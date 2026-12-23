/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.PrequantumIntegrality.Irreducible
import Canon.Lemmas.QuantumRep.AnalyticSections.HolomorphicRatio
import Canon.Lemmas.QuantumRep.AnalyticSections.NormalSections
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.StatementNotions.ChernForm.HolomorphicMaps

/-!
# The Verlinde bundle and the sections over the moduli variety

Let the moduli space of flat connections be the space of complex points of a normal variety `X`,
with the complex structure of a point of Teichmüller space over the irreducible classes, and let `N`
be a line bundle on `X` whose analytic line bundle is the `k`-th power of the line bundle of the
moduli space. Then the algebraic sections of `N` over `X` are the elements of the fibre of the
Verlinde bundle: the smooth sections over the irreducible classes that are holomorphic and extend
continuously to the whole space.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_addEquiv_verlindeFibre`: the identification.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter Topology
open StatementNotions StatementNotions.SchemePoints FlatConnection Supplements
open FurtherTheory.Faithful (isOpenQuotientMap_proj isOpen_irreducibleModuli)
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The part of the circle bundle over the irreducible classes is dense. -/
theorem dense_preimage_irreducibleModuli : Dense {p | Q.proj p ∈ irreducibleModuli g n d} :=
  (LaszloCone.hasConeCharts Q.two_le_genus Q.rank_pos).dense.preimage
    (isOpenQuotientMap_proj Q).isOpenMap

/-- The values `v s` of the sections `s` of the line bundle `N` on a scheme `X`, functions on the
circle bundle, identify the analytic line bundle of `N` with the `k`-th power of the line bundle of
`Q`, for the complex structure of `h`. -/
structure IsAnalyticLine (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    {X : Over (Spec (CommRingCat.of ℂ))} (x : Q.Total → analyticPoints X) (N : X.left.Modules)
    (k : ℕ+) (v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ) : Prop where
  smul : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (s : Γ(N, W)) (f : Γ(X.left, W')) (p : Q.Total),
    x p ∈ pointsIn W' → v (f • N.res hW s) p = evalOrZero f (x p) * v s p
  ne_zero : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ∀ p, x p ∈ pointsIn W → v e p ≠ 0
  rotate : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ∀ (c : Circle) (p : Q.Total),
    x p ∈ pointsIn W → v e (c • p) * (c : ℂ) ^ (k : ℕ) = v e p
  continuousOn : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e →
    ContinuousOn (v e) {p | x p ∈ pointsIn W}
  contMDiffAt : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ∀ p : Q.CircleBundle,
    x p.1 ∈ pointsIn W →
      ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : Q.CircleBundle => v e q.1) p
  isHolomorphicAt : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ∀ p : Q.CircleBundle,
    x p.1 ∈ pointsIn W → Q.IsHolomorphicAt h hh k (fun q : Q.CircleBundle => v e q.1) p

variable {Q} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {X : Over (Spec (CommRingCat.of ℂ))} {N : X.left.Modules} {k : ℕ+}
  {v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ}

namespace IsAnalyticLine

variable {x : Q.Total → analyticPoints X}

/-- The values of a restriction. -/
theorem res (hv : Q.IsAnalyticLine h hh x N k v) {W W' : X.left.Opens} (hW : W' ≤ W) (s : Γ(N, W))
    {p : Q.Total} (hp : x p ∈ pointsIn W') : v (N.res hW s) p = v s p := by
  have h1 := hv.smul hW s 1 p hp
  rwa [one_smul, evalOrZero_of_mem _ hp, map_one, one_mul] at h1

/-- The values of a multiple. -/
theorem smul_apply (hv : Q.IsAnalyticLine h hh x N k v) {W : X.left.Opens} (f : Γ(X.left, W))
    (s : Γ(N, W)) {p : Q.Total} (hp : x p ∈ pointsIn W) :
    v (f • s) p = evalOrZero f (x p) * v s p := by
  have h1 := hv.smul le_rfl s f p hp
  rwa [res_self] at h1

/-- Near a point the values of a section are those of a generator times a regular function. -/
theorem exists_eq_mul (hv : Q.IsAnalyticLine h hh x N k v) (hN : N.IsInvertible) (s : Γ(N, ⊤))
    (p : Q.Total) : ∃ (W : X.left.Opens) (e : Γ(N, W)) (a : Γ(X.left, W)), IsGenerator N e ∧
      x p ∈ pointsIn W ∧ ∀ q, x q ∈ pointsIn W → v s q = evalOrZero a (x q) * v e q := by
  obtain ⟨W, hW, e, he⟩ := hN.exists_isGenerator (basePoint (x p))
  obtain ⟨a, ha⟩ := (he W le_rfl).2 (N.res le_top s)
  dsimp only at ha
  rw [res_self] at ha
  exact ⟨W, e, a, he, mem_pointsIn_iff.2 hW, fun q hq => by
    rw [← hv.smul_apply a e hq, ha, hv.res le_top s hq]⟩

/-- The values of a section over the whole space are continuous. -/
theorem continuous_apply (hv : Q.IsAnalyticLine h hh x N k v) (hN : N.IsInvertible)
    (hx : Continuous x) (s : Γ(N, ⊤)) : Continuous (v s) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨W, e, a, he, hp, ha⟩ := hv.exists_eq_mul hN s p
  have ha' : ContinuousOn (evalOrZero a) (pointsIn W) :=
    continuousOn_iff_continuous_domRestrict.2 ((continuous_evalHom a).congr fun q =>
      (evalOrZero_of_mem a q.2).symm)
  exact (((ha'.comp hx.continuousOn fun _ hq => hq).mul (hv.continuousOn e he)).congr
    ha).continuousAt (((isOpen_pointsIn W).preimage hx).mem_nhds hp)

/-- The values of a sum. -/
theorem add_apply (hv : Q.IsAnalyticLine h hh x N k v) (hN : N.IsInvertible) (s s' : Γ(N, ⊤))
    (p : Q.Total) : v (s + s') p = v s p + v s' p := by
  obtain ⟨W, hW, e, he⟩ := hN.exists_isGenerator (basePoint (x p))
  have hp : x p ∈ pointsIn W := mem_pointsIn_iff.2 hW
  obtain ⟨a, ha⟩ := (he W le_rfl).2 (N.res le_top s)
  obtain ⟨b, hb⟩ := (he W le_rfl).2 (N.res le_top s')
  dsimp only at ha hb
  rw [res_self] at ha hb
  have h1 : (a + b) • e = N.res le_top (s + s') := by
    rw [add_smul, ha, hb]
    exact (map_add (N.presheaf.map (homOfLE le_top).op).hom s s').symm
  rw [← hv.res le_top s hp, ← hv.res le_top s' hp, ← hv.res le_top (s + s') hp, ← h1, ← ha, ← hb,
    hv.smul_apply _ e hp, hv.smul_apply _ e hp, hv.smul_apply _ e hp, evalOrZero_of_mem _ hp,
    evalOrZero_of_mem _ hp, evalOrZero_of_mem _ hp, map_add, add_mul]

/-- A section without values other than zero is zero. -/
theorem eq_zero [LocallyOfFiniteType X.hom] [IsReduced X.left]
    (hv : Q.IsAnalyticLine h hh x N k v) (hN : N.IsInvertible) (hx : Function.Surjective x)
    {s : Γ(N, ⊤)} (hs : ∀ p, v s p = 0) : s = 0 := by
  have h1 (y : X.left) : ∃ V : X.left.Opens, y ∈ V ∧ N.res (le_top : V ≤ ⊤) s = 0 := by
    obtain ⟨V, hy, e, he⟩ := hN.exists_isGenerator y
    obtain ⟨a, ha⟩ := (he V le_rfl).2 (N.res le_top s)
    dsimp only at ha
    rw [res_self] at ha
    refine ⟨V, hy, ?_⟩
    rw [← ha, QuantumRep.AnalyticSections.eq_of_evalOrZero_eq (f := a) (g := 0) fun p hp => ?_,
      zero_smul]
    obtain ⟨q, rfl⟩ := hx p
    have h2 := hv.res le_top s hp
    rw [← ha, hv.smul_apply _ _ hp, hs] at h2
    rw [(mul_eq_zero.1 h2).resolve_right (hv.ne_zero _ he _ hp), evalOrZero_of_mem _ hp, map_zero]
  choose V hV hs' using h1
  exact TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab X.left) V ⊤
    (fun y => homOfLE le_top) (fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hV y⟩) s 0
    fun y => (hs' y).trans (map_zero (N.presheaf.map (homOfLE le_top).op).hom).symm

end IsAnalyticLine

/-- A section over the moduli space under the rotations of the circle bundle. -/
theorem apply_smul_mul_pow {F : Q.Total → ℂ} (hF : F ∈ Q.globalSections k h hh) (c : Circle)
    (p : Q.Total) : F (c • p) * (c : ℂ) ^ (k : ℕ) = F p := by
  have h1 : Continuous fun p => F (c • p) * (c : ℂ) ^ (k : ℕ) :=
    (hF.1.comp (continuous_const_smul c)).mul continuous_const
  refine congrFun (h1.ext_on Q.dense_preimage_irreducibleModuli hF.1 fun p hp => ?_) p
  have hcp : Q.proj (c • p) = Q.proj p := ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
  exact hF.2.1.2 c ⟨p, hp⟩ ⟨c • p, hcp ▸ hp⟩ rfl

/-- A continuous section that is holomorphic over the irreducible classes is algebraic. -/
theorem exists_section_eq [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
    (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) (hN : N.IsInvertible)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    {U : X.left.Opens} (hU₀ : (U : Set X.left).Nonempty)
    (hU : ∀ p ∈ pointsIn U, Φ p ∈ irreducibleModuli g n d)
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N k v) {f : Q.CircleBundle → ℂ}
    (hf : f ∈ Q.verlindeFibre k h hh) :
    ∃ s : Γ(N, ⊤), ∀ p : Q.CircleBundle, v s p.1 = f p := by
  let _ := Q.charted
  have := Q.isManifold
  have ⟨hfs, hfh, F, hF, hFf⟩ := hf
  have : CompactSpace (SpecialUnitaryModuli g n d) := FurtherTheory.Faithful.compactSpace_moduli
  have : CompactSpace (analyticPoints X) := Φ.symm.compactSpace
  have hπ : IsOpenQuotientMap fun p : Q.Total => Φ.symm (Q.proj p) :=
    Φ.symm.isOpenQuotientMap.comp (isOpenQuotientMap_proj Q)
  have hFc (c : Circle) (p : Q.Total) : F (c • p) * (c : ℂ) ^ (k : ℕ) = F p :=
    apply_smul_mul_pow ⟨hF, (funext hFf : F ∘ _ = f) ▸ hf⟩ c p
  -- the coefficients
  choose r hr using hπ.surjective
  let τ {W : X.left.Opens} (e : Γ(N, W)) (q : analyticPoints X) : ℂ := F (r q) / v e (r q)
  have hτ {W : X.left.Opens} {e : Γ(N, W)} (he : IsGenerator N e) {p : Q.Total}
      (hp : Φ.symm (Q.proj p) ∈ pointsIn W) : F p = τ e (Φ.symm (Q.proj p)) * v e p := by
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff p (r (Φ.symm (Q.proj p)))).1 (Φ.symm.injective (hr _).symm)
    have h1 := hv.rotate e he c p hp
    have h2 : v e (c • p) ≠ 0 := fun h0 => hv.ne_zero e he p hp (by rw [← h1, h0, zero_mul])
    simp only [τ, ← hc]
    rw [← hFc c p, ← h1, ← mul_assoc, div_mul_cancel₀ _ h2]
  have hc {W : X.left.Opens} (e : Γ(N, W)) (he : IsGenerator N e) :
      ContinuousOn (τ e) (pointsIn W) := by
    refine (hπ.isQuotientMap.continuousOn_isOpen_iff (isOpen_pointsIn W)).2 ?_
    refine (hF.continuousOn.div (hv.continuousOn e he) fun p hp => hv.ne_zero e he p hp).congr
      fun p hp => ?_
    exact (eq_div_iff (hv.ne_zero e he p hp)).2 (hτ he hp).symm
  have hx (q : analyticPoints X) : Φ.symm (Q.proj (r q)) = q := hr q
  have hres {W W' : X.left.Opens} (hW : W' ≤ W) (e : Γ(N, W)) (e' : Γ(N, W')) (f : Γ(X.left, W'))
      (he : IsGenerator N e) (he' : IsGenerator N e') (hf : N.res hW e = f • e')
      (q : analyticPoints X) (hq : q ∈ pointsIn W') : τ e' q = evalOrZero f q * τ e q := by
    have hq' : Φ.symm (Q.proj (r q)) ∈ pointsIn W' := (hx q).symm ▸ hq
    have h1 : v e (r q) = evalOrZero f q * v e' (r q) := by
      rw [← hv.res hW e hq', hf, hv.smul_apply f e' hq', hx]
    have h3 : v e' (r q) ≠ 0 := hv.ne_zero e' he' _ hq'
    have h4 := hτ he (pointsIn_mono hW hq')
    have h5 := hτ he' hq'
    rw [hx] at h4 h5
    refine mul_right_cancel₀ h3 ?_
    rw [← h5, h4, h1]
    ring
  have hd {W : X.left.Opens} (e : Γ(N, W)) (he : IsGenerator N e) {m : ℕ}
      (s : (Fin m → ℂ) → analyticPoints X) (y : Fin m → ℂ) (hs : ContinuousAt s y)
      (hyW : s y ∈ pointsIn W) (hyU : s y ∈ pointsIn U)
      (hy : ∀ {V : X.left.Opens} (f : Γ(X.left, V)), s y ∈ pointsIn V →
        DifferentiableAt ℂ (fun z => evalOrZero f (s z)) y) :
      DifferentiableAt ℂ (fun z => τ e (s z)) y := by
    classical
    let m₀ : irreducibleModuli g n d := ⟨Φ (s y), hU _ hyU⟩
    let s' (z : Fin m → ℂ) : irreducibleModuli g n d :=
      if hz : Φ (s z) ∈ irreducibleModuli g n d then ⟨Φ (s z), hz⟩ else m₀
    have hs' : ∀ᶠ z in 𝓝 y, (s' z).1 = Φ (s z) := by
      filter_upwards [(Φ.continuous.continuousAt.comp hs).eventually_mem
        (isOpen_irreducibleModuli.mem_nhds (hU _ hyU))] with z hz
      exact congrArg Subtype.val (dif_pos hz)
    have hsy : s' y = m₀ := dif_pos (hU _ hyU)
    have hs'c : ContinuousAt s' y := IsInducing.subtypeVal.continuousAt_iff.2
      ((Φ.continuous.continuousAt.comp hs).congr (hs'.mono fun _ => Eq.symm))
    let p₀ : Q.CircleBundle := ⟨r (s y), by
      rw [← Φ.apply_symm_apply (Q.proj (r (s y))), hx]
      exact hU _ hyU⟩
    have hp₀ : Q.projIrr p₀ = s' y := hsy.symm ▸ Subtype.ext
      ((Φ.apply_symm_apply _).symm.trans (congrArg Φ (hx (s y))))
    have hp₀W : Φ.symm (Q.proj p₀.1) ∈ pointsIn W := (hx (s y)).symm ▸ hyW
    let φ (m : irreducibleModuli g n d) : ℂ := τ e (Φ.symm m.1)
    have hfe : ∀ᶠ q in 𝓝 p₀, f q = φ (Q.projIrr q) * v e q.1 := by
      have h1 : Continuous fun q : Q.CircleBundle => Φ.symm (Q.proj q.1) :=
        hπ.continuous.comp continuous_subtype_val
      filter_upwards [h1.continuousAt.eventually_mem ((isOpen_pointsIn W).mem_nhds hp₀W)] with q hq
      rw [← hFf]
      exact hτ he hq
    obtain ⟨hφ, hφJ⟩ := contMDiffAt_of_eq_mul (φ := φ) (hfs.1 p₀) (hfh p₀)
      (hv.contMDiffAt e he p₀ hp₀W) (hv.isHolomorphicAt e he p₀ hp₀W) (hv.ne_zero e he _ hp₀W) hfe
    rw [hp₀] at hφ hφJ
    refine (hΦ.differentiableAt_comp hs'c (hφ.mdifferentiableAt (by simp)) hφJ
      fun f' hf' => ?_).congr_of_eventuallyEq ?_
    · have h1 : Φ.symm (s' y).1 ∈ pointsIn _ := hf'
      rw [hs'.self_of_nhds, Φ.symm_apply_apply] at h1
      refine (hy f' h1).congr_of_eventuallyEq (hs'.mono fun z hz => ?_)
      exact congrArg (evalOrZero f') ((congrArg Φ.symm hz).trans (Φ.symm_apply_apply _))
    · exact hs'.mono fun z hz => congrArg (τ e)
        ((congrArg Φ.symm hz).trans (Φ.symm_apply_apply _)).symm
  obtain ⟨s, hs⟩ := QuantumRep.AnalyticSections.exists_section_of_coefficients (τ := τ) hX hN
    hres hc hU₀ hd
  refine ⟨s, fun p => ?_⟩
  obtain ⟨W, hW, e, he⟩ := hN.exists_isGenerator (basePoint (Φ.symm (Q.proj p.1)))
  obtain ⟨a, ha⟩ := (he W le_rfl).2 (N.res le_top s)
  have hp : Φ.symm (Q.proj p.1) ∈ pointsIn W := mem_pointsIn_iff.2 hW
  dsimp only at ha
  rw [res_self] at ha
  rw [← hFf, hτ he hp, ← hs e he a ha.symm _ hp, ← hv.smul_apply a e hp, ha, hv.res le_top s hp]

/-- A section of the line bundle is holomorphic over the irreducible classes. -/
theorem IsAnalyticLine.mem_verlindeFibre (hN : N.IsInvertible)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N k v) (s : Γ(N, ⊤)) :
    (fun p : Q.CircleBundle => v s p.1) ∈ Q.verlindeFibre k h hh := by
  let _ := Q.charted
  have hx : Continuous fun p : Q.Total => Φ.symm (Q.proj p) :=
    Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  have h1 (p : Q.CircleBundle) : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : Q.CircleBundle => v s p.1) p ∧
        Q.IsHolomorphicAt h hh k (fun p : Q.CircleBundle => v s p.1) p := by
    obtain ⟨W, e, a, he, hp, ha⟩ := hv.exists_eq_mul hN s p.1
    refine isHolomorphicAt_of_eq_mul (φ := fun m => evalOrZero a (Φ.symm m.1))
      (hv.contMDiffAt e he p hp) (hv.isHolomorphicAt e he p hp) ?_ ?_ ?_
    · exact hΦ.contMDiffAt a hp
    · exact (hΦ.2.1 a).2 _ hp
    · filter_upwards [((isOpen_pointsIn W).preimage
        (hx.comp continuous_subtype_val)).mem_nhds hp] with q hq
      exact ha _ hq
  refine ⟨⟨fun p => (h1 p).1, fun c p q hpq => ?_⟩, fun p => (h1 p).2, v s,
    hv.continuous_apply hN hx s, fun _ => rfl⟩
  obtain ⟨W, e, a, he, hp, ha⟩ := hv.exists_eq_mul hN s p.1
  have hq : Q.proj q.1 = Q.proj p.1 := ((Q.proj_eq_iff _ _).2 ⟨c, hpq⟩).symm
  have h2 := hv.rotate e he c p.1 hp
  change v s q.1 * (c : ℂ) ^ (k : ℕ) = v s p.1
  rw [ha _ hp, ha q.1 (by rw [hq]; exact hp), mul_assoc, hq, ← h2, hpq]

/-- The sections of the line bundle are elements of the fibre of the Verlinde bundle. -/
theorem IsAnalyticLine.exists_addHom [LocallyOfFiniteType X.hom] [IsReduced X.left]
    (hN : N.IsInvertible) (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N k v) :
    ∃ E : Γ(N, ⊤) →+ Q.verlindeFibre k h hh, Function.Injective E ∧
      (∀ (c : ℂ) (s : Γ(N, ⊤)), E (constHom (X := X) ⊤ c • s) = c • E s) ∧
        ∀ (s : Γ(N, ⊤)) (p : Q.CircleBundle), (E s).1 p = v s p.1 := by
  have hx : Continuous fun p : Q.Total => Φ.symm (Q.proj p) :=
    Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  let E : Γ(N, ⊤) →+ Q.verlindeFibre k h hh :=
    { toFun s := ⟨fun p => v s p.1, hv.mem_verlindeFibre hN Φ hΦ s⟩
      map_zero' := Subtype.ext (funext fun p => by
        have h1 := hv.add_apply hN 0 0 p.1
        rw [add_zero] at h1
        exact left_eq_add.1 h1)
      map_add' s s' := Subtype.ext (funext fun p => hv.add_apply hN s s' p.1) }
  refine ⟨E, (injective_iff_map_eq_zero E).2 fun s hs => ?_,
    fun c s => Subtype.ext (funext fun p => ?_), fun _ _ => rfl⟩
  · refine hv.eq_zero hN (Φ.symm.surjective.comp Q.isQuotientMap_proj.surjective) fun p => ?_
    exact congrFun ((hv.continuous_apply hN hx s).ext_on Q.dense_preimage_irreducibleModuli
      continuous_const fun p hp => congrFun (congrArg Subtype.val hs) ⟨p, hp⟩) p
  have hp : Φ.symm (Q.proj p.1) ∈ pointsIn (⊤ : X.left.Opens) := by
    rw [pointsIn_top]
    exact Set.mem_univ _
  refine (hv.smul_apply _ s hp).trans ?_
  rw [evalOrZero_of_mem _ hp]
  exact congrArg (· * _) (congrArg (· c) (evalHom_comp_constHom _ hp))

/-- **The fibre of the Verlinde bundle is the space of sections over the moduli space.** -/
theorem exists_addEquiv_verlindeFibre [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x))
    (hN : N.IsInvertible) (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    {U : X.left.Opens} (hU₀ : (U : Set X.left).Nonempty)
    (hU : ∀ p ∈ pointsIn U, Φ p ∈ irreducibleModuli g n d)
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N k v) :
    ∃ E : Γ(N, ⊤) ≃+ Q.verlindeFibre k h hh,
      (∀ (c : ℂ) (s : Γ(N, ⊤)), E (constHom (X := X) ⊤ c • s) = c • E s) ∧
        ∀ (s : Γ(N, ⊤)) (p : Q.CircleBundle), (E s).1 p = v s p.1 := by
  obtain ⟨E, hE, hc, hv'⟩ := hv.exists_addHom hN Φ hΦ
  refine ⟨AddEquiv.ofBijective E ⟨hE, fun f => ?_⟩, hc, hv'⟩
  obtain ⟨s, hs⟩ := exists_section_eq hX hN Φ hΦ hU₀ hU hv f.2
  exact ⟨s, Subtype.ext (funext fun p => (hv' s p).trans (hs p))⟩

end QuantumRep.SUn.QuantumModuli
