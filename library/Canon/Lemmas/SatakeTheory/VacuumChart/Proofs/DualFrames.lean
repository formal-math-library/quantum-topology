import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Height
import Canon.Lemmas.SatakeTheory.VacuumChart.DualFrame
import Canon.Lemmas.SatakeTheory.VacuumChart.HomogeneousFields
import Canon.Lemmas.SatakeTheory.VacuumChart.NegativeSections
import Canon.Lemmas.SatakeTheory.VacuumChart.RowBrackets
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusRows

/-!
# Dual frames

A chart around the split bundles with fixed torus bundle has a dual frame: the sections of the
adjoint bundle of negative degree are dual to some of the coordinates of weights that are not
positive.

## Main results

* `DerivedGeometry.ClassicalPrestack.SliceChart.ker_origin`: functions that vanish at the origin.
* `SatakeTheory.CoarseFunctor.exists_isDualFrame`: **dual frames** and the number of their elements.
-/

noncomputable section

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.ClassicalPrestack
open HopfAlgebra (PointDerivation adjointCoact antipode IsReductive Pinning)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

/-- Let finitely many linear forms separate the vectors of each of a family of subspaces, and let
each form vanish on all but one of these. Some of the forms have dual vectors and still separate.
Their number is the dimension of the sum of the subspaces. -/
theorem exists_finset_dual {k M ι μ : Type*} [Field k] [AddCommGroup M] [Module k M] [Finite ι]
    [DecidableEq ι] {V : μ → Submodule k M} {f : ι → Module.Dual k M} {w : ι → μ}
    (h₀ : ∀ i m, w i ≠ m → V m ≤ LinearMap.ker (f i))
    (h : ∀ m, ∀ g ∈ V m, (∀ i, f i g = 0) → g = 0) :
    ∃ I : Finset ι, (∀ m, ∀ g ∈ V m, (∀ i ∈ I, w i = m → f i g = 0) → g = 0) ∧
      (∀ i ∈ I, ∃ g ∈ V (w i), ∀ j ∈ I, f j g = if i = j then 1 else 0) ∧
        I.card = Module.finrank k ↥(⨆ m, V m) := by
  cases nonempty_fintype ι
  obtain ⟨I, hI, hmin⟩ := (wellFounded_lt (α := Finset ι)).has_min
    {I | ∀ m, ∀ g ∈ V m, (∀ i ∈ I, f i g = 0) → g = 0}
    ⟨Finset.univ, fun m g hg hi ↦ h m g hg fun i ↦ hi i (Finset.mem_univ i)⟩
  have hdual (i) (hi : i ∈ I) : ∃ g ∈ V (w i), ∀ j ∈ I, f j g = if i = j then 1 else 0 := by
    have h₁ : ¬ ∀ m, ∀ g ∈ V m, (∀ j ∈ I.erase i, f j g = 0) → g = 0 :=
      fun h ↦ hmin _ h (Finset.erase_ssubset hi)
    push Not at h₁
    obtain ⟨m, g, hg, hgi, hg₀⟩ := h₁
    have h₂ : f i g ≠ 0 := fun h₂ ↦ hg₀ (hI m g hg fun j hj ↦ by
      obtain rfl | hij := eq_or_ne j i
      exacts [h₂, hgi j (Finset.mem_erase.2 ⟨hij, hj⟩)])
    obtain rfl : w i = m := by
      by_contra hm
      exact h₂ (h₀ i m hm hg)
    refine ⟨(f i g)⁻¹ • g, (V _).smul_mem _ hg, fun j hj ↦ ?_⟩
    rw [map_smul, smul_eq_mul]
    split_ifs with hij
    · rw [← hij, inv_mul_cancel₀ h₂]
    · rw [hgi j (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩), mul_zero]
  refine ⟨I, fun m g hg hi ↦ hI m g hg fun i hiI ↦ ?_, hdual, ?_⟩
  · by_cases hm : w i = m
    exacts [hi i hiI hm, h₀ i m hm hg]
  -- the forms are coordinates of the sum
  let φ : ↥(⨆ m, V m) →ₗ[k] I → k := LinearMap.pi fun i ↦ f i ∘ₗ Submodule.subtype _
  have hφ : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun g hg ↦ Subtype.ext ?_, fun x ↦ ?_⟩
    · obtain ⟨s, hs, hsg⟩ := (Submodule.mem_iSup_iff_exists_finsupp V g.1).1 g.2
      refine hsg.symm.trans (Finset.sum_eq_zero fun m hm ↦ hI m _ (hs m) fun i hi ↦ ?_)
      by_cases him : w i = m
      · refine Eq.trans ?_ ((congrArg (f i) hsg).trans (congrFun hg ⟨i, hi⟩))
        rw [Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem m hm]
        exact fun m' _ hm' ↦ h₀ i m' (him ▸ hm'.symm) (hs m')
      · exact h₀ i m him (hs m)
    · choose! g hg hgi using hdual
      refine ⟨∑ i : I, x i • ⟨g i, Submodule.mem_iSup_of_mem _ (hg i i.2)⟩, funext fun j ↦ ?_⟩
      simp [φ, hgi _ _ j j.2]
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

end SatakeTheory.CoarseFunctor

namespace DerivedGeometry.ClassicalPrestack.SliceChart

variable {k : Type u} [Field k] {Y : ClassicalPrestack k} {a : Y.obj} {n : ℕ} (S : SliceChart Y a n)

/-- The action of a number on the functions of the chart. -/
private def act (t : kˣ) : Y.p.obj S.point →ₐ[k] Y.p.obj S.point :=
  (Y.p.map (S.scaling.smul (Units.map (algebraMap k (Y.p.obj S.point)) t) (𝟙 _))).hom

private theorem act_apply (t : kˣ) {q : ℤ} {f : Y.p.obj S.point}
    (hf : f ∈ S.scaling.functionWeight q) : S.act t f = (↑(t ^ q) : k) • f := by
  refine (hf _ _).trans ?_
  rw [CategoryTheory.Functor.map_id, Algebra.smul_def, ← map_zpow]
  rfl

private theorem eq_zero_of_act [Infinite k] {E : Y.p.obj S.point →ₗ[k] k} {N : ℤ}
    (hE : ∀ t f, E (S.act t f) = ↑(t ^ N) * E f) {q : ℤ} (hq : q ≠ N) {f : Y.p.obj S.point}
    (hf : f ∈ S.scaling.functionWeight q) : E f = 0 := by
  have h := (⊥ : Submodule k k).mem_of_sum_zpow_smul_mem
    (f := .single q (E f) - .single N (E f)) (fun t ↦ by
      have h₁ := hE t f
      rw [S.act_apply t hf, map_smul, smul_eq_mul] at h₁
      rw [Finsupp.sum_sub_index (by simp [mul_sub]), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), smul_eq_mul, smul_eq_mul, h₁, sub_self]
      exact zero_mem _) q
  simpa [Finsupp.single_eq_of_ne hq] using h

variable {z : Y.p.obj S.point →ₐ[k] k} (hz : ∀ i, z (S.coordinates.coord i) = 0)

include hz

/-- The functions that vanish at the origin are the combinations of the coordinates. -/
theorem ker_origin : RingHom.ker z = Ideal.span (Set.range S.coordinates.coord) := by
  set J := Ideal.span (Set.range S.coordinates.coord)
  have hJ : J ≤ RingHom.ker z := Ideal.span_le.2 (Set.range_subset_iff.2 hz)
  refine le_antisymm (fun f hf ↦ ?_) hJ
  obtain ⟨p, hp⟩ := S.bijective_aeval.2 ((Y.p.map S.slice).hom f)
  let x (i : {i // 0 < S.weight i}) := S.coordinates.coord i
  have h₁ : f - MvPolynomial.aeval x p ∈ J := by
    refine Ideal.span_mono (Set.image_subset_range _ _) (S.ker_slice.le ?_)
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, ← hp]
    exact (DFunLike.congr_fun (MvPolynomial.comp_aeval x (Y.p.map S.slice).hom) p).symm
  have h₂ : MvPolynomial.aeval x p - algebraMap k _ (MvPolynomial.constantCoeff p) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have h₃ : (fun i ↦ Ideal.Quotient.mkₐ k J (x i)) = 0 :=
      funext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
    refine (DFunLike.congr_fun (MvPolynomial.comp_aeval x (Ideal.Quotient.mkₐ k J)) p).trans ?_
    rw [h₃, MvPolynomial.aeval_zero]
    rfl
  have h₃ := add_mem h₁ h₂
  rw [sub_add_sub_cancel] at h₃
  have h₄ := hJ h₃
  rw [RingHom.mem_ker, map_sub, show z f = 0 from hf, zero_sub, neg_eq_zero, AlgHom.commutes] at h₄
  rwa [show MvPolynomial.constantCoeff p = 0 from h₄, map_zero, sub_zero] at h₃

private theorem origin_act (t : kˣ) (f : Y.p.obj S.point) : z (S.act t f) = z f := by
  have h₁ : f - algebraMap k _ (z f) ∈ Ideal.span (Set.range S.coordinates.coord) := by
    rw [← S.ker_origin hz, RingHom.mem_ker, map_sub, AlgHom.commutes]
    exact sub_self _
  have h₂ : Ideal.span (Set.range S.coordinates.coord) ≤ RingHom.ker (z.comp (S.act t)) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i ↦ by
      refine (congrArg z (S.act_apply t (S.coord_mem i))).trans ?_
      rw [map_smul, hz, smul_zero])
  have h₃ := h₂ h₁
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at h₃
  exact h₃

variable [Infinite k]

/-- Functions of a weight that is not zero vanish at the origin. -/
theorem origin_eq_zero {q : ℤ} (hq : q ≠ 0) {f : Y.p.obj S.point}
    (hf : f ∈ S.scaling.functionWeight q) : z f = 0 :=
  S.eq_zero_of_act (E := z.toLinearMap) (N := 0) (fun t f ↦ by simp [S.origin_act hz]) hq hf

/-- The derivative of a function by a coordinate of another weight vanishes at the origin. -/
theorem origin_deriv_eq_zero {q : ℤ} {j : Fin n} (hq : q ≠ S.scale * S.weight j)
    {f : Y.p.obj S.point} (hf : f ∈ S.scaling.functionWeight q) :
    z (S.coordinates.deriv j f) = 0 := by
  classical
  let E := S.coordinates.tangentVector z j
  refine S.eq_zero_of_act (E := E.1) (N := S.scale * S.weight j) (fun t f ↦ ?_) hq hf
  have h₁ := comp_mem_tangentVectors (S.act t) E.2 (p := z) fun f ↦ S.origin_act hz t f
  have h₂ : (⟨_, h₁⟩ : tangentVectors z) = (↑(t ^ (S.scale * S.weight j)) : k) • E := by
    have h₃ (l) : E.1 (S.act t (S.coordinates.coord l)) =
        if j = l then ↑(t ^ (S.scale * S.weight j)) else 0 := by
      rw [S.act_apply t (S.coord_mem l), map_smul, smul_eq_mul]
      refine (congrArg (_ * z ·) (S.coordinates.deriv_coord j l)).trans ?_
      split_ifs with h
      · rw [map_one, mul_one, h]
      · rw [map_zero, mul_zero]
    rw [S.coordinates.eq_sum_tangentVector z ⟨_, h₁⟩]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h₃, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, E]
  exact LinearMap.congr_fun (congrArg Subtype.val h₂) f

end DerivedGeometry.ClassicalPrestack.SliceChart

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {r : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {Y : ClassicalPrestack k} {a : Y.obj} {n : ℕ} {S : SliceChart Y a n}
  {T : TwoChartTorsor H C (Y.p.obj S.point)}
  {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A section of the adjoint bundle at the origin gives vertical fields of all weights. -/
theorem exists_homogeneous_field (hT : IsSubmersive T)
    (hV : ∀ {D : Derivation k (Y.p.obj S.point) (Y.p.obj S.point)} {e : Module.End k T.P},
      ExtendChartLifts T D e e → IsVertical (w := S.point) D)
    (hκ : AreOriginRows hd S.coordinates T κ)
    {θ : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k} (hθ : ∀ x, θ (T₀.cech _ 0 x) = 0)
    (hc : ∀ l, S.weight l ≠ 1 → θ (κ l) = 0)
    {g : (T₀.P₀.rows fun i j ↦ antipode k (d j i)) × T₀.P₁.rows fun i j ↦ antipode k (d j i)}
    (hg : T₀.cech _ 0 g = 0) (m : ℤ) :
    ∃ v : Derivation k (Y.p.obj S.point) (Y.p.obj S.point), IsVertical (w := S.point) v ∧
      (∀ l, v (S.coordinates.coord l) ∈
        S.scaling.functionWeight (S.scale * (m + S.weight l - 1))) ∧
      (∀ l, v (S.coordinates.coord l) ∈ Ideal.span (Set.range S.coordinates.coord)) ∧
      ∀ j, S.weight j = m → S.coordinates.deriv j (∑ l, θ (κ l) • v (S.coordinates.coord l)) +
        algebraMap k _ (θ ((adjointDerivation T₀.P hd (T₀.ι₀.mapRows g.1)).2.mapRows (κ j))) ∈
          Ideal.span (Set.range S.coordinates.coord) := by
  obtain ⟨z, D, e, hDe, hz, hzD, hD⟩ := hκ.exists_vertical hT hg
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨v, hv, hvq⟩ := (hV hDe).exists_homogeneous S.scaling S.coordinates (S.scale * (m - 1))
  have h₁ (E : Y.p.obj S.point →ₗ[k] k) {q : ℤ} {f} (hE : ∀ p, p ≠ q →
      ∀ f ∈ S.scaling.functionWeight p, E f = 0)
      (hf : f ∈ ⨆ (p : ℤ) (_ : p ≠ q), S.scaling.functionWeight p) : E f = 0 :=
    (iSup₂_le hE : _ ≤ LinearMap.ker E) hf
  rw [← S.ker_origin hz]
  refine ⟨v, hv, fun l ↦ ?_, fun l ↦ ?_, fun j hj ↦ ?_⟩
  · convert (hvq _ _ (S.coord_mem l)).1 using 2
    ring
  · obtain ⟨h₂, h₃⟩ := hvq _ _ (S.coord_mem l)
    by_cases hq : S.scale * S.weight l + S.scale * (m - 1) = 0
    · have h₄ := h₁ z.toLinearMap (fun p hp f hf ↦ S.origin_eq_zero hz (hq ▸ hp) hf) h₃
      rw [map_sub, sub_eq_zero] at h₄
      exact h₄.symm.trans (hzD _)
    · exact S.origin_eq_zero hz hq h₂
  · have h₂ (l) : θ (κ l) * z (S.coordinates.deriv j (v (S.coordinates.coord l))) =
        θ (κ l) * z (S.coordinates.deriv j (D (S.coordinates.coord l))) := by
      by_cases hl : S.weight l = 1
      · have h₃ := h₁ (z.toLinearMap ∘ₗ (S.coordinates.deriv j : _ →ₗ[k] _)) (fun p hp f hf ↦
          S.origin_deriv_eq_zero hz (fun h ↦ hp (h.trans (by rw [hj, hl]; ring))) hf)
          (hvq _ _ (S.coord_mem l)).2
        rw [map_sub, sub_eq_zero] at h₃
        exact congrArg _ h₃.symm
      · rw [hc l hl, zero_mul, zero_mul]
    obtain ⟨x, hx⟩ := hD j
    have h₃ := hθ x
    rw [hx, map_add, map_sum] at h₃
    rw [RingHom.mem_ker, map_add, map_sum, map_sum, AlgHom.commutes, add_comm]
    refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun l _ ↦ ?_)) h₃
    rw [Derivation.map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h₂, mul_comm]

/-- A degree that is positive on the simple roots is positive on the positive roots. -/
theorem degree_pos (hG : IsReductive k H) {deg : Λ →+ ℤ} (hdeg : ∀ α ∈ P.simpleRoots, 0 < deg α)
    {α : Λ} (hα : α ∈ P.positiveRoots) : 0 < deg α := by
  classical
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨deg', -, h, -⟩ := P.exists_isPositiveGrading_height hG
  induction hn : (deg' α).toNat using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    by_cases hs : α ∈ P.simpleRoots
    · exact hdeg α hs
    · have h₁ : ¬ ∀ β ∈ P.positiveRoots, ∀ γ ∈ P.positiveRoots, β + γ ≠ α := fun h ↦ hs ⟨hα, h⟩
      push Not at h₁
      obtain ⟨β, hβ, γ, hγ, rfl⟩ := h₁
      have h₂ := (h β hβ).1
      have h₃ := (h γ hγ).1
      rw [map_add] at hn ⊢
      exact add_pos (ih _ (by omega) hβ rfl) (ih _ (by omega) hγ rfl)

variable (hd) in
/-- The action of adjoint rows on a row. -/
private def rowAction (v : T₀.P.rows fun i j ↦ antipode k (d j i)) :
    (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] T₀.P.rows fun i j ↦ antipode k (d j i) where
  toFun e := (adjointDerivation T₀.P hd e).2.mapRows v
  map_add' e e' := Subtype.ext (funext fun _ ↦ LinearMap.congr_fun
    (congrArg Subtype.val (map_add (adjointDerivation T₀.P hd) e e')) _)
  map_smul' c e := Subtype.ext (funext fun _ ↦ LinearMap.congr_fun
    (congrArg Subtype.val (map_smul (adjointDerivation T₀.P hd) c e)) _)

variable (hG : IsReductive k H) {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
  (r₀ : FamilyAlong P.torus T₀ U₀) {t : Multiplicative Λ →* C.A}
  (F₀ : U₀.Frame (TwoChartTorsor.torusTransition t))

include hd hG in
/-- The sections of negative degree are sums of sections of degrees `2 * (m - 1)`. -/
private theorem iSup_iSup_weightSections {deg : Λ →+ ℤ} (hdeg : ∀ α ∈ P.simpleRoots, deg α = 2) :
    ⨆ (m : ℤ) (ψ : Λ) (_ : m ≤ 0 ∧ deg ψ = 2 * (m - 1)),
      weightSections r₀ (fun i j ↦ antipode k (d j i)) ψ =
        negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg := by
  have h : ⨆ (ψ : Λ) (_ : ∃ m : ℤ, m ≤ 0 ∧ deg ψ = 2 * (m - 1)),
      weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ =
        ⨆ (ψ : Λ) (_ : deg ψ < 0), weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ := by
    refine iSup_congr fun ψ ↦ ?_
    by_cases hb : weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ = ⊥
    · simp [hb]
    · obtain ⟨m, hm⟩ := even_of_weightRows_ne_bot hG r₀.hom hd hdeg hb
      exact iSup_congr_Prop ⟨fun ⟨m, _, _⟩ ↦ by omega, fun _ ↦ ⟨m + 1, by omega, by omega⟩⟩
        fun _ ↦ rfl
  have h' := iSup_weightSections r₀ (isComatrix_antipode_adjoint hd)
    fun ψ ↦ ∃ m : ℤ, m ≤ 0 ∧ deg ψ = 2 * (m - 1)
  rw [h] at h'
  rw [negativeSections, ← h', iSup_comm]
  simp only [iSup_exists]

include hG F₀ in
/-- A section of negative degree at the origin is zero if the functional vanishes on the classes to
which it moves those of the coordinate fields. -/
private theorem eq_zero_of_forall_rowAction (hT : IsSubmersive T)
    (hκ : AreOriginRows hd S.coordinates T κ) {deg : Λ →+ ℤ}
    (hdeg : ∀ α ∈ P.simpleRoots, deg α = 2)
    {θ : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k} (hθ : ∀ x, θ (T₀.cech _ 0 x) = 0)
    (h₁ : ∀ α ∈ P.simpleRoots, ∃ v ∈ weightRows r₀.hom _ (-α), θ v ≠ 0)
    (h₀ : ∀ ψ, -ψ ∉ P.simpleRoots → ∀ v ∈ weightRows r₀.hom _ ψ, θ v = 0)
    {g : (T₀.P₀.rows fun i j ↦ antipode k (d j i)) × T₀.P₁.rows fun i j ↦ antipode k (d j i)}
    (hg : g ∈ negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg)
    (h : ∀ j, θ (rowAction hd (κ j) (T₀.ι₀.mapRows g.1)) = 0) : g = 0 := by
  have he : T₀.ι₀.mapRows g.1 = T₀.ι₁.mapRows g.2 :=
    sub_eq_zero.1 ((cech_zero_apply g.1 g.2).symm.trans hg.1)
  have hpos : T₀.ι₀.mapRows g.1 ∈ ⨆ α ∈ P.positiveRoots, weightRows r₀.hom _ (-α) := by
    refine (iSup₂_le fun ψ hψ ↦ ?_ : _ ≤ ⨆ α ∈ P.positiveRoots, weightRows r₀.hom _ (-α)) hg.2
    by_cases hb : weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ = ⊥
    · exact hb ▸ bot_le
    rcases mem_positiveRoots_of_weightRows_ne_bot hG r₀.hom hd hb with rfl | h | h
    · exact absurd (map_zero deg) hψ.ne
    · exact absurd (degree_pos (P := P) hG (fun α hα ↦ (hdeg α hα).symm ▸ two_pos) h) hψ.not_gt
    · exact le_iSup₂_of_le (-ψ) h (by rw [neg_neg])
  refine eq_zero_of_mapRows_eq_zero hg.1
    (eq_zero_of_forall_mapRows_eq_zero hG r₀ F₀ hd hθ h₁ h₀ hpos fun v ↦ ?_)
  obtain ⟨a, ⟨x, y⟩, hx⟩ := hκ.exists_sub_mem_range hT v
  have h₂ : T₀.cech _ 0 ((adjointDerivation T₀.P₀ hd g.1).2.mapRows x,
      (adjointDerivation T₀.P₁ hd g.2).2.mapRows y) =
        (adjointDerivation T₀.P hd (T₀.ι₀.mapRows g.1)).2.mapRows (T₀.cech _ 0 (x, y)) := by
    rw [cech_zero_apply, cech_zero_apply, map_sub]
    refine congrArg₂ (· - ·) (Subtype.ext (funext fun j ↦ apply_adjointDerivation hd _ _ _)) ?_
    rw [he]
    exact Subtype.ext (funext fun j ↦ apply_adjointDerivation hd _ _ _)
  rw [← sub_add_cancel v (∑ j, a j • κ j), ← hx, map_add, map_add, ← h₂, hθ, zero_add, map_sum,
    map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, map_smul]
  exact (congrArg _ (h j)).trans (smul_zero _)

include hG F₀ in
/-- **Dual frames**: the sections of the adjoint bundle of negative degree at the origin are dual to
some of the coordinates of weights that are not positive, by a functional `θ` on the first
cohomology of the adjoint bundle that lives on the simple roots and is not zero on any of them. The
number of these coordinates is the dimension of the space of sections. -/
theorem exists_isDualFrame (hT : IsSubmersive T)
    (hV : ∀ {D : Derivation k (Y.p.obj S.point) (Y.p.obj S.point)} {e : Module.End k T.P},
      ExtendChartLifts T D e e → IsVertical (w := S.point) D)
    (hκ : AreOriginRows hd S.coordinates T κ) {χ : Fin n → Λ}
    (hχ : ∀ j, κ j ∈ weightRows r₀.hom _ (χ j)) {deg : Λ →+ ℤ}
    (hdeg : ∀ α ∈ P.simpleRoots, deg α = 2) (hw : ∀ j, 2 * S.weight j = -deg (χ j))
    {θ : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k} (hθ : ∀ x, θ (T₀.cech _ 0 x) = 0)
    (h₁ : ∀ α ∈ P.simpleRoots, ∃ v ∈ weightRows r₀.hom _ (-α), θ v ≠ 0)
    (h₀ : ∀ ψ, -ψ ∉ P.simpleRoots → ∀ v ∈ weightRows r₀.hom _ ψ, θ v = 0) :
    ∃ (I : Finset (Fin n)) (v : Fin n → Derivation k (Y.p.obj S.point) (Y.p.obj S.point)),
      S.IsDualFrame (fun j ↦ θ (κ j)) I v ∧ (∀ i ∈ I, S.weight i ≤ 0) ∧
      I.card = Module.finrank k (negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg) ∧
        ∀ m ≤ 0, ∀ g, T₀.cech _ 0 g = 0 →
          T₀.ι₀.mapRows g.1 ∈ ⨆ (ψ : Λ) (_ : deg ψ = 2 * (m - 1)), weightRows r₀.hom _ ψ →
            (∀ i ∈ I, S.weight i = m → θ ((adjointDerivation T₀.P hd
              (T₀.ι₀.mapRows g.1)).2.mapRows (κ i)) = 0) → g = 0 := by
  have hc (l) (hl : S.weight l ≠ 1) : θ (κ l) = 0 := h₀ _ (fun hs ↦ hl (by
    have h₂ := hdeg _ hs
    have h₃ := hw l
    rw [map_neg] at h₂
    omega)) _ (hχ l)
  let V (m : ℤ) := ⨆ (ψ : Λ) (_ : m ≤ 0 ∧ deg ψ = 2 * (m - 1)),
    weightSections r₀ (fun i j ↦ antipode k (d j i)) ψ
  have hVN : ⨆ m, V m = _ := iSup_iSup_weightSections (hd := hd) hG r₀ hdeg
  let f (j : Fin n) := -(θ ∘ₗ rowAction hd (κ j) ∘ₗ T₀.ι₀.mapRows ∘ₗ LinearMap.fst k _
    (T₀.P₁.rows fun i j ↦ antipode k (d j i)))
  obtain ⟨I, hI, hdual, hcard⟩ := exists_finset_dual (V := V) (f := f) (w := S.weight)
    (fun j m hj ↦ iSup₂_le fun ψ hψ g hg ↦ neg_eq_zero.2 (h₀ (χ j + ψ) (fun hs ↦ hj (by
      have h₂ := hdeg _ hs
      have h₃ := hw j
      rw [map_neg, map_add] at h₂
      omega)) _ (mapRows_mem_weightRows r₀.hom hd hg.2 (hχ j))))
    fun m g hg h ↦ eq_zero_of_forall_rowAction hG r₀ F₀ hT hκ hdeg hθ h₁ h₀
      (hVN ▸ Submodule.mem_iSup_of_mem m hg) fun j ↦ neg_eq_zero.1 (h j)
  have hI₀ (i) (hi : i ∈ I) : S.weight i ≤ 0 := by
    by_contra hm
    obtain ⟨g, hg, hgi⟩ := hdual i hi
    rw [show V _ = ⊥ by simp [V, hm], Submodule.mem_bot] at hg
    have h₂ := hgi i hi
    rw [hg, map_zero, if_pos rfl] at h₂
    exact zero_ne_one h₂
  choose! g hg hgi using hdual
  have hg₀ (i) (hi : i ∈ I) : T₀.cech _ 0 (g i) = 0 :=
    ((hVN ▸ Submodule.mem_iSup_of_mem _ (hg i hi) : g i ∈ negativeSections r₀ _ deg)).1
  choose! v hv hvw hvs hvd using fun i (hi : i ∈ I) ↦
    exists_homogeneous_field hT hV hκ hθ hc (hg₀ i hi) (S.weight i)
  refine ⟨I, v, ⟨hv, hvw, hvs, fun i hi j hj hij ↦ ?_⟩, hI₀, hVN ▸ hcard, fun m hm g hg hgm h ↦
    hI m g ?_ fun i hi him ↦ neg_eq_zero.2 (h i hi him)⟩
  · have h₂ := hvd i hi j hij
    have h₃ : θ ((adjointDerivation T₀.P hd (T₀.ι₀.mapRows (g i).1)).2.mapRows (κ j)) =
        -(if i = j then 1 else 0) := neg_eq_iff_eq_neg.1 (hgi i hi j hj)
    rwa [h₃, map_neg, ← sub_eq_add_neg, apply_ite (algebraMap k _), map_one, map_zero] at h₂
  · refine (iSup_weightSections r₀ (isComatrix_antipode_adjoint hd) _).ge ⟨hg, ?_⟩
    simp only [hm, true_and]
    exact hgm

end SatakeTheory.CoarseFunctor
