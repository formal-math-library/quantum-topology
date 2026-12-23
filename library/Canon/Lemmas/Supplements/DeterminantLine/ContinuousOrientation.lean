/-
Continuous orientations of the determinant lines of a family of operators.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.NearbyTransport
import Canon.Lemmas.Supplements.DeterminantLine.Transport
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadBorders

/-!
# Continuous orientations of determinant lines

The determinant lines of a continuous family of Fredholm operators form a line bundle.  Near an
operator of the family finitely many vectors make all operators onto, the kernels of the extended
operators are a vector bundle, and `det (ker D) ⊗ (det (coker D))^*` is naturally isomorphic to the
determinant of this kernel tensored with the dual of the determinant of the added unknowns.  So
orientations of the determinant lines of all operators are continuous if near each operator they are
given in this way by continuous bases of the kernels.

## Main definition

* `Supplements.DeterminantLine.IsContinuousAt`: continuous orientations.

## Main results

* `Supplements.DeterminantLine.isContinuousAt_iff`: orientations are continuous if and only if
  near each operator one framing induces them.
* `Supplements.DeterminantLine.isContinuousOrientation_iff`: along a path of Fredholm operators
  they are the orientations which framings carry along.
* `Supplements.DeterminantLine.transportSign_iff_exists_isContinuousAt`: the sign of transport is
  that of the orientations at the two ends of a continuous section.
-/

open SingularInstanton Module Set Filter Topology
open FloerAnalysis.Orientation (Realisation relSign_eq_sign_lastMap)
open FloerAnalysis.Orientation.Realisation (boundedForms eq_zero_of_boundedForms)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

section Solutions

variable {D : U → T} {m n : ℕ} {ψ : Fin m → T} {Q : U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
  {e : Fin n → U0 × (Fin m → ℝ)}

/-- The solutions of the equation extended by the vectors of a framing are combinations of the
solutions for which its equations are the coordinates. -/
theorem eq_sum_smul_of_extend (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hf : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (he : ∀ i, Border.extend D ψ Q M (((e i).1 : U), (e i).2) = (0, Pi.single i 1))
    {x : U0 × (Fin m → ℝ)} (hx : D x.1 + ∑ j, x.2 j • ψ j = 0) :
    x = ∑ i, (Q x.1 + M.mulVec x.2) i • e i := by
  let QL : U0 →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun u => Q u
      map_add' := fun u v => hf.2.2.1 u u.2 v v.2
      map_smul' := fun c u => hf.2.2.2.1 c u u.2 }
  let F : U0 × (Fin m → ℝ) →ₗ[ℝ] T × (Fin n → ℝ) :=
    LinearMap.prod ((IsLinearMap.mk' _ hD).coprod (Fintype.linearCombination ℝ ψ))
      (QL.coprod M.mulVecLin)
  have hF : ∀ x, F x = Border.extend D ψ Q M ((x.1 : U), x.2) := fun _ => rfl
  have h1 : Function.Injective F := (injective_iff_map_eq_zero F).2 fun y hy => by
    have h2 := (((Border.isFraming_mk_iff _ _ _).1 hf).2.2.2.2 0 T0.zero_mem 0).unique
      (y₁ := ((y.1 : U), y.2)) (y₂ := (((0 : U0) : U), 0)) ⟨y.1.2, (hF y).symm.trans hy⟩
      ⟨U0.zero_mem, (hF 0).symm.trans (map_zero F)⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h2)) (congrArg Prod.snd h2 :)
  refine h1 ?_
  rw [map_sum, Finset.sum_congr rfl fun i _ => by rw [map_smul, hF, he i]]
  refine Prod.ext ?_ ?_
  · rw [hF, Prod.fst_sum]
    simpa [Border.extend] using hx
  · rw [hF, Prod.snd_sum]
    funext i
    simp [Border.extend, Pi.single_apply]

/-- **A border is a framing of relative sign one** to a framing with the same vectors if its
functions have a positive determinant on the solutions for which the equations of the framing are
the coordinates. -/
theorem relSign_eq_one_of_det_pos (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hf : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 univ)
    (he : ∀ i, Border.extend D ψ Q M (((e i).1 : U), (e i).2) = (0, Pi.single i 1))
    {Q' : U →ₗ[ℝ] Fin n → ℝ} {M' : Matrix (Fin n) (Fin m) ℝ}
    (h : 0 < (Matrix.of fun i j => (Q' (e j).1 + M'.mulVec (e j).2) i).det) :
    Border.IsFraming (⟨m, n, ψ, Q', M'⟩ : Border U T) D U0 T0 univ ∧
      relSign D (U0 : Set U) T0 univ (⟨m, n, ψ, Q', M'⟩ : Border U T) ⟨m, n, ψ, Q, M⟩ = 1 := by
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (Q' (e j).1 + M'.mulVec (e j).2) i
  have h1 (u : U0) (p : Fin m → ℝ) (hu : D u + ∑ j, p j • ψ j = 0) :
      Q' u + M'.mulVec p = B.mulVec (Q u + M.mulVec p) := by
    have h2 := eq_sum_smul_of_extend hD hf he (x := (u, p)) hu
    have h3 := congrArg ((Q' ∘ₗ U0.subtype).coprod M'.mulVecLin) h2
    rw [map_sum] at h3
    refine Eq.trans h3 (funext fun i => ?_)
    simp only [B, Matrix.mulVec, dotProduct, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hg : Border.IsFraming (⟨m, n, ψ, Q', M'⟩ : Border U T) D U0 T0 univ := by
    refine FarFloer.Taubes.isFraming_of_injective hD hf rfl hf.1 (fun _ => trivial)
      (fun u _ v _ => map_add Q' u v) (fun c u _ => map_smul Q' c u) fun x hx h0 => ?_
    have h2 : D x.1 + ∑ j, x.2 j • ψ j = 0 := congrArg Prod.fst h0
    have h3 : Q x.1 + M.mulVec x.2 = 0 := Matrix.eq_zero_of_mulVec_eq_zero h.ne'
      ((h1 ⟨x.1, hx⟩ x.2 h2).symm.trans (congrArg Prod.snd h0))
    have h4 : ((⟨x.1, hx⟩, x.2) : U0 × (Fin m → ℝ)) = 0 :=
      (eq_sum_smul_of_extend hD hf he (x := (⟨x.1, hx⟩, x.2)) h2).trans
        (Finset.sum_eq_zero fun i _ => by
          change (Q x.1 + M.mulVec x.2) i • e i = 0
          rw [h3, Pi.zero_apply, zero_smul])
    exact Prod.ext (congrArg (fun z => (z.1 : U)) h4) (congrArg Prod.snd h4 :)
  refine ⟨hg, (relSign_eq_sign_lastMap (b := ⟨m, n, ψ, Q', M'⟩) hD
    (A := LinearMap.toContinuousLinearMap B.mulVecLin) hg hf fun u p hu => h1 u p hu).trans ?_⟩
  have h2 : (LinearMap.toContinuousLinearMap B.mulVecLin).det = B.det := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, ← Matrix.toLin'_apply',
      LinearMap.det_toLin']
  rw [h2, sign_pos h]
  rfl

end Solutions

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (R : Realisation U0 T0 Q0 W E) {P : Type*} [TopologicalSpace P] {D : P → U → T}

/-- The orientations `o t` of the determinant lines of the maps `D t` are *continuous* at `t₀`, as a
section of the line bundle of these lines.  There are vectors `ψ₁, …, ψₘ` which make the maps
`(u, x) ↦ D t u + ∑ xⱼ ψⱼ` onto for all `t` near `t₀`, and bases `e t` of the kernels of these maps,
continuous at `t₀` as elements of `W × ℝᵐ`, and `o t` is the orientation given by `e t` and the
standard basis of `ℝᵐ`: it is induced by the framing whose equations are the coordinates for the
basis `e t`. -/
def IsContinuousAt (hD : ∀ t, IsLinearMap ℝ fun u : U0 => D t u) (o : ∀ t, Ray ℝ (Line (hD t) T0))
    (t₀ : P) : Prop :=
  ∃ (m n : ℕ) (ψ : Fin m → T) (e : P → Fin n → U0 × (Fin m → ℝ)),
    ContinuousAt (fun t i => (R.emb (e t i).1, (e t i).2)) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∃ (Q : U → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ),
        Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) (D t) U0 T0 univ ∧
          (∀ i, Border.extend (D t) ψ Q M (((e t i).1 : U), (e t i).2) = (0, Pi.single i 1)) ∧
            IsInducedBy ⟨m, n, ψ, Q, M⟩ (o t)

variable {R} {hD : ∀ t, IsLinearMap ℝ fun u : U0 => D t u} {o : ∀ t, Ray ℝ (Line (hD t) T0)}
  {t₀ : P}

/-- A bounded linear map takes finitely many independent vectors to the standard basis. -/
theorem exists_apply_eq_single {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {v : Fin n → V} (hv : LinearIndependent ℝ v) :
    ∃ l : V →L[ℝ] Fin n → ℝ, ∀ i, l (v i) = Pi.single i 1 := by
  let b := Basis.span hv
  have : FiniteDimensional ℝ (Submodule.span ℝ (range v)) := Module.Finite.of_basis b
  obtain ⟨l, hl⟩ := ContinuousLinearMap.exist_extension_of_finiteDimensional_range
    (LinearMap.toContinuousLinearMap (b.equivFun : Submodule.span ℝ (range v) →ₗ[ℝ] Fin n → ℝ))
  refine ⟨l, fun i => ?_⟩
  have h1 : (b i : V) = v i := congrArg Subtype.val (Basis.span_apply hv i)
  have h2 := DFunLike.congr_fun hl (b i)
  rw [← h1]
  refine h2.symm.trans (funext fun j => ?_)
  simp [Pi.single_apply, eq_comm]

/-- Near each operator one framing induces continuous orientations. -/
theorem IsContinuousAt.exists_framing (h : IsContinuousAt R hD o t₀) :
    ∃ g : Border U T, ∀ᶠ t in 𝓝 t₀, g.IsFraming (D t) U0 T0 (boundedForms R.emb) ∧
      IsInducedBy g (o t) := by
  obtain ⟨m, n, ψ, e, he, h⟩ := h
  let v : P → Fin n → W × (Fin m → ℝ) := fun t i => (R.emb (e t i).1, (e t i).2)
  -- the basis at the given operator is independent
  have hv : LinearIndependent ℝ (v t₀) := by
    obtain ⟨Q, M, hf, hQ, -⟩ := h.self_of_nhds
    let QL : U0 →ₗ[ℝ] Fin n → ℝ :=
      { toFun := fun u => Q u
        map_add' := fun u v => hf.2.2.1 u u.2 v v.2
        map_smul' := fun c u => hf.2.2.2.1 c u u.2 }
    have h1 : LinearIndependent ℝ (e t₀) := .of_comp (QL.coprod M.mulVecLin) (by
      convert (Pi.basisFun ℝ (Fin n)).linearIndependent using 1
      funext i
      rw [Pi.basisFun_apply]
      exact congrArg Prod.snd (hQ i))
    exact h1.map' (R.emb.prodMap LinearMap.id) (LinearMap.ker_eq_bot.2
      (R.emb_injective.prodMap Function.injective_id))
  obtain ⟨l, hl⟩ := exists_apply_eq_single hv
  obtain ⟨Q, hQ⟩ := LinearMap.exists_extend
    ((l : W × (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ) ∘ₗ LinearMap.inl ℝ W (Fin m → ℝ) ∘ₗ R.emb)
  let M := LinearMap.toMatrix'
    ((l : W × (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ) ∘ₗ LinearMap.inr ℝ W (Fin m → ℝ))
  have hQ' (u : U0) : Q u = l (R.emb u, 0) := LinearMap.congr_fun hQ u
  have hQM (u : U0) (x : Fin m → ℝ) : Q u + M.mulVec x = l (R.emb u, x) := by
    rw [hQ', ← Matrix.mulVecLin_apply, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    change l (R.emb u, 0) + l (0, x) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  -- the values on the bases near the given operator
  let B : P → Matrix (Fin n) (Fin n) ℝ := fun t => Matrix.of fun i j =>
    (Q (e t j).1 + M.mulVec (e t j).2) i
  have hB : ContinuousAt (fun t => (B t).det) t₀ := by
    refine (continuous_id.matrix_det).continuousAt.comp ?_
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    simp only [Matrix.of_apply, hQM]
    exact (continuous_apply i).continuousAt.comp
      (l.continuous.continuousAt.comp (continuousAt_pi.1 he j))
  have hB1 : B t₀ = 1 := by
    ext i j
    simp only [B, Matrix.of_apply, hQM]
    rw [show (R.emb (e t₀ j).1, (e t₀ j).2) = v t₀ j from rfl, hl]
    simp [Matrix.one_apply, Pi.single_apply]
  refine ⟨⟨m, n, ψ, Q, M⟩, ?_⟩
  filter_upwards [h, hB.eventually_const_lt (u := 0) (by simp [hB1])] with t
    ⟨Q', M', hf, he', ho⟩ ht
  obtain ⟨hg, h1⟩ := relSign_eq_one_of_det_pos (hD t) hf he' ht
  exact ⟨⟨hg.1, fun i => ⟨(ContinuousLinearMap.proj i).comp
    (l.comp (ContinuousLinearMap.inl ℝ W (Fin m → ℝ))), fun u => congrFun (hQ' u) i⟩, hg.2.2⟩,
    one_smul ℤˣ (o t) ▸ (isInducedBy_smul_iff hf hg ho 1).2 ((relSign_comm (hD t)).trans h1)⟩

/-- The same Banach spaces with all bounded forms. -/
private def bounded (R : Realisation U0 T0 Q0 W E) : Realisation U0 T0 (boundedForms R.emb) W E :=
  { R with
    exists_form := fun _ hq => hq
    forms_separate := fun _ hu => eq_zero_of_boundedForms R.emb_injective hu }

private theorem realises_bounded {D : U → T} {L : W →L[ℝ] E} (h : R.Realises D L) :
    (bounded R).Realises D L :=
  ⟨h.isLinearMap, h.mapsTo, h.comm, h.regular⟩

variable [CompleteSpace W] [CompleteSpace E]

/-- **Orientations are continuous** if and only if near each operator one framing induces them. -/
theorem isContinuousAt_iff {L : P → W →L[ℝ] E} (hR : ∀ t, R.Realises (D t) (L t))
    (hL : ∀ t, IsFredholm (L t)) (hc : Continuous L) :
    IsContinuousAt R hD o t₀ ↔ ∃ g : Border U T, ∀ᶠ t in 𝓝 t₀,
      g.IsFraming (D t) U0 T0 (boundedForms R.emb) ∧ IsInducedBy g (o t) := by
  refine ⟨fun h => h.exists_framing, fun ⟨g, hg⟩ => ?_⟩
  set S := {t | g.IsFraming (D t) U0 T0 (boundedForms R.emb)}
  have hS : S ∈ 𝓝 t₀ := hg.mono fun _ h => h.1
  choose x hx h using fun i : Fin g.n => (bounded R).exists_continuousOn_solution (S := S)
    (fun t _ => realises_bounded (hR t)) (fun t _ => hL t) hc.continuousOn (g := g) (fun _ h => h)
    (f := fun _ => 0) (fun _ _ => T0.zero_mem) (eF := fun _ => 0)
    (fun _ _ => (map_zero R.tgt).symm) continuousOn_const (y := fun _ => Pi.single i 1)
    continuousOn_const
  choose! u hu hs using h
  obtain ⟨m, n, ψ, Q, M⟩ := g
  refine ⟨m, n, ψ, fun t i => (u i t, (x i t).2), continuousAt_pi.2 fun i => ?_, ?_⟩
  · exact ((hx i).continuousAt hS).congr (by
      filter_upwards [hS] with t ht using Prod.ext (hu i t ht).symm rfl)
  · filter_upwards [hg] with t ⟨ht, ho⟩
    refine ⟨Q, M, ⟨ht.1, fun _ => trivial, ht.2.2⟩, fun i => ?_, ho⟩
    have h1 := (Border.solve_spec (ht.2.2.2.2 0 T0.zero_mem (Pi.single i 1)).exists).2
    rw [hs i t ht] at h1
    exact h1

section Path

variable {a b : ℝ} {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
  {hD : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0 => D t u}
  {o o' : ∀ t (ht : t ∈ Icc a b), Ray ℝ (Line (hD t ht) T0)}
  (hR : ∀ t ∈ Icc a b, R.Realises (D t) (L t)) (hL : ∀ t ∈ Icc a b, IsFredholm (L t))
  (hc : ContinuousOn L (Icc a b))

include hR hL hc

/-- Orientations that framings carry along a path are continuous. -/
theorem IsContinuousOrientation.isContinuousAt (h : IsContinuousOrientation Q0 o) (t₀ : Icc a b) :
    IsContinuousAt R (fun t : Icc a b => hD t t.2) (fun t => o t t.2) t₀ := by
  obtain ⟨N, r, g, h0, h1, hm, hg⟩ := h
  choose hF σ hσ using hg
  have hb {t : ℝ} {g : Border U T} (hg : g.IsFraming (D t) U0 T0 Q0) :
      g.IsFraming (D t) U0 T0 (boundedForms R.emb) :=
    ⟨hg.1, fun i => R.exists_form _ (hg.2.1 i), hg.2.2⟩
  have hp {t : ℝ} (ht : t ∈ Icc a b) : ∃ i : Fin (N + 1), t ∈ Icc (r i.castSucc) (r i.succ) :=
    FarFloer.Taubes.exists_mem_piece (by rwa [h0, h1])
  -- a framing that induces the given orientation
  obtain ⟨k, hk, hko⟩ : ∃ k : Border U T, k.IsFraming (D t₀) U0 T0 (boundedForms R.emb) ∧
      IsInducedBy k (o t₀ t₀.2) := by
    obtain ⟨i, hi⟩ := hp t₀.2
    obtain ⟨e, he⟩ := exists_equiv_isInducedBy (hD t₀ t₀.2) T0 (Q0 := boundedForms R.emb)
      (fun q ⟨l, hl⟩ => ⟨-l, fun u => congrArg Neg.neg (hl u)⟩) ⟨0, fun _ => rfl⟩
      (hb ((hF i).1 t₀ hi))
    obtain ⟨k, hk⟩ := Quot.exists_rep (e.symm (o t₀ t₀.2))
    exact ⟨k.1, k.2, (he k _).2 (by rw [hk, e.apply_symm_apply])⟩
  refine (isContinuousAt_iff (L := fun t : Icc a b => L t) (fun t => hR t t.2) (fun t => hL t t.2)
    (continuousOn_iff_continuous_domRestrict.1 hc)).2 ⟨k, ?_⟩
  have h2 := (hc t₀ t₀.2).eventually (FarFloer.Signs.eventually_isFraming_of_realises
    (realises_bounded (hR t₀ t₀.2)) (hL t₀ t₀.2) hk)
  have h3 : ∀ᶠ t in 𝓝[Icc a b] (t₀ : ℝ), ∀ i : Fin (N + 1), t ∈ Icc (r i.castSucc) (r i.succ) →
      ∀ ht : t ∈ Icc a b, k.IsFraming (D t) U0 T0 (boundedForms R.emb) →
        IsInducedBy k (o t ht) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : (t₀ : ℝ) ∈ Icc (r i.castSucc) (r i.succ)
    · have h4 := (hc t₀ t₀.2).eventually (FarFloer.Signs.eventually_relSign_eq
        (realises_bounded (hR t₀ t₀.2)) (hL t₀ t₀.2) (hb ((hF i).1 t₀ hi)) hk)
      have h5 := (isInducedBy_smul_iff (hb ((hF i).1 t₀ hi)) hk (hσ i t₀ t₀.2 hi) (σ i)).1 (by
        rwa [smul_smul, Int.units_mul_self, one_smul])
      filter_upwards [h4] with t h4 hti ht hkt
      have h6 := (isInducedBy_smul_iff (hb ((hF i).1 t hti)) hkt (hσ i t ht hti) (σ i)).2
        ((h4 (hL t ht) _ (realises_bounded (hR t ht))).trans h5)
      rwa [smul_smul, Int.units_mul_self, one_smul] at h6
    · filter_upwards [nhdsWithin_le_nhds (isClosed_Icc.isOpen_compl.mem_nhds hi)] with t h4 h5
      exact absurd h5 h4
  rw [nhdsWithin_eq_map_subtype_coe t₀.2] at h2 h3
  filter_upwards [h2, h3] with t h2 h3
  have h4 := h2 (hL t t.2) _ (realises_bounded (hR t t.2))
  obtain ⟨i, hi⟩ := hp t.2
  exact ⟨h4, h3 i hi t.2 h4⟩

/-- **A continuous orientation is determined** by its value at one operator. -/
theorem eq_of_isContinuousAt
    (h : ∀ t : Icc a b, IsContinuousAt R (fun t : Icc a b => hD t t.2) (fun t => o t t.2) t)
    (h' : ∀ t : Icc a b, IsContinuousAt R (fun t : Icc a b => hD t t.2) (fun t => o' t t.2) t)
    {t₀ t₁ : Icc a b} (h₀ : o t₀ t₀.2 = o' t₀ t₀.2) : o t₁ t₁.2 = o' t₁ t₁.2 := by
  have h1 : IsLocallyConstant fun t : Icc a b => o t t.2 = o' t t.2 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨g, hg⟩ := (h t).exists_framing
    obtain ⟨g', hg'⟩ := (h' t).exists_framing
    have h2 {s : Icc a b} (h3 : g.IsFraming (D s) U0 T0 (boundedForms R.emb) ∧
        IsInducedBy g (o s s.2)) (h4 : g'.IsFraming (D s) U0 T0 (boundedForms R.emb) ∧
          IsInducedBy g' (o' s s.2)) : (o s s.2 = o' s s.2) =
        (relSign (D s) (U0 : Set U) T0 (boundedForms R.emb) g g' = 1) := by
      refine propext (Iff.trans ?_ (isInducedBy_smul_iff h3.1 h4.1 h3.2 1))
      rw [one_smul]
      exact ⟨fun e => e ▸ h4.2, fun e => e.unique h4.1 h4.2⟩
    have h3 := (hc t t.2).eventually (FarFloer.Signs.eventually_relSign_eq
      (realises_bounded (hR t t.2)) (hL t t.2) hg.self_of_nhds.1 hg'.self_of_nhds.1)
    rw [nhdsWithin_eq_map_subtype_coe t.2] at h3
    filter_upwards [hg, hg', h3] with s h4 h5 h6
    rw [h2 h4 h5, h2 hg.self_of_nhds hg'.self_of_nhds,
      h6 (hL s s.2) _ (realises_bounded (hR s s.2))]
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  exact (h1.apply_eq_of_preconnectedSpace t₁ t₀).symm ▸ h₀

end Path

variable {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
  {hD : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u}
  (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t)) (hL : ∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L t))
  (hc : ContinuousOn L (Icc 0 1))

include hR hL hc

/-- **Framings carry exactly the continuous orientations** along a path of Fredholm operators. -/
theorem isContinuousOrientation_iff
    {o : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Ray ℝ (Line (hD t ht) T0)} :
    IsContinuousOrientation Q0 o ↔
      ∀ t : Icc (0 : ℝ) 1, IsContinuousAt R (fun t : Icc (0 : ℝ) 1 => hD t t.2)
        (fun t => o t t.2) t := by
  refine ⟨fun h t => h.isContinuousAt hR hL hc t, fun h => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨f₀, hf₀⟩ := R.exists_framing (hR 0 h0) (hL 0 h0)
  obtain ⟨f₁, hf₁⟩ := R.exists_framing (hR 1 h1) (hL 1 h1)
  obtain ⟨s, hs⟩ := R.exists_transportSign hR hL hc f₀ f₁
  obtain ⟨τ, rfl⟩ := hs.isUnit hD hf₀ hf₁
  obtain ⟨-, -, hD', o', ho', h2, -⟩ := (transportSign_iff_exists_ray τ).1 hs
  -- the two orientations of the first line agree up to a sign
  obtain ⟨k, hk⟩ := (h 0).exists_framing
  obtain ⟨h3, h4⟩ := hk.self_of_nhds
  have h5 : f₀.IsFraming (D 0) U0 T0 (boundedForms R.emb) :=
    ⟨hf₀.1, fun i => R.exists_form _ (hf₀.2.1 i), hf₀.2.2⟩
  obtain ⟨ρ, hρ⟩ := isUnit_relSign (hD 0 h0) h3 h5
  have h6 := h2.unique hf₀ ((isInducedBy_smul_iff h3 h5 h4 ρ).2 hρ.symm)
  have h7 : o = fun t ht => ρ • o' t ht := funext fun t => funext fun ht =>
    eq_of_isContinuousAt hR hL hc h (o' := fun t ht => ρ • o' t ht)
      (fun t => (ho'.smul ρ).isContinuousAt hR hL hc t) (t₀ := 0) (t₁ := ⟨t, ht⟩) (by
        change o 0 h0 = ρ • o' 0 h0
        rw [h6, smul_smul, Int.units_mul_self, one_smul]
        rfl)
  rw [h7]
  exact ho'.smul ρ

/-- **The sign of transport is that of the orientations of the determinant line bundle.**  Let
`D t`, `0 ≤ t ≤ 1`, be a norm continuous path of Fredholm operators.  Two framings of its ends
differ by the sign `σ` exactly if there are orientations `o t` of the lines
`det (ker (D t)) ⊗ (det (coker (D t)))^*`, continuous as a section of the line bundle of these
lines, such that the first framing induces `o 0` and the second one `σ` times `o 1`. -/
theorem transportSign_iff_exists_isContinuousAt {f₀ f₁ : Border U T}
    (h₀ : f₀.IsFraming (D 0) U0 T0 Q0) (h₁ : f₁.IsFraming (D 1) U0 T0 Q0) (σ : ℤˣ) :
    TransportSign D U0 T0 Q0 f₀ f₁ σ ↔
      ∃ o : ∀ t : Icc (0 : ℝ) 1, Ray ℝ (Line (hR t t.2).isLinearMap T0),
        (∀ t, IsContinuousAt R (fun t : Icc (0 : ℝ) 1 => (hR t t.2).isLinearMap) o t) ∧
          IsInducedBy f₀ (o 0) ∧ IsInducedBy f₁ (σ • o 1) := by
  rw [transportSign_iff_exists_ray]
  refine ⟨fun ⟨_, _, hD, o, ho, h2⟩ =>
      ⟨fun t => o t t.2, fun t => ho.isContinuousAt hR hL hc t, h2⟩,
    fun ⟨o, ho, h2⟩ => ⟨h₀, h₁, fun t ht => (hR t ht).isLinearMap, fun t ht => o ⟨t, ht⟩,
      (isContinuousOrientation_iff hR hL hc).2 ho, h2⟩⟩

end Supplements.DeterminantLine
