/-
The differentials of the representatives of a glued manifold made from the pieces.
-/
import Canon.Lemmas.Manifold.CutAlongForms
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedParts
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.LeafDifferentialDual

/-!
# Differentials of the joined representatives

Off the seam the representatives made from those of the pieces are smooth.  They need not be
closed: the differential of each is a combination of those of the next degree, an `A`-representative
of the first piece going to those of the second and a `B`-representative of the second to those of
the first, with the integrals over the seam of the representatives of the pieces as coefficients.

## Main definitions

* `QuantisationTheory.BVBFV.chiDifferential`, `QuantisationTheory.BVBFV.chiDualDifferential`: the
  coefficients.

## Main results

* `QuantisationTheory.BVBFV.isSmoothFormOn_image_of_pullback_eq`: a form with smooth pull-back by a
  local diffeomorphism is smooth.
* `QuantisationTheory.BVBFV.IsJoinedForms.isSmoothFormOn_chi`, `isSmoothFormOn_chiDual`.
* `QuantisationTheory.BVBFV.IsJoinedForms.extDeriv_chi`, `extDeriv_chiDual`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] {k : ℕ}
  {f : A → M} {U : Set A} {η : (y : M) → TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ}
  {θ : (x : A) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
  (hU : IsOpen U) (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt I I ∞ f x)
include hU hloc

omit [IsManifold I ∞ M] [IsManifold I ∞ A] in
/-- Local diffeomorphisms carry an open set to an open set. -/
theorem isOpen_image_of_isLocalDiffeomorphAt : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hl := hloc x hx
  have hback : hl.localInverse (f x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
  filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
    (hl.localInverse_contMDiffOn.continuousOn.continuousAt
      (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)).preimage_mem_nhds
        (hU.mem_nhds (hback.symm ▸ hx))] with y hy hyU
  exact ⟨hl.localInverse y, hyU, hl.localInverse_right_inv hy⟩

/-- **A form with smooth pull-back by a local diffeomorphism is smooth** on the image. -/
theorem isSmoothFormOn_image_of_pullback_eq
    (hθ : Manifold.IsSmoothFormOn I U θ)
    (heq : ∀ x ∈ U, Manifold.pullback I I f η x = θ x) :
    Manifold.IsSmoothFormOn I (f '' U) η := by
  rintro _ ⟨x, hx, rfl⟩
  have hl := hloc x hx
  set g := hl.localInverse
  have hsrc := g.open_source.mem_nhds hl.localInverse_mem_source
  have hback : g (f x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
  have hg : ∀ y ∈ g.source, ContMDiffAt I I ∞ g y := fun y hy =>
    hl.localInverse_contMDiffOn.contMDiffAt (g.open_source.mem_nhds hy)
  have hV : IsOpen (g.source ∩ g ⁻¹' U) :=
    hl.localInverse_contMDiffOn.continuousOn.isOpen_inter_preimage g.open_source hU
  have hmem : f x ∈ g.source ∩ g ⁻¹' U := by
    refine ⟨hl.localInverse_mem_source, ?_⟩
    show g (f x) ∈ U
    rwa [hback]
  refine ((hθ.pullback hV (fun y hy => hg y hy.1) fun y hy => hy.2).congr hV fun y hy => ?_) _ hmem
  have h1 : f (g y) = y := hl.localInverse_right_inv hy.1
  have h3 := mfderiv_comp y ((hloc _ hy.2).mdifferentiableAt (by simp))
    ((hg y hy.1).mdifferentiableAt (by simp))
  rw [(Filter.eventuallyEq_of_mem (g.open_source.mem_nhds hy.1)
    hl.localInverse_eqOn_right : f ∘ g =ᶠ[𝓝 y] id).mfderiv_eq, mfderiv_id] at h3
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [Manifold.pullback_apply, ← heq _ hy.2]
  refine Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm
  have key : ∀ y₁ y₂ : M, y₁ = y₂ → ∀ u : Fin k → E,
      (show E [⋀^Fin k]→L[ℝ] ℝ from η y₁) u =
        (show E [⋀^Fin k]→L[ℝ] ℝ from η y₂) u := by
    rintro y₁ _ rfl u
    rfl
  refine (key y (f (g y)) h1.symm w).trans (congrArg (η (f (g y))) (funext fun i => ?_))
  exact congrArg (fun T : E →L[ℝ] E =>
    T (w i)) h3

/-- The differential of the form pulls back to that of its pull-back. -/
theorem pullback_extDeriv_of_pullback_eq
    (hθ : Manifold.IsSmoothFormOn I U θ)
    (heq : ∀ x ∈ U, Manifold.pullback I I f η x = θ x) {x : A}
    (hx : x ∈ U) :
    Manifold.pullback I I f (Manifold.extDeriv I η) x =
      Manifold.extDeriv I θ x :=
  ((isSmoothFormOn_image_of_pullback_eq hU hloc hθ heq).extDeriv_pullback hU
    (fun y hy => (hloc y hy).contMDiffAt) (fun _ hy => mem_image_of_mem f hy) hx).symm.trans
      (Manifold.extDeriv_congr_of_eqOn hU heq hx)

end Transfer

section Combination

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (n + 1)) A] {k : ℕ} {f : A → M}

/-- A combination of forms of the next degree pulls back to that combination. -/
theorem pullback_sum_castForm {κ : Type*} [Fintype κ] {deg : κ → ℕ} (p : ℕ) (c : κ → ℝ)
    (η : ∀ K, (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (deg K)]→L[ℝ] ℝ) (x : A) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f
        (fun y => ∑ K, if h : deg K = p then c K • castForm h (η K) y else 0) x =
      ∑ K, if h : deg K = p then
        c K • castForm h (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (η K)) x else 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  refine Eq.trans (ContinuousAlternatingMap.sum_apply _ _)
    (Eq.trans ?_ (ContinuousAlternatingMap.sum_apply _ _).symm)
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases h : deg K = p
  · rw [dif_pos h, dif_pos h]
    subst h
    exact congrArg (c K * ·) (Manifold.pullback_apply _ _ _ _).symm
  · rw [dif_neg h, dif_neg h]
    rfl

omit [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (n + 1)) A] in
/-- Renaming the degree respects equality at a point. -/
theorem castForm_congr_at {p : ℕ} (h : k = p)
    {η η' : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin k]→L[ℝ] ℝ} {y : M} (he : η y = η' y) :
    castForm h η y = castForm h η' y := by
  subst h
  exact he

end Combination

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- The seam is closed. -/
theorem isClosed_range_joinedSeam : IsClosed (range G.seam) :=
  (isCompact_range G.isCutAlong.2.1.1.continuous).isClosed

/-- The folding map is a local diffeomorphism off the seam of the first piece. -/
theorem isLocalDiffeomorphAt_fold_inl {x : P₁.M} (hx : x ∉ range (seamPointFst G)) :
    IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (G.fold ∘ Sum.inl) x :=
  isLocalDiffeomorphAt_comp_inl_iff.2
    (G.isCutAlong.isLocalDiffeomorphAt (isClosed_range_joinedSeam G)
      (inl_notMem_preimage_seam G hx))

/-- The folding map is a local diffeomorphism off the seam of the second piece. -/
theorem isLocalDiffeomorphAt_fold_inr {x : P₂.M} (hx : x ∉ range (seamPointSnd G)) :
    IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (G.fold ∘ Sum.inr) x :=
  isLocalDiffeomorphAt_comp_inr_iff.2
    (G.isCutAlong.isLocalDiffeomorphAt (isClosed_range_joinedSeam G)
      (inr_notMem_preimage_seam G hx))

/-- A point off the seam comes from one of a piece off its seam. -/
theorem exists_fold_eq_of_notMem_seam {z : P.M} (hz : z ∉ range G.seam) :
    (∃ x, x ∉ range (seamPointFst G) ∧ G.fold (Sum.inl x) = z) ∨
      ∃ x, x ∉ range (seamPointSnd G) ∧ G.fold (Sum.inr x) = z := by
  obtain ⟨w, hw⟩ := G.isCutAlong.2.2.2.2.2.1.2.2.1 z
  rcases w with x | x
  · exact Or.inl ⟨x, fun ⟨s, hs⟩ => hz ⟨s, by rw [← fold_seamPointFst G s, hs, hw]⟩, hw⟩
  · exact Or.inr ⟨x, fun ⟨s, hs⟩ => hz ⟨s, by rw [← fold_seamPointSnd G s, hs, hw]⟩, hw⟩

/-- The coefficient of `K` in the differential of the `A`-representative `R`. -/
def chiDifferential : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res →
    c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ
  | Sum.inl r, Sum.inr k => if c₂.gaugeData.deg k = c₁.gaugeData.deg r + 1 then
      (-1 : ℝ) ^ (n + c₁.gaugeData.deg r + 1) * seamProduct G c₁ c₂ k r else 0
  | _, _ => 0

/-- The coefficient of `K` in the differential of the `B`-representative `R`. -/
def chiDualDifferential : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res →
    c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ
  | Sum.inr r, Sum.inl k => if c₁.gaugeData.deg k + 1 = c₂.gaugeData.deg r then
      seamProduct G c₁ c₂ r k else 0
  | _, _ => 0

variable {G c₁ c₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
include hJ

/-- An `A`-representative pulled back to the first piece. -/
theorem IsJoinedForms.pullback_chi_fst (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) {x : P₁.M}
    (hx : x ∉ range (seamPointFst G)) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (chi R) x =
      (Sum.rec (motive := fun R => TangentSpace (𝓡∂ (n + 1)) x
          [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ)
        (fun r => c₁.gaugeData.chi r x) (fun _ => 0) R) := by
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  cases R with
  | inl r => exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ => a v) (hJ.chi_fst r x hx)
  | inr r => exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ =>
      a (fun i => foldTangentFst G x (v i))) (hJ.chi_opposite r x hx)

/-- An `A`-representative pulled back to the second piece. -/
theorem IsJoinedForms.pullback_chi_snd (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd G)) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (chi R) x =
      (Sum.rec (motive := fun R => TangentSpace (𝓡∂ (n + 1)) x
          [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ)
        (fun r => ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg r + 1))) • leafFormA G c₁ c₂ r x)
        (fun r => c₂.gaugeData.chi r x) R) := by
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  cases R with
  | inl r => exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ => a v) (hJ.chi_cross r x hx)
  | inr r => exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ => a v) (hJ.chi_snd r x hx)

/-- A `B`-representative pulled back to the first piece. -/
theorem IsJoinedForms.pullback_chiDual_fst (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) {x : P₁.M}
    (hx : x ∉ range (seamPointFst G)) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (chiDual R) x =
      (Sum.rec (motive := fun R => TangentSpace (𝓡∂ (n + 1)) x
          [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ)
        (fun r => c₁.gaugeData.chiDual r x) (fun r => leafFormB G c₁ c₂ r x) R) := by
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  cases R with
  | inl r =>
    exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ => a v) (hJ.chiDual_fst r x hx)
  | inr r =>
    exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ => a v) (hJ.chiDual_cross r x hx)

/-- A `B`-representative pulled back to the second piece. -/
theorem IsJoinedForms.pullback_chiDual_snd (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd G)) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (chiDual R) x =
      (Sum.rec (motive := fun R => TangentSpace (𝓡∂ (n + 1)) x
          [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ)
        (fun _ => 0) (fun r => c₂.gaugeData.chiDual r x) R) := by
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  cases R with
  | inl r => exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ =>
      a (fun i => foldTangentSnd G x (v i))) (hJ.chiDual_opposite r x hx)
  | inr r =>
    exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ => a v) (hJ.chiDual_snd r x hx)

omit hJ in
/-- Forms agree off the seam of the glued manifold if their pull-backs to both pieces do. -/
theorem eq_of_pullback_fold_eq {k : ℕ}
    {η η' : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : ∀ x ∉ range (seamPointFst G),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) η x =
        Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) η' x)
    (h₂ : ∀ x ∉ range (seamPointSnd G),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) η x =
        Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) η' x)
    {z : P.M} (hz : z ∉ range G.seam) : η z = η' z := by
  rcases exists_fold_eq_of_notMem_seam G hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    choose u hu using fun i => (bijective_foldTangentFst G x).2 (v i)
    rw [← funext hu]
    exact congrArg (fun a : PointVector n [⋀^Fin k]→L[ℝ] ℝ => a u) (h₁ x hx)
  · refine ContinuousAlternatingMap.ext fun v => ?_
    choose u hu using fun i => (bijective_foldTangentSnd G x).2 (v i)
    rw [← funext hu]
    exact congrArg (fun a : PointVector n [⋀^Fin k]→L[ℝ] ℝ => a u) (h₂ x hx)

/-- **The joined `A`-representatives are smooth off the seam.** -/
theorem IsJoinedForms.isSmoothFormOn_chi (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) :
    Manifold.IsSmoothFormOn (𝓡∂ (n + 1)) (range G.seam)ᶜ (chi R) := by
  intro z hz
  rcases exists_fold_eq_of_notMem_seam G hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · refine isSmoothFormOn_image_of_pullback_eq (isClosed_range_seamPointFst G).isOpen_compl
      (fun x hx => isLocalDiffeomorphAt_fold_inl G hx) ?_
      (fun x hx => hJ.pullback_chi_fst R hx) _ ⟨x, hx, rfl⟩
    cases R with
    | inl r => exact (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1.isSmoothFormOn _
    | inr r => exact Manifold.isSmoothFormOn_zero
  · refine isSmoothFormOn_image_of_pullback_eq (isClosed_range_seamPointSnd G).isOpen_compl
      (fun x hx => isLocalDiffeomorphAt_fold_inr G hx) ?_
      (fun x hx => hJ.pullback_chi_snd R hx) _ ⟨x, hx, rfl⟩
    cases R with
    | inl r => exact (isSmoothFormOn_leafFormA G c₁ c₂ r).smul _
    | inr r => exact (gf₂.repA _ (c₂.basisA r.1 r.2)).1.2.1.isSmoothFormOn _

/-- **The joined `B`-representatives are smooth off the seam.** -/
theorem IsJoinedForms.isSmoothFormOn_chiDual (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) :
    Manifold.IsSmoothFormOn (𝓡∂ (n + 1)) (range G.seam)ᶜ (chiDual R) := by
  intro z hz
  rcases exists_fold_eq_of_notMem_seam G hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · refine isSmoothFormOn_image_of_pullback_eq (isClosed_range_seamPointFst G).isOpen_compl
      (fun x hx => isLocalDiffeomorphAt_fold_inl G hx) ?_
      (fun x hx => hJ.pullback_chiDual_fst R hx) _ ⟨x, hx, rfl⟩
    cases R with
    | inl r => exact (gf₁.repB _ (c₁.basisB r.1 r.2)).1.2.1.isSmoothFormOn _
    | inr r => exact isSmoothFormOn_leafFormB G c₁ c₂ r
  · refine isSmoothFormOn_image_of_pullback_eq (isClosed_range_seamPointSnd G).isOpen_compl
      (fun x hx => isLocalDiffeomorphAt_fold_inr G hx) ?_
      (fun x hx => hJ.pullback_chiDual_snd R hx) _ ⟨x, hx, rfl⟩
    cases R with
    | inl r => exact Manifold.isSmoothFormOn_zero
    | inr r => exact (gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1.isSmoothFormOn _

/-- **The differentials of the joined `A`-representatives off the seam.** -/
theorem IsJoinedForms.extDeriv_chi (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    {z : P.M} (hz : z ∉ range G.seam) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (chi R) z =
      ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
        chiDifferential G c₁ c₂ R K • castForm h (chi K) z else 0 := by
  refine eq_of_pullback_fold_eq (η' := fun y => ∑ K,
    if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
      chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0)
    (fun x hx => ?_) (fun x hx => ?_) hz
  · rw [pullback_sum_castForm]
    refine (pullback_extDeriv_of_pullback_eq (θ := fun y => Sum.rec
      (motive := fun R => TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ)
      (fun r => c₁.gaugeData.chi r y) (fun _ => 0) R)
      (isClosed_range_seamPointFst G).isOpen_compl
      (fun y hy => isLocalDiffeomorphAt_fold_inl G hy) ?_
      (fun y hy => hJ.pullback_chi_fst R hy) hx).trans ?_
    · cases R with
      | inl r => exact (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1.isSmoothFormOn _
      | inr r => exact Manifold.isSmoothFormOn_zero
    refine Eq.trans (b := 0) ?_ (Finset.sum_eq_zero fun K _ => ?_).symm
    · cases R with
      | inl r => exact congrFun (P₁.extDeriv_eq_zero (gf₁.repA _ (c₁.basisA r.1 r.2))) x
      | inr r => exact congrFun ((Manifold.extDerivLinear (𝓡∂ (n + 1)) P₁.M _).map_zero) x
    split
    · next h =>
      refine ContinuousAlternatingMap.ext fun v => ?_
      show chiDifferential G c₁ c₂ R K * _ = (0 : ℝ)
      rcases R with r | r <;> rcases K with k | k
      any_goals exact zero_mul _
      refine mul_eq_zero_of_right _ ((castForm_apply h _ x v).trans ?_)
      exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ => a _)
        (hJ.pullback_chi_fst (Sum.inr k) hx)
    · rfl
  · rw [pullback_sum_castForm]
    refine (pullback_extDeriv_of_pullback_eq (θ := fun y => Sum.rec
      (motive := fun R => TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ)
      (fun r => ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg r + 1))) • leafFormA G c₁ c₂ r y)
      (fun r => c₂.gaugeData.chi r y) R)
      (isClosed_range_seamPointSnd G).isOpen_compl
      (fun y hy => isLocalDiffeomorphAt_fold_inr G hy) ?_
      (fun y hy => hJ.pullback_chi_snd R hy) hx).trans ?_
    · cases R with
      | inl r => exact (isSmoothFormOn_leafFormA G c₁ c₂ r).smul _
      | inr r => exact (gf₂.repA _ (c₂.basisA r.1 r.2)).1.2.1.isSmoothFormOn _
    rw [Fintype.sum_sum_type]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (Finset.sum_eq_zero fun k _ => ?_).symm rfl)
    · rw [zero_add]
      cases R with
      | inl r =>
        refine (congrFun (Manifold.extDeriv_smul _ (leafFormA G c₁ c₂ r)) x).trans ?_
        rw [Pi.smul_apply, extDeriv_leafFormA G c₁ c₂ r hx, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : c₂.gaugeData.deg k = c₁.gaugeData.deg r + 1
        swap
        · rw [dif_neg h, smul_zero]
          exact Eq.symm (dif_neg h)
        rw [dif_pos h, smul_smul]
        refine Eq.trans ?_ (Eq.symm (dif_pos h))
        refine congrArg₂ (· • ·) ?_
          (castForm_congr_at h (hJ.pullback_chi_snd (Sum.inr k) hx).symm)
        · simp only [chiDifferential, if_pos h]
          rw [h, ← mul_assoc, ← pow_add]
          refine congrArg (· * _) ?_
          rw [show n * (c₁.gaugeData.deg r + 1) + (n + (n + 1) * (c₁.gaugeData.deg r + 1)) =
            n + c₁.gaugeData.deg r + 1 + 2 * (n * (c₁.gaugeData.deg r + 1)) by ring, pow_add,
            pow_mul, neg_one_sq, one_pow, mul_one]
      | inr r =>
        refine (congrFun (P₂.extDeriv_eq_zero (gf₂.repA _ (c₂.basisA r.1 r.2))) x).trans
          (Finset.sum_eq_zero fun k _ => ?_).symm
        split
        · exact ContinuousAlternatingMap.ext fun v => zero_mul _
        · rfl
    split
    · next h =>
      refine ContinuousAlternatingMap.ext fun v => ?_
      show chiDifferential G c₁ c₂ R (Sum.inl k) * _ = (0 : ℝ)
      cases R <;> exact zero_mul _
    · rfl

/-- **The differentials of the joined `B`-representatives off the seam.** -/
theorem IsJoinedForms.extDeriv_chiDual (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    {z : P.M} (hz : z ∉ range G.seam) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (chiDual R) z =
      ∑ K, if h : n + 1 - joinedDegree c₁ c₂ K = n + 1 - joinedDegree c₁ c₂ R + 1 then
        chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) z else 0 := by
  refine eq_of_pullback_fold_eq (η' := fun y => ∑ K,
    if h : n + 1 - joinedDegree c₁ c₂ K = n + 1 - joinedDegree c₁ c₂ R + 1 then
      chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0)
    (fun x hx => ?_) (fun x hx => ?_) hz
  · rw [pullback_sum_castForm]
    refine (pullback_extDeriv_of_pullback_eq (θ := fun y => Sum.rec (motive := fun R =>
        TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ)
      (fun r => c₁.gaugeData.chiDual r y) (fun r => leafFormB G c₁ c₂ r y) R)
      (isClosed_range_seamPointFst G).isOpen_compl
      (fun y hy => isLocalDiffeomorphAt_fold_inl G hy) ?_
      (fun y hy => hJ.pullback_chiDual_fst R hy) hx).trans ?_
    · cases R with
      | inl r => exact (gf₁.repB _ (c₁.basisB r.1 r.2)).1.2.1.isSmoothFormOn _
      | inr r => exact isSmoothFormOn_leafFormB G c₁ c₂ r
    rw [Fintype.sum_sum_type]
    refine Eq.trans ?_ (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun k _ => ?_).symm)
    · rw [add_zero]
      cases R with
      | inl r =>
        refine (congrFun (P₁.extDeriv_eq_zero (gf₁.repB _ (c₁.basisB r.1 r.2))) x).trans
          (Finset.sum_eq_zero fun k _ => ?_).symm
        split
        · exact ContinuousAlternatingMap.ext fun v => zero_mul _
        · rfl
      | inr r =>
        refine (extDeriv_leafFormB G c₁ c₂ r hx).trans (Finset.sum_congr rfl fun k _ => ?_)
        by_cases h : n + 1 - c₁.gaugeData.deg k = n + 1 - c₂.gaugeData.deg r + 1
        swap
        · rw [dif_neg h]
          exact Eq.symm (dif_neg h)
        rw [dif_pos h]
        refine Eq.trans ?_ (Eq.symm (dif_pos h))
        have hdeg : c₁.gaugeData.deg k + 1 = c₂.gaugeData.deg r := by
          have h' : n + 1 - (k.1 : ℕ) = n + 1 - (r.1 : ℕ) + 1 := h
          have := r.1.2
          show (k.1 : ℕ) + 1 = (r.1 : ℕ)
          omega
        exact congrArg₂ (· • ·) (if_pos hdeg).symm
          (castForm_congr_at h (hJ.pullback_chiDual_fst (Sum.inl k) hx).symm)
    split
    · next h =>
      refine ContinuousAlternatingMap.ext fun v => ?_
      show chiDualDifferential G c₁ c₂ R (Sum.inr k) * _ = (0 : ℝ)
      cases R <;> exact zero_mul _
    · rfl
  · rw [pullback_sum_castForm]
    refine (pullback_extDeriv_of_pullback_eq (θ := fun y => Sum.rec (motive := fun R =>
        TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ)
      (fun _ => 0) (fun r => c₂.gaugeData.chiDual r y) R)
      (isClosed_range_seamPointSnd G).isOpen_compl
      (fun y hy => isLocalDiffeomorphAt_fold_inr G hy) ?_
      (fun y hy => hJ.pullback_chiDual_snd R hy) hx).trans ?_
    · cases R with
      | inl r => exact Manifold.isSmoothFormOn_zero
      | inr r => exact (gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1.isSmoothFormOn _
    refine Eq.trans (b := 0) ?_ (Finset.sum_eq_zero fun K _ => ?_).symm
    · cases R with
      | inl r => exact congrFun ((Manifold.extDerivLinear (𝓡∂ (n + 1)) P₂.M _).map_zero) x
      | inr r => exact congrFun (P₂.extDeriv_eq_zero (gf₂.repB _ (c₂.basisB r.1 r.2))) x
    split
    · next h =>
      refine ContinuousAlternatingMap.ext fun v => ?_
      show chiDualDifferential G c₁ c₂ R K * _ = (0 : ℝ)
      rcases R with r | r <;> rcases K with k | k
      any_goals exact zero_mul _
      refine mul_eq_zero_of_right _ ((castForm_apply h _ x v).trans ?_)
      exact congrArg (fun a : PointVector n [⋀^Fin _]→L[ℝ] ℝ => a _)
        (hJ.pullback_chiDual_snd (Sum.inl k) hx)
    · rfl

end QuantisationTheory.BVBFV
