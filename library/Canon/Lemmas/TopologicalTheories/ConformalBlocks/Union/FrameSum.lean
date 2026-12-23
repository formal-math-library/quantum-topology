/-
Frame exponents on disjoint unions.
-/
import Canon.Lemmas.Bordism.ComponentLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Blocks
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Periods
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.RestrictPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Split

/-!
# Frame exponents on disjoint unions

A one-form on a part of a surface extends by zero, so normalised forms on two surfaces give
normalised forms on their disjoint union.  The matrix of periods there is block diagonal, and
frame exponents add.

## Main results

* `FarTopology.ConformalBlocks.IsPiece.isHolomorphicFormOn_extendForm`: extensions by zero.
* `FarTopology.ConformalBlocks.IsFrameExponent.sum`: frame exponents add on disjoint unions.
-/

open Set Filter Function Topology BordismB AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

namespace IsPiece

variable {A W : MarkedSurface} {ι : A.surface.carrier → W.surface.carrier}
  {e : A.points → W.points}

/-- The extension of a one-form on a part by zero. -/
def extendForm (_h : IsPiece ι e) (η : CovectorField A.surface.carrier) :
    CovectorField W.surface.carrier :=
  haveI := Classical.propDecidable
  fun y => if hy : y ∈ range ι then
    (η hy.choose : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) else 0

/-- The extension is the form on the part. -/
theorem extendForm_apply (h : IsPiece ι e) (η : CovectorField A.surface.carrier)
    (x : A.surface.carrier) : h.extendForm η (ι x) = η x := by
  have hy : ι x ∈ range ι := mem_range_self x
  refine (dif_pos hy).trans ?_
  rw [h.isOpenEmbedding.injective hy.choose_spec]

/-- The extension is zero off the part. -/
theorem extendForm_apply_of_notMem (h : IsPiece ι e) (η : CovectorField A.surface.carrier)
    {y : W.surface.carrier} (hy : y ∉ range ι) : h.extendForm η y = 0 :=
  dif_neg hy

/-- The integral of an extension along the image of a path is that of the form. -/
theorem pathIntegral_extendForm (h : IsPiece ι e) (η : CovectorField A.surface.carrier)
    (γ : ℝ → A.surface.carrier) :
    pathIntegral (h.extendForm η) (ι ∘ γ) = pathIntegral η γ := by
  rw [← h.pathIntegral_restrictForm]
  exact congrArg (fun θ => pathIntegral θ γ) (funext (h.extendForm_apply η))

/-- The integral of an extension along a path off the part vanishes. -/
theorem pathIntegral_extendForm_of_notMem (h : IsPiece ι e) (η : CovectorField A.surface.carrier)
    {γ : ℝ → W.surface.carrier} (hγ : ∀ t, γ t ∉ range ι) :
    pathIntegral (h.extendForm η) γ = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun t _ => ?_).trans (by simp)
  simp only [h.extendForm_apply_of_notMem η (hγ t)]
  rfl

/-- **The extension of a holomorphic form by zero is holomorphic.** -/
theorem isHolomorphicFormOn_extendForm (h : IsPiece ι e) {C₁ : ComplexStructure A.surface}
    {C : ComplexStructure W.surface}
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) (M' := C.Curve) ι)
    {η : CovectorField A.surface.carrier}
    (hη : letI := C₁.chartedSpace; IsHolomorphicFormOn η univ) :
    letI := C.chartedSpace
    IsHolomorphicFormOn (h.extendForm η) univ := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  intro φ hφ
  classical
  rcases isEmpty_or_nonempty A.surface.carrier with hA | hA
  · refine ⟨0, differentiableOn_const 0, fun y _ v => ?_⟩
    rw [h.extendForm_apply_of_notMem η fun ⟨x, _⟩ => isEmptyElim x]
    simp
  have : Nonempty C₁.Curve := hA
  set ξ : OpenPartialHomeomorph C₁.Curve ℂ := (IsOpenEmbedding.toOpenPartialHomeomorph
    (ι : C₁.Curve → C.Curve) h.isOpenEmbedding).trans (φ : OpenPartialHomeomorph C.Curve ℂ)
  have hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C₁.Curve := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn ξ.open_source ?_)
      (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn ξ.open_target ?_)
    · exact ((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).comp
        hd.mdifferentiableOn fun x hx => hx.2
    · have hs : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (M' := C.Curve) φ.symm ξ.target :=
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).mono fun z hz =>
          hz.1
      refine ((StableMappingClass.Moduli.mdifferentiableOn_invFun hd h.isOpenEmbedding).comp hs
        fun z hz => ?_).congr fun z hz => ?_
      · obtain ⟨a, -, ha⟩ := hz.2
        exact ⟨a, ha⟩
      · obtain ⟨a, -, (ha : ι a = φ.symm z)⟩ := hz.2
        show (IsOpenEmbedding.toOpenPartialHomeomorph (ι : C₁.Curve → C.Curve)
          h.isOpenEmbedding).symm (φ.symm z) = invFun ι (φ.symm z)
        rw [← ha]
        exact (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ h.isOpenEmbedding).trans
          (leftInverse_invFun h.isOpenEmbedding.injective a).symm
  obtain ⟨f, hf, heq⟩ := hη ξ hξ
  refine ⟨fun z => if φ.symm z ∈ range ι then f z else 0, ?_, ?_⟩
  · rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
    have hsrc : φ.symm (φ y) = y := φ.left_inv hy
    by_cases hyr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hyr
      have hx : φ (ι x) ∈ ξ '' (ξ.source ∩ univ) := ⟨x, ⟨⟨trivial, hy⟩, trivial⟩, rfl⟩
      have himg : ξ '' (ξ.source ∩ univ) ∈ 𝓝 (φ (ι x)) := by
        rw [inter_univ, ξ.image_source_eq_target] at hx ⊢
        exact ξ.open_target.mem_nhds hx
      refine ((hf.differentiableAt himg).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [(φ.continuousAt_symm (φ.map_source hy)).preimage_mem_nhds
        (h.isOpenEmbedding.isOpen_range.mem_nhds (hsrc.symm ▸ mem_range_self x))] with z hz
      exact if_pos hz
    · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_ |>.differentiableWithinAt
      filter_upwards [(φ.continuousAt_symm (φ.map_source hy)).preimage_mem_nhds
        (h.isClosed_range.isOpen_compl.mem_nhds (hsrc.symm ▸ hyr))] with z hz
      exact if_neg hz
  · intro y hy v
    by_cases hyr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hyr
      rw [h.extendForm_apply]
      refine (heq x ⟨⟨trivial, hy.1⟩, trivial⟩ v).trans ?_
      have hd' : coordinateDifferential (φ : W.surface.carrier → ℂ) (ι x) =
          coordinateDifferential (fun a => φ (ι a) : A.surface.carrier → ℂ) x :=
        (h.mfderiv_comp φ x).symm
      show _ = (if φ.symm (φ (ι x)) ∈ range ι then f (φ (ι x)) else 0) * _
      rw [hd', φ.left_inv hy.1, if_pos (mem_range_self x)]
      rfl
    · show _ = (if φ.symm (φ y) ∈ range ι then f (φ y) else 0) * _
      rw [h.extendForm_apply_of_notMem η hyr, φ.left_inv hy.1, if_neg hyr]
      simp

end IsPiece

variable {S T : MarkedSurface}

/-- The subgroup of the first cohomology of a disjoint union given by subgroups of the two. -/
def sumSubgroup (L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1))
    (M : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)) :
    Submodule ℤ (singularCohomologyB ℤ (S.union T).surface.carrier ℤ 1) :=
  L.comap (singularCohomologyB.map ℤ ℤ 1
      (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.union T).surface.carrier))) ⊓
    M.comap (singularCohomologyB.map ℤ ℤ 1
      (⟨Sum.inr, continuous_inr⟩ : C(T.surface.carrier, (S.union T).surface.carrier)))

variable {p q : ℕ} {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
  {M : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)}
  {a : Fin p → singularCohomologyB ℤ S.surface.carrier ℤ 1}
  {b : Fin q → singularCohomologyB ℤ T.surface.carrier ℤ 1}
  {u : Fin (p + q) → singularCohomologyB ℤ (S.union T).surface.carrier ℤ 1}

/-- Classes of a disjoint union restricting to bases of two subgroups form a basis of their
sum. -/
theorem linearIndependent_and_span_sum
    (ha : LinearIndependent ℤ a) (has : Submodule.span ℤ (range a) = L)
    (hb : LinearIndependent ℤ b) (hbs : Submodule.span ℤ (range b) = M)
    (hu₁ : ∀ k, singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.union T).surface.carrier)) (u k) =
      Sum.elim a (fun _ => 0) (finSumFinEquiv.symm k))
    (hu₂ : ∀ k, singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inr, continuous_inr⟩ : C(T.surface.carrier, (S.union T).surface.carrier)) (u k) =
      Sum.elim (fun _ => 0) b (finSumFinEquiv.symm k)) :
    LinearIndependent ℤ u ∧ Submodule.span ℤ (range u) = sumSubgroup L M := by
  set P := singularCohomologyB.map ℤ ℤ 1
    (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.union T).surface.carrier))
  set Q := singularCohomologyB.map ℤ ℤ 1
    (⟨Sum.inr, continuous_inr⟩ : C(T.surface.carrier, (S.union T).surface.carrier))
  have hP : ∀ g : Fin (p + q) → ℤ,
      P (∑ k, g k • u k) = ∑ i, g (finSumFinEquiv (.inl i)) • a i := fun g => by
    rw [map_sum, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [map_zsmul, hu₁, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    refine (add_eq_left).2 (Finset.sum_eq_zero fun i _ => zsmul_zero _)
  have hQ : ∀ g : Fin (p + q) → ℤ,
      Q (∑ k, g k • u k) = ∑ i, g (finSumFinEquiv (.inr i)) • b i := fun g => by
    rw [map_sum, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [map_zsmul, hu₂, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    refine (add_eq_right).2 (Finset.sum_eq_zero fun i _ => zsmul_zero _)
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg k => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
    · exact Fintype.linearIndependent_iff.1 ha (fun i => g (finSumFinEquiv (.inl i)))
        ((hP g).symm.trans ((congrArg P hg).trans (map_zero P))) i
    · exact Fintype.linearIndependent_iff.1 hb (fun i => g (finSumFinEquiv (.inr i)))
        ((hQ g).symm.trans ((congrArg Q hg).trans (map_zero Q))) i
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · show P (u k) ∈ L
      rw [hu₁]
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
      · simpa using has ▸ Submodule.subset_span (mem_range_self i)
      · simp
    · show Q (u k) ∈ M
      rw [hu₂]
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
      · simp
      · simpa using hbs ▸ Submodule.subset_span (mem_range_self i)
  · rintro x ⟨hxL, hxM⟩
    have hxL' : P x ∈ L := hxL
    have hxM' : Q x ∈ M := hxM
    rw [← has, Submodule.mem_span_range_iff_exists_fun] at hxL'
    rw [← hbs, Submodule.mem_span_range_iff_exists_fun] at hxM'
    obtain ⟨α, hα⟩ := hxL'
    obtain ⟨β, hβ⟩ := hxM'
    have hx : x = ∑ k, (Sum.elim α β (finSumFinEquiv.symm k)) • u k := by
      refine sub_eq_zero.1 (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℤ ℤ 1
        (X := S.surface.carrier) (Y := T.surface.carrier) _ ?_ ?_)
      · show P _ = 0
        rw [map_sub, hP, sub_eq_zero]
        simp only [Equiv.symm_apply_apply, Sum.elim_inl]
        exact hα.symm
      · show Q _ = 0
        rw [map_sub, hQ, sub_eq_zero]
        simp only [Equiv.symm_apply_apply, Sum.elim_inr]
        exact hβ.symm
    rw [hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self k))

/-- A frame exponent is that of an invertible matrix of periods, given a map of periods. -/
theorem IsFrameExponent.exists_det_ne_zero [ChartedSpace ℂ S.surface.carrier] {g : ℕ}
    {per : singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℤ] (Fin g → ℂ)}
    (hper : FrameCocycle.IsPeriodMap S per)
    {L L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hL : S.surface.IsCupLagrangian L) (hL' : S.surface.IsCupLagrangian L') {Λ : ℂ}
    (h : IsFrameExponent S.surface L L' Λ) :
    ∃ (n : ℕ) (R : Matrix (Fin n) (Fin n) ℂ),
      IsPeriodRatio S.surface L L' R ∧ R.det ≠ 0 ∧ Λ = frameExponent R := by
  obtain ⟨n, R, hR, -⟩ := h.2.2.2
  refine ⟨n, R, hR, ?_, h.eq_frameExponent hR⟩
  obtain ⟨rfl, a, b, W, -, -, -, hsb, hPW, rfl⟩ := hper.eq_ratio hL hR
  have hdet := congrArg Matrix.det hPW
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  rw [Matrix.det_mul]
  exact mul_ne_zero (hper.det_periodMatrix_ne_zero hL' hsb) (right_ne_zero_of_mul_eq_one hdet)

variable {C₁ : ComplexStructure S.surface} {C₂ : ComplexStructure T.surface}
  {C : ComplexStructure (S.union T).surface}

/-- **Matrices of periods on a disjoint union are block diagonal.** -/
theorem IsPeriodRatio.sum
    (hd₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) (M' := C.Curve) Sum.inl)
    (hd₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C₂.Curve) (M' := C.Curve) Sum.inr)
    {L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    {M' : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)}
    {R₁ : Matrix (Fin p) (Fin p) ℂ} {R₂ : Matrix (Fin q) (Fin q) ℂ}
    (h₁ : letI := C₁.chartedSpace; IsPeriodRatio S.surface L L' R₁)
    (h₂ : letI := C₂.chartedSpace; IsPeriodRatio T.surface M M' R₂) :
    letI := C.chartedSpace
    IsPeriodRatio (S.union T).surface (sumSubgroup L M) (sumSubgroup L' M')
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks R₁ 0 0 R₂)) := by
  obtain ⟨a, a', γ, γ', η, hai, has, ha'i, ha's, hloop, hη, hper⟩ := h₁
  obtain ⟨b, b', δ, δ', θ, hbi, hbs, hb'i, hb's, hloop', hθ, hper'⟩ := h₂
  have hS := isPiece_inl S T
  have hT := isPiece_inr S T
  choose A hA₁ hA₂ hA using fun i => (hloop i).1.exists_inl (N := T.surface)
  choose A' hA'₁ hA'₂ hA' using fun i => (hloop i).2.exists_inl (N := T.surface)
  choose B hB₁ hB₂ hB using fun i => (hloop' i).1.exists_inr (M := S.surface)
  choose B' hB'₁ hB'₂ hB' using fun i => (hloop' i).2.exists_inr (M := S.surface)
  obtain ⟨hi, hs⟩ := linearIndependent_and_span_sum (u := Sum.elim A B ∘ finSumFinEquiv.symm)
    hai has hbi hbs (fun k => by
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]; exact hA₁ i
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]; exact hB₁ i)
    (fun k => by
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]; exact hA₂ i
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]; exact hB₂ i)
  obtain ⟨hi', hs'⟩ := linearIndependent_and_span_sum (u := Sum.elim A' B' ∘ finSumFinEquiv.symm)
    ha'i ha's hb'i hb's (fun k => by
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]; exact hA'₁ i
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]; exact hB'₁ i)
    (fun k => by
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]; exact hA'₂ i
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]; exact hB'₂ i)
  refine ⟨Sum.elim A B ∘ finSumFinEquiv.symm, Sum.elim A' B' ∘ finSumFinEquiv.symm,
    Sum.elim (fun i => Sum.inl ∘ γ i) (fun i => Sum.inr ∘ δ i) ∘ finSumFinEquiv.symm,
    Sum.elim (fun i => Sum.inl ∘ γ' i) (fun i => Sum.inr ∘ δ' i) ∘ finSumFinEquiv.symm,
    Sum.elim (fun i => hS.extendForm (η i)) (fun i => hT.extendForm (θ i)) ∘ finSumFinEquiv.symm,
    hi, hs, hi', hs', fun k => ?_, fun k => ?_, fun i j => ?_⟩
  · obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]; exact ⟨hA k, hA' k⟩
    · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]; exact ⟨hB k, hB' k⟩
  · obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      exact hS.isHolomorphicFormOn_extendForm hd₁ (hη k)
    · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      exact hT.isHolomorphicFormOn_extendForm hd₂ (hθ k)
  · have z₁ : ∀ (j : Fin q) (g : ℝ → S.surface.carrier),
        pathIntegral (hT.extendForm (θ j)) (Sum.inl ∘ g) = 0 := fun j g =>
      hT.pathIntegral_extendForm_of_notMem _ fun t ⟨x, hx⟩ => Sum.inr_ne_inl hx
    have z₂ : ∀ (j : Fin p) (g : ℝ → T.surface.carrier),
        pathIntegral (hS.extendForm (η j)) (Sum.inr ∘ g) = 0 := fun j g =>
      hS.pathIntegral_extendForm_of_notMem _ fun t ⟨x, hx⟩ => Sum.inl_ne_inr hx
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]
    · exact ⟨(hS.pathIntegral_extendForm _ _).trans (hper i j).1,
        (hper i j).2.trans (hS.pathIntegral_extendForm _ _).symm⟩
    · exact ⟨z₁ j _, (z₁ j _).symm⟩
    · exact ⟨z₂ j _, (z₂ j _).symm⟩
    · exact ⟨(hT.pathIntegral_extendForm _ _).trans (hper' i j).1,
        (hper' i j).2.trans (hT.pathIntegral_extendForm _ _).symm⟩

/-- **Frame exponents add on disjoint unions**, given maps of periods on the two surfaces. -/
theorem IsFrameExponent.sum
    (hd₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) (M' := C.Curve) Sum.inl)
    (hd₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C₂.Curve) (M' := C.Curve) Sum.inr)
    {g₁ g₂ : ℕ} {per₁ : singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℤ] (Fin g₁ → ℂ)}
    {per₂ : singularCohomologyB ℤ T.surface.carrier ℤ 1 →ₗ[ℤ] (Fin g₂ → ℂ)}
    (hper₁ : letI := C₁.chartedSpace; FrameCocycle.IsPeriodMap S per₁)
    (hper₂ : letI := C₂.chartedSpace; FrameCocycle.IsPeriodMap T per₂)
    {L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    {M' : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)}
    (hL : S.surface.IsCupLagrangian L) (hL' : S.surface.IsCupLagrangian L')
    (hM : T.surface.IsCupLagrangian M) (hM' : T.surface.IsCupLagrangian M') {Λ₁ Λ₂ : ℂ}
    (h₁ : letI := C₁.chartedSpace; IsFrameExponent S.surface L L' Λ₁)
    (h₂ : letI := C₂.chartedSpace; IsFrameExponent T.surface M M' Λ₂) :
    letI := C.chartedSpace
    IsFrameExponent (S.union T).surface (sumSubgroup L M) (sumSubgroup L' M') (Λ₁ + Λ₂) := by
  obtain ⟨p, R₁, hR₁, hd, rfl⟩ :=
    @IsFrameExponent.exists_det_ne_zero S C₁.chartedSpace _ _ hper₁ _ _ hL hL' _ h₁
  obtain ⟨q, R₂, hR₂, hd', rfl⟩ :=
    @IsFrameExponent.exists_det_ne_zero T C₂.chartedSpace _ _ hper₂ _ _ hM hM' _ h₂
  rw [← FrameCocycle.frameExponent_reindex_fromBlocks finSumFinEquiv hd hd']
  exact IsPeriodRatio.isFrameExponent C (hL.sum hM) (hL'.sum hM')
    (IsPeriodRatio.sum hd₁ hd₂ hR₁ hR₂)

end FarTopology.ConformalBlocks

end
