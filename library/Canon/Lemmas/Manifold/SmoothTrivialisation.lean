import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth trivialisations of tangent bundles

A family `F` of linear isomorphisms from `ℝⁿ` onto the tangent spaces of a smooth manifold is a
smooth map `M × ℝⁿ → TM` as soon as the `n` vector fields `p ↦ F p eᵢ` are smooth, and then its
inverse is smooth.  A linear map of `ℝⁿ` that moves every vector of the standard basis by less
than `1 / (n + 1)` is joined to the identity by a segment of injective maps.

## Main results

* `Manifold.contMDiff_trivialisation_of_vectorFields`: smoothness from the vector fields.
* `Manifold.contMDiff_trivialisation_symm`: smoothness of the inverse.
* `Manifold.injective_segment_of_norm_sub_single_lt`: the segment of injective maps.
-/

open scoped Manifold ContDiff Topology
open Module Set Bundle

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- If the vector fields of a family of linear isomorphisms are smooth, so is the trivialisation
they define. -/
theorem contMDiff_trivialisation_of_vectorFields
    (h : ∀ i, ContMDiff I I.tangent ∞ fun p : M =>
      (⟨p, F p (EuclideanSpace.single i (1 : ℝ))⟩ : TangentBundle I M)) :
    ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞
      fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, F q.1 q.2⟩ : TangentBundle I M) := by
  intro q₀
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_fst, ?_⟩
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) q₀.1 with he
  have hmem : q₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q₀.1
  have hc : ∀ i, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p => (e ⟨p, F p (EuclideanSpace.single i (1 : ℝ))⟩).2) q₀.1 := fun i =>
    (contMDiffAt_totalSpace.1 (h i q₀.1)).2
  have hsum : ContMDiffAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun q : M × EuclideanSpace ℝ (Fin n) =>
        ∑ i, q.2 i • (e ⟨q.1, F q.1 (EuclideanSpace.single i (1 : ℝ))⟩).2) q₀ := by
    refine ContMDiffAt.sum fun i _ => ?_
    exact (((EuclideanSpace.proj i).contMDiff).contMDiffAt.comp q₀ contMDiffAt_snd).smul
      ((hc i).comp q₀ contMDiffAt_fst)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(e.open_baseSet.preimage continuous_fst).mem_nhds hmem] with q hq
  have h1 : q.2 = ∑ i, q.2 i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : ∀ w, (e ⟨q.1, w⟩).2 = e.linearEquivAt ℝ q.1 hq w := fun w => rfl
  simp only [h2]
  conv_lhs => rw [h1]
  simp [map_sum]

/-- The inverse of a smooth trivialisation of the tangent bundle by linear isomorphisms is
smooth. -/
theorem contMDiff_trivialisation_symm
    (h : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞
      fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, F q.1 q.2⟩ : TangentBundle I M)) :
    ContMDiff I.tangent (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      fun x : TangentBundle I M => (x.proj, (F x.proj).symm x.2) := by
  intro x₀
  have hproj : ContMDiffAt I.tangent I ∞ (fun x : TangentBundle I M => x.proj) x₀ :=
    contMDiffAt_proj (TangentSpace I)
  refine hproj.prodMk ?_
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀.proj with he
  have hmem : x₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀.proj
  let A : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun p =>
    ∑ i, (EuclideanSpace.proj i).smulRight
      (e ⟨p, F p (EuclideanSpace.single i (1 : ℝ))⟩).2
  have hA : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞ A
      x₀.proj := by
    refine ContMDiffAt.sum fun i _ => ?_
    have h1 : ContMDiff I I.tangent ∞
        (fun p : M => (⟨p, F p (EuclideanSpace.single i (1 : ℝ))⟩ : TangentBundle I M)) :=
      h.comp (contMDiff_id.prodMk contMDiff_const)
    have h2 := (contMDiffAt_totalSpace.1 (h1 x₀.proj)).2
    exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))) (EuclideanSpace.proj i)).contMDiff.contMDiffAt.comp x₀.proj h2
  have hA_apply : ∀ p (hp : p ∈ e.baseSet) v, A p v = e.linearEquivAt ℝ p hp (F p v) := by
    intro p hp v
    have h1 : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : ∀ w, (e ⟨p, w⟩).2 = e.linearEquivAt ℝ p hp w := fun w => rfl
    simp only [A, h2, sum_apply, ContinuousLinearMap.smulRight_apply]
    conv_rhs => rw [h1]
    simp [map_sum]
  have hinv : ∀ p ∈ e.baseSet, (A p).IsInvertible := fun p hp =>
    ⟨((F p).trans (e.linearEquivAt ℝ p hp)).toContinuousLinearEquiv, by
      ext v : 1
      exact (hA_apply p hp v).symm⟩
  have hI : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
      (fun p => (A p).inverse) x₀.proj :=
    ((hinv _ hmem).contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x₀.proj hA
  have he2 : ContMDiffAt I.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun x : TangentBundle I M => (e x).2) x₀ :=
    (contMDiffAt_totalSpace.1 contMDiffAt_id).2
  refine ((hI.comp x₀ hproj).clm_apply he2).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (e.mem_source.2 hmem)] with x hx
  have hp := e.mem_source.1 hx
  symm
  rw [Function.comp_apply, (hinv _ hp).inverse_apply_eq, hA_apply _ hp,
    LinearEquiv.apply_symm_apply]
  rfl

/-- The straight segment from the identity to a linear map which moves each vector of the
standard basis by less than `1 / (n + 1)` consists of injective maps. -/
theorem injective_segment_of_norm_sub_single_lt {c : Fin n → EuclideanSpace ℝ (Fin n)}
    (hc : ∀ i, ‖c i - EuclideanSpace.single i (1 : ℝ)‖ < 1 / (n + 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective ((1 - t) • LinearMap.id + t • Basis.constr
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ℝ c :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : v + t • ∑ i, v i • (c i - EuclideanSpace.single i (1 : ℝ)) = 0 := by
    have h1 : ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : Basis.constr (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ℝ c v =
        ∑ i, v i • c i := by
      simp [Basis.constr_apply_fintype]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, h2] at hv
    simp only [smul_sub, Finset.sum_sub_distrib, h1]
    rw [← hv]
    module
  by_contra hne
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hne
  have h3 : ‖∑ i, v i • (c i - EuclideanSpace.single i (1 : ℝ))‖ ≤
      n * (‖v‖ * (1 / (n + 1))) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (‖v‖ * (1 / (n + 1))) fun i _ => ?_).trans ?_
    · rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (hc i).le (norm_nonneg _) (norm_nonneg _)
    · simp
  have h4 : ‖v‖ ≤ n * (‖v‖ * (1 / (n + 1))) := by
    calc ‖v‖ = ‖t • ∑ i, v i • (c i - EuclideanSpace.single i (1 : ℝ))‖ := by
          conv_lhs => rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      _ ≤ 1 * ‖∑ i, v i • (c i - EuclideanSpace.single i (1 : ℝ))‖ := by
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact ht.2
      _ ≤ _ := by rw [one_mul]; exact h3
  have h5 : (n : ℝ) * (‖v‖ * (1 / (n + 1))) < ‖v‖ := by
    rw [mul_one_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  linarith

end Manifold
