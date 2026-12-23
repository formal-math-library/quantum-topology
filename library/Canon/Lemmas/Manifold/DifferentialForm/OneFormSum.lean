/-
One-forms on compact manifolds as sums of functions times differentials.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.SuperPoint.Evaluation
import Canon.Lemmas.Manifold.SuperPoint.Evaluation.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# One-forms as sums

A smooth one-form on a compact manifold is a finite sum of functions times differentials.

## Main results

* `Manifold.exists_eq_sum_mul_mvfderiv`: a one-form and its exterior derivative.
-/

universe u

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- **One-forms on a compact manifold** are sums of functions times differentials. -/
theorem exists_eq_sum_mul_mvfderiv {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : IsSmoothForm I η) : ∃ (ι : Type u) (_ : Fintype ι) (f g : ι → C^∞⟮I, M; ℝ⟯),
      (∀ x v, η x (fun _ => v) = ∑ i, f i x * mvfderiv I (g i) x v) ∧
        ∀ x v w, extDeriv I η x ![v, w] = ∑ i, (mvfderiv I (f i) x v * mvfderiv I (g i) x w -
          mvfderiv I (f i) x w * mvfderiv I (g i) x v) := by
  choose f g hfg using fun x₀ => SuperPoint.exists_eventually_eq_sum_monomial I x₀ hη
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun x₀ => interior {y | ∀ v : Fin 1 → TangentSpace I y,
      η y v = ∑ s, f x₀ s y * diffWedge I (g x₀ s) y v}) fun x₀ _ =>
        isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hfg x₀))
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : t => interior {y | ∀ v : Fin 1 → TangentSpace I y,
      η y v = ∑ s, f i s y * diffWedge I (g i s) y v}) (fun _ => isOpen_interior) fun x hx => by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
        exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  let F (i : t × (Fin 1 → Fin (Module.finrank ℝ E))) : C^∞⟮I, M; ℝ⟯ := ρ i.1 * f i.1 i.2
  let G (i : t × (Fin 1 → Fin (Module.finrank ℝ E))) : Fin 1 → C^∞⟮I, M; ℝ⟯ := g i.1 i.2
  have h1 (x : M) (v : Fin 1 → TangentSpace I x) :
      η x v = ∑ i, F i x * diffWedge I (G i) x v := by
    have h2 (i : t) : ∑ s, ρ i x * f i s x * diffWedge I (g i s) x v = ρ i x * η x v := by
      by_cases hx : x ∈ tsupport (ρ i)
      · rw [interior_subset (hρ i hx) v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have h3 : ∑ i, ρ i x = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_univ x)
    rw [Fintype.sum_prod_type]
    refine ((Finset.sum_congr rfl fun i _ => h2 i).trans ?_).symm
    rw [← Finset.sum_mul, h3, one_mul]
  have h2 : η = ∑ i, fun x => F i x • diffWedge I (G i) x :=
    funext fun x => ContinuousAlternatingMap.ext fun v => by simp [h1 x v]
  refine ⟨t × (Fin 1 → Fin (Module.finrank ℝ E)), inferInstance, F, fun i => G i 0, fun x v => ?_,
    fun x v w => ?_⟩
  · simp [h1, diffWedge_apply]
  · rw [h2, CechDeRham.extDeriv_sum _ fun i _ => (isSmoothForm_diffWedge (G i)).real_fun_smul (F i),
      Finset.sum_congr rfl fun i _ => extDeriv_smul_diffWedge (F i) (G i)]
    simp [diffWedge_apply, Matrix.det_fin_two]

end Manifold
