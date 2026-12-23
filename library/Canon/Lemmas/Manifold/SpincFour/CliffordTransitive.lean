/-
Clifford multiplication of a nonzero positive spinor is onto.
-/
import Canon.Manifold.SpincFour.Structure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tangent vectors act transitively on spinors

For a spin-c structure in dimension four and a nonzero positive spinor `φ` at a point, the map
`v ↦ γ(v) φ` is an isomorphism of the tangent space with the negative spinors there.  So a
negative spinor orthogonal to all `γ(v) φ` is zero: this is the pointwise step in transversality
of the Seiberg–Witten equations.

## Main results

* `Manifold.SpincStructureFour.exists_clifford_mulVec_eq`: the map is onto.
* `Manifold.SpincStructureFour.eq_zero_of_forall_re_dotProduct`: the orthogonality statement.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- A tangent vector killing a nonzero positive spinor is zero. -/
theorem eq_zero_of_clifford_mulVec_eq_zero {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {φ : Fin 2 → ℂ} (hφ : φ ≠ 0) {v : TangentSpace (𝓡 4) x} (h : S.clifford i x v *ᵥ φ = 0) :
    v = 0 := by
  by_contra hv
  have h1 : ((g.inner x v v : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ φ = 0 := by
    rw [← S.conjTranspose_clifford_mul i x hx v, ← mulVec_mulVec, h, mulVec_zero]
  rw [smul_mulVec, one_mulVec, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact (g.pos x v hv).ne' (Complex.ofReal_eq_zero.1 h1)
  · exact hφ h1

/-- **Clifford multiplication of a nonzero positive spinor is onto.** -/
theorem exists_clifford_mulVec_eq {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {φ : Fin 2 → ℂ} (hφ : φ ≠ 0) (w : Fin 2 → ℂ) :
    ∃ v : TangentSpace (𝓡 4) x, S.clifford i x v *ᵥ φ = w := by
  let f : TangentSpace (𝓡 4) x →ₗ[ℝ] (Fin 2 → ℂ) :=
    { toFun := fun v => S.clifford i x v *ᵥ φ
      map_add' := fun a b => by rw [map_add, add_mulVec]
      map_smul' := fun c a => by rw [map_smul, smul_mulVec, RingHom.id_apply] }
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv =>
    S.eq_zero_of_clifford_mulVec_eq_zero hx hφ hv
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  have hd : finrank ℝ (TangentSpace (𝓡 4) x) = finrank ℝ (Fin 2 → ℂ) := by
    rw [show finrank ℝ (TangentSpace (𝓡 4) x) = 4 from finrank_euclideanSpace_fin,
      Module.finrank_pi_fintype, Fin.sum_univ_two, Complex.finrank_real_complex]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hf w

/-- A negative spinor whose real inner product with `γ(v) φ` is zero for all tangent vectors `v`,
with `φ` nonzero, is zero. -/
theorem eq_zero_of_forall_re_dotProduct {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {φ : Fin 2 → ℂ} (hφ : φ ≠ 0) {w : Fin 2 → ℂ}
    (h : ∀ v : TangentSpace (𝓡 4) x, (star w ⬝ᵥ (S.clifford i x v *ᵥ φ)).re = 0) : w = 0 := by
  obtain ⟨v, hv⟩ := S.exists_clifford_mulVec_eq hx hφ w
  have h0 := h v
  rw [hv] at h0
  have hsum : ∑ k, Complex.normSq (w k) = 0 := by
    rw [← h0, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  funext k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (w j)).1 hsum k
    (Finset.mem_univ k)
  exact Complex.normSq_eq_zero.1 hk

end Manifold.SpincStructureFour
