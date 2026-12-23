import Canon.Models.FramedOneTransfer.Header
import Canon.Models.FramedOneTransfer.OrientationFraming

noncomputable section

open Set Topology Manifold Bundle Module
open scoped Manifold ContDiff

namespace FramedOneTransfer

/-- The coordinate sum `(a, v) ↦ ∑ aᵢ + ∑ vᵢ` on `ℝᵏ × ℝ¹`, as a linear form. -/
def sumForm (k : ℕ) : (EuclideanSpace ℝ (Fin k) × E1) →ₗ[ℝ] ℝ where
  toFun p := ∑ i, WithLp.ofLp p.1 i + ∑ i, WithLp.ofLp p.2 i
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, WithLp.ofLp_add, Pi.add_apply,
      Finset.sum_add_distrib]
    ring
  map_smul' a p := by
    simp only [Prod.smul_fst, Prod.smul_snd, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- The value of `sumForm`. -/
theorem sumForm_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin k) × E1) :
    sumForm k p = ∑ i, WithLp.ofLp p.1 i + ∑ i, WithLp.ofLp p.2 i :=
  rfl

/-- At `k = 0` the coordinate sum is `c0` of the `ℝ¹` part. -/
theorem sumForm_zero_apply (p : EuclideanSpace ℝ (Fin 0) × E1) : sumForm 0 p = c0 p.2 := by
  rw [sumForm_apply]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_singleton, zero_add, c0]

/-- At `k = 0` the coordinate sum is injective. -/
theorem sumForm_injective {k : ℕ} (hk : k = 0) : Function.Injective (sumForm k) := by
  subst hk
  intro p q h
  rw [sumForm_zero_apply, sumForm_zero_apply] at h
  exact Prod.ext (Subsingleton.elim _ _) (eq_of_c0_eq h)

/-- The trivial dimension `1 - finrank ℝ ℝ¹` of a `1`-framing of a `1`-manifold is `0`. -/
theorem one_sub_finrank_E1 : 1 - finrank ℝ E1 = 0 := by
  rw [finrank_E1]

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  [IsManifold (𝓡∂ 1) ∞ W]

/-- `frCoord φ x v` is the coordinate sum of `φ_x (0, v)`. -/
theorem frCoord_eq_sumForm (φ : DFraming (𝓡∂ 1) W 1) (x : W) (v : TangentSpace (𝓡∂ 1) x) :
    frCoord φ x v = sumForm _ (φ.toFraming.toTrivialization ⟨x, (0, v)⟩).2 :=
  rfl

/-- F2b: a `1`-framing of a `1`-manifold gives an orientation, the vectors of positive value
(`coordOfFraming` read by the coordinate sum, injective at `k = 0`). -/
theorem f2b : F2b := fun _ _ _ _ φ =>
  ⟨(coordOfFraming φ.toFraming (sumForm _)
      (sumForm_injective one_sub_finrank_E1)).toOrientation,
    fun x b => coordOfFraming_toOrientation_iff _ _ _ x b⟩

/-- F2a: an orientation of a compact `1`-manifold gives a `1`-framing positive exactly on the
oriented vectors (`exists_framing_of_orientation` at `k = 1 - finrank ℝ ℝ¹`). -/
theorem f2a : F2a := by
  intro W _ _ _ _ _ o
  obtain ⟨ψ, hψ, hb⟩ := exists_framing_of_orientation (1 - finrank ℝ E1) o
  refine ⟨⟨by rw [finrank_E1], ψ⟩, fun x b => ?_⟩
  rw [frCoord_eq_sumForm, sumForm_apply]
  show _ ↔ 0 < ∑ i, WithLp.ofLp (ψ.toTrivialization ⟨x, (0, b 0)⟩).2.1 i +
    ∑ i, WithLp.ofLp (ψ.toTrivialization ⟨x, (0, b 0)⟩).2.2 i
  rw [(hψ x (b 0)).1]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, Finset.sum_const_zero, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, zero_add]
  exact hb x b

end FramedOneTransfer
