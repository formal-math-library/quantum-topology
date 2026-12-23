/-
The Euler characteristic of the torus with one hole.
-/
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.Published5.HoledTorus
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.SingularHomology.EulerHandles

/-!
# The Euler characteristic of the torus with one hole

The torus is the union of the torus with one hole and a disc, and its Euler characteristic is zero,
so that of the torus with one hole is `-1`.

## Main result

* `Published5.HoledTorus.eulerCharacteristic_eq`: the Euler characteristic.
-/

open AlgebraicTopology Metric Set

namespace Published5.HoledTorus

/-- The Euler characteristic of the torus with one hole is `-1`. -/
theorem eulerCharacteristic_eq :
    eulerCharacteristic ↥{p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re ≤ 1} = -1 := by
  let c : closedBall (0 : ℂ) 1 × Unit → Circle × Circle :=
    fun p => disc (Complex.orthonormalBasisOneI.repr p.1)
  have hcov : ∀ x : Circle × Circle, x ∈ {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re ≤ 1} ∨
      ∃ (_ : Fin 1) (p : closedBall (0 : ℂ) 1 × Unit), c p = x := fun x => by
    refine (le_or_gt ((x.1 : ℂ).re + (x.2 : ℂ).re) 1).imp id fun h => ?_
    obtain ⟨v, hv, rfl⟩ := image_disc_ball.superset h
    refine ⟨0, (⟨Complex.orthonormalBasisOneI.repr.symm v, ?_⟩, ()), ?_⟩
    · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact (mem_ball_zero_iff.1 hv).le
    · exact congrArg disc (LinearIsometryEquiv.apply_symm_apply _ _)
  have hbd : ∀ (_ : Fin 1) (p : closedBall (0 : ℂ) 1 × Unit),
      c p ∈ {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re ≤ 1} ↔ ‖(p.1 : ℂ)‖ = 1 := by
    intro _ p
    have hp := mem_closedBall_zero_iff.1 p.1.2
    have h : c p ∈ disc '' ball 0 1 ↔ ‖(p.1 : ℂ)‖ < 1 := by
      rw [isOpenEmbedding_disc_and.1.injective.mem_set_image, mem_ball_zero_iff,
        LinearIsometryEquiv.norm_map]
    rw [image_disc_ball, mem_ofPred_eq] at h
    rw [mem_ofPred_eq, ← not_lt, h, not_lt, le_antisymm_iff, and_iff_right hp]
  obtain ⟨hT, hT0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    ((isHomologyFinite_sphere 1).of_homotopyEquiv
      Circle.homeomorphEuclideanSphere.toHomotopyEquiv)
  obtain ⟨hiff, hχ⟩ := eulerCharacteristic_of_handles (isClosed_le (by fun_prop) continuous_const)
    (fun _ => c) (fun _ => isOpenEmbedding_disc_and.1.continuous.comp (by fun_prop))
    (fun i j p q h => ⟨Subsingleton.elim i j, Prod.ext (Subtype.ext
      (Complex.orthonormalBasisOneI.repr.injective (isOpenEmbedding_disc_and.1.injective h))) rfl⟩)
    hcov hbd (isHomologyFinite_of_contractibleSpace (X := Unit))
  have h := hχ (hiff.2 ⟨_, hT⟩)
  rw [hT0, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace Unit, Nat.cast_one,
    mul_one] at h
  linarith

end Published5.HoledTorus
