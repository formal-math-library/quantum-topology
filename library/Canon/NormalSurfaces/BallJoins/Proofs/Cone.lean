/-
Cones on spheres are balls.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Union
import Mathlib.Topology.UnitInterval

/-!
# Cones on spheres

A continuous image of the sphere times an interval which identifies exactly the top is a ball,
whose sphere is the image of the bottom.

## Main results

* `NormalSurfaces.isBallPair_of_cone`: the cone is a ball.
-/

open Set Metric Topology
open scoped unitInterval

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A continuous map of a sphere times an interval which identifies the top to one point and
nothing else has a ball as image, with the image of the bottom as sphere. -/
theorem isBallPair_of_cone {S : Type*} [TopologicalSpace S]
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Q : S × I → X) (hQ : Continuous Q)
    (htop : ∀ a b, Q (a, 1) = Q (b, 1))
    (hinj : ∀ p q, Q p = Q q → p = q ∨ p.2 = 1 ∧ q.2 = 1) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (range Q) (range fun a => Q (a, 0)) := by
  let P : S × I → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p =>
    ⟨(1 - (p.2 : ℝ)) • (e p.1 : EuclideanSpace ℝ (Fin 3)), by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 (e p.1).2, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 p.2.2.2)]
      linarith [p.2.2.1]⟩
  have hP : Continuous P := by fun_prop
  have : CompactSpace S := e.symm.compactSpace
  have hnorm : ∀ p, ‖(P p : EuclideanSpace ℝ (Fin 3))‖ = 1 - (p.2 : ℝ) := fun p => by
    simp only [P, norm_smul, mem_sphere_zero_iff_norm.1 (e p.1).2, mul_one]
    exact Real.norm_of_nonneg (sub_nonneg.2 p.2.2.2)
  have hPs : Function.Surjective P := by
    intro y
    by_cases hy : (y : EuclideanSpace ℝ (Fin 3)) = 0
    · exact ⟨(e.symm ⟨EuclideanSpace.single 0 1, by simp⟩, 1), Subtype.ext (by simp [P, hy])⟩
    · have hn : 0 < ‖(y : EuclideanSpace ℝ (Fin 3))‖ := norm_pos_iff.2 hy
      have hle : ‖(y : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
      refine ⟨(e.symm ⟨‖(y : EuclideanSpace ℝ (Fin 3))‖⁻¹ • y, by simp [norm_smul, hn.ne']⟩,
        ⟨1 - ‖(y : EuclideanSpace ℝ (Fin 3))‖, by linarith, by linarith⟩), Subtype.ext ?_⟩
      simp [P, smul_smul, hn.ne']
  have hPQ : ∀ p q, P p = P q ↔ Q p = Q q := by
    intro p q
    constructor
    · intro h
      have hn := congrArg (fun z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => ‖z.1‖) h
      have ht : p.2 = q.2 := Subtype.ext (by linarith [hnorm p, hnorm q])
      by_cases h1 : p.2 = 1
      · obtain ⟨a, t⟩ := p
        obtain ⟨b, u⟩ := q
        obtain rfl : t = 1 := h1
        obtain rfl : (1 : I) = u := ht
        exact htop a b
      · have hne : (1 - (p.2 : ℝ)) ≠ 0 := sub_ne_zero.2 fun h' => h1 (Subtype.ext h'.symm)
        have hv := congrArg Subtype.val h
        simp only [P, ← ht] at hv
        exact congrArg Q (Prod.ext (e.injective (Subtype.ext (smul_right_injective _ hne hv))) ht)
    · intro h
      rcases hinj p q h with rfl | ⟨hp, hq⟩
      · rfl
      · exact Subtype.ext (by simp [P, hp, hq])
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X := Q ∘ Function.surjInv hPs
  have hφP : φ ∘ P = Q := funext fun p => (hPQ _ _).1 (Function.surjInv_eq hPs (P p))
  have hφ : Continuous φ := (hP.isClosedMap.isQuotientMap hP hPs).continuous_iff.2 (hφP ▸ hQ)
  have hφi : Function.Injective φ := fun x y h => by
    rw [← Function.surjInv_eq hPs x, ← Function.surjInv_eq hPs y]
    exact (hPQ _ _).2 h
  refine isBallPair_of_isEmbedding (hφ.isClosedEmbedding hφi).isEmbedding ?_ ?_
  · rw [← hPs.range_comp φ, hφP]
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨a, t⟩, rfl⟩ := hPs y
      have h0 : t = 0 := Subtype.ext (by
        have : ‖(P (a, t) : EuclideanSpace ℝ (Fin 3))‖ = 1 := hy
        simpa using (hnorm (a, t)).symm.trans this)
      exact ⟨a, by subst h0; exact (congrFun hφP _).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨P (a, 0), by simp [hnorm], congrFun hφP _⟩

end NormalSurfaces
