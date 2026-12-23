/-
The degree of one field in two frames with one horizontal plane on the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Integrality
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.PlaneFrame
import Canon.Lemmas.SeibergWitten.FrameChange

/-!
# Changing the frame of a degree

Two positive frames whose first two members span one plane outside a compact set give a field
which lies in that plane there the same degree.

## Main results

* `SeibergWitten.Cylinder.degree_eq_of_plane`: the degrees are equal.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **The degree does not see a change of frame which keeps the horizontal plane on the ends.** -/
theorem degree_eq_of_plane (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hu2 : ∀ x ∉ K, direction he' u x 2 = 0)
    (h0 : ∀ x ∉ K, he.coeff 2 x (e' 0 x) = 0) (h1 : ∀ x ∉ K, he.coeff 2 x (e' 1 x) = 0) :
    IsTuraevClass.degree o he θ u = IsTuraevClass.degree o he' θ u := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hrel := fun x => exists_direction_eq_smul_sum he he' u (hu0 x)
  have hu2' : ∀ x ∉ K, direction he u x 2 = 0 := fun x hx => by
    obtain ⟨c, -, hc⟩ := hrel x
    simp only [hc, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_three, h0 x hx,
      h1 x hx, hu2 x hx]
    ring
  rw [degree_eq_integral_of_horizontal o he ho he hθ hu hu0 hK hu2',
    degree_eq_integral_of_horizontal o he ho he' hθ hu hu0 hK hu2]
  exact congrArg _ (integral_sum_mul_areaComponent_eq_of_smul he
    (fun l => contMDiff_angularForm_frame he hθ l) (frameCurl_angularForm_eq_zero he hθ hθ1)
    (contMDiff_direction he u hu hu0) (contMDiff_direction he' u hu hu0)
    (fun x => dotProduct_direction_self he u (hu0 x))
    (fun x => dotProduct_direction_self he' u (hu0 x))
    (a := fun i x k => he.coeff k x (e' i x)) (fun i => contMDiff_coeff_frame he he' i)
    (fun x => dotProduct_cross_coeff_frame_pos he he' _ ((ho x).trans (ho' x).symm))
    hrel hK h0 h1 hu2)

end SeibergWitten.Cylinder

end
