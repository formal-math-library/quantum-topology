/-
The mirror symmetry of the five tetrahedra after a 2–3 move.
-/
import Canon.Lemmas.SpineCalculus.MoveModels.Twists

/-!
# The mirror

The reflection of the sphere in the hyperplane between the poles exchanges the two poles of the
bipyramid in the five tetrahedra and takes the pentagon onto its mirror image. It is a
homeomorphism which is not isotopic to the identity.

## Main definitions

* `SpineCalculus.MoveModels.mirror`: the reflection, with `SpineCalculus.MoveModels.mirrorTet`
  and `SpineCalculus.MoveModels.mirrorOrder` on the tetrahedra and their vertices.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveModels

/-- The reflection in the third coordinate. -/
def flipTwo (u : Space) : Space :=
  !₂[u 0, u 1, -u 2, u 3]

/-- Reflecting twice does nothing. -/
theorem flipTwo_flipTwo (u : Space) : flipTwo (flipTwo u) = u := by
  ext i
  fin_cases i <;> simp [flipTwo]

/-- The reflection commutes with scaling. -/
theorem flipTwo_smul (c : ℝ) (u : Space) : flipTwo (c • u) = c • flipTwo u := by
  ext i
  fin_cases i <;> simp [flipTwo]

/-- The reflection of a point is not the origin. -/
theorem flipTwo_ne_zero (p : Sphere) : flipTwo p ≠ 0 := fun h => coe_ne_zero p (by
  have := congrArg flipTwo h
  rw [flipTwo_flipTwo] at this
  rw [this]
  ext i
  fin_cases i <;> simp [flipTwo])

/-- The reflection of the sphere. -/
def mirrorMap (p : Sphere) : Sphere :=
  direction (flipTwo p) (flipTwo_ne_zero p)

/-- Reflecting the sphere twice does nothing. -/
theorem mirrorMap_mirrorMap (p : Sphere) : mirrorMap (mirrorMap p) = p := by
  refine (direction_eq_of_smul (coe_ne_zero p) _
    (inv_pos.2 (norm_pos_iff.2 (flipTwo_ne_zero p))) ?_).trans (direction_coe p)
  show flipTwo (‖flipTwo p‖⁻¹ • flipTwo p) = _
  rw [flipTwo_smul, flipTwo_flipTwo]

/-- The reflection as a homeomorphism. -/
def mirror : Sphere ≃ₜ Sphere where
  toFun := mirrorMap
  invFun := mirrorMap
  left_inv := mirrorMap_mirrorMap
  right_inv := mirrorMap_mirrorMap
  continuous_toFun := continuous_direction
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)) _
  continuous_invFun := continuous_direction
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)) _

/-- The tetrahedron onto which the mirror takes each of the five. -/
def mirrorTet : Perm (Fin 5) :=
  swap 3 4

/-- The renumbering which goes with it. -/
def mirrorOrder : Fin 5 → Perm (Fin 4) :=
  ![swap 0 3, swap 1 3, swap 0 3, swap 0 1, swap 0 1]

/-- The mirror carries each tetrahedron affinely onto its image. -/
theorem mirror_point (t : Fin 5) (x x' : Tetra)
    (h : ∀ a, (x' : Fin 4 → ℝ) (mirrorOrder t a) = (x : Fin 4 → ℝ) a) :
    mirror (exchanged.point t x) = exchanged.point (mirrorTet t) x' := by
  have hlab : ∀ (t : Fin 5) (a : Fin 4),
      exchangedLab (mirrorTet t) (mirrorOrder t a) = swap 3 4 (exchangedLab t a) := by decide
  have hp : ∀ k, push (exchangedLab (mirrorTet t)) x' k =
      push (exchangedLab t) x (swap 3 4 k) := fun k => by
    simp only [push]
    refine (Equiv.sum_comp (mirrorOrder t) fun b =>
      if exchangedLab (mirrorTet t) b = k then (x' : Fin 4 → ℝ) b else 0).symm.trans
        (Finset.sum_congr rfl fun a _ => ?_)
    simp only [h a, hlab, ← Equiv.eq_symm_apply, Equiv.symm_swap]
  have hlow : low (push (exchangedLab (mirrorTet t)) x') = low (push (exchangedLab t) x) := by
    simp [low, hp, swap_apply_of_ne_of_ne]
  have hflip : flipTwo (exchanged.vec t (push (exchangedLab t) x)) =
      exchanged.vec (mirrorTet t) (push (exchangedLab (mirrorTet t)) x') := by
    ext i
    fin_cases i <;> simp [flipTwo, hp, hlow, swap_apply_of_ne_of_ne, min_comm]
  refine direction_eq_of_smul (exchanged.vec_ne_zero _ x'.2.1)
    (flipTwo_ne_zero (exchanged.point t x))
    (inv_pos.2 (norm_pos_iff.2 (exchanged.vec_ne_zero t x.2.1))) ?_
  show flipTwo (‖_‖⁻¹ • exchanged.vec t (push (exchangedLab t) x)) = _
  rw [flipTwo_smul, hflip]

/-- The mirror carries the pentagon onto its mirror image. -/
theorem mirror_edge (t : Fin 5) (s s' : TetEdge) (h : s'.1 = s.1.image (mirrorOrder t)) :
    exchanged.tri.edge (mirrorTet t) s' ∈ exchangedMirrorH.linkEdges ↔
      exchanged.tri.edge t s ∈ exchangedH.linkEdges := by
  obtain rfl : s' = ⟨s.1.image (mirrorOrder t),
      (Finset.card_image_of_injective _ (Equiv.injective _)).trans s.2⟩ := Subtype.ext h
  have key : ∀ (t : Fin 5) (s : TetEdge),
      (∃ r ∈ mirrorPentagon, exchanged.key (fun _ => false) r = exchanged.key (fun _ => false)
          (mirrorTet t, ⟨s.1.image (mirrorOrder t),
            (Finset.card_image_of_injective _ (Equiv.injective _)).trans s.2⟩)) ↔
        ∃ r ∈ exchangedPentagon,
          exchanged.key (fun _ => false) r = exchanged.key (fun _ => false) (t, s) := by
    decide +kernel
  exact ((SphereChart.edge_mem_chosen_iff isKey_exchanged _ (_, _)).trans (key t s)).trans
    (SphereChart.edge_mem_chosen_iff isKey_exchanged _ (t, s)).symm

end SpineCalculus.MoveModels

end
