import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.StringNet.VecGWord
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pivotal

/-!
# Colours of strands between loops in graded vector spaces

In the category `TensorCat.VecG k ω` of graded vector spaces of a group `G`, a strand of degree
`g` that runs from a loop of degree `s` to a loop of degree `t` has degree `s⁻¹ * g * t` after
the loops are merged with it. So the change of its colour to a simple object of another degree
is zero, and the space of vertex colours of a labelling is at most a line.

## Main results

* `StringNet.nonempty_loopColour_iso_single`: the degree of a strand with the loops added.
* `StringNet.project_loopColour_eq_zero`: the change of colours to another degree is zero.
* `StringNet.finrank_vertexColours_vecG_le_one`: the summand of a labelling is at most a line.
-/

namespace StringNet

universe u v t

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorCat.VecG
open scoped TensorProduct

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

/-- A strand of degree `g e` between loops of degrees `s` around its ends has degree
`s⁻¹ * g e * t` once the loops are merged with it. -/
theorem nonempty_loopColour_iso_single (a : V → VecG k ω) (X : E → VecG k ω) (s : V → G)
    (g : E → G) (ha : ∀ v, Nonempty (a v ≅ single k ω (s v)))
    (hX : ∀ e, Nonempty (X e ≅ single k ω (g e))) (e : E) :
    Nonempty (loopColour o a X e ≅ single k ω ((s (M.vert (posDart M o e)))⁻¹ * g e *
      s (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e))))) := by
  obtain ⟨i⟩ := nonempty_rightDual_iso (ha (M.vert (posDart M o e)))
  obtain ⟨d⟩ := nonempty_rightDual_single_iso (k := k) (ω := ω) (s (M.vert (posDart M o e)))
  obtain ⟨x⟩ := hX e
  obtain ⟨j⟩ := ha (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e)))
  obtain ⟨m⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω)
    (s (M.vert (posDart M o e)))⁻¹ (g e)
  obtain ⟨m'⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω)
    ((s (M.vert (posDart M o e)))⁻¹ * g e) (s (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e))))
  exact ⟨tensorIso (tensorIso (i ≪≫ d) x ≪≫ m) j ≪≫ m'⟩

variable [IsAlgClosed k] [Finite G] (base : F → D)

/-- The change of colours from strands with loops to a labelling is zero when, on some edge,
the degree of the label is not the degree of the strand with the loops. -/
theorem project_loopColour_eq_zero [CharZero k] (a : V → VecG k ω) (X : E → VecG k ω)
    (s : V → G) (g : E → G) (ha : ∀ v, Nonempty (a v ≅ single k ω (s v)))
    (hX : ∀ e, Nonempty (X e ≅ single k ω (g e))) (l' : E → SimpleClass (VecG k ω)) {e : E}
    (h : classDeg k ω (l' e) ≠ (s (M.vert (posDart M o e)))⁻¹ * g e *
      s (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e)))) :
    project k M o base (loopColour o a X) (fun e => (l' e).out) = 0 := by
  classical
  obtain ⟨i⟩ := nonempty_loopColour_iso_single o a X s g ha hX e
  obtain ⟨j⟩ := nonempty_out_iso_single_classDeg (l' e)
  have h0 : Module.finrank k (loopColour o a X e ⟶ (l' e).out) = 0 := by
    rw [(Linear.homCongr k i j).finrank_eq, finrank_single_hom_single, if_neg (Ne.symm h)]
  have : IsEmpty (∀ e, Fin (Module.finrank k (loopColour o a X e ⟶ (l' e).out))) :=
    isEmpty_pi.2 ⟨e, by rw [h0]; exact Fin.isEmpty'⟩
  unfold project
  exact finsum_of_isEmpty _

omit [IsAlgClosed k] [Finite G] in
/-- The product over the faces of the spaces of vertex colours of a labelling is at most a
line. -/
theorem finrank_vertexColours_vecG_le_one (l : E → SimpleClass (VecG k ω)) :
    Module.finrank k
      (⨂[k] f : F, (𝟙_ (VecG k ω) ⟶ boundaryWord M o base (fun e => (l e).out) f)) ≤ 1 := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have := fun X Y : VecG k ω => finite_hom X Y
  rw [PiTensorProduct.finrank_eq_prod]
  refine Finset.prod_le_one' fun f _ => ?_
  rw [finrank_unit_hom_boundaryWord]
  split_ifs <;> norm_num

end StringNet
