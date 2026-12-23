/-
Bent composites out of the empty manifold as gluings.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BentGluing
import Canon.Lemmas.Bordism.Cylinder

/-!
# Bent composites out of the empty manifold

A bordism out of the empty manifold is the gluing of the empty cylinder and of itself.  So the
bent composite of such a bordism, of a cylinder and of a bordism after them is the gluing of the
bent first bordism and of the two others, whose union is the same for every first bordism.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.isGluing_id_of_isEmpty`: the gluing with the empty
  cylinder.
* `ShortProofs.TuraevViroExtended.Pieces.exists_isGluing_bendIn_of_isEmpty`: the bent composite.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open BordismB

variable {m : ℕ} {M N L : ClosedOrientedManifold m}

/-- A bordism out of the empty manifold is glued from a cylinder over it and from itself. -/
theorem isGluing_id_of_isEmpty [IsEmpty M.carrier] (f : BordismB M N)
    (r : (cylinder M).carrier → f.carrier) : IsGluing (cylinder M) f f r id := by
  have hC : IsEmpty (cylinder M).carrier := ⟨fun w => isEmptyElim (cylinderDiffeomorph M w).2⟩
  refine IsGluing.mk continuous_of_discreteTopology continuous_id
    (fun w => isEmptyElim w) injective_id ?_ (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w => isEmptyElim w) (fun w _ => ?_) (fun w _ => ?_) (fun y => isEmptyElim y)
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  · exact eq_univ_of_forall fun w => Or.inr ⟨w, rfl⟩
  · exact (Diffeomorph.refl (𝓡∂ (m + 1)) f.carrier ∞).isLocalDiffeomorph w
  · exact Manifold.Orientation.preservesAt_id f.orientation w

/-- **The bent composite out of the empty manifold**: glued from the bent first bordism and from
the union of the cylinder and of the second one, where both parts sit as in the composite. -/
theorem exists_isGluing_bendIn_of_isEmpty [IsEmpty M.carrier] {f y : BordismB M N}
    {g : BordismB N L} {X : BordismB M L} {i₁ : f.carrier → y.carrier}
    {i₂ : (cylinder N).carrier → y.carrier} {j₁ : y.carrier → X.carrier}
    {j₂ : g.carrier → X.carrier} (h₁ : IsGluing f (cylinder N) y i₁ i₂)
    (h₂ : IsGluing y g X j₁ j₂) :
    ∃ a₂ : ((glue (cylinder N) g).sum (cylinder M).mate).carrier → X.bendIn.carrier,
      IsGluing f.bendIn ((glue (cylinder N) g).sum (cylinder M).mate) X.bendIn (j₁ ∘ i₁) a₂ ∧
      j₂ = a₂ ∘ Sum.inl ∘ glueR (cylinder N) g ∧
      j₁ ∘ i₂ = a₂ ∘ Sum.inl ∘ glueL (cylinder N) g := by
  have hz := isGluing_glueL_glueR (cylinder N) g
  have hX := h₁.assoc hz h₂
  have hA := isGluing_id_of_isEmpty f fun w => isEmptyElim (cylinderDiffeomorph M w).2
  let a₂ := Sum.elim (hz.desc (j₁ ∘ i₂) j₂)
    ((j₁ ∘ i₁) ∘ fun w : (cylinder M).mate.carrier => isEmptyElim (cylinderDiffeomorph M w).2)
  have hB : IsGluing f.bendIn ((glue (cylinder N) g).sum (cylinder M).mate) X.bendIn (j₁ ∘ i₁)
      a₂ :=
    isGluing_bendIn_whisker (f := id) hA hX
  exact ⟨a₂, hB,
    funext fun w => (hz.desc_right (IsGluing.assoc_compat h₁ h₂) w).symm,
    funext fun w => (hz.desc_left _ _ w).symm⟩

end ShortProofs.TuraevViroExtended.Pieces
