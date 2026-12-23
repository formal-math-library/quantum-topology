/-
The cobordism glued from two along their common surface.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.CompositeLinks

/-!
# Composition of combinatorial cobordisms

## Main definitions

* `TuraevViro.CombinatorialCobordism.trans`: two cobordisms glued along their common surface.
-/

open Function

namespace TuraevViro.CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ : Type} [Finite D₁] [Finite D₂] [Finite D₃]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₃ : CombinatorialMapB D₃ V₃ E₃ F₃} (W : CombinatorialCobordism N₁ N₂)
  (W' : CombinatorialCobordism N₂ N₃)

/-- The free sides of the composite: those of the first surface in the first manifold and those of
the third in the second. -/
theorem bijective_side : Bijective (Sum.elim
    (fun d => ⟨CellGluing.Seam.inl _ _ (W.side (.inl d)).1, fun h => by
      obtain h | ⟨e, he⟩ := (W.seam W').isInterior_inl.1 h
      · exact (W.side (.inl d)).2 h
      · exact Sum.inr_ne_inl (W.side.injective (Subtype.ext he))⟩)
    (fun d => ⟨CellGluing.Seam.inr _ _ (W'.side (.inr d)).1, fun h => by
      obtain h | ⟨e, he⟩ := (W.seam W').isInterior_inr.1 h
      · exact (W'.side (.inr d)).2 h
      · exact Sum.inl_ne_inr (W'.side.injective (Subtype.ext he))⟩) :
    D₁ ⊕ D₃ → {d : Σ p, (W.seam W').cells.Dart p // ¬ (W.seam W').cells.IsInterior d}) := by
  constructor
  · rintro (d | d) (e | e) h
    · exact congrArg _ (Sum.inl_injective (W.side.injective (Subtype.ext
        (CellGluing.Seam.inl_injective (congrArg Subtype.val h)))))
    · exact absurd (congrArg Subtype.val h) CellGluing.Seam.inl_ne_inr
    · exact absurd (congrArg Subtype.val h) CellGluing.Seam.inr_ne_inl
    · exact congrArg _ (Sum.inr_injective (W'.side.injective (Subtype.ext
        (CellGluing.Seam.inr_injective (congrArg Subtype.val h)))))
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := CellGluing.Seam.exists_dart x
    · rw [(W.seam W').isInterior_inl, not_or] at hx
      obtain ⟨d | d, hd⟩ := W.side.surjective ⟨a, hx.1⟩
      · exact ⟨.inl d, Subtype.ext (congrArg (CellGluing.Seam.inl _ _) (congrArg Subtype.val hd))⟩
      · exact absurd ⟨d, congrArg Subtype.val hd⟩ hx.2
    · rw [(W.seam W').isInterior_inr, not_or] at hx
      obtain ⟨d | d, hd⟩ := W'.side.surjective ⟨a, hx.1⟩
      · refine absurd ⟨N₂.flip d, ?_⟩ hx.2
        exact (congrArg (fun e => (W'.side (.inl e)).1) (N₂.flip_flip d)).trans
          (congrArg Subtype.val hd)
      · exact ⟨.inr d, Subtype.ext (congrArg (CellGluing.Seam.inr _ _) (congrArg Subtype.val hd))⟩

/-- The composite of two cobordisms, glued along their common surface. -/
noncomputable def trans : CombinatorialCobordism N₁ N₃ where
  manifold := CellGluing.Seam.manifold (W.isManifold_seam W')
  side := Equiv.ofBijective _ (W.bijective_side W')
  step_inl d := congrArg (CellGluing.Seam.inl _ _) (W.step_inl d)
  step_inr d := congrArg (CellGluing.Seam.inr _ _) (W'.step_inr d)
  flip_class x := x.rec (fun d => (W.seam W').eqvGen_inl (W.flip_class (.inl d)))
    fun d => (W.seam W').eqvGen_inr (W'.flip_class (.inr d))

end TuraevViro.CombinatorialCobordism
