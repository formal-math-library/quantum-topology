/-
The sides of the discs of a band on a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeReduced

/-!
# The discs of a band on a tube

The discs of a band on the tube between two parts are the discs of the parts other than the two at
the ends of the tube, with the same sides.

## Main results

* `IsBandIn.disc_tube`, `IsBandIn.exists_disc_tube`: the discs.
* `IsBandIn.map_side_tube`: **their sides.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ : Orientation M₁} {o₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {f₁ : F₁} {f₂ : F₂}
  {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
  {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr f₂}}
  (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
      face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := f₁) (b := f₂)))
    (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
    (tubeColours (Sum.inl f₁) (Sum.inr f₂) (Sum.elim Y₁ Y₂)) Γ j disc)

include h

/-- A disc of the band is a coloured disc off the tube. -/
theorem IsBandIn.disc_tube (c : κ) :
    (disc c).1 ≠ Sum.inl f₁ ∧ (disc c).1 ≠ Sum.inr f₂ ∧
      Sum.elim Y₁ Y₂ (disc c).1 = some (S.colour c) := by
  classical
  have e := h.colour_eq c
  have hne : (disc c).1 ≠ Sum.inl f₁ := fun e' => by
    rw [tubeColours, if_pos e'] at e
    exact Option.some_ne_none _ e.symm
  rw [tubeColours, if_neg hne] at e
  exact ⟨hne, (disc c).2, e⟩

/-- Every coloured disc off the tube is a disc of the band. -/
theorem IsBandIn.exists_disc_tube {f : F₁ ⊕ F₂} (h₁ : f ≠ Sum.inl f₁) (h₂ : f ≠ Sum.inr f₂)
    (hY : Sum.elim Y₁ Y₂ f ≠ none) : ∃ c, (disc c).1 = f := by
  classical
  obtain ⟨c, hc⟩ := h.exists_disc ⟨f, h₂⟩ (by rwa [tubeColours, if_neg h₁])
  exact ⟨c, congrArg Subtype.val hc⟩

/-- **The sides of a disc of the band are those of the disc of the part.** -/
theorem IsBandIn.map_side_tube (c : κ) :
    (S.side c).map j = (walk (sumMap M₁ M₂) (sumBase base₁.1 base₂.1 (disc c).1)).map
      (fun x => Sum.inl ((sumMap M₁ M₂).flip x)) := by
  set N := tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
    (Sum.inl_ne_inr (a := f₁) (b := f₂))
  refine List.map_injective_iff.2 N.flip.injective ?_
  rw [List.map_map, List.map_map]
  refine (h.side_eq c).trans ?_
  refine (walk_tubeMap_of_ne _ ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
    Sum.inl_ne_inr (h.disc_tube c).1 (h.disc_tube c).2.1).trans ?_
  refine List.map_congr_left fun x _ => ?_
  show _ = Sum.inl ((sumMap M₁ M₂).flip ((sumMap M₁ M₂).flip x))
  rw [(sumMap M₁ M₂).flip_flip]

omit h in
/-- The sides of a disc of the first part among those of the sum. -/
theorem map_walk_sum_inl {Rm₁ κ₁ : Type t} {S₁ : BandShape C Rm₁ κ₁} {Γ₁ : Set E₁}
    {j₁ : Rm₁ → D₁} {disc₁ : κ₁ → F₁} (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁)
    (o : Orientation M₂) (c : κ₁) :
    (walk (sumMap M₁ M₂) (sumBase base₁.1 base₂.1 (Sum.inl (disc₁ c)))).map
        (fun x => (Sum.inl ((sumMap M₁ M₂).flip x) : (D₁ ⊕ D₂) ⊕ Bool)) =
      (S₁.side c).map fun b => Sum.inl (Sum.inl (j₁ b)) := by
  refine (congrArg (List.map _) ((sumInl o₁ o base₁.1 base₂.1).walk_map (disc₁ c)).symm).trans ?_
  rw [← h₁.side_eq c, List.map_map, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  show Sum.inl (Sum.inl (M₁.flip (M₁.flip (j₁ b)))) = _
  rw [M₁.flip_flip]

omit h in
/-- The sides of a disc of the second part among those of the sum. -/
theorem map_walk_sum_inr {Rm₂ κ₂ : Type t} {S₂ : BandShape C Rm₂ κ₂} {Γ₂ : Set E₂}
    {j₂ : Rm₂ → D₂} {disc₂ : κ₂ → F₂} (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂)
    (o : Orientation M₁) (c : κ₂) :
    (walk (sumMap M₁ M₂) (sumBase base₁.1 base₂.1 (Sum.inr (disc₂ c)))).map
        (fun x => (Sum.inl ((sumMap M₁ M₂).flip x) : (D₁ ⊕ D₂) ⊕ Bool)) =
      (S₂.side c).map fun b => Sum.inl (Sum.inr (j₂ b)) := by
  refine (congrArg (List.map _) ((sumInr o o₂ base₁.1 base₂.1).walk_map (disc₂ c)).symm).trans ?_
  rw [← h₂.side_eq c, List.map_map, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  show Sum.inl (Sum.inr (M₂.flip (M₂.flip (j₂ b)))) = _
  rw [M₂.flip_flip]

end ShortProofs.TuraevViroExtended
