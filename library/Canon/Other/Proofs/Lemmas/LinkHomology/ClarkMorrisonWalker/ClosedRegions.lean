import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Interchange
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LocalRelations

/-!
# Surfaces without marks and seams

Such a surface is the list of the circles on each of its regions, with their degrees and dots, so
stacks of small ones can be computed.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum ComponentData

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

/-- The circle of an atom, there being no seam. -/
def flatAtom {Z : Type} [IsEmpty Z] : SurfaceAtom S T Z → S.Circle ⊕ T.Circle :=
  Sum.map id (Sum.elim id fun x => isEmptyElim x.1)

theorem flatAtom_injective {Z : Type} [IsEmpty Z] :
    Function.Injective (flatAtom (S := S) (T := T) (Z := Z)) := by
  rintro (a | a | a) (b | b | b) h <;> first
    | exact isEmptyElim a.1
    | exact isEmptyElim b.1
    | simpa [flatAtom] using h

/-- The regions of a surface without seams, on circles. -/
def flat (X : DisorientedSurface S T) [IsEmpty X.Seam] :
    Multiset (ComponentData (S.Circle ⊕ T.Circle)) :=
  X.regions.map (ComponentData.map flatAtom)

/-- Surfaces without seams and with the same regions are homeomorphic. -/
theorem isHomeomorphic_of_flat {X Y : DisorientedSurface S T} [IsEmpty X.Seam] [IsEmpty Y.Seam]
    [IsEmpty (S.Mark ⊕ T.Mark)] (h : X.flat = Y.flat) : X.IsHomeomorphic Y := by
  refine ⟨Equiv.equivOfIsEmpty _ _, fun m => isEmptyElim m,
    Multiset.map_injective (fun p q hpq => ?_) (Eq.trans ?_ h)⟩
  · exact ComponentData.ext (Finset.image_injective flatAtom_injective
      (congrArg ComponentData.boundary hpq)) (congrArg ComponentData.degree hpq :)
      (congrArg ComponentData.dots hpq :)
  · refine map_map_congr fun p => ?_
    refine (ComponentData.map_map _ _ _).trans (congrArg (fun k => ComponentData.map k p) ?_)
    funext x
    rcases x with x | x | x <;> first | exact isEmptyElim x.1 | rfl

/-- The circles of the lower surface among those of three levels. -/
def lowerFlat : S.Circle ⊕ T.Circle → S.Circle ⊕ (T.Circle ⊕ U.Circle) :=
  Sum.map id inl

/-- The circles of the upper surface among those of three levels. -/
def upperFlat : T.Circle ⊕ U.Circle → S.Circle ⊕ (T.Circle ⊕ U.Circle) :=
  inr

/-- The circles of both ends among those of three levels. -/
def outerFlat : S.Circle ⊕ U.Circle → S.Circle ⊕ (T.Circle ⊕ U.Circle) :=
  Sum.map id inr

instance isEmpty_stackedSeam (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    [IsEmpty f.Seam] [IsEmpty g.Seam] : IsEmpty (f.stack g).Seam :=
  show IsEmpty (f.StackedSeam g) from
    ⟨fun z => by induction z using Quot.ind with | _ x => exact isEmptyElim x⟩

/-- The regions of a stack of surfaces without seams are glued along the middle circles. -/
theorem flat_stack (f : DisorientedSurface S T) (g : DisorientedSurface T U) [IsEmpty f.Seam]
    [IsEmpty g.Seam] :
    (f.stack g).flat = (amalgamate (f.flat.map (ComponentData.map lowerFlat) +
      g.flat.map (ComponentData.map upperFlat))).map (ComponentData.comap outerFlat) := by
  classical
  have : IsEmpty (f.StackedSeam g) := isEmpty_stackedSeam f g
  let Φ : f.StackAtom g → S.Circle ⊕ (T.Circle ⊕ U.Circle) :=
    Sum.map id (Sum.map id (Sum.elim id fun x => isEmptyElim x.1))
  have hΦ : Function.Injective Φ := by
    rintro (a | a | a | a) (b | b | b | b) h <;> first
      | exact isEmptyElim a.1
      | exact isEmptyElim b.1
      | simpa [Φ] using h
  have hp : f.flat.map (ComponentData.map lowerFlat) + g.flat.map (ComponentData.map upperFlat) =
      (stackPieces f g).map (ComponentData.map Φ) := by
    refine Eq.trans ?_ (Multiset.map_add _ _ _).symm
    refine congrArg₂ (· + ·) ?_ ?_ <;>
    · refine (map_map_congr fun p => ?_).trans (map_map_congr fun p => rfl).symm
      refine map_map_eq ?_
      rintro (x | x | x) <;> first | exact isEmptyElim x.1 | rfl
  rw [hp, amalgamate_map hΦ]
  refine (map_map_congr fun Q => ?_).trans (map_map_congr fun Q => rfl).symm
  refine map_comap_of_pullback (h := Φ) _ ?_ ?_ Q
  · rintro (x | x | x) <;> first | exact isEmptyElim x.1 | rfl
  · rintro (c | c | c | c) (b | b) hc <;> first
      | exact isEmptyElim c.1
      | (have he : c = b := by simpa [Φ, outerFlat] using hc
         subst he
         first | exact ⟨inl c, rfl, rfl⟩ | exact ⟨inr (inl c), rfl, rfl⟩)
      | simp [Φ, outerFlat] at hc

variable {P : Type} [DecidableEq P]

instance isEmpty_ofPieces_seam {Z : Type} [Fintype Z] [DecidableEq Z] [h : IsEmpty Z]
    (o : S.Mark ⊕ T.Mark → Z) (h₁ h₂) (piece : SurfaceAtom S T Z → P) (h₃) :
    IsEmpty (ofPieces o h₁ h₂ piece h₃).Seam :=
  h

/-- The regions of a surface without marks and seams made by naming the pieces. -/
theorem flat_ofPieces [IsEmpty S.Mark] [IsEmpty T.Mark] {Z : Type} [Fintype Z] [DecidableEq Z]
    [IsEmpty Z] (o : S.Mark ⊕ T.Mark → Z) (h₁ h₂) (piece : SurfaceAtom S T Z → P) (h₃)
    (q : S.Circle ⊕ T.Circle → P)
    (hq : ∀ a, piece a = q (flatAtom a)) :
    (ofPieces o h₁ h₂ piece h₃).flat = (Finset.univ.image q).val.map fun v =>
      ⟨{a | q a = v}, 4 * (2 - ((Finset.univ.filter fun a => q a = v).card : ℤ)), 0⟩ := by
  classical
  have hc : ∀ a : SurfaceAtom S T Z, boundaryCurve o a = {a} := fun a => by
    ext b
    simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hab => ?_, fun hba => hba ▸ .refl _⟩
    induction hab with
    | rel a b hab => obtain ⟨x, -, -⟩ := hab; exact isEmptyElim x.1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih'.trans ih
  have hsurj : Function.Surjective (flatAtom (S := S) (T := T) (Z := Z)) := by
    rintro (a | a)
    · exact ⟨inl a, rfl⟩
    · exact ⟨inr (inl a), rfl⟩
  have hfil : ∀ v, (Finset.univ.filter fun a => piece a = v).image flatAtom =
      Finset.univ.filter fun a => q a = v := fun v => by
    ext a
    obtain ⟨a, rfl⟩ := hsurj a
    simp [flatAtom_injective.eq_iff, hq]
  have himg : Finset.univ.image piece = Finset.univ.image q := by
    rw [show piece = q ∘ flatAtom from funext hq, ← Finset.image_image,
      Finset.image_univ_of_surjective hsurj]
  refine (Multiset.map_map _ _ _).trans ?_
  rw [himg]
  refine Multiset.map_congr rfl fun v _ => ComponentData.ext (hfil v) ?_ rfl
  have hs : IsEmpty (BoundarySide S T) := inferInstance
  rw [← hfil v, Finset.card_image_of_injective _ flatAtom_injective]
  show 4 * (2 - (((Finset.univ.filter fun a => piece a = v).image
    (boundaryCurve o)).card : ℤ)) - _ =
      4 * (2 - ((Finset.univ.filter fun a => piece a = v).card : ℤ))
  rw [funext hc,
    Finset.card_image_of_injective _ Finset.singleton_injective]
  simp [Finset.eq_empty_of_isEmpty]

end DisorientedSurface

end Canon.ClarkMorrisonWalker
