/-
The 2-unitors of a tricategory from companions.
-/
import Canon.Lemmas.StatementNotions.Tricategory.AssociatorCompanions
import Canon.Lemmas.StatementNotions.Tricategory.SideCells

/-!
# The 2-unitors of a tricategory from companions

Let the associator of a tricategory come from companions. The left, middle and right 2-unitors
compare composites of a component of the associator and a component of a unitor. They come from
squares of which one side is a component of the associator and the opposite side is an identity. If
these squares satisfy two equations, the 2-unitors satisfy the two unit axioms.

## Main definitions

* `StatementNotions.UnitCores`: the squares and their equations.
* `StatementNotions.UnitCores.leftIso`, `StatementNotions.UnitCores.middleIso`,
  `StatementNotions.UnitCores.rightIso`: the 2-unitors.

## Main results

* `StatementNotions.UnitCores.unitPrisms`: the two unit axioms.
-/

universe t s w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding pasteNat idNat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace StatementNotions

section Pasting

variable {B : Type u} [Bicategory.{w, v} B] {v₀ v₁ v₂ v₃ u₁ w₀ w₁ : B} {x₁ : v₀ ⟶ v₁}
  {x₂ : v₁ ⟶ v₂} {x₃ : v₂ ⟶ v₃} {y₁ : v₀ ⟶ u₁} {y₂ : u₁ ⟶ v₃} {z : w₀ ⟶ w₁} {l₀ : v₂ ⟶ w₁}
  {l₁ : v₃ ⟶ w₁} {l₃ : v₁ ⟶ w₀} {l₄ : v₀ ⟶ w₀}

/-- An equation of pastings of three squares, solved for the third. -/
theorem prism_chain (W : x₁ ≫ l₃ ≅ l₄) (Z : x₃ ≫ l₁ ≅ l₀) (S : l₃ ≫ z ≅ x₂ ≫ l₀)
    (π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (θ : l₄ ≫ z ⟶ y₁ ≫ y₂ ≫ l₁)
    (h : (pasteNat (ρ_ l₄ ≪≫ W.symm) (pasteNat S (ρ_ l₀ ≪≫ Z.symm))).hom ≫ π.hom ▷ l₁ =
      𝟙 _ ⊗≫ θ ⊗≫ 𝟙 _) :
    (x₁ ≫ x₂) ◁ Z.inv ⊗≫ π.hom ▷ l₁ = 𝟙 _ ⊗≫ x₁ ◁ S.inv ⊗≫ W.hom ▷ z ⊗≫ θ ⊗≫ 𝟙 _ := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  calc _ = 𝟙 _ ⊗≫ x₁ ◁ (S.inv ≫ S.hom) ⊗≫ (x₁ ≫ x₂) ◁ Z.inv ⊗≫ π.hom ▷ l₁ := by
        rw [S.inv_hom_id]
        bicategory
    _ = 𝟙 _ ⊗≫ x₁ ◁ S.inv ⊗≫ (W.hom ≫ W.inv) ▷ z ⊗≫ x₁ ◁ S.hom ⊗≫ (x₁ ≫ x₂) ◁ Z.inv ⊗≫
          π.hom ▷ l₁ := by
        rw [W.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ x₁ ◁ S.inv ⊗≫ W.hom ▷ z ⊗≫
          (((α_ l₄ (𝟙 w₀) (z ≫ 𝟙 w₁)).inv ≫ ((ρ_ l₄).hom ≫ W.inv) ▷ (z ≫ 𝟙 w₁) ≫
          (α_ x₁ l₃ (z ≫ 𝟙 w₁)).hom ≫
            x₁ ◁ ((α_ l₃ z (𝟙 w₁)).inv ≫ S.hom ▷ 𝟙 w₁ ≫ (α_ x₂ l₀ (𝟙 w₁)).hom ≫
              x₂ ◁ ((ρ_ l₀).hom ≫ Z.inv) ≫ (α_ x₂ x₃ l₁).inv) ≫ (α_ x₁ (x₂ ≫ x₃) l₁).inv) ≫
          π.hom ▷ l₁) := by bicategory
    _ = _ := by
        rw [h]
        bicategory

/-- The first prism, from pastings of squares. -/
theorem prism_left {l₂ l₅ : u₁ ⟶ w₁} {W : x₁ ≫ l₃ ≅ l₄} {Z : x₃ ≫ l₁ ≅ l₀} {S : l₃ ≫ z ≅ x₂ ≫ l₀}
    {T : l₄ ≫ z ≅ y₁ ≫ l₅} {E : l₅ ≅ l₂} {N : y₂ ≫ l₁ ≅ l₂} {π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂}
    (h : l₄ ◁ ((λ_ _).hom ≫ z ◁ (λ_ (𝟙 w₁)).inv) ≫
        (pasteNat T (pasteNat (ρ_ l₅ ≪≫ E ≪≫ (λ_ l₂).symm) (ρ_ l₂ ≪≫ N.symm))).hom =
      (pasteNat (ρ_ l₄ ≪≫ W.symm) (pasteNat S (ρ_ l₀ ≪≫ Z.symm))).hom ≫
        (π.hom ≫ y₁ ◁ (λ_ y₂).inv) ▷ l₁) :
    (x₁ ≫ x₂) ◁ Z.inv ⊗≫ π.hom ▷ l₁ ⊗≫ y₁ ◁ N.hom =
      𝟙 _ ⊗≫ x₁ ◁ S.inv ⊗≫ W.hom ▷ z ⊗≫ T.hom ⊗≫ y₁ ◁ E.hom ⊗≫ 𝟙 _ := by
  have h' := prism_chain W Z S π (T.hom ⊗≫ y₁ ◁ (E.hom ≫ N.inv)) (by
    rw [comp_whiskerRight, ← Category.assoc] at h
    rw [← cancel_mono ((y₁ ◁ (λ_ y₂).inv) ▷ l₁), ← h]
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory)
  calc _ = ((x₁ ≫ x₂) ◁ Z.inv ⊗≫ π.hom ▷ l₁) ⊗≫ y₁ ◁ N.hom := by bicategory
    _ = 𝟙 _ ⊗≫ x₁ ◁ S.inv ⊗≫ W.hom ▷ z ⊗≫ T.hom ⊗≫ y₁ ◁ E.hom ⊗≫ y₁ ◁ (N.inv ≫ N.hom) := by
        rw [h']
        bicategory
    _ = _ := by
        rw [N.inv_hom_id]
        bicategory

/-- The second prism, from pastings of squares. -/
theorem prism_right {l₂ l₅ : u₁ ⟶ w₀} {W : x₁ ≫ l₃ ≅ l₄} {Z : x₃ ≫ l₁ ≅ l₀} {S : l₃ ≫ z ≅ x₂ ≫ l₀}
    {N : y₁ ≫ l₂ ≅ l₄} {E : l₂ ≅ l₅} {T : l₅ ≫ z ≅ y₂ ≫ l₁} {π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂}
    (h : l₄ ◁ (𝟙 w₀ ◁ ((ρ_ z).hom ≫ (λ_ z).inv)) ≫
        (pasteNat (ρ_ l₄ ≪≫ N.symm) (pasteNat (ρ_ l₂ ≪≫ E ≪≫ (λ_ l₅).symm) T)).hom =
      (pasteNat (ρ_ l₄ ≪≫ W.symm) (pasteNat S (ρ_ l₀ ≪≫ Z.symm))).hom ≫
        (π.hom ≫ y₁ ◁ (λ_ y₂).inv) ▷ l₁) :
    (x₁ ≫ x₂) ◁ Z.inv ⊗≫ π.hom ▷ l₁ =
      𝟙 _ ⊗≫ x₁ ◁ S.inv ⊗≫ W.hom ▷ z ⊗≫ N.inv ▷ z ⊗≫ y₁ ◁ (E.hom ▷ z ≫ T.hom) ⊗≫ 𝟙 _ := by
  rw [prism_chain W Z S π (N.inv ▷ z ⊗≫ y₁ ◁ (E.hom ▷ z ≫ T.hom)) (by
    rw [comp_whiskerRight, ← Category.assoc] at h
    rw [← cancel_mono ((y₁ ◁ (λ_ y₂).inv) ▷ l₁), ← h]
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory)]
  bicategory

end Pasting

section

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c} {a b c d e : Obj}

/-- The composite of two squares of which one side is an identity. -/
theorem compNat_rightUnit {p p' q : Hom a b} {r r' s : Hom b c} {f : p ⟶ p'} {x : p ⟶ q}
    {f' : q ⟶ p'} (e : f ≅ x ≫ f') {g : r ⟶ r'} {y : r ⟶ s} {g' : s ⟶ r'} (e' : g ≅ y ≫ g') :
    (compNat comp (ρ_ f ≪≫ e) (ρ_ g ≪≫ e')).hom =
      compHom comp f g ◁ (compIdIso comp p' r').hom ≫ (ρ_ (compHom comp f g)).hom ≫
        (compHomIso comp e e').hom ≫ (compTensorator comp x f' y g').inv := by
  have h := (comp a b c).map₂_right_unitor (f ×ₘ g)
  simp only [compNat, compTensorator, compHomIso, compIdIso, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv]
  have h' : ((comp a b c).map₂Iso (Iso.prod (ρ_ f ≪≫ e) (ρ_ g ≪≫ e') :
        ((f ≫ 𝟙 p') ×ₘ (g ≫ 𝟙 r') : (p, r) ⟶ (p', r')) ≅ (x ≫ f') ×ₘ (y ≫ g'))).hom =
      (comp a b c).map₂ (ρ_ (f ×ₘ g : (p, r) ⟶ (p', r'))).hom ≫
        ((comp a b c).map₂Iso (Iso.prod e e' :
          (f ×ₘ g : (p, r) ⟶ (p', r')) ≅ (x ≫ f') ×ₘ (y ≫ g'))).hom :=
    (comp a b c).map₂_comp (ρ_ (f ×ₘ g : (p, r) ⟶ (p', r'))).hom
      (e.hom ×ₘ e'.hom : (f ×ₘ g : (p, r) ⟶ (p', r')) ⟶ (x ≫ f') ×ₘ (y ≫ g'))
  erw [h', h]
  simp

variable {K : ∀ a b, Companions.{t, s} (Hom a b)}
  [P : ∀ a b c, BifunctorCompanions (K a b) (K b c) (K a c) (comp a b c)]

/-- The composite of two squares of which one side is an identity is a square. -/
theorem isSquare_compHomIso {p p' q : Hom a b} {r r' s : Hom b c} {f : p ⟶ p'} {x : p ⟶ q}
    {f' : q ⟶ p'} {e : f ≅ x ≫ f'} {g : r ⟶ r'} {y : r ⟶ s} {g' : s ⟶ r'} {e' : g ≅ y ≫ g'}
    {mx : (K a b).Marked x} {my : (K b c).Marked y} {m : (K a b).Core f f'} {n : (K b c).Core g g'}
    (hm : (K a b).IsSquare (ρ_ f ≪≫ e) m) (hn : (K b c).IsSquare (ρ_ g ≪≫ e') n) :
    (K a c).IsSquare (ρ_ (compHom comp f g) ≪≫ compHomIso comp e e' ≪≫
      (compTensorator comp x f' y g').symm) ((P a b c).core m n) := by
  refine (AssociatorCompanions.isSquare_compNat hm hn).transport (Iso.refl _)
    (compIdIso comp p' r') ?_
  rw [compNat_rightUnit]
  simp

/-- Squares for the 2-unitors, with the equations that the unit axioms need. -/
structure UnitCores (M : AssociatorCompanions K comp)
    {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
    (leftUnitor : ∀ a b, Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b)))
    (rightUnitor : ∀ a b,
      Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))) where
  /-- The square of the left 2-unitor. -/
  left {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).Core (compHom comp (lApp leftUnitor A) (𝟙 B)) (lApp leftUnitor (compObj comp A B))
  isOver_left {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).IsOver ((M.assoc a a b c).app ((idObj id a, A), B)) ((K a c).refl _) (left A B)
  /-- The square of the middle 2-unitor. -/
  middle {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).Core (compHom comp (rApp rightUnitor A) (𝟙 B)) (compHom comp (𝟙 A) (lApp leftUnitor B))
  isOver_middle {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).IsOver ((M.assoc a b b c).app ((A, idObj id b), B)) ((K a c).refl _) (middle A B)
  /-- The square of the right 2-unitor. -/
  right {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).Core (rApp rightUnitor (compObj comp A B)) (compHom comp (𝟙 A) (rApp rightUnitor B))
  isOver_right {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).IsOver ((M.assoc a b c c).app ((A, B), idObj id c)) ((K a c).refl _) (right A B)
  /-- The square of the comparison of a composite of identities with an identity. -/
  unit {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).Core (compHom comp (𝟙 A) (𝟙 B)) (𝟙 (compObj comp A B))
  isTwoCell_unit {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).IsTwoCell (compIdIso comp A B) (unit A B)
  /-- The square of its inverse. -/
  unitInv {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).Core (𝟙 (compObj comp A B)) (compHom comp (𝟙 A) (𝟙 B))
  isTwoCell_unitInv {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    (K a c).IsTwoCell (compIdIso comp A B).symm (unitInv A B)
  left_prism {a b c d : Obj} (A : Hom a b) (B : Hom b c) (D : Hom c d) :
    (K a d).transCore ((P a c d).core (middle A B) ((K c d).idCore (𝟙 D)))
        ((K a d).transCore ((M.assoc a b c d).core ((𝟙 A ×ₘ lApp leftUnitor B) ×ₘ 𝟙 D))
          ((P a b d).core ((K a b).idCore (𝟙 A)) (left B D))) =
      (K a d).transCore ((M.assoc a b c d).core ((rApp rightUnitor A ×ₘ 𝟙 B) ×ₘ 𝟙 D))
        ((K a d).transCore ((P a b d).core ((K a b).idCore (rApp rightUnitor A)) (unit B D))
          (middle A (compObj comp B D)))
  right_prism {a b c d : Obj} (A : Hom a b) (B : Hom b c) (D : Hom c d) :
    (K a d).transCore ((P a c d).core (right A B) ((K c d).idCore (𝟙 D)))
        ((K a d).transCore ((M.assoc a b c d).core ((𝟙 A ×ₘ rApp rightUnitor B) ×ₘ 𝟙 D))
          ((P a b d).core ((K a b).idCore (𝟙 A)) (middle B D))) =
      (K a d).transCore (middle (compObj comp A B) D)
        ((K a d).transCore ((P a c d).core (unitInv A B) ((K c d).idCore (lApp leftUnitor D)))
          ((M.assoc a b c d).core ((𝟙 A ×ₘ 𝟙 B) ×ₘ lApp leftUnitor D)))

namespace UnitCores

variable {M : AssociatorCompanions K comp}
    {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
    {leftUnitor : ∀ a b, Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
    {rightUnitor : ∀ a b,
      Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
    (N : UnitCores M leftUnitor rightUnitor)

/-- The left 2-unitor. -/
def leftIso (A : Hom a b) (B : Hom b c) :
    assocApp M.associator (idObj id a) A B ≫ lApp leftUnitor (compObj comp A B) ≅
      compHom comp (lApp leftUnitor A) (𝟙 B) :=
  ((K a c).sideIso (N.isOver_left A B)).symm

/-- The middle 2-unitor. -/
def middleIso (A : Hom a b) (B : Hom b c) :
    assocApp M.associator A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp leftUnitor B) ≅
      compHom comp (rApp rightUnitor A) (𝟙 B) :=
  ((K a c).sideIso (N.isOver_middle A B)).symm

/-- The right 2-unitor. -/
def rightIso (A : Hom a b) (B : Hom b c) :
    assocApp M.associator A B (idObj id c) ≫ compHom comp (𝟙 A) (rApp rightUnitor B) ≅
      rApp rightUnitor (compObj comp A B) :=
  ((K a c).sideIso (N.isOver_right A B)).symm

/-- The left 2-unitor is the 2-morphism of its square. -/
theorem isSquare_leftIso (A : Hom a b) (B : Hom b c) :
    (K a c).IsSquare (ρ_ _ ≪≫ (N.leftIso A B).symm) (N.left A B) :=
  Companions.isSquare_sideIso (N.isOver_left A B)

/-- The middle 2-unitor is the 2-morphism of its square. -/
theorem isSquare_middleIso (A : Hom a b) (B : Hom b c) :
    (K a c).IsSquare (ρ_ _ ≪≫ (N.middleIso A B).symm) (N.middle A B) :=
  Companions.isSquare_sideIso (N.isOver_middle A B)

/-- The right 2-unitor is the 2-morphism of its square. -/
theorem isSquare_rightIso (A : Hom a b) (B : Hom b c) :
    (K a c).IsSquare (ρ_ _ ≪≫ (N.rightIso A B).symm) (N.right A B) :=
  Companions.isSquare_sideIso (N.isOver_right A B)

/-- The two unit axioms. -/
theorem unitPrisms : UnitPrisms (comp := comp) M.pentagonIso N.middleIso N.leftIso N.rightIso := by
  constructor
  · intro a b c d A B D
    refine prism_left ?_
    have s₁ := isSquare_compHomIso (comp := comp) (N.isSquare_middleIso A B)
      ((K c d).isSquare_idNat (𝟙 D))
    have s₂ := M.isSquare_assocNat (𝟙 A) (lApp leftUnitor B) (𝟙 D)
    have s₃ := isSquare_compHomIso (comp := comp) ((K a b).isSquare_idNat (𝟙 A))
      (N.isSquare_leftIso B D)
    have t₁ := M.isSquare_assocNat (rApp rightUnitor A) (𝟙 B) (𝟙 D)
    have t₂ := BifunctorCompanions.isTwoCell (T := comp a b d)
      (Companions.isTwoCell_refl (K := K a b) (rApp rightUnitor A)) (N.isTwoCell_unit B D)
    have t₃ := N.isSquare_middleIso A (compObj comp B D)
    have h := (s₁.paste (s₂.paste s₃)).congr (N.left_prism A B D)
    have h' := h.modification (t₁.paste (Companions.IsSquare.paste t₂ t₃))
      ((M.pentagonIso A (idObj id b) B D).hom ≫ _ ◁ (λ_ _).inv) ((λ_ _).hom ≫ _ ◁ (λ_ (𝟙 _)).inv)
    exact h'
  · intro a b c d A B D
    refine prism_right ?_
    have s₁ := isSquare_compHomIso (comp := comp) (N.isSquare_rightIso A B)
      ((K c d).isSquare_idNat (𝟙 D))
    have s₂ := M.isSquare_assocNat (𝟙 A) (rApp rightUnitor B) (𝟙 D)
    have s₃ := isSquare_compHomIso (comp := comp) ((K a b).isSquare_idNat (𝟙 A))
      (N.isSquare_middleIso B D)
    have t₁ := N.isSquare_middleIso (compObj comp A B) D
    have t₂ := BifunctorCompanions.isTwoCell (T := comp a c d) (N.isTwoCell_unitInv A B)
      (Companions.isTwoCell_refl (K := K c d) (lApp leftUnitor D))
    have t₃ := M.isSquare_assocNat (𝟙 A) (𝟙 B) (lApp leftUnitor D)
    have h := (s₁.paste (s₂.paste s₃)).congr (N.right_prism A B D)
    exact h.modification (t₁.paste (Companions.IsSquare.paste t₂ t₃))
      ((M.pentagonIso A B (idObj id c) D).hom ≫ _ ◁ (λ_ _).inv) (𝟙 _ ◁ ((ρ_ _).hom ≫ (λ_ _).inv))

end UnitCores

end

end StatementNotions
