import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SquareNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.UnitCubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation

/-!
# 2-morphisms of a presented bicategory lying over 2-morphisms of a model

Let `I` be a model of `P` in `M`. Squares connect values of sentences of `P` with 1-morphisms of
`M` along fixed 1-morphisms at their ends. A 2-morphism between sentences lies over a 2-morphism of
`M` when its value commutes with the squares. This is closed under composition, whiskering and
tensor products, and each structure 2-morphism of `P.Free` lies over that of `M`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}
  {x y z x₁ y₁ z₁ x₂ y₂ x₃ y₃ : P.Free} {x' y' z' x₁' y₁' z₁' x₂' y₂' x₃' y₃' : M}

/-! ### Squares over sentences -/

section Squares

variable {E : I.evalObj x.word ⟶ x'} {E' : I.evalObj y.word ⟶ y'} {E'' : I.evalObj z.word ⟶ z'}
  {F : I.evalObj x₂.word ⟶ x₂'} {F' : I.evalObj y₂.word ⟶ y₂'}

/-- The tensor product of 1-morphisms out of values of words, out of the value of their product. -/
def tensorBase (E : I.evalObj x.word ⟶ x') (F : I.evalObj x₂.word ⟶ x₂') :
    I.evalObj (tensorObj x x₂).word ⟶ tensorObj x' x₂' :=
  tensorHom E F

variable (I) in
/-- The identity out of the value of the empty word. -/
def unitBase : I.evalObj (unit : P.Free).word ⟶ unit :=
  𝟙 (unit : M)

/-- The identity square over an identity sentence. -/
def idOver (E : I.evalObj x.word ⟶ x') : BicatSquare (I.evalHom (𝟙 x)) (𝟙 x') E E :=
  BicatSquare.id E

/-- The pasting of squares over a composite sentence. -/
def pasteOver {f : x ⟶ y} {f' : x' ⟶ y'} {g : y ⟶ z} {g' : y' ⟶ z'}
    (s : BicatSquare (I.evalHom f) f' E E') (t : BicatSquare (I.evalHom g) g' E' E'') :
    BicatSquare (I.evalHom (f ≫ g)) (f' ≫ g') E E'' :=
  BicatSquare.paste s t

/-- The tensor product of squares over a tensor product of sentences. -/
def tensorOver {f : x ⟶ y} {f' : x' ⟶ y'} {g : x₂ ⟶ y₂} {g' : x₂' ⟶ y₂'}
    (s : BicatSquare (I.evalHom f) f' E E') (t : BicatSquare (I.evalHom g) g' F F') :
    BicatSquare (I.evalHom (tensorHom f g)) (tensorHom f' g') (tensorBase E F)
      (tensorBase E' F') :=
  BicatSquare.tensor s t

variable (A : I.evalObj x.word ⟶ x') (B : I.evalObj y.word ⟶ y') (C : I.evalObj z.word ⟶ z')

/-- The square over an associator. -/
def associatorOver :
    BicatSquare (I.evalHom (associator x y z).hom) (associator x' y' z').hom
      (tensorBase (tensorBase A B) C) (tensorBase A (tensorBase B C)) :=
  associatorNat A B C

/-- The square over the inverse of an associator. -/
def associatorInvOver :
    BicatSquare (I.evalHom (associator x y z).inv) (associator x' y' z').inv
      (tensorBase A (tensorBase B C)) (tensorBase (tensorBase A B) C) :=
  associatorInvNat A B C

/-- The square over a left unitor. -/
def leftUnitorOver :
    BicatSquare (I.evalHom (leftUnitor x).hom) (leftUnitor x').hom
      (tensorBase (unitBase I) A) A :=
  leftUnitorNat A

/-- The square over a right unitor. -/
def rightUnitorOver :
    BicatSquare (I.evalHom (rightUnitor x).hom) (rightUnitor x').hom A
      (tensorBase A (unitBase I)) :=
  rightUnitorNat A

/-- The square over a braiding. -/
def braidingOver :
    BicatSquare (I.evalHom (braiding x y)) (braiding x' y') (tensorBase A B) (tensorBase B A) :=
  braidingNat A B

end Squares

/-- The value of an invertible 2-morphism. -/
abbrev evalCellIso (I : P.Model M) {f g : x ⟶ y} (p : f ≅ g) :
    I.evalHom f ≅ I.evalHom g :=
  (evalPseudofunctor I).map₂Iso p

/-- A 2-morphism of `P.Free` lies over one of `M` along two squares when its value commutes with
them. -/
def LiesOver {E : I.evalObj x.word ⟶ x'} {E' : I.evalObj y.word ⟶ y'} {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (s : BicatSquare (I.evalHom f) f' E E')
    (t : BicatSquare (I.evalHom g) g' E E') (p : f ⟶ g) (q : f' ⟶ g') : Prop :=
  E ◁ q ≫ t.hom = s.hom ≫ evalCell I p ▷ E'

namespace LiesOver

variable {E : I.evalObj x.word ⟶ x'} {E' : I.evalObj y.word ⟶ y'} {E'' : I.evalObj z.word ⟶ z'}
  {f g h : x ⟶ y} {f' g' h' : x' ⟶ y'} {s : BicatSquare (I.evalHom f) f' E E'}
  {t : BicatSquare (I.evalHom g) g' E E'} {r : BicatSquare (I.evalHom h) h' E E'}

/-- An identity lies over an identity. -/
theorem id (s : BicatSquare (I.evalHom f) f' E E') : LiesOver s s (𝟙 f) (𝟙 f') := by
  change E ◁ 𝟙 f' ≫ s.hom = s.hom ≫ 𝟙 (I.evalHom f) ▷ E'
  simp

/-- Composites lie over composites. -/
theorem comp {p : f ⟶ g} {q : f' ⟶ g'} {p₁ : g ⟶ h} {q₁ : g' ⟶ h'} (h₀ : LiesOver s t p q)
    (h₁ : LiesOver t r p₁ q₁) : LiesOver s r (p ≫ p₁) (q ≫ q₁) := by
  induction p using Quotient.inductionOn with | _ p => ?_
  induction p₁ using Quotient.inductionOn with | _ p₁ => ?_
  simp only [LiesOver] at h₀ h₁ ⊢
  change _ = s.hom ≫ (evalCell I (cellMk p) ≫ evalCell I (cellMk p₁)) ▷ E'
  rw [whiskerLeft_comp, Category.assoc, h₁, reassoc_of% h₀, comp_whiskerRight]

/-- Inverses lie over inverses. -/
theorem inv {p : f ≅ g} {q : f' ≅ g'} (h₀ : LiesOver s t p.hom q.hom) :
    LiesOver t s p.inv q.inv :=
  BicatSquare.IsCompatible.symm (p := evalCellIso I p) (q := q) h₀

/-- A square is natural along a 2-morphism and the one under it. -/
theorem isNatural {p : f ⟶ g} {q : f' ⟶ g'} (h₀ : LiesOver s t p q) :
    BicatSquare.IsNatural (u := E) (v := E') (f := I.evalHom f) (g := f') s.symm t.symm
      (evalCell I p) q :=
  BicatSquare.isNatural_symm_iff.2 h₀

/-- Naturality of transposed squares is lying over. -/
theorem of_isNatural {p : f ⟶ g} {q : f' ⟶ g'}
    (h₀ : BicatSquare.IsNatural (u := E) (v := E') (f := I.evalHom f) (g := f') s.symm t.symm
      (evalCell I p) q) : LiesOver s t p q :=
  BicatSquare.isNatural_symm_iff.1 h₀

/-- Whiskering on the left lies over whiskering. -/
theorem whiskerLeft {E₀ : I.evalObj x₁.word ⟶ x₁'} {k : x₁ ⟶ x} {k' : x₁' ⟶ x'}
    (e : BicatSquare (I.evalHom k) k' E₀ E) {p : f ⟶ g} {q : f' ⟶ g'} (h₀ : LiesOver s t p q) :
    LiesOver (pasteOver e s) (pasteOver e t) (k ◁ p) (k' ◁ q) := by
  induction p using Quotient.inductionOn with | _ p => ?_
  have h := (BicatSquare.isNatural_refl e.symm).comp h₀.isNatural
  simp only [id_whiskerRight, Category.id_comp] at h
  rw [← BicatSquare.paste_symm, ← BicatSquare.paste_symm] at h
  exact of_isNatural h

/-- Whiskering on the right lies over whiskering. -/
theorem whiskerRight {p : f ⟶ g} {q : f' ⟶ g'} (h₀ : LiesOver s t p q) {k : y ⟶ z}
    {k' : y' ⟶ z'} (e : BicatSquare (I.evalHom k) k' E' E'') :
    LiesOver (pasteOver s e) (pasteOver t e) (p ▷ k) (q ▷ k') := by
  induction p using Quotient.inductionOn with | _ p => ?_
  have h := h₀.isNatural.comp (BicatSquare.isNatural_refl e.symm)
  simp only [whiskerLeft_id, Category.comp_id] at h
  rw [← BicatSquare.paste_symm, ← BicatSquare.paste_symm] at h
  exact of_isNatural h

/-- Tensor products lie over tensor products. -/
theorem tensor {F : I.evalObj x₂.word ⟶ x₂'} {F' : I.evalObj y₂.word ⟶ y₂'} {f₂ g₂ : x₂ ⟶ y₂}
    {f₂' g₂' : x₂' ⟶ y₂'} {s₂ : BicatSquare (I.evalHom f₂) f₂' F F'}
    {t₂ : BicatSquare (I.evalHom g₂) g₂' F F'} {p : f ⟶ g} {q : f' ⟶ g'} {p₂ : f₂ ⟶ g₂}
    {q₂ : f₂' ⟶ g₂'} (h₀ : LiesOver s t p q) (h₂ : LiesOver s₂ t₂ p₂ q₂) :
    LiesOver (tensorOver s s₂) (tensorOver t t₂) (tensorHom₂ p p₂)
      (tensorHom₂ q q₂) := by
  induction p using Quotient.inductionOn with | _ p => ?_
  induction p₂ using Quotient.inductionOn with | _ p₂ => ?_
  have h := h₀.isNatural.tensor h₂.isNatural
  rw [← BicatSquare.tensor_symm, ← BicatSquare.tensor_symm] at h
  exact of_isNatural h

/-- Equal 2-morphisms of `M` have lying over them, along given squares, one 2-morphism when
whiskering by the last 1-morphism is injective. -/
theorem eq {E₀ : y' ⟶ I.evalObj y.word} (i : E' ≫ E₀ ≅ 𝟙 _) {p p₁ : f ⟶ g} {q q₁ : f' ⟶ g'}
    (hfaith : ∀ {p p₁ : f ⟶ g}, evalCell I p = evalCell I p₁ → p = p₁)
    (h₀ : LiesOver s t p q) (h₁ : LiesOver s t p₁ q₁) (hq : q = q₁) : p = p₁ := by
  subst hq
  simp only [LiesOver] at h₀ h₁
  refine hfaith (whiskerRight_injective_of_iso i ?_)
  rw [← cancel_epi s.hom, ← h₀, h₁]

end LiesOver

/-! ### Structure 2-morphisms -/

section Structure

variable {A : I.evalObj x.word ⟶ x'} {B : I.evalObj y.word ⟶ y'} {C : I.evalObj z.word ⟶ z'}
  {A₁ : I.evalObj x₁.word ⟶ x₁'} {B₁ : I.evalObj y₁.word ⟶ y₁'}
  {C₁ : I.evalObj z₁.word ⟶ z₁'} {f : x ⟶ x₁} {g : y ⟶ y₁} {h : z ⟶ z₁}
  {f' : x' ⟶ x₁'} {g' : y' ⟶ y₁'} {h' : z' ⟶ z₁'}
  (sf : BicatSquare (I.evalHom f) f' A A₁) (sg : BicatSquare (I.evalHom g) g' B B₁)
  (sh : BicatSquare (I.evalHom h) h' C C₁)

/-- An associator of composition lies over an associator. -/
theorem liesOver_compAssoc {D : I.evalObj x₂.word ⟶ x₂'} {D' : I.evalObj x₃.word ⟶ x₃'}
    {k : x₁ ⟶ x₂} {k' : x₁' ⟶ x₂'} {l : x₂ ⟶ x₃} {l' : x₂' ⟶ x₃'}
    (sk : BicatSquare (I.evalHom k) k' A₁ D) (sl : BicatSquare (I.evalHom l) l' D D') :
    LiesOver (pasteOver (pasteOver sf sk) sl)
      (pasteOver sf (pasteOver sk sl)) (α_ f k l).hom (α_ f' k' l').hom :=
  BicatSquare.isCompatible_paste_assoc sf sk sl

/-- A left unitor of composition lies over a left unitor. -/
theorem liesOver_idComp :
    LiesOver (pasteOver (idOver A) sf) sf (λ_ f).hom (λ_ f').hom :=
  BicatSquare.isCompatible_id_paste sf

/-- A right unitor of composition lies over a right unitor. -/
theorem liesOver_compId :
    LiesOver (pasteOver sf (idOver A₁)) sf (ρ_ f).hom (ρ_ f').hom :=
  BicatSquare.isCompatible_paste_id sf

variable (A B C)

/-- The comparison of a tensor product of identities lies over that of `M`. -/
theorem liesOver_tensorId :
    LiesOver (I := I) (tensorOver (idOver A) (idOver B))
      (idOver (tensorBase A B)) (tensorId x y).hom (tensorId x' y').hom :=
  BicatSquare.isCompatible_tensor_id A B

variable {A B C}

/-- The tensorator lies over the tensorator. -/
theorem liesOver_tensorComp {D : I.evalObj x₂.word ⟶ x₂'} {D' : I.evalObj y₂.word ⟶ y₂'}
    {k : x₁ ⟶ x₂} {k' : x₁' ⟶ x₂'} {l : y₁ ⟶ y₂} {l' : y₁' ⟶ y₂'}
    (sk : BicatSquare (I.evalHom k) k' A₁ D) (sl : BicatSquare (I.evalHom l) l' B₁ D') :
    LiesOver (pasteOver (tensorOver sf sg) (tensorOver sk sl))
      (tensorOver (pasteOver sf sk) (pasteOver sg sl))
      (tensorComp f g k l).hom (tensorComp f' g' k' l').hom :=
  (BicatSquare.isCompatible_tensor_paste sf sk sg sl).symm

/-- The associator square lies over the associator square. -/
theorem liesOver_associatorNat :
    LiesOver (I := I)
      (pasteOver (tensorOver (tensorOver sf sg) sh)
        (associatorOver A₁ B₁ C₁))
      (pasteOver (associatorOver A B C) (tensorOver sf (tensorOver sg sh)))
      (SymmetricMonoidalBicategoryData.associatorNat f g h).hom (associatorNat f' g' h').hom :=
  isCompatible_associatorNat_squares sf sg sh

/-- The left unitor square lies over the left unitor square. -/
theorem liesOver_leftUnitorNat :
    LiesOver (I := I)
      (pasteOver (tensorOver (idOver (unitBase I)) sf)
        (leftUnitorOver A₁))
      (pasteOver (leftUnitorOver A) sf)
      (SymmetricMonoidalBicategoryData.leftUnitorNat f).hom (leftUnitorNat f').hom :=
  isCompatible_leftUnitorNat_squares sf

/-- The right unitor square lies over the right unitor square. -/
theorem liesOver_rightUnitorNat :
    LiesOver (I := I) (pasteOver sf (rightUnitorOver A₁))
      (pasteOver (rightUnitorOver A)
        (tensorOver sf (idOver (unitBase I))))
      (SymmetricMonoidalBicategoryData.rightUnitorNat f).hom (rightUnitorNat f').hom :=
  isCompatible_rightUnitorNat_squares sf

/-- The braiding square lies over the braiding square. -/
theorem liesOver_braidingNat :
    LiesOver (I := I) (pasteOver (tensorOver sf sg) (braidingOver A₁ B₁))
      (pasteOver (braidingOver A B) (tensorOver sg sf))
      (SymmetricMonoidalBicategoryData.braidingNat f g).hom (braidingNat f' g').hom :=
  isCompatible_braidingNat_squares sf sg

variable (A B C) (D : I.evalObj x₂.word ⟶ x₂')

/-- The unit of an associator lies over that of `M`. -/
theorem liesOver_associator_unit :
    LiesOver (I := I) (idOver (tensorBase (tensorBase A B) C))
      (pasteOver (associatorOver A B C) (associatorInvOver A B C))
      (associator x y z).unit.hom (associator x' y' z').unit.hom :=
  isCompatible_associator_unit A B C

/-- The counit of an associator lies over that of `M`. -/
theorem liesOver_associator_counit :
    LiesOver (I := I) (pasteOver (associatorInvOver A B C) (associatorOver A B C))
      (idOver (tensorBase A (tensorBase B C))) (associator x y z).counit.hom
      (associator x' y' z').counit.hom :=
  isCompatible_associator_counit A B C

/-- The pentagonator lies over the pentagonator. -/
theorem liesOver_pentagonator :
    LiesOver (I := I)
      (pasteOver (tensorOver (associatorOver A B C) (idOver D))
        (pasteOver (associatorOver A (tensorBase B C) D)
          (tensorOver (idOver A) (associatorOver B C D))))
      (pasteOver (associatorOver (tensorBase A B) C D) (associatorOver A B (tensorBase C D)))
      (SymmetricMonoidalBicategoryData.pentagonator x y z x₂).hom
      (pentagonator x' y' z' x₂').hom :=
  SymmetricMonoidalBicategory.isModification.pentagonator_natural A B C D

/-- The middle unit 2-morphism lies over that of `M`. -/
theorem liesOver_middleUnit :
    LiesOver (I := I)
      (pasteOver (tensorOver (rightUnitorOver A) (idOver B))
        (pasteOver (associatorOver A (unitBase I) B)
          (tensorOver (idOver A) (leftUnitorOver B))))
      (idOver (tensorBase A B)) (SymmetricMonoidalBicategoryData.middleUnit x y).hom
      (middleUnit x' y').hom :=
  SymmetricMonoidalBicategory.isModification.middleUnit_natural A B

/-- The hexagonator `R` lies over that of `M`. -/
theorem liesOver_hexagonatorForward :
    LiesOver (I := I)
      (pasteOver (associatorOver A B C)
        (pasteOver (braidingOver A (tensorBase B C)) (associatorOver B C A)))
      (pasteOver (tensorOver (braidingOver A B) (idOver C))
        (pasteOver (associatorOver B A C)
          (tensorOver (idOver B) (braidingOver A C))))
      (SymmetricMonoidalBicategoryData.hexagonatorForward x y z).hom
      (hexagonatorForward x' y' z').hom :=
  SymmetricMonoidalBicategory.isModification.hexagonatorForward_natural A B C

/-- The hexagonator `S` lies over that of `M`. -/
theorem liesOver_hexagonatorReverse :
    LiesOver (I := I)
      (pasteOver (associatorInvOver A B C)
        (pasteOver (braidingOver (tensorBase A B) C) (associatorInvOver C A B)))
      (pasteOver (tensorOver (idOver A) (braidingOver B C))
        (pasteOver (associatorInvOver A C B)
          (tensorOver (braidingOver A C) (idOver B))))
      (SymmetricMonoidalBicategoryData.hexagonatorReverse x y z).hom
      (hexagonatorReverse x' y' z').hom :=
  SymmetricMonoidalBicategory.isModification.hexagonatorReverse_natural A B C

/-- The syllepsis lies over the syllepsis. -/
theorem liesOver_syllepsis :
    LiesOver (I := I) (idOver (tensorBase A B))
      (pasteOver (braidingOver A B) (braidingOver B A))
      (SymmetricMonoidalBicategoryData.syllepsis x y).hom (syllepsis x' y').hom :=
  SymmetricMonoidalBicategory.isModification.syllepsis_natural A B

end Structure

end SymmetricMonoidalPresentation.Free

end Canon
