import Canon.Lemmas.OpenClosedTFT.GeneratedData
import Canon.Published3.OpenClosed.KnowledgeableFrobenius

/-!
# The Frobenius object with the generators as structure maps

A Frobenius object is determined by its multiplication, its unit and its counit, and the map back of
a knowledgeable one by the rest.  So the interval and the circle carry exactly one knowledgeable
Frobenius object whose multiplications, units, counits and zipper are the generating surfaces:
`Published3.OpenClosed.knowledgeableFrobenius`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published3.Links.OpenClosed

section Uniqueness

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {X Y Z : D} {m : X ⊗ X ⟶ X}
  {o : 𝟙_ D ⟶ X} {d : X ⟶ X ⊗ X} {e : X ⟶ 𝟙_ D}

/-- The first zigzag of a Frobenius object. -/
theorem zigzag (ho : o ▷ X ≫ m = (λ_ X).hom) (hd : m ≫ d = d ▷ X ≫ (α_ X X X).hom ≫ X ◁ m)
    (he : d ≫ X ◁ e = (ρ_ X).inv) :
    (λ_ X).inv ≫ (o ≫ d) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (m ≫ e) ≫ (ρ_ X).hom = 𝟙 X := by
  have h := congrArg (fun f => (λ_ X).inv ≫ o ▷ X ≫ f ≫ X ◁ e ≫ (ρ_ X).hom) hd
  simp only [Category.assoc, reassoc_of% he, Iso.inv_hom_id, Category.comp_id, ho] at h
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  exact h.symm

/-- A map to a product with a Frobenius object is determined by its pairing with that object. -/
theorem eq_of_pairing (ho : o ▷ X ≫ m = (λ_ X).hom)
    (hd : m ≫ d = d ▷ X ≫ (α_ X X X).hom ≫ X ◁ m) (he : d ≫ X ◁ e = (ρ_ X).inv)
    {f g : Y ⟶ X ⊗ Z}
    (h : X ◁ f ≫ (α_ X X Z).inv ≫ (m ≫ e) ▷ Z = X ◁ g ≫ (α_ X X Z).inv ≫ (m ≫ e) ▷ Z) :
    f = g := by
  have key : ∀ f : Y ⟶ X ⊗ Z, f = (λ_ Y).inv ≫ (o ≫ d) ▷ Y ≫ (α_ X X Y).hom ≫
      X ◁ (X ◁ f ≫ (α_ X X Z).inv ≫ (m ≫ e) ▷ Z) ≫ X ◁ (λ_ Z).hom := fun f => by
    calc f = f ≫ ((λ_ X).inv ≫ (o ≫ d) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (m ≫ e) ≫ (ρ_ X).hom) ▷ Z := by
          rw [zigzag ho hd he, id_whiskerRight, Category.comp_id]
      _ = (λ_ Y).inv ≫ (𝟙_ D ◁ f ≫ (o ≫ d) ▷ (X ⊗ Z)) ≫ (α_ X X (X ⊗ Z)).hom ≫
          X ◁ ((α_ X X Z).inv ≫ (m ≫ e) ▷ Z ≫ (λ_ Z).hom) := by monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  rw [key f, key g, h]

/-- A Frobenius structure is determined by its multiplication, its unit and its counit. -/
theorem frobeniusObj_ext {X : D} {p q : FrobeniusObj X} (hmul : p.mul = q.mul)
    (hone : p.one = q.one) (hcounit : p.counit = q.counit) : p = q := by
  have hcomul : p.comul = q.comul := by
    refine eq_of_pairing p.one_mul p.mul_comul p.comul_counit ?_
    have hq : p.mul ≫ q.comul = X ◁ q.comul ≫ (α_ X X X).inv ≫ p.mul ▷ X := by
      rw [hmul]
      exact q.mul_comul'
    have hp := p.mul_comul'
    rw [comp_whiskerRight, ← reassoc_of% hp, ← reassoc_of% hq]
    exact congrArg (p.mul ≫ ·) (p.counit_comul.trans (hcounit ▸ q.counit_comul.symm))
  obtain @⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, _, _⟩ := p
  obtain @⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, _, _⟩ := q
  cases hmul
  cases hone
  cases hcounit
  cases hcomul
  rfl

end Uniqueness

section Generators

open OpenClosedWord

/-- **The object of the generators.** A knowledgeable Frobenius object on the interval and the
circle has the generators as its structure maps exactly when it is the official one. -/
theorem isGeneratedBy_iff {P : KnowledgeableFrobenius OpenClosedWord} (eA : P.A = interval)
    (eC : P.C = circle) :
    OpenClosedTQFT.IsGeneratedBy P eA eC ↔ P = Published3.OpenClosed.knowledgeableFrobenius := by
  constructor
  · intro h
    obtain @⟨A, C, p, _, q, _, i, j, k⟩ := P
    dsimp only at eA eC
    subst eA eC
    obtain ⟨hmC, hoC, hεC, hmA, hoA, hεA, hι⟩ := h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_tensorHom_id]
      at hmC hoC hεC hmA hoA hεA hι
    obtain rfl : p = Published3.OpenClosed.knowledgeableFrobenius.frobA :=
      frobeniusObj_ext hmA hoA hεA
    obtain rfl : q = Published3.OpenClosed.knowledgeableFrobenius.frobC :=
      frobeniusObj_ext hmC hoC hεC
    obtain rfl : i = zipperHom := hι
    obtain rfl : j = cozipperHom := by
      have h : circle ◁ j ≫ pantsHom ≫ capHom = circle ◁ cozipperHom ≫ pantsHom ≫ capHom :=
        k.duality.trans Published3.OpenClosed.cozipper_adjoint.symm
      have e : ∀ f : interval ⟶ circle, circle ◁ (f ≫ (ρ_ circle).inv) ≫ (α_ _ _ _).inv ≫
          (pantsHom ≫ capHom) ▷ 𝟙_ OpenClosedWord =
            (circle ◁ f ≫ pantsHom ≫ capHom) ≫ (ρ_ (𝟙_ OpenClosedWord)).inv := fun f => by
        monoidal
      refine (cancel_mono (ρ_ circle).inv).1 (eq_of_pairing Published3.OpenClosed.one_pants
        Published3.OpenClosed.pants_copants Published3.OpenClosed.copants_counit ?_)
      rw [e, e, h]
    rfl
  · rintro rfl
    exact planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl

end Generators

end Published3.Links.OpenClosed
