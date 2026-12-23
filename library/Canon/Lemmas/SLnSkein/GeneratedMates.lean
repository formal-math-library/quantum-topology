/-
Sliding across a dual generator by mates.
-/
import Canon.Lemmas.SLnSkein.GeneratedBraiding

/-!
# Sliding across a dual generator

Let `x` and `y` be colours of generators with braidings, with a natural cup `𝟙 ⟶ x ⊗ y` and a cap
`y ⊗ x ⟶ 𝟙` satisfying the zigzag identity. The inverse of the braiding of a word past `y` is then
the mate of its braiding past `x`. So a morphism that slides across `x` slides across `y`, and the
braiding of `x` with `y` is natural when the braiding of `x` with itself is.

## Main results

* `SLnSkein.GenBraiding.slide_right_of_cup`, `SLnSkein.GenBraiding.slide_left_of_cup`: sliding
  across `x` gives sliding across `y`.
* `SLnSkein.GenBraiding.isNatural_of_cup`: naturality of the braiding of `x` with `y`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u w

namespace SLnSkein

namespace GenBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {K : Type w} {G : GenBraiding C K}
  {x y : K}

section Right

variable {η : 𝟙_ C ⟶ G.obj x ⊗ G.obj y} {ε : G.obj y ⊗ G.obj x ⟶ 𝟙_ C}

variable (η) in
/-- A cup next to a word, the word braided past the first end, and then a morphism. -/
def cupSlide (u : Word K) {Z : C} (g : G.val u ⊗ G.obj y ⟶ Z) :
    G.val u ⊗ 𝟙_ C ⟶ G.obj x ⊗ Z :=
  G.val u ◁ η ≫ (α_ _ _ _).inv ≫ (G.braidR u x).hom ▷ G.obj y ≫ (α_ _ _ _).hom ≫ G.obj x ◁ g

variable (η ε) in
/-- The mate of the braiding of a word past the first end of a cup. -/
def cupMate (u : Word K) : G.obj y ⊗ G.val u ⟶ G.val u ⊗ G.obj y :=
  G.obj y ◁ (ρ_ (G.val u)).inv ≫ G.obj y ◁ cupSlide η u (𝟙 _) ≫ (α_ _ _ _).inv ≫
    ε ▷ (G.val u ⊗ G.obj y) ≫ (λ_ _).hom

/-- The mate followed by a morphism, as a cup slide and a cap. -/
theorem cupMate_comp (u : Word K) {Z : C} (g : G.val u ⊗ G.obj y ⟶ Z) :
    cupMate η ε u ≫ g = G.obj y ◁ (ρ_ (G.val u)).inv ≫ G.obj y ◁ cupSlide η u g ≫
      (α_ _ _ _).inv ≫ ε ▷ Z ≫ (λ_ Z).hom := by
  simp only [cupMate, cupSlide, Category.assoc, whiskerLeft_comp, whiskerLeft_id,
    Category.id_comp]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- A word braided past both ends of a natural cup. -/
theorem cupSlide_braidR (hη : G.IsNatural (u := .unit) (w := .tensor (.gen x) (.gen y)) η)
    (u : Word K) :
    cupSlide η u (G.braidR u y).hom =
      (ρ_ (G.val u)).hom ≫ (λ_ (G.val u)).inv ≫ η ▷ G.val u ≫ (α_ _ _ _).hom := by
  have h := braid_naturality_right hη u
  simp only [braid, val, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc] at h
  rw [← cancel_mono (α_ (G.obj x) (G.obj y) (G.val u)).inv]
  simpa [cupSlide] using h

/-- The mate is the inverse of the braiding past the second end. -/
theorem cupMate_braidR (hη : G.IsNatural (u := .unit) (w := .tensor (.gen x) (.gen y)) η)
    (hz : G.obj y ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ G.obj y = (ρ_ _).hom ≫ (λ_ _).inv) (u : Word K) :
    cupMate η ε u ≫ (G.braidR u y).hom = 𝟙 _ := by
  rw [cupMate_comp, cupSlide_braidR hη]
  calc _ = 𝟙 _ ⊗≫ (G.obj y ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ G.obj y) ▷ G.val u ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [hz]; monoidal

/-- The inverse of the braiding past the second end is the mate. -/
theorem braidR_inv_eq_cupMate (hη : G.IsNatural (u := .unit) (w := .tensor (.gen x) (.gen y)) η)
    (hz : G.obj y ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ G.obj y = (ρ_ _).hom ≫ (λ_ _).inv) (u : Word K) :
    (G.braidR u y).inv = cupMate η ε u := by
  rw [← cancel_mono (G.braidR u y).hom, cupMate_braidR hη hz, Iso.inv_hom_id]

/-- A morphism that slides across a generator slides across its dual, on the right. -/
theorem slide_right_of_cup (hη : G.IsNatural (u := .unit) (w := .tensor (.gen x) (.gen y)) η)
    (hz : G.obj y ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ G.obj y = (ρ_ _).hom ≫ (λ_ _).inv)
    {u w : Word K} {f : G.val u ⟶ G.val w}
    (hf : f ▷ G.obj x ≫ (G.braidR w x).hom = (G.braidR u x).hom ≫ G.obj x ◁ f) :
    f ▷ G.obj y ≫ (G.braidR w y).hom = (G.braidR u y).hom ≫ G.obj y ◁ f := by
  rw [← cancel_epi (G.braidR u y).inv, braidR_inv_eq_cupMate hη hz, cupMate_comp,
    cupMate_comp]
  congr 2
  have h1 : cupSlide η u (f ▷ G.obj y ≫ (G.braidR w y).hom) =
      f ▷ 𝟙_ C ≫ cupSlide η w (G.braidR w y).hom := by
    simp only [cupSlide, whiskerLeft_comp]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← hf,
      comp_whiskerRight_assoc]
  have h2 : cupSlide η u ((G.braidR u y).hom ≫ G.obj y ◁ f) =
      cupSlide η u (G.braidR u y).hom ≫ G.obj x ◁ G.obj y ◁ f := by
    simp [cupSlide]
  rw [h1, h2, cupSlide_braidR hη, cupSlide_braidR hη]
  simp only [Category.assoc]
  rw [rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right]

/-- If the braiding of `x` with itself is natural, so is that of `x` with its dual. -/
theorem isNatural_of_cup (hη : G.IsNatural (u := .unit) (w := .tensor (.gen x) (.gen y)) η)
    (hε : G.IsNatural (u := .tensor (.gen y) (.gen x)) (w := .unit) ε)
    (hz : G.obj y ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ G.obj y = (ρ_ _).hom ≫ (λ_ _).inv)
    (hb : G.IsNatural (u := .tensor (.gen x) (.gen x)) (w := .tensor (.gen x) (.gen x))
      (G.b x x).hom) :
    G.IsNatural (u := .tensor (.gen x) (.gen y)) (w := .tensor (.gen y) (.gen x))
      (G.b x y).hom := by
  have hslide : G.IsNatural (u := .tensor (.gen x) .unit)
      (w := .tensor (.gen x) (.tensor (.gen x) (.gen y)))
      (cupSlide η (.gen x) (𝟙 _)) :=
    (hη.whiskerLeft (.gen x)).comp
      ((IsNatural.associator_inv (.gen x) (.gen x) (.gen y)).comp
        ((hb.whiskerRight (.gen y)).comp
          ((IsNatural.associator (.gen x) (.gen x) (.gen y)).comp
            ((IsNatural.id (.tensor (.gen x) (.gen y))).whiskerLeft (.gen x)))))
  have h : G.IsNatural (u := .tensor (.gen y) (.gen x)) (w := .tensor (.gen x) (.gen y))
      (cupMate η ε (.gen x)) :=
    ((IsNatural.rightUnitor_inv (.gen x)).whiskerLeft (.gen y)).comp
      ((hslide.whiskerLeft (.gen y)).comp
        ((IsNatural.associator_inv (.gen y) (.gen x) (.tensor (.gen x) (.gen y))).comp
          ((hε.whiskerRight (.tensor (.gen x) (.gen y))).comp
            (IsNatural.leftUnitor (.tensor (.gen x) (.gen y))))))
  rw [← braidR_inv_eq_cupMate hη hz] at h
  exact IsNatural.inv (u := .tensor (.gen y) (.gen x)) (w := .tensor (.gen x) (.gen y))
    (e := (G.b x y).symm) h

end Right

section Left

variable {η : 𝟙_ C ⟶ G.obj y ⊗ G.obj x} {ε : G.obj x ⊗ G.obj y ⟶ 𝟙_ C}

variable (η) in
/-- A cup next to a word, the second end braided past the word, and then a morphism. -/
def cupSlideLeft (u : Word K) {Z : C} (g : G.obj y ⊗ G.val u ⟶ Z) :
    𝟙_ C ⊗ G.val u ⟶ Z ⊗ G.obj x :=
  η ▷ G.val u ≫ (α_ _ _ _).hom ≫ G.obj y ◁ (G.braidL x u).hom ≫ (α_ _ _ _).inv ≫ g ▷ G.obj x

variable (η ε) in
/-- The mate of the braiding of the second end of a cup past a word. -/
def cupMateLeft (u : Word K) : G.val u ⊗ G.obj y ⟶ G.obj y ⊗ G.val u :=
  (λ_ (G.val u)).inv ▷ G.obj y ≫ cupSlideLeft η u (𝟙 _) ▷ G.obj y ≫ (α_ _ _ _).hom ≫
    (G.obj y ⊗ G.val u) ◁ ε ≫ (ρ_ _).hom

/-- The left mate followed by a morphism, as a cup slide and a cap. -/
theorem cupMateLeft_comp (u : Word K) {Z : C} (g : G.obj y ⊗ G.val u ⟶ Z) :
    cupMateLeft η ε u ≫ g = (λ_ (G.val u)).inv ▷ G.obj y ≫ cupSlideLeft η u g ▷ G.obj y ≫
      (α_ _ _ _).hom ≫ Z ◁ ε ≫ (ρ_ Z).hom := by
  simp only [cupMateLeft, cupSlideLeft, Category.assoc, comp_whiskerRight, id_whiskerRight,
    Category.id_comp]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- Both ends of a natural cup braided past a word. -/
theorem cupSlideLeft_braidL (hη : G.IsNatural (u := .unit) (w := .tensor (.gen y) (.gen x)) η)
    (u : Word K) :
    cupSlideLeft η u (G.braidL y u).hom =
      (λ_ (G.val u)).hom ≫ (ρ_ (G.val u)).inv ≫ G.val u ◁ η ≫ (α_ _ _ _).inv := by
  have h := braid_naturality_left hη u
  rw [braid_unit_left, braid_tensor_left, braid_gen_left, braid_gen_left] at h
  simp only [val, Category.assoc] at h
  rw [← cancel_mono (α_ (G.val u) (G.obj y) (G.obj x)).hom]
  simpa [cupSlideLeft] using h

/-- The left mate is the inverse of the braiding of the first end past the word. -/
theorem cupMateLeft_braidL (hη : G.IsNatural (u := .unit) (w := .tensor (.gen y) (.gen x)) η)
    (hz : η ▷ G.obj y ≫ (α_ _ _ _).hom ≫ G.obj y ◁ ε = (λ_ _).hom ≫ (ρ_ _).inv) (u : Word K) :
    cupMateLeft η ε u ≫ (G.braidL y u).hom = 𝟙 _ := by
  rw [cupMateLeft_comp, cupSlideLeft_braidL hη]
  calc _ = 𝟙 _ ⊗≫ G.val u ◁ (η ▷ G.obj y ≫ (α_ _ _ _).hom ≫ G.obj y ◁ ε) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [hz]; monoidal

/-- A morphism that slides across a generator slides across its dual, on the left. -/
theorem slide_left_of_cup (hη : G.IsNatural (u := .unit) (w := .tensor (.gen y) (.gen x)) η)
    (hz : η ▷ G.obj y ≫ (α_ _ _ _).hom ≫ G.obj y ◁ ε = (λ_ _).hom ≫ (ρ_ _).inv)
    {u w : Word K} {f : G.val u ⟶ G.val w}
    (hf : G.obj x ◁ f ≫ (G.braidL x w).hom = (G.braidL x u).hom ≫ f ▷ G.obj x) :
    G.obj y ◁ f ≫ (G.braidL y w).hom = (G.braidL y u).hom ≫ f ▷ G.obj y := by
  have hinv : (G.braidL y u).inv = cupMateLeft η ε u := by
    rw [← cancel_mono (G.braidL y u).hom, cupMateLeft_braidL hη hz, Iso.inv_hom_id]
  rw [← cancel_epi (G.braidL y u).inv, hinv, cupMateLeft_comp, cupMateLeft_comp]
  congr 3
  have h1 : cupSlideLeft η u (G.obj y ◁ f ≫ (G.braidL y w).hom) =
      𝟙_ C ◁ f ≫ cupSlideLeft η w (G.braidL y w).hom := by
    simp only [cupSlideLeft, comp_whiskerRight]
    rw [whisker_exchange_assoc, associator_naturality_right_assoc,
      ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← hf,
      whiskerLeft_comp_assoc]
  have h2 : cupSlideLeft η u ((G.braidL y u).hom ≫ f ▷ G.obj y) =
      cupSlideLeft η u (G.braidL y u).hom ≫ f ▷ G.obj y ▷ G.obj x := by
    simp [cupSlideLeft]
  rw [h1, h2, cupSlideLeft_braidL hη, cupSlideLeft_braidL hη]
  simp only [Category.assoc]
  rw [leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

end Left

end GenBraiding

end SLnSkein
