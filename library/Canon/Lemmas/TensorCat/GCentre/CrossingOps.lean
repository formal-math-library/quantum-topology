import Canon.Lemmas.TensorCat.GCentre.Crossing

/-!
# Operations on crossings

* `Grading.Crossing.unit`: the unit object is its own crossing in every degree.
* `Grading.Crossing.one`: every object is its own crossing of degree `1`, by the inverse
  half-braiding.
* `Grading.Crossing.congr`: a crossing of degree `g` as one of an equal degree.
* `Grading.Crossing.tensor`: the tensor product of two crossings of the same degree.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.Crossing

open CategoryTheory MonoidalCategory

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C}

/-- The unit constraints as an isomorphism `W ⊗ 𝟙 ≅ 𝟙 ⊗ W`. -/
def unitE (W : C) : W ⊗ 𝟙_ C ≅ 𝟙_ C ⊗ W :=
  ρ_ W ≪≫ (λ_ W).symm

/-- Two isomorphisms `W ⊗ A ≅ P ⊗ W` and `W ⊗ B ≅ Q ⊗ W`, composed. -/
@[simps!]
def tensorE {W A B P Q : C} (e : W ⊗ A ≅ P ⊗ W) (e' : W ⊗ B ≅ Q ⊗ W) :
    W ⊗ (A ⊗ B) ≅ (P ⊗ Q) ⊗ W :=
  (α_ W A B).symm ≪≫ whiskerRightIso e B ≪≫ α_ P W B ≪≫ whiskerLeftIso P e' ≪≫ (α_ P Q W).symm

/-- The unit object is its own crossing in every degree, by the unit constraints. -/
def unit (γ : Grading G C) (g : G) : Crossing γ g (𝟙_ γ.GCentre) where
  pt := 𝟙_ γ.GCentre
  e W _ := unitE W
  natural {W W'} _ _ f := by
    change f ▷ 𝟙_ C ≫ (unitE W').hom = (unitE W).hom ≫ 𝟙_ C ◁ f
    simp only [unitE, Iso.trans_hom, Iso.symm_hom]
    monoidal
  tensor_right W Y hW hY h := by
    rw [GCentre.tensorUnit_inv]
    change (ρ_ (W ⊗ Y)).hom ≫ (λ_ (W ⊗ Y)).inv = (α_ W Y (𝟙_ C)).hom ≫
      W ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ (α_ W (𝟙_ C) Y).inv ≫
        ((ρ_ W).hom ≫ (λ_ W).inv) ▷ Y ≫ (α_ (𝟙_ C) W Y).hom
    monoidal
  tensor_left X W hX hW h := by
    rw [GCentre.tensorUnit_inv]
    change (ρ_ (X ⊗ W)).hom ≫ (λ_ (X ⊗ W)).inv = (α_ X W (𝟙_ C)).hom ≫
      X ◁ ((ρ_ W).hom ≫ (λ_ W).inv) ≫ (α_ X (𝟙_ C) W).inv ≫
        ((ρ_ X).hom ≫ (λ_ X).inv) ▷ W ≫ (α_ (𝟙_ C) X W).hom
    monoidal

/-- Every object is its own crossing of degree `1`, by the inverse half-braiding. -/
def one (A : γ.GCentre) : Crossing γ 1 A where
  pt := A
  e W hW := (A.2.β W hW).symm
  natural hW hW' f := RelativeHalfBraiding.inv_naturality A.2 hW hW' f
  tensor_right W Y hW hY h := RelativeHalfBraiding.inv_tensor A.2 W Y hW hY h
  tensor_left X W hX hW h := RelativeHalfBraiding.inv_tensor A.2 X W hX hW h

/-- A crossing of degree `g` as a crossing of an equal degree. -/
def congr {g g' : G} (hg : g = g') {A : γ.GCentre} (c : Crossing γ g A) : Crossing γ g' A where
  pt := c.pt
  e W hW := c.e W (by rw [hg]; exact hW)
  natural hW hW' f := c.natural _ _ f
  tensor_right W Y hW hY h := c.tensor_right W Y _ hY _
  tensor_left X W hX hW h := c.tensor_left X W hX _ _

/-- The tensor product of crossings of two objects is a crossing of their tensor product. -/
def tensor {g : G} {A B : γ.GCentre} (c : Crossing γ g A) (c' : Crossing γ g B) :
    Crossing γ g (A ⊗ B) where
  pt := c.pt ⊗ c'.pt
  e W hW := tensorE (c.e W hW) (c'.e W hW)
  natural {W W'} hW hW' f := by
    change f ▷ (A.1 ⊗ B.1) ≫ (tensorE (c.e W' hW') (c'.e W' hW')).hom =
      (tensorE (c.e W hW) (c'.e W hW)).hom ≫ (c.pt.1 ⊗ c'.pt.1) ◁ f
    simp only [tensorE_hom]
    calc
      _ = 𝟙 _ ⊗≫ (f ▷ A.1 ≫ (c.e W' hW').hom) ▷ B.1 ⊗≫ c.pt.1 ◁ (c'.e W' hW').hom ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (c.e W hW).hom ▷ B.1 ⊗≫ c.pt.1 ◁ (f ▷ B.1 ≫ (c'.e W' hW').hom) ⊗≫ 𝟙 _ := by
        rw [c.natural hW hW' f]; monoidal
      _ = _ := by
        rw [c'.natural hW hW' f]; monoidal
  tensor_right W Y hW hY h := by
    rw [GCentre.tensor_inv]
    change (tensorE (c.e (W ⊗ Y) h) (c'.e (W ⊗ Y) h)).hom = (α_ W Y (A.1 ⊗ B.1)).hom ≫
      W ◁ ((α_ Y A.1 B.1).inv ≫ (A.2.β Y hY).inv ▷ B.1 ≫ (α_ A.1 Y B.1).hom ≫
        A.1 ◁ (B.2.β Y hY).inv ≫ (α_ A.1 B.1 Y).inv) ≫ (α_ W (A.1 ⊗ B.1) Y).inv ≫
          (tensorE (c.e W hW) (c'.e W hW)).hom ▷ Y ≫ (α_ (c.pt.1 ⊗ c'.pt.1) W Y).hom
    simp only [tensorE_hom, c.tensor_right W Y hW hY h, c'.tensor_right W Y hW hY h]
    calc
      _ = 𝟙 _ ⊗≫ W ◁ (A.2.β Y hY).inv ▷ B.1 ⊗≫
          ((c.e W hW).hom ▷ (Y ⊗ B.1) ≫ (c.pt.1 ⊗ W) ◁ (B.2.β Y hY).inv) ⊗≫
            c.pt.1 ◁ (c'.e W hW).hom ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  tensor_left X W hX hW h := by
    rw [GCentre.tensor_inv]
    change (tensorE (c.e (X ⊗ W) h) (c'.e (X ⊗ W) h)).hom = (α_ X W (A.1 ⊗ B.1)).hom ≫
      X ◁ (tensorE (c.e W hW) (c'.e W hW)).hom ≫ (α_ X (c.pt.1 ⊗ c'.pt.1) W).inv ≫
        ((α_ X c.pt.1 c'.pt.1).inv ≫ (c.pt.2.β X hX).inv ▷ c'.pt.1 ≫ (α_ c.pt.1 X c'.pt.1).hom ≫
          c.pt.1 ◁ (c'.pt.2.β X hX).inv ≫ (α_ c.pt.1 c'.pt.1 X).inv) ▷ W ≫
            (α_ (c.pt.1 ⊗ c'.pt.1) X W).hom
    simp only [tensorE_hom, c.tensor_left X W hX hW h, c'.tensor_left X W hX hW h]
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (c.e W hW).hom ▷ B.1 ⊗≫
          ((c.pt.2.β X hX).inv ▷ (W ⊗ B.1) ≫ (c.pt.1 ⊗ X) ◁ (c'.e W hW).hom) ⊗≫
            c.pt.1 ◁ (c'.pt.2.β X hX).inv ▷ W ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- A tensor product of morphisms over morphisms lies over their tensor product. -/
theorem IsOver.tensor {g : G} {A A' B B' : γ.GCentre} {c : Crossing γ g A} {d : Crossing γ g A'}
    {c' : Crossing γ g B} {d' : Crossing γ g B'} {f : A ⟶ A'} {f' : B ⟶ B'} {h : c.pt ⟶ d.pt}
    {h' : c'.pt ⟶ d'.pt} (H : c.IsOver d f h) (H' : c'.IsOver d' f' h') :
    (c.tensor c').IsOver (d.tensor d') (f ⊗ₘ f') (h ⊗ₘ h') := fun W hW => by
  change (tensorE (c.e W hW) (c'.e W hW)).hom ≫ (h.f ⊗ₘ h'.f) ▷ W =
    W ◁ (f.f ⊗ₘ f'.f) ≫ (tensorE (d.e W hW) (d'.e W hW)).hom
  simp only [tensorE_hom]
  rw [MonoidalCategory.tensorHom_def f.f, MonoidalCategory.tensorHom_def' h.f]
  calc
    _ = 𝟙 _ ⊗≫ (c.e W hW).hom ▷ B.1 ⊗≫ c.pt.1 ◁ ((c'.e W hW).hom ≫ h'.f ▷ W) ⊗≫
        h.f ▷ d'.pt.1 ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((c.e W hW).hom ▷ B.1 ≫ (c.pt.1 ⊗ W) ◁ f'.f) ⊗≫
        (c.pt.1 ◁ (d'.e W hW).hom ≫ h.f ▷ (d'.pt.1 ⊗ W)) ⊗≫ 𝟙 _ := by rw [H' W hW]; monoidal
    _ = 𝟙 _ ⊗≫ (W ⊗ A.1) ◁ f'.f ⊗≫ ((c.e W hW).hom ≫ h.f ▷ W) ▷ B'.1 ⊗≫
        d.pt.1 ◁ (d'.e W hW).hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange h.f]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (A.1 ◁ f'.f ≫ f.f ▷ B'.1) ⊗≫ (d.e W hW).hom ▷ B'.1 ⊗≫
        d.pt.1 ◁ (d'.e W hW).hom ⊗≫ 𝟙 _ := by rw [H W hW]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The associator lies over the associator. -/
theorem isOver_associator {g : G} {A B E : γ.GCentre} (c : Crossing γ g A) (c' : Crossing γ g B)
    (c'' : Crossing γ g E) :
    ((c.tensor c').tensor c'').IsOver (c.tensor (c'.tensor c'')) (α_ A B E).hom
      (α_ c.pt c'.pt c''.pt).hom := fun W hW => by
  change (tensorE (tensorE (c.e W hW) (c'.e W hW)) (c''.e W hW)).hom ≫
      (α_ c.pt.1 c'.pt.1 c''.pt.1).hom ▷ W =
    W ◁ (α_ A.1 B.1 E.1).hom ≫ (tensorE (c.e W hW) (tensorE (c'.e W hW) (c''.e W hW))).hom
  simp only [tensorE_hom]
  monoidal

/-- The left unitor lies over the left unitor. -/
theorem isOver_leftUnitor {g : G} {A : γ.GCentre} (c : Crossing γ g A) :
    ((unit γ g).tensor c).IsOver c (λ_ A).hom (λ_ c.pt).hom := fun W hW => by
  change (tensorE (unitE W) (c.e W hW)).hom ≫ (λ_ c.pt.1).hom ▷ W =
    W ◁ (λ_ A.1).hom ≫ (c.e W hW).hom
  simp only [tensorE_hom, unitE, Iso.trans_hom, Iso.symm_hom]
  monoidal

/-- The right unitor lies over the right unitor. -/
theorem isOver_rightUnitor {g : G} {A : γ.GCentre} (c : Crossing γ g A) :
    (c.tensor (unit γ g)).IsOver c (ρ_ A).hom (ρ_ c.pt).hom := fun W hW => by
  change (tensorE (c.e W hW) (unitE W)).hom ≫ (ρ_ c.pt.1).hom ▷ W =
    W ◁ (ρ_ A.1).hom ≫ (c.e W hW).hom
  simp only [tensorE_hom, unitE, Iso.trans_hom, Iso.symm_hom]
  monoidal

/-- An equality of degrees lies over the identity. -/
theorem isOver_congr {g g' : G} (hg : g = g') {A : γ.GCentre} (c : ∀ g, Crossing γ g A) :
    (congr hg (c g)).IsOver (c g') (𝟙 A) (eqToHom (congrArg (fun m => (c m).pt) hg)) := by
  subst hg
  exact fun W hW => by simp [congr]

end TensorCat.Grading.Crossing
