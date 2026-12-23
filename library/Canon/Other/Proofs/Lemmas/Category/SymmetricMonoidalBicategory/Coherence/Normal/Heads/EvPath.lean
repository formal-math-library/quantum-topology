import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Robust

/-!
# The removal of a pair commutes with a path further to the right

The moves that interchange the removal of a pair at the head with one layer combine to one 2-cell
for a whole path, natural in 2-cells between paths.

## Main definitions

* `evHeadPathIso`: a pair removed at the head commutes with a path further to the right.

## Main results

* `evHeadPathIso_cons`: the cell of a path, one layer at a time.
* `evHeadPathIso_natural`: naturality in 2-cells between paths.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L L' L'' : List O}

variable (obj e c) in
/-- A pair removed at the head commutes with a path further to the right. -/
def evHeadPathIso (p : Layers (ElbowLayer a b) L L') :
    (((p.lift b).lift a).append (.single (.of (.ev L')))).eval obj (ElbowLayer.eval obj e c) ≅
      (Layers.cons (.of (.ev L)) p).eval obj (ElbowLayer.eval obj e c) :=
  ((p.lift b).lift a).evalAppend obj _ _ ≪≫
    whiskerRightIso
      ((p.lift b).evalLift obj _ a ≪≫ tensorIso (Iso.refl _) (p.evalLift obj _ b)) _ ≪≫
    whiskerLeftIso _ (ρ_ _) ≪≫ evHeadNat e (p.eval obj (ElbowLayer.eval obj e c))

/-- A cell in the second factor moves through the composition of tensor products. -/
theorem compTensorLeft_step (x : M) {u v w : M} {F : u ⟶ v} {Q Q' : v ⟶ w} {R : u ⟶ w}
    {P : tensorObj x v ⟶ tensorObj x w} (ι : P ≅ tensorHom (𝟙 x) Q) (η : Q ≅ Q')
    (k : F ≫ Q' ≅ R) :
    (whiskerLeftIso (tensorHom (𝟙 x) F) ι ≪≫ compTensorLeft x F Q) ≪≫
        tensorIso (Iso.refl _) (whiskerLeftIso F η ≪≫ k) =
      whiskerLeftIso (tensorHom (𝟙 x) F) (ι ≪≫ tensorIso (Iso.refl _) η) ≪≫
        tensorComp (𝟙 x) F (𝟙 x) Q' ≪≫ tensorIso (λ_ (𝟙 x)) k := by
  have hN := HomFunctor.compTensorLeft_natural_right x F η.hom
  ext
  change (tensorHom (𝟙 x) F ◁ ι.hom ≫ (compTensorLeft x F Q).hom) ≫
      tensorHom₂ (𝟙 (𝟙 x)) (F ◁ η.hom ≫ k.hom) =
    tensorHom (𝟙 x) F ◁ (ι.hom ≫ tensorHom₂ (𝟙 (𝟙 x)) η.hom) ≫
      (tensorComp (𝟙 x) F (𝟙 x) Q').hom ≫ tensorHom₂ (λ_ (𝟙 x)).hom k.hom
  have h₁ : tensorHom₂ (𝟙 (𝟙 x)) (F ◁ η.hom ≫ k.hom) =
      tensorHom₂ (𝟙 (𝟙 x)) (F ◁ η.hom) ≫ tensorHom₂ (𝟙 (𝟙 x)) k.hom := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  have h₂ : tensorHom₂ (λ_ (𝟙 x)).hom k.hom =
      tensorHom₂ (λ_ (𝟙 x)).hom (𝟙 _) ≫ tensorHom₂ (𝟙 (𝟙 x)) k.hom := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, Category.id_comp]
  rw [h₁, h₂, Category.assoc, ← reassoc_of% hN, Bicategory.whiskerLeft_comp]
  simp

/-- Two letters in front of a path, one layer at a time. -/
theorem evalLiftTwice_cons (f : Layer (ElbowLayer a b) L L')
    (p : Layers (ElbowLayer a b) L' L'') :
    ((Layers.cons f p).lift b).evalLift obj (ElbowLayer.eval obj e c) a ≪≫
        tensorIso (Iso.refl _) ((Layers.cons f p).evalLift obj (ElbowLayer.eval obj e c) b) =
      whiskerLeftIso ((Layer.cons a (Layer.cons b f)).eval obj (ElbowLayer.eval obj e c))
          ((p.lift b).evalLift obj (ElbowLayer.eval obj e c) a ≪≫
            tensorIso (Iso.refl _) (p.evalLift obj (ElbowLayer.eval obj e c) b)) ≪≫
        tensorComp (𝟙 (obj a)) _ (𝟙 (obj a)) _ ≪≫
          tensorIso (λ_ (𝟙 (obj a))) (compTensorLeft (obj b) _ _) :=
  compTensorLeft_step (obj a) _ _ _

/-- The conjugate of a composite interchange, regrouped. -/
theorem evPath_conj {B : Type u} [Bicategory.{w, v} B] {x y z t s r : B} {A : x ⟶ y}
    {Q T : y ⟶ z} {T' : x ⟶ z} {Ev : z ⟶ t} {Z : y ⟶ t} {F : s ⟶ r} {E₁ : x ⟶ s} {E₂ : y ⟶ r}
    {P : r ⟶ t} (app : Z ≅ Q ≫ Ev ≫ 𝟙 t) (ι : Q ≅ T) (k : A ≫ T ≅ T') (n : T ≫ Ev ≅ E₂ ≫ P)
    (n' : A ≫ E₂ ≅ E₁ ≫ F) :
    (whiskerLeftIso A app ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso (whiskerLeftIso A ι ≪≫ k) _ ≪≫
        whiskerLeftIso T' (ρ_ Ev) ≪≫ whiskerRightIso k.symm Ev ≪≫
          (α_ _ _ _ ≪≫ whiskerLeftIso A n ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso n' P ≪≫
            α_ _ _ _) ≪≫ whiskerLeftIso E₁ (Iso.refl _) =
      whiskerLeftIso A (app ≪≫ whiskerRightIso ι _ ≪≫ whiskerLeftIso T (ρ_ Ev) ≪≫ n) ≪≫
        ((whiskerLeftIso A (whiskerLeftIso E₂ (λ_ P).symm ≪≫ (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm) ≪≫
          whiskerRightIso (whiskerLeftIso A (ρ_ E₂) ≪≫ n' ≪≫ whiskerLeftIso E₁ (ρ_ F).symm) P ≪≫
          (whiskerLeftIso E₁ (whiskerLeftIso F (λ_ P).symm ≪≫ (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm).symm) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ app.hom ⊗≫ A ◁ ι.hom ▷ Ev ⊗≫ (k.hom ≫ k.inv) ▷ Ev ⊗≫ A ◁ n.hom ⊗≫
          n'.hom ▷ P ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The cell of a path begins with the move of its first layer. -/
theorem evHeadPathIso_cons (d : ElbowIsos obj a b e c) (f : Layer (ElbowLayer a b) L L')
    (p : Layers (ElbowLayer a b) L' L'') :
    evHeadPathIso obj e c (.cons f p) =
      whiskerLeftIso ((Layer.cons a (Layer.cons b f)).eval obj (ElbowLayer.eval obj e c))
          (evHeadPathIso obj e c p) ≪≫
        ((ElbowMove.natEv f).append p).eval d := by
  simp only [evHeadPathIso]
  rw [evalLiftTwice_cons]
  simp only [ElbowMove.eval, Layers.evalAppend, evHeadNat_comp, BicatSquare.changeSides,
    BicatSquare.comp]
  exact evPath_conj _ _ _ _ _

/-- The cell of a path is natural in 2-cells between paths. -/
theorem evHeadPathIso_natural {p q : Layers (ElbowLayer a b) L L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) :
    ((p.lift b).lift a).evalAppend obj (ElbowLayer.eval obj e c) (.single (.of (.ev L'))) ≪≫
        whiskerRightIso (Layers.liftIso obj (ElbowLayer.eval obj e c) a
          (Layers.liftIso obj (ElbowLayer.eval obj e c) b κ)) _ ≪≫
        (((q.lift b).lift a).evalAppend obj (ElbowLayer.eval obj e c) _).symm ≪≫
          evHeadPathIso obj e c q =
      evHeadPathIso obj e c p ≪≫ whiskerLeftIso _ κ := by
  have hn := evHeadNat_natural e κ.hom
  simp only [BicatSquare.IsNatural] at hn
  have hκ : (Layers.liftIso obj (ElbowLayer.eval obj e c) a
        (Layers.liftIso obj (ElbowLayer.eval obj e c) b κ)).hom ≫
        ((q.lift b).evalLift obj (ElbowLayer.eval obj e c) a ≪≫
          tensorIso (Iso.refl _) (q.evalLift obj (ElbowLayer.eval obj e c) b)).hom =
      ((p.lift b).evalLift obj (ElbowLayer.eval obj e c) a ≪≫
          tensorIso (Iso.refl _) (p.evalLift obj (ElbowLayer.eval obj e c) b)).hom ≫
        tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) κ.hom) := by
    simp only [Layers.liftIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.inv_hom_id_assoc]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  ext
  simp only [evHeadPathIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc] at hκ ⊢
  rw [← comp_whiskerRight_assoc, hκ]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc]
  erw [hn]

end Canon.SymmetricMonoidalBicategoryData
