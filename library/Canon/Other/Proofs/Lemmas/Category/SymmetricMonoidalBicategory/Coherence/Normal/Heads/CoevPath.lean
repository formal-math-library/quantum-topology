import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.EvPath
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Outside

/-!
# The insertion of a pair commutes with a path further to the right

The moves that interchange the insertion of a pair at the head with one layer combine to one 2-cell
for a whole path, natural in 2-cells between paths.

## Main definitions

* `coevHeadPathIso`: a pair inserted at the head commutes with a path further to the right.

## Main results

* `coevHeadPathIso_cons`: the cell of a path, one layer at a time.
* `coevHeadPathIso_single`: the cell of one layer is its interchange.
* `coevHeadPathIso_natural`: naturality in 2-cells between paths.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L L' L'' : List O}

variable (obj e c) in
/-- A pair inserted at the head commutes with a path further to the right. -/
def coevHeadPathIso (p : Layers (ElbowLayer a b) L L') :
    (p.append (.single (.of (.coev L')))).eval obj (ElbowLayer.eval obj e c) ≅
      (Layers.cons (.of (.coev L)) ((p.lift b).lift a)).eval obj (ElbowLayer.eval obj e c) :=
  p.evalAppend obj _ _ ≪≫ whiskerLeftIso _ (ρ_ _) ≪≫
    coevHeadNat c (p.eval obj (ElbowLayer.eval obj e c)) ≪≫
    whiskerLeftIso _
      ((p.lift b).evalLift obj _ a ≪≫ tensorIso (Iso.refl _) (p.evalLift obj _ b)).symm

/-- The conjugate of a composite interchange, regrouped. -/
theorem coevPath_conj {B : Type u} [Bicategory.{w, v} B] {x y z t s r : B} {F : x ⟶ y}
    {Q : y ⟶ z} {C : x ⟶ s} {C' : y ⟶ r} {C'' : z ⟶ t} {A : s ⟶ r} {T : r ⟶ t}
    {T' : s ⟶ t} {X : y ⟶ t} {U : r ⟶ t} (app : X ≅ Q ≫ C'' ≫ 𝟙 t) (n : Q ≫ C'' ≅ C' ≫ T)
    (n' : F ≫ C' ≅ C ≫ A) (k : A ≫ T ≅ T') (ι : U ≅ T) :
    (whiskerLeftIso F app ≪≫ (α_ _ _ _).symm) ≪≫ whiskerLeftIso (F ≫ Q) (ρ_ C'') ≪≫
        (whiskerRightIso (Iso.refl (F ≫ Q)).symm C'' ≪≫
          (α_ _ _ _ ≪≫ whiskerLeftIso F n ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso n' T ≪≫
            α_ _ _ _) ≪≫ whiskerLeftIso C k) ≪≫
        whiskerLeftIso C (whiskerLeftIso A ι ≪≫ k).symm =
      whiskerLeftIso F (app ≪≫ whiskerLeftIso Q (ρ_ C'') ≪≫ n ≪≫ whiskerLeftIso C' ι.symm) ≪≫
        ((whiskerLeftIso F (whiskerLeftIso C' (λ_ U).symm ≪≫ (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm) ≪≫
          whiskerRightIso (whiskerLeftIso F (ρ_ C') ≪≫ n' ≪≫ whiskerLeftIso C (ρ_ A).symm) U ≪≫
          (whiskerLeftIso C (whiskerLeftIso A (λ_ U).symm ≪≫ (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm).symm) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ F ◁ app.hom ⊗≫ F ◁ n.hom ⊗≫ n'.hom ▷ T ⊗≫ C ◁ (k.hom ≫ k.inv) ⊗≫
          C ◁ A ◁ ι.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ app.hom ⊗≫ F ◁ n.hom ⊗≫
          (n'.hom ▷ T ≫ (C ≫ A) ◁ ι.inv) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The cell of a path begins with the move of its first layer. -/
theorem coevHeadPathIso_cons (d : ElbowIsos obj a b e c) (f : Layer (ElbowLayer a b) L L')
    (p : Layers (ElbowLayer a b) L' L'') :
    coevHeadPathIso obj e c (.cons f p) =
      whiskerLeftIso (f.eval obj (ElbowLayer.eval obj e c)) (coevHeadPathIso obj e c p) ≪≫
        ((ElbowMove.natCoev f).append ((p.lift b).lift a)).eval d := by
  simp only [coevHeadPathIso]
  rw [evalLiftTwice_cons]
  simp only [ElbowMove.eval, Layers.evalAppend, coevHeadNat_comp, BicatSquare.changeSides,
    BicatSquare.comp]
  exact coevPath_conj _ _ _ _ _

/-- The interchange with a single layer is the interchange with its path. -/
theorem coevHeadPathIso_single (d : ElbowIsos obj a b e c) (f : Layer (ElbowLayer a b) L L') :
    coevHeadPathIso obj e c (.single f) = (ElbowMove.natCoev f).eval d := by
  have hb := compTensorLeft_comp_id (obj b) (f.eval obj (ElbowLayer.eval obj e c))
  have ha := compTensorLeft_comp_id (obj a)
    (tensorHom (𝟙 (obj b)) (f.eval obj (ElbowLayer.eval obj e c)))
  have hn := coevHeadNat_natural c (ρ_ (f.eval obj (ElbowLayer.eval obj e c))).hom
  simp only [BicatSquare.IsNatural] at hn
  have hT : ((((Layers.single f).lift b).evalLift obj (ElbowLayer.eval obj e c) a) ≪≫
      tensorIso (Iso.refl _) ((Layers.single f).evalLift obj (ElbowLayer.eval obj e c) b)) =
      ρ_ _ ≪≫ tensorIso (Iso.refl _)
        (tensorIso (Iso.refl _) (ρ_ (f.eval obj (ElbowLayer.eval obj e c))).symm) := by
    ext
    have hb' : ((Layers.single f).evalLift obj (ElbowLayer.eval obj e c) b).hom =
        (ρ_ _).hom ≫
          tensorHom₂ (𝟙 (𝟙 (obj b))) (ρ_ (f.eval obj (ElbowLayer.eval obj e c))).inv := by
      rw [← hb, Category.assoc, Category.assoc, ← HomFunctor.tensorHom₂_comp, Iso.hom_inv_id,
        Category.comp_id, HomFunctor.tensorHom₂_id, Category.comp_id]
      rfl
    change _ ≫ tensorHom₂ (𝟙 (𝟙 (obj a))) _ =
      _ ≫ tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) _)
    rw [hb', ← ha, Category.assoc, Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.comp_id]
    exact Category.assoc _ _ _
  simp only [coevHeadPathIso, ElbowMove.eval]
  rw [hT]
  ext
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Bicategory.whiskerLeft_comp]
  erw [← reassoc_of% hn]
  dsimp [Layers.eval]
  bicategory

/-- The cell of a path is natural in 2-cells between paths. -/
theorem coevHeadPathIso_natural {p q : Layers (ElbowLayer a b) L L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) :
    p.evalAppend obj (ElbowLayer.eval obj e c) (.single (.of (.coev L'))) ≪≫
        whiskerRightIso κ _ ≪≫ (q.evalAppend obj (ElbowLayer.eval obj e c) _).symm ≪≫
          coevHeadPathIso obj e c q =
      coevHeadPathIso obj e c p ≪≫ whiskerLeftIso _
        (Layers.liftIso obj (ElbowLayer.eval obj e c) a
          (Layers.liftIso obj (ElbowLayer.eval obj e c) b κ)) := by
  have hn := coevHeadNat_natural c κ.hom
  simp only [BicatSquare.IsNatural] at hn
  have hκ : ((p.lift b).evalLift obj (ElbowLayer.eval obj e c) a ≪≫
          tensorIso (Iso.refl _) (p.evalLift obj (ElbowLayer.eval obj e c) b)).inv ≫
      (Layers.liftIso obj (ElbowLayer.eval obj e c) a
        (Layers.liftIso obj (ElbowLayer.eval obj e c) b κ)).hom =
      tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) κ.hom) ≫
        ((q.lift b).evalLift obj (ElbowLayer.eval obj e c) a ≪≫
          tensorIso (Iso.refl _) (q.evalLift obj (ElbowLayer.eval obj e c) b)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simp only [Layers.liftIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.inv_hom_id_assoc]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  ext
  simp only [coevHeadPathIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc] at hκ ⊢
  rw [← whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, hκ, Bicategory.whiskerLeft_comp]
  erw [reassoc_of% hn]

end Canon.SymmetricMonoidalBicategoryData
