import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.SatakeTheory.Tori.Characters.ProductFibres

/-!
# Powers of a prestack as a functor of the labels

The power of a prestack by a set of labels is a product of copies of it, so it is functorial in the
labels.

## Main definitions and results

* `SatakeTheory.labelPower.isLimit`: the power is a product;
* `SatakeTheory.labelPower.change φ`: the map of powers along a map `φ` of labels;
* `SatakeTheory.prodMap_id`, `SatakeTheory.prodMap_comp`: products of maps of prestacks.
-/

universe u

open CategoryTheory Limits CartesianMonoidalCategory Simplicial InfinityCat DerivedGeometry

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] (W : Prestack k) {ι κ μ : Type u}

variable {W} in
/-- The map to the power given by its members. -/
def labelPower.lift {T : Prestack k} (p : ι → (T ⟶ W)) : T ⟶ labelPower ι W :=
  ObjectProperty.homMk (fibrewisePower.lift (labelledMap fun j => Prestack.Hom.points (p j))
    (labelledMap_comp fun j => Prestack.Hom.points_proj (p j)))

variable {W} in
/-- The members of the map given by its members. -/
theorem labelPower.lift_comp_eval {T : Prestack k} (p : ι → (T ⟶ W)) (j : ι) :
    labelPower.lift p ≫ labelPower.eval W j = p j :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((labelPower.lift_eval _
    (labelledMap_comp fun j => Prestack.Hom.points_proj (p j)) j).trans (atLabel_labelledMap _ j)))

/-- The power of a prestack is a product of copies of it. -/
def labelPower.isLimit : IsLimit (Fan.mk (labelPower ι W) (labelPower.eval W)) :=
  Fan.IsLimit.mk _ (fun s => labelPower.lift s.proj) (fun s => labelPower.lift_comp_eval s.proj)
    fun s m hm => ObjectProperty.hom_ext _ (Over.OverMorphism.ext (labelPower.hom_ext
      ((Over.w m.hom).trans (Over.w (labelPower.lift s.proj).hom).symm) fun j =>
        congrArg Prestack.Hom.points ((hm j).trans (labelPower.lift_comp_eval s.proj j).symm)))

/-- The map of powers along a map of labels: the member with the label `i` is the one with the label
`φ i`. -/
def labelPower.change (φ : ι → κ) : labelPower κ W ⟶ labelPower ι W :=
  labelPower.lift fun i => labelPower.eval W (φ i)

/-- The members of the image of a family. -/
theorem labelPower.change_eval (φ : ι → κ) (i : ι) :
    labelPower.change W φ ≫ labelPower.eval W i = labelPower.eval W (φ i) :=
  labelPower.lift_comp_eval _ i

/-- Along the identity of labels nothing changes. -/
theorem labelPower.change_id : labelPower.change W (id : ι → ι) = 𝟙 _ :=
  (labelPower.isLimit W).hom_ext fun i =>
    (labelPower.change_eval W id i.as).trans (Category.id_comp _).symm

/-- The maps along composites are the composites. -/
theorem labelPower.change_comp (φ : ι → κ) (ψ : κ → μ) :
    labelPower.change W (ψ ∘ φ) = labelPower.change W ψ ≫ labelPower.change W φ :=
  (labelPower.isLimit W).hom_ext fun i => (labelPower.change_eval W (ψ ∘ φ) i.as).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (labelPower.change_eval W φ i.as)).trans
      (labelPower.change_eval W ψ (φ i.as)))).symm

/-- The product of identities is the identity. -/
theorem prodMap_id (Y Z : Prestack k) : Prestack.prod.map (𝟙 Y) (𝟙 Z) = 𝟙 (Prestack.prod Y Z) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))))

/-- Products of composites are composites of products. -/
theorem prodMap_comp {Y Y' Y'' Z Z' Z'' : Prestack k} (f : Y ⟶ Y') (f' : Y' ⟶ Y'') (g : Z ⟶ Z')
    (g' : Z' ⟶ Z'') : Prestack.prod.map (f ≫ f') (g ≫ g') =
      Prestack.prod.map f g ≫ Prestack.prod.map f' g' := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Prestack.Hom.points f')
      (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _))
  · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Prestack.Hom.points g')
      (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _))

end SatakeTheory

end
