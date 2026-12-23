/-
The centre of a product, as the Deligne product of the centres.
-/
import Canon.Lemmas.TensorCat.DeligneNatIso
import Canon.Lemmas.TensorCat.KongZheng.EndCentre
import Canon.Lemmas.TensorCat.WittGroup.Products
import Canon.Lemmas.TensorCat.WittRelation.CenterProduct

/-!
# The centre of `C ⊠ Dᵐᵒᵖ`

Let `P` present `A` as the product of (copies of) the small finite tensor categories `C` and
`Dᵐᵒᵖ`. A pair of central objects of `C` and `D` gives a central object of `A`.

* `TensorCat.FinTensorCat.Product.smallFunctor P`: the functor `C × Dᵐᵒᵖ ⥤ A`.
* `TensorCat.FinTensorCat.Product.centreFunctor P`: the functor `Z(C) × Z(D) ⥤ Z(A)`, braided
  for the braiding of `Z(C)` and the reversed braiding of `Z(D)`.
* `TensorCat.FinTensorCat.Product.isDeligneProduct_centreFunctor`: for indecomposable multifusion
  categories it exhibits the centre of `A` as the Deligne product of the two centres.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe w v v₁ u₁ u₂ u₃

namespace TensorCat

namespace FinTensorCat.Product

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v} k}
  {A : FinTensorCat.{w, v, v + 1} k} (P : Product C.ulift D.ulift.mop A)

/-- The passage of `Dᵐᵒᵖ` to the copy in the next universe. -/
def mopUp (D : FinTensorCat.{w, v, v} k) : D.mop.carrier ⥤ D.ulift.mop.carrier :=
  D.uliftUp.mopLift

/-- The passage to the copy is monoidal. -/
instance mopUpMonoidal : (mopUp D).Monoidal :=
  inferInstanceAs D.uliftUp.mopLift.Monoidal

/-- The functor of a presentation, on the small categories. -/
def smallFunctor : C.carrier × D.mop.carrier ⥤ A.carrier :=
  (C.uliftUp.prod (mopUp D)) ⋙ P.functor

/-- The functor of a presentation on the small categories is monoidal. -/
instance smallFunctorMonoidal : P.smallFunctor.Monoidal :=
  inferInstanceAs ((C.uliftUp.prod (mopUp D)) ⋙ P.functor).Monoidal

/-- The functor of a presentation on the small categories exhibits a Deligne product. -/
theorem isDeligneProduct_smallFunctor [IsAlgClosed k] [IsSemisimple C.carrier]
    [IsSemisimple D.carrier] : IsDeligneProduct k P.smallFunctor := by
  have : IsSemisimple C.ulift.carrier := IsSemisimple.of_isEquivalence C.uliftUp
  have : IsSemisimple D.ulift.carrier := IsSemisimple.of_isEquivalence D.uliftUp
  have := D.ulift.isSemisimple_mop
  have : (mopUp D).Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : (mopUp D).Linear k := ⟨fun {_ _} _ _ => rfl⟩
  have : (mopUp D).IsEquivalence := inferInstanceAs D.uliftUp.mopLift.IsEquivalence
  exact IsDeligneProduct.prod_comp k P.isDeligneProduct C.uliftUp (mopUp D)

/-- The functor from the centre of `D` with the reversed braiding to that of `Dᵐᵒᵖ`. -/
def centreMop (D : FinTensorCat.{w, v, v} k) :
    DrinfeldCenter D.carrier ⥤ DrinfeldCenter D.mop.carrier :=
  DrinfeldCenter.revToMop D.carrier

/-- It is monoidal, the tensorator being made of the braiding. -/
instance centreMopMonoidal : (centreMop D).Monoidal :=
  inferInstanceAs (DrinfeldCenter.revToMop D.carrier).Monoidal

/-- The functor to the centre of `Dᵐᵒᵖ` is additive. -/
instance centreMop_additive : (centreMop D).Additive :=
  ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext
    (let _ := mopPreadditiveStructure D.carrier
     haveI := mopFunctor_additive D.carrier
     (mopFunctor D.carrier).map_add (f := (DrinfeldCenter.forget D.carrier).map f)
       (g := (DrinfeldCenter.forget D.carrier).map g))⟩

/-- The functor to the centre of `Dᵐᵒᵖ` is linear. -/
instance centreMop_linear : (centreMop D).Linear k :=
  ⟨fun {_ _} f r => DrinfeldCenter.hom_ext
    (let _ := mopPreadditiveStructure D.carrier
     let _ := mopLinearStructure D.carrier k
     haveI := mopFunctor_linear D.carrier k
     (mopFunctor D.carrier).map_smul r ((DrinfeldCenter.forget D.carrier).map f))⟩

variable [IsAlgClosed k] [IsSemisimple C.carrier] [IsSemisimple D.carrier]

/-- The central object of `A ≅ C ⊠ Dᵐᵒᵖ` given by a pair of central objects of `C` and `D`. -/
def centreFunctor : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤
    DrinfeldCenter A.carrier :=
  (Functor.id _).prod (centreMop D) ⋙ DrinfeldCenter.pairFunctor P.isDeligneProduct_smallFunctor

/-- The functor between the centres is monoidal. -/
instance centreFunctorMonoidal : P.centreFunctor.Monoidal :=
  inferInstanceAs ((Functor.id _).prod (centreMop D) ⋙
    DrinfeldCenter.pairFunctor P.isDeligneProduct_smallFunctor).Monoidal

/-- The functor between the centres is braided for the braiding of `Z(C)` and the reversed
braiding of `Z(D)`. -/
theorem isProdBraided_centreFunctor :
    letI := reverseBraiding (DrinfeldCenter D.carrier)
    IsProdBraided P.centreFunctor := by
  intro X X' Y Y'
  let F := DrinfeldCenter.pairFunctor P.isDeligneProduct_smallFunctor
  have h : μ F (X, (centreMop D).obj Y) (X', (centreMop D).obj Y') ≫
      F.map (Prod.mkHom (β_ X X').hom (β_ ((centreMop D).obj Y) ((centreMop D).obj Y')).hom) =
      (β_ (F.obj (X, (centreMop D).obj Y)) (F.obj (X', (centreMop D).obj Y'))).hom ≫
        μ F (X', (centreMop D).obj Y') (X, (centreMop D).obj Y) :=
    DrinfeldCenter.isProdBraided_pairFunctor _ X X' _ _
  have h' : μ (centreMop D) Y Y' ≫ (centreMop D).map (β_ Y' Y).inv =
      (β_ ((centreMop D).obj Y) ((centreMop D).obj Y')).hom ≫ μ (centreMop D) Y' Y :=
    DrinfeldCenter.revToMopTensorIso_braiding (C := D.carrier) Y Y'
  change (μ F (X, (centreMop D).obj Y) (X', (centreMop D).obj Y') ≫
      F.map (Prod.mkHom (𝟙 (X ⊗ X')) (μ (centreMop D) Y Y'))) ≫
      F.map (Prod.mkHom (β_ X X').hom ((centreMop D).map (β_ Y' Y).inv)) =
    (β_ (F.obj (X, (centreMop D).obj Y)) (F.obj (X', (centreMop D).obj Y'))).hom ≫
      μ F (X', (centreMop D).obj Y') (X, (centreMop D).obj Y) ≫
        F.map (Prod.mkHom (𝟙 (X' ⊗ X)) (μ (centreMop D) Y' Y))
  rw [← reassoc_of% h, Category.assoc, ← F.map_comp, ← F.map_comp]
  congr 2
  exact Prod.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm) h'

/-- The functor between the centres is additive in the first variable. -/
theorem additive_sectL_centreFunctor (Y : DrinfeldCenter D.carrier) :
    (Prod.sectL (DrinfeldCenter C.carrier) Y ⋙ P.centreFunctor).Additive :=
  ⟨fun {_ _ f g} => DrinfeldCenter.pairFunctor_map_add_left _ f g
    ((centreMop D).map (𝟙 Y))⟩

/-- The functor between the centres is linear in the first variable. -/
theorem linear_sectL_centreFunctor (Y : DrinfeldCenter D.carrier) :
    (Prod.sectL (DrinfeldCenter C.carrier) Y ⋙ P.centreFunctor).Linear k :=
  ⟨fun {X X'} f r => DrinfeldCenter.hom_ext (by
    obtain ⟨e, he⟩ := P.isDeligneProduct_smallFunctor.exists_homEquiv
      ((DrinfeldCenter.forget C.carrier).obj X) ((DrinfeldCenter.forget C.carrier).obj X')
      (MonoidalOpposite.mop ((DrinfeldCenter.forget D.carrier).obj Y))
      (MonoidalOpposite.mop ((DrinfeldCenter.forget D.carrier).obj Y))
    exact ((he _ _).symm.trans ((congrArg e (TensorProduct.smul_tmul' r
      ((DrinfeldCenter.forget C.carrier).map f)
      ((DrinfeldCenter.forget D.mop.carrier).map ((centreMop D).map (𝟙 Y)))).symm).trans
        (e.map_smul r _))).trans (congrArg (r • ·) (he _ _)))⟩

/-- The functor between the centres is additive in the second variable. -/
theorem additive_sectR_centreFunctor (X : DrinfeldCenter C.carrier) :
    (Prod.sectR X (DrinfeldCenter D.carrier) ⋙ P.centreFunctor).Additive :=
  ⟨fun {_ _ f g} =>
    (congrArg (fun t => (DrinfeldCenter.pairFunctor P.isDeligneProduct_smallFunctor).map
      (Prod.mkHom (𝟙 X) t)) ((centreMop D).map_add (f := f) (g := g))).trans
    (DrinfeldCenter.pairFunctor_map_add_right
      P.isDeligneProduct_smallFunctor (𝟙 X) ((centreMop D).map f) ((centreMop D).map g))⟩

/-- The functor between the centres is linear in the second variable. -/
theorem linear_sectR_centreFunctor (X : DrinfeldCenter C.carrier) :
    (Prod.sectR X (DrinfeldCenter D.carrier) ⋙ P.centreFunctor).Linear k :=
  ⟨fun {Y Y'} f r => DrinfeldCenter.hom_ext (by
    let g := (DrinfeldCenter.forget D.mop.carrier).map ((centreMop D).map f)
    obtain ⟨e, he⟩ := P.isDeligneProduct_smallFunctor.exists_homEquiv
      ((DrinfeldCenter.forget C.carrier).obj X) ((DrinfeldCenter.forget C.carrier).obj X)
      (MonoidalOpposite.mop ((DrinfeldCenter.forget D.carrier).obj Y))
      (MonoidalOpposite.mop ((DrinfeldCenter.forget D.carrier).obj Y'))
    let x := (DrinfeldCenter.forget C.carrier).map (𝟙 X)
    have hf : (DrinfeldCenter.forget D.mop.carrier).map ((centreMop D).map (r • f)) = r • g := by
      rw [(centreMop D).map_smul]
      rfl
    change P.smallFunctor.map (Prod.mkHom x
      ((DrinfeldCenter.forget D.mop.carrier).map ((centreMop D).map (r • f)))) =
      r • P.smallFunctor.map (Prod.mkHom x g)
    exact (congrArg (fun t => P.smallFunctor.map (Prod.mkHom x t)) hf).trans
      (((he x (r • g)).symm.trans ((congrArg e ((TensorProduct.mk k _ _ x).map_smul r g)).trans
        (e.map_smul r _))).trans (congrArg (r • ·) (he x g))))⟩

variable [CharZero k]

/-- **The centre of `C ⊠ Dᵐᵒᵖ` is the Deligne product of the two centres.** -/
theorem isDeligneProduct_centreFunctor (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) :
    IsDeligneProduct k P.centreFunctor := by
  have := C.isMultifusion_of_isSemisimple
  have := D.isMultifusion_of_isSemisimple
  have := D.isSemisimple_mop
  have := D.mop.isMultifusion_of_isSemisimple
  have hT := P.isDeligneProduct_smallFunctor
  have := hT.isMultifusion
  have hDm : MonoidalCategory.IsIndecomposable D.mop.carrier := hD.mop
  have hC1 := isFusion_center_of_isIndecomposable k hC
  have hD1 := isFusion_center_of_isIndecomposable k hD
  have hDm1 := isFusion_center_of_isIndecomposable k hDm
  have hA1 : IsFusion k (DrinfeldCenter A.carrier) := by
    obtain ⟨U, R, hU⟩ := exists_simple_retract_unit k hC.1
    obtain ⟨V, S, hV⟩ := exists_simple_retract_unit k hDm.1
    have : Simple (P.smallFunctor.obj (U, V)) := hT.simple_obj_multifusion
    exact Column.isFusion_center k (prodRetract P.smallFunctor R S)
      (hT.exists_mem_prodRetract R S (Column.exists_mem_of_isIndecomposable k R hC)
        (Column.exists_mem_of_isIndecomposable k S hDm))
  have hdim : FPdimCat k (DrinfeldCenter A.carrier) =
      FPdimCat k (DrinfeldCenter C.carrier) * FPdimCat k (DrinfeldCenter D.carrier) :=
    (hT.FPdimCat_center_eq_mul_of_isIndecomposable hC hDm).trans
      (congrArg _ D.FPdimCat_center_mop)
  have hC2 := hasTrivialMugerCenter_center_of_isIndecomposable k hC
  have hD2 := hasTrivialMugerCenter_center_of_isIndecomposable k hD
  have hD3 : @HasTrivialMugerCenter (DrinfeldCenter D.carrier) _ _
      (reverseBraidedCategory (DrinfeldCenter D.carrier)) _ := fun X hX =>
    hD2 X fun Y hY => (RevBraided.centralize_iff (M := DrinfeldCenter D.carrier) X Y).1 (hX Y hY)
  let _ : BraidedCategory (DrinfeldCenter D.carrier) :=
    reverseBraidedCategory (DrinfeldCenter D.carrier)
  let F := P.centreFunctor
  have : Fact (IsProdBraided F) := ⟨P.isProdBraided_centreFunctor⟩
  have : (fstFunctor F).Additive := by
    have := P.additive_sectL_centreFunctor (𝟙_ _)
    exact inferInstanceAs (Prod.sectL (DrinfeldCenter C.carrier) (𝟙_ _) ⋙ F).Additive
  have : (fstFunctor F).Linear k := by
    have := P.linear_sectL_centreFunctor (𝟙_ _)
    exact inferInstanceAs ((Prod.sectL (DrinfeldCenter C.carrier) (𝟙_ _) ⋙ F).Linear k)
  have : (sndFunctor F).Additive := by
    have := P.additive_sectR_centreFunctor (𝟙_ _)
    exact inferInstanceAs (Prod.sectR (𝟙_ _) (DrinfeldCenter D.carrier) ⋙ F).Additive
  have : (sndFunctor F).Linear k := by
    have := P.linear_sectR_centreFunctor (𝟙_ _)
    exact inferInstanceAs ((Prod.sectR (𝟙_ _) (DrinfeldCenter D.carrier) ⋙ F).Linear k)
  refine ((isDeligneProduct_of_FPdimCat_eq_mul k (fstFunctor F) (sndFunctor F) hC2 hD3
    (fun X Y => PrTensorLemmas.centralize_sectL_sectR P.isProdBraided_centreFunctor X Y)
    hdim).1).of_natIso ?_
  refine NatIso.ofComponents (fun x => Functor.Monoidal.μIso F (x.1, 𝟙_ _) (𝟙_ _, x.2) ≪≫
    F.mapIso (Iso.prod (ρ_ x.1) (λ_ x.2))) fun {x y} f => ?_
  change (F.map (Prod.mkHom f.1 (𝟙 _)) ⊗ₘ F.map (Prod.mkHom (𝟙 _) f.2)) ≫
      μ F (y.1, 𝟙_ _) (𝟙_ _, y.2) ≫ F.map (Prod.mkHom (ρ_ y.1).hom (λ_ y.2).hom) =
    (μ F (x.1, 𝟙_ _) (𝟙_ _, x.2) ≫ F.map (Prod.mkHom (ρ_ x.1).hom (λ_ x.2).hom)) ≫ F.map f
  rw [μ_natural_assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
  congr 2
  exact Prod.hom_ext (by simp) (by simp)

end FinTensorCat.Product

end TensorCat
