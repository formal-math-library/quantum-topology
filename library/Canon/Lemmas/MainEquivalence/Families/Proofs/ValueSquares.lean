import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedTuples
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.StrictBaseChange
import Canon.Lemmas.SatakeTheory.Existence.PairedUniversal

/-!
# Universal arrows of tuples of values over strict squares

An arrow from a tuple of values at the points of a prestack to an inverse image is universal when it
is the tensor product followed by a universal arrow of sheaves.  Such an arrow restricts along a
square of prestacks that commutes on the nose, when the square is a 2-fibre product over the reduced
algebras, or when the restriction from the 2-fibre product loses no map out of the tensor product.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalOver_of_bijective_pairLift`
* `SatakeTheory.MainEquivalence.isUniversalOver_of_strictEquivalence`
-/

universe u w

open CategoryTheory DerivedGeometry LanglandsSpectral InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory MonoidalCategory
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberInclusion_comp_eq fiberProductFst
  isWeakEquivalence_fibre_deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.HeckeKernel (pairLift)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Squares

variable {W V Z Q W' V' Z' Q' : Type*} [Category* W] [Category* V] [Category* Z] [Category* Q]
  [Category* W'] [Category* V'] [Category* Z'] [Category* Q'] {b : V ⥤ W} {h : V ⥤ Q} {a : W ⥤ Z}
  {q : Q ⥤ Z} {b' : V' ⥤ W'} {h' : V' ⥤ Q'} {a' : W' ⥤ Z'} {q' : Q' ⥤ Z'} {E : W ⥤ W'} {F : V ⥤ V'}
  {G : Z ⥤ Z'} {H : Q ⥤ Q'} [E.IsEquivalence] [F.IsEquivalence] [G.IsEquivalence] [H.IsEquivalence]

/-- A square keeps universal arrows out of an object when an equivalent square does. -/
theorem isUniversalArrowTo_of_equivalent_square (eb : b ⋙ E = F ⋙ b') (eh : h ⋙ H = F ⋙ h')
    (ea : a ⋙ G = E ⋙ a') (eq : q ⋙ G = H ⋙ q') (w : b ⋙ a = h ⋙ q) (w' : b' ⋙ a' = h' ⋙ q')
    {X : W'} (hu : ∀ {M N} {u : M ⟶ b.obj N}, (E.obj M ≅ X) → b.IsUniversalArrowTo u →
      q.IsUniversalArrowTo (N := h.obj N) (a.map u ≫ eqToHom (Functor.congr_obj w N)))
    {Y : V'} {t : X ⟶ b'.obj Y} (ht : b'.IsUniversalArrowTo t) :
    q'.IsUniversalArrowTo (N := h'.obj Y) (a'.map t ≫ eqToHom (Functor.congr_obj w' Y)) := by
  let i := E.objObjPreimageIso X
  let j := F.objObjPreimageIso Y
  let M := E.objPreimage X
  let N := F.objPreimage Y
  let t₁ : E.obj M ⟶ b'.obj (F.obj N) := i.hom ≫ t ≫ b'.map j.inv
  have ht₁ : b'.IsUniversalArrowTo t₁ := (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 ht)
  let u : M ⟶ b.obj N := E.preimage (t₁ ≫ eqToHom (Functor.congr_obj eb N).symm)
  have hu₁ : E.map u ≫ (eqToIso eb).hom.app N = t₁ := by
    simp [u]
  have h₁ : b.IsUniversalArrowTo u :=
    (Functor.IsUniversalArrowTo.map_equivalence_iff (eqToIso eb) u).1 (hu₁.symm ▸ ht₁)
  have h₂ := (Functor.IsUniversalArrowTo.map_equivalence_iff (eqToIso eq) _).2 (hu i h₁)
  have h₃ : q'.IsUniversalArrowTo (N := h'.obj (F.obj N))
      (a'.map t₁ ≫ eqToHom (Functor.congr_obj w' (F.obj N))) := by
    refine h₂.of_heq rfl (Functor.congr_obj ea M) (Functor.congr_obj eh N) ?_
    rw [← hu₁, a'.map_comp, G.map_comp, eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app,
      eqToHom_map, eqToHom_map, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
    exact (CategoryTheory.comp_eqToHom_heq _ _).trans ((Functor.hcongr_hom ea u).symm.trans
      (CategoryTheory.comp_eqToHom_heq _ _).symm)
  have h₄ : a'.map t ≫ eqToHom (Functor.congr_obj w' Y) =
      a'.map i.inv ≫ (a'.map t₁ ≫ eqToHom (Functor.congr_obj w' (F.obj N))) ≫
        q'.map (h'.map j.hom) := by
    have hj := (eqToIso w').hom.naturality j.hom
    have hj' : a'.map (b'.map j.inv) ≫ a'.map (b'.map j.hom) = 𝟙 _ := by
      rw [← a'.map_comp, ← b'.map_comp, j.inv_hom_id, b'.map_id, a'.map_id]
    simp only [eqToIso.hom, eqToHom_app, Functor.comp_map] at hj
    simp [t₁, ← hj, reassoc_of% hj']
  rw [h₄]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 h₃)

end Squares

section Operators

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {P : C ⥤ FinPtd.{w}} {Q : D ⥤ FinPtd.{w}} {P' : C' ⥤ FinPtd.{w}} {Q' : D' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hQ : IsOperatorCategory Q) (hP' : IsOperatorCategory P')
  (hQ' : IsOperatorCategory Q') (R : OperatorMap Q P) (R' : OperatorMap Q' P')
  (A : OperatorMap P P') (B : OperatorMap Q Q')

/-- **A square of maps of categories of operators keeps a universal arrow out of a tuple** if it
keeps those out of the product of the tuple. -/
theorem isUniversalOver_of_product_square {c : FinPtd.{w}} {φ : c ⟶ FinPtd.of.{w} 1} {x : C} {y : D}
    {t : x ⟶ R.functor.obj y} (hφ : P.IsHomLift φ t)
    (ht : LanglandsSpectral.IsUniversalOver P Q R.functor φ (𝟙 _) t)
    (w : colourFunctor hQ hP R ⋙ colourFunctor hP hP' A =
      colourFunctor hQ hQ' B ⋙ colourFunctor hQ' hP' R')
    (h : ∀ {X : Colours hP} {Y : Colours hQ} {m : x ⟶ X.1}, IsUniversalArrow P m → P.IsHomLift φ m →
      ∀ {s : X ⟶ (colourFunctor hQ hP R).obj Y}, (colourFunctor hQ hP R).IsUniversalArrowTo s →
        (colourFunctor hQ' hP' R').IsUniversalArrowTo (N := (colourFunctor hQ hQ' B).obj Y)
          ((colourFunctor hP hP' A).map s ≫ eqToHom (Functor.congr_obj w Y)))
    {x' : C'} {y' : D'} (hx : x' = A.functor.obj x) (hy : y' = B.functor.obj y)
    {t' : x' ⟶ R'.functor.obj y'} (ht' : t' ≍ A.functor.map t) :
    LanglandsSpectral.IsUniversalOver P' Q' R'.functor φ (𝟙 _) t' := by
  subst hx hy
  have hy : Q.obj y = FinPtd.of 1 := (R.obj_eq y).symm.trans (IsHomLift.codomain_eq P φ t)
  obtain ⟨X, m, s, hm, rfl, hs⟩ := exists_isUniversalArrowTo hP hQ R (Z := ⟨y, hy⟩) hφ ht
  have hφ' := LanglandsTheory.isHomLift_of_comp_right s.2 hφ
  have key := isUniversalOver_of_isUniversalArrowTo hP' hQ' R' (A.preservesUniversal m hm)
    (LanglandsTheory.Hecke.isHomLift_map A.over_eq hφ') (h hm hφ' hs) (𝟙 _) (fun i => ⟨i, rfl⟩)
  have e := eqToHom_map (Functor.Fiber.fiberInclusion (p := P') (S := FinPtd.of 1))
    (Functor.congr_obj w ⟨y, hy⟩)
  refine Eq.mpr (congrArg _ (eq_of_heq (ht'.trans ?_))) key
  refine (heq_of_eq (A.functor.map_comp m s.1)).trans (HEq.symm ?_)
  exact (heq_of_eq (congrArg (_ ≫ _ ≫ ·) e)).trans ((heq_of_eq (Category.assoc _ _ _).symm).trans
    (CategoryTheory.comp_eqToHom_heq _ _))

end Operators

/-- A commuting square of symmetric monoidal functors commutes on objects over one position. -/
theorem colourMap_square {C D D' E : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
    {g : D.total ⟶ E.total} {f' : C.total ⟶ D'.total} {g' : D'.total ⟶ E.total}
    (hf : IsSymmetricMonoidalFunctor C D f) (hg : IsSymmetricMonoidalFunctor D E g)
    (hf' : IsSymmetricMonoidalFunctor C D' f') (hg' : IsSymmetricMonoidalFunctor D' E g')
    (w : f ≫ g = f' ≫ g') : colourMap hf ⋙ colourMap hg = colourMap hf' ⋙ colourMap hg' :=
  have h : IsSymmetricMonoidalFunctor C E (f ≫ g) :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hg.1).trans hf.1),
      fun e he => hg.2 _ (hf.2 e he)⟩
  congrArg (colourFunctor _ _)
    ((ofSymMon_comp hf hg h rfl).trans (ofSymMon_comp hf' hg' h w.symm).symm)

variable {k : Type u} [Field k] [CharZero k]

section Prestacks

variable {X Y Z T : Prestack k}

/-- The values of inverse images of single sheaves. -/
theorem colourPullback_comp_valueColours (f : X ⟶ Y) : colourPullback f ⋙ valueColours X =
    valueColours Y ⋙ colourMap (isSymmetricMonoidalFunctor_pullValues f) :=
  colourMap_square _ _ _ _ (toValues_pullValues f).symm

/-- Inverse images of tuples of values along composites. -/
theorem pullValues_comp_pullValues (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullValues g ≫ pullValues f = pullValues (f ≫ g) :=
  correspondenceFamilyPullback_comp (moduleFamilyProj k)
    ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (_ ◁ ·) (Prestack.dgPointsMap_comp f g).symm)) _ _ _ _ _ _

/-- Inverse images of single values along a commuting square. -/
theorem colourMap_pullValues_square {f : X ⟶ Y} {g : Y ⟶ T} {f' : X ⟶ Z} {g' : Z ⟶ T}
    (w : f ≫ g = f' ≫ g') : colourMap (isSymmetricMonoidalFunctor_pullValues g) ⋙
        colourMap (isSymmetricMonoidalFunctor_pullValues f) =
      colourMap (isSymmetricMonoidalFunctor_pullValues g') ⋙
        colourMap (isSymmetricMonoidalFunctor_pullValues f') :=
  colourMap_square _ _ _ _ ((pullValues_comp_pullValues f g).trans ((congrArg pullValues w).trans
    (pullValues_comp_pullValues f' g').symm))

end Prestacks

variable {W V Q Z : ClassicalPrestack k}
  {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {a : Z.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {q : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory} {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}

omit [CharZero k] in
theorem deRhamMap_comp_square (w : a.comp b = q.comp h) :
    deRhamMap a ≫ deRhamMap b = deRhamMap q ≫ deRhamMap h :=
  (deRhamMap_comp' a b).symm.trans ((congrArg deRhamMap w).trans (deRhamMap_comp' q h))

/-- Universal arrows of single values restrict along strict squares. -/
theorem isUniversalArrowTo_of_bijective_pairLift (w : a.comp b = q.comp h)
    (hb : IsUniversallyLeftAdjointable (deRhamMap b))
    {X : Colours (isOperatorCategory_homotopyIndex (valueTensor W.deRham))}
    {Y : Colours (isOperatorCategory_homotopyIndex (valueTensor V.deRham))}
    {s : X ⟶ (colourMap (isSymmetricMonoidalFunctor_pullValues (deRhamMap b))).obj Y}
    (hs : (colourMap (isSymmetricMonoidalFunctor_pullValues (deRhamMap b))).IsUniversalArrowTo s)
    (hX : ∀ {M : sheafColours W.deRham}, ((valueColours W.deRham).obj M ≅ X) →
      ∀ A, Function.Bijective ((colourPullback (deRhamMap (pairLift a q (eqToHom w)))).map :
        ((colourPullback (deRhamMap (fiberProductFst b h))).obj M ⟶ A) → _)) :
    (colourMap (isSymmetricMonoidalFunctor_pullValues (deRhamMap q))).IsUniversalArrowTo
      (N := (colourMap (isSymmetricMonoidalFunctor_pullValues (deRhamMap h))).obj Y)
      ((colourMap (isSymmetricMonoidalFunctor_pullValues (deRhamMap a))).map s ≫
        eqToHom (Functor.congr_obj (colourMap_pullValues_square (deRhamMap_comp_square w)) Y)) := by
  have w₁ : colourPullback (deRhamMap b) ⋙ colourPullback (deRhamMap a) =
      colourPullback (deRhamMap h) ⋙ colourPullback (deRhamMap q) :=
    (colourPullback_comp rfl).symm.trans ((congrArg colourPullback (deRhamMap_comp_square w)).trans
      (colourPullback_comp rfl))
  exact isUniversalArrowTo_of_equivalent_square (colourPullback_comp_valueColours (deRhamMap b))
    (colourPullback_comp_valueColours (deRhamMap h))
    (colourPullback_comp_valueColours (deRhamMap a))
    (colourPullback_comp_valueColours (deRhamMap q)) w₁
    (colourMap_pullValues_square (deRhamMap_comp_square w)) (X := X) (fun {M N u} i hu =>
      _root_.MainEquivalence.isUniversalArrowTo_of_bijective_pairLift w hb hu
        (hX i) (CategoryTheory.comp_eqToHom_heq _ _)) hs

variable {x : ((SSet.truncation 2).obj (valueTensor W.deRham).total).HomotopyCategory}
  {y : ((SSet.truncation 2).obj (valueTensor V.deRham).total).HomotopyCategory}
  {t : x ⟶ (mapHo (pullValues (deRhamMap b))).obj y} {c : FinPtd.{u + 1}}
  {φ : c ⟶ FinPtd.of.{u + 1} 1}
  {x' : ((SSet.truncation 2).obj (valueTensor Z.deRham).total).HomotopyCategory}
  {y' : ((SSet.truncation 2).obj (valueTensor Q.deRham).total).HomotopyCategory}
  {t' : x' ⟶ (mapHo (pullValues (deRhamMap q))).obj y'}

/-- **Universal arrows out of tuples of values restrict along strict squares** when the restriction
from the 2-fibre product is bijective on the maps out of the tensor product of the tuple. -/
theorem isUniversalOver_of_bijective_pairLift (w : a.comp b = q.comp h)
    (hb : IsUniversallyLeftAdjointable (deRhamMap b))
    (hφ : (valuePositions W.deRham).IsHomLift φ t)
    (ht : LanglandsSpectral.IsUniversalOver (valuePositions W.deRham) (valuePositions V.deRham)
      (mapHo (pullValues (deRhamMap b))) φ (𝟙 _) t)
    (hx : ∀ {M : sheafColours W.deRham} (m : x ⟶ ((valueColours W.deRham).obj M).1),
      IsUniversalArrow (valuePositions W.deRham) m → (valuePositions W.deRham).IsHomLift φ m →
      ∀ A, Function.Bijective
        ((colourPullback (deRhamMap (pairLift a q (eqToHom w)))).map :
          ((colourPullback (deRhamMap (fiberProductFst b h))).obj M ⟶ A) → _))
    (hx' : x' = (mapHo (pullValues (deRhamMap a))).obj x)
    (hy' : y' = (mapHo (pullValues (deRhamMap h))).obj y)
    (ht' : t' ≍ (mapHo (pullValues (deRhamMap a))).map t) :
    LanglandsSpectral.IsUniversalOver (valuePositions Z.deRham) (valuePositions Q.deRham)
      (mapHo (pullValues (deRhamMap q))) φ (𝟙 _) t' := by
  refine isUniversalOver_of_product_square
    (isOperatorCategory_homotopyIndex (valueTensor W.deRham))
    (isOperatorCategory_homotopyIndex (valueTensor V.deRham))
    (isOperatorCategory_homotopyIndex (valueTensor Z.deRham))
    (isOperatorCategory_homotopyIndex (valueTensor Q.deRham))
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap b)))
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap q)))
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap a)))
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap h))) hφ ht
    (colourMap_pullValues_square (deRhamMap_comp_square w)) (fun {X Y m} hm hφ s hs => ?_)
    hx' hy' ht'
  exact isUniversalArrowTo_of_bijective_pairLift w hb hs fun {M} i => by
    let j : ((valueColours W.deRham).obj M).1 ≅ X.1 := Functor.Fiber.fiberInclusion.mapIso i
    have hj : (valuePositions W.deRham).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) j.inv := i.inv.2
    exact hx (m ≫ j.inv) (hm.comp (isUniversalArrow_of_isIso j.inv))
      (Category.comp_id φ ▸ inferInstance)

/-- **Universal arrows out of tuples of values restrict along strict squares** that are equivalent
to the 2-fibre product over the reduced algebras. -/
theorem isUniversalOver_of_strictEquivalence (w : a.comp b = q.comp h)
    (hE : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (pairLift a q (eqToHom w)) R)).IsEquivalence)
    (hb : IsUniversallyLeftAdjointable (deRhamMap b))
    (hφ : (valuePositions W.deRham).IsHomLift φ t)
    (ht : LanglandsSpectral.IsUniversalOver (valuePositions W.deRham) (valuePositions V.deRham)
      (mapHo (pullValues (deRhamMap b))) φ (𝟙 _) t)
    (hx' : x' = (mapHo (pullValues (deRhamMap a))).obj x)
    (hy' : y' = (mapHo (pullValues (deRhamMap h))).obj y)
    (ht' : t' ≍ (mapHo (pullValues (deRhamMap a))).map t) :
    LanglandsSpectral.IsUniversalOver (valuePositions Z.deRham) (valuePositions Q.deRham)
      (mapHo (pullValues (deRhamMap q))) φ (𝟙 _) t' :=
  have := Tori.isEquivalence_colourPullback (isWeakEquivalence_fibre_deRhamMap _ hE)
  isUniversalOver_of_bijective_pairLift w hb hφ ht
    (fun _ _ _ _ => Functor.FullyFaithful.map_bijective (.ofFullyFaithful _) _ _) hx' hy' ht'

end SatakeTheory.MainEquivalence

end
