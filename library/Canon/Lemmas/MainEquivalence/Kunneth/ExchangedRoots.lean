import Canon.Lemmas.MainEquivalence.Kunneth.RootElements
import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.Lines.Transformations

/-!
# Products of square roots in the other order

An exterior product of lines on two prestacks is one in the other order.  The product of a root of
each of the lines does not depend on the order, up to an isomorphism that is natural in the roots.

## Main definitions

* `SatakeTheory.MainEquivalence.exchangeLine φ`: an exterior product of lines in the other order.
* `SatakeTheory.MainEquivalence.exchangeRoots φ`: products of roots in the other order.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  LanglandsSpectral TensorProduct SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X Y W : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y}
  {L₀ : StackLine W} {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))

/-- **An exterior product of lines in the other order.** -/
def exchangeLine : StackLine.Iso ((M.pullback (prodFst Y X)).tensor (L.pullback (prodSnd Y X)))
    (L₀.pullback ((prodLift (prodSnd Y X) (prodFst Y X)).comp F)) :=
  let σ := prodLift (prodSnd Y X) (prodFst Y X)
  let t₁ : StackLine.Iso (L.pullback (prodSnd Y X)) ((L.pullback (prodFst X Y)).pullback σ) :=
    (L.pullbackCompIso σ (prodFst X Y)).symm
  let t₂ : StackLine.Iso (M.pullback (prodFst Y X)) ((M.pullback (prodSnd X Y)).pullback σ) :=
    (M.pullbackCompIso σ (prodSnd X Y)).symm
  swapLine ((t₁.tensor t₂).trans ((StackLine.pullbackTensorIso σ _ _).trans
    ((φ.pullback σ).trans (L₀.pullbackCompIso σ F))))

theorem exteriorValue_exchangeLine (a : (Y.prod X).obj) (y : M.module a.fst) (x : L.module a.snd) :
    exteriorValue (exchangeLine φ) a y x =
      exteriorValue φ ((prodLift (prodSnd Y X) (prodFst Y X)).obj a) x y :=
  rfl

/-- Elements of products of roots are sums of products of elements. -/
theorem exteriorRoots_induction {P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj}
    {C : SquareRootPoint.root ((exteriorRoots φ).obj P) → Prop} (zero : C 0)
    (add : ∀ z w, C z → C w → C (z + w)) (times : ∀ s x, C (timesElement φ P s x)) (z) : C z :=
  TensorProduct.induction_on (motive := C) z zero (fun x s => times s x) add

/-- The scalars of the third line act on products through the first factor. -/
theorem exteriorRoots_smul (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj)
    (r : W.p.obj (F.obj (rootPoints L M P))) (z : SquareRootPoint.root ((exteriorRoots φ).obj P)) :
    (show W.p.obj (SquareRootPoint.point ((exteriorRoots φ).obj P)) from r) • z =
      (show (X.prod Y).p.obj (rootPairs.product ((toRootPairs L M).obj P)).point from
        (eqToHom (F.w_obj (rootPoints L M P))).hom r) •
          (show (rootPairs.product ((toRootPairs L M).obj P)).root from z) :=
  rfl

variable (P : ((squareRootGerbe M).prod (squareRootGerbe L)).obj)

/-- A pair of roots in the other order. -/
abbrev exchangedPair : ((squareRootGerbe L).prod (squareRootGerbe M)).obj :=
  (prodLift (prodSnd _ _) (prodFst _ _)).obj P

/-- The elements of a product of roots in the other order. -/
def exchangeElements : SquareRootPoint.root ((exteriorRoots (exchangeLine φ)).obj P) →+
    SquareRootPoint.root ((exteriorRoots φ).obj (exchangedPair P)) :=
  swapTensor (show Y.p.obj (prodRootFst M L P).point = X.p.obj (prodRootSnd M L P).point from
    ((prodSnd Y X).w_obj (rootPoints M L P)).symm) (prodRootFst M L P).root (prodRootSnd M L P).root

theorem surjective_exchangeElements : Function.Surjective (exchangeElements φ P) := fun z => by
  induction z using exteriorRoots_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add z w hz hw =>
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := hw
    exact ⟨a + b, map_add _ _ _⟩
  | times s x => exact ⟨timesElement (exchangeLine φ) P x s, rfl⟩

theorem exchangeElements_smul' (r : Y.p.obj (prodRootFst M L P).point)
    (z : (rootPairs.product ((toRootPairs M L).obj P)).root) :
    exchangeElements φ P ((show (Y.prod X).p.obj
        (rootPairs.product ((toRootPairs M L).obj P)).point from r) • z) =
      (show (X.prod Y).p.obj (rootPairs.product ((toRootPairs L M).obj (exchangedPair P))).point
        from (eqToHom ((prodSnd Y X).w_obj (rootPoints M L P)).symm).hom r) •
          (show (rootPairs.product ((toRootPairs L M).obj (exchangedPair P))).root from
            exchangeElements φ P z) :=
  swapTensor_smul (show Y.p.obj (prodRootFst M L P).point = X.p.obj (prodRootSnd M L P).point from
    ((prodSnd Y X).w_obj (rootPoints M L P)).symm) (prodRootFst M L P).root (prodRootSnd M L P).root
      r z

theorem exchangeElements_smul (r : W.p.obj (F.obj (rootPoints L M (exchangedPair P))))
    (z : SquareRootPoint.root ((exteriorRoots (exchangeLine φ)).obj P)) :
    exchangeElements φ P ((show W.p.obj
        (SquareRootPoint.point ((exteriorRoots (exchangeLine φ)).obj P)) from r) • z) =
      (show W.p.obj (SquareRootPoint.point ((exteriorRoots φ).obj (exchangedPair P))) from
        (W.p.map (𝟙 (F.obj (rootPoints L M (exchangedPair P))))).hom r) •
          exchangeElements φ P z := by
  have h : (W.p.map (𝟙 (F.obj (rootPoints L M (exchangedPair P))))).hom r = r := by
    rw [W.p.map_id]
    rfl
  rw [h]
  exact (congrArg (exchangeElements φ P) (exteriorRoots_smul (exchangeLine φ) P r z)).trans
    ((exchangeElements_smul' φ P _ z).trans ((congrArg
      (fun f : W.p.obj (F.obj (rootPoints L M (exchangedPair P))) ⟶
          X.p.obj (prodRootSnd M L P).point =>
        (show (X.prod Y).p.obj (rootPairs.product ((toRootPairs L M).obj (exchangedPair P))).point
          from f.hom r) •
            (show (rootPairs.product ((toRootPairs L M).obj (exchangedPair P))).root from
              exchangeElements φ P z)) (eqToHom_trans _ _)).trans
                (exteriorRoots_smul φ (exchangedPair P) r (exchangeElements φ P z)).symm))

theorem square_exchangeElements
    (z w : SquareRootPoint.root ((exteriorRoots (exchangeLine φ)).obj P)) :
    SquareRootPoint.square ((exteriorRoots (exchangeLine φ)).obj P) z w =
      SquareRootPoint.square ((exteriorRoots φ).obj (exchangedPair P)) (exchangeElements φ P z)
        (exchangeElements φ P w) := by
  let b := SquareRootPoint.square ((exteriorRoots φ).obj (exchangedPair P))
  let e := exchangeElements φ P
  induction z using exteriorRoots_induction with
  | zero =>
    exact (LinearMap.map_zero₂ _ w).trans
      ((congrArg (b · (e w)) (map_zero e)).trans (LinearMap.map_zero₂ _ _)).symm
  | add z z' hz hz' =>
    exact (LinearMap.map_add₂ _ z z' w).trans ((congrArg₂ (· + ·) hz hz').trans
      ((congrArg (b · (e w)) (map_add e z z')).trans (LinearMap.map_add₂ _ _ _ _)).symm)
  | times s x =>
    induction w using exteriorRoots_induction with
    | zero => exact (map_zero _).trans ((congrArg _ (map_zero e)).trans (map_zero _)).symm
    | add w w' hw hw' =>
      exact (map_add _ w w').trans ((congrArg₂ (· + ·) hw hw').trans
        ((congrArg _ (map_add e w w')).trans (map_add _ _ _)).symm)
    | times t y =>
      exact (square_timesElement (exchangeLine φ) P s t x y).trans
        ((exteriorValue_exchangeLine φ _ _ _).trans
          (square_timesElement φ (exchangedPair P) x y s t).symm)

/-- The product of a pair of roots in the other order. -/
def exchangeRootsHom : (exteriorRoots (exchangeLine φ)).obj P ⟶
    (exteriorRoots φ).obj (exchangedPair P) where
  point := 𝟙 (F.obj (rootPoints L M (exchangedPair P)))
  root := exchangeElements φ P
  root_smul := exchangeElements_smul φ P
  span_range_root := (congrArg (Submodule.span _) (surjective_exchangeElements φ P).range_eq).trans
    Submodule.span_univ
  map_square z w := (L₀.map_id _ _).trans (square_exchangeElements φ P z w)

/-- **Products of roots in the other order**, naturally in the roots. -/
def exchangeRoots : exteriorRoots (exchangeLine φ) ⟶
    (prodLift (prodSnd _ _) (prodFst _ _)).comp (exteriorRoots φ) where
  app := exchangeRootsHom φ
  naturality P Q m := by
    refine SquareRootPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (AddMonoidHom.ext fun z => ?_)
    induction z using exteriorRoots_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add z w hz hw =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hw).trans (map_add _ _ _).symm)
    | times s x => rfl
  isHomLift' P := IsHomLift.of_fac' _ _ _ ((exteriorRoots (exchangeLine φ)).w_obj P)
    (((prodLift (prodSnd _ _) (prodFst _ _)).comp (exteriorRoots φ)).w_obj P) ((W.p.map_id _).trans
      ((eqToHom_refl _ rfl).symm.trans ((eqToHom_trans _ _).symm.trans
        (congrArg (eqToHom ((exteriorRoots (exchangeLine φ)).w_obj P) ≫ ·)
          (Category.id_comp _).symm))))

end SatakeTheory.MainEquivalence

end
