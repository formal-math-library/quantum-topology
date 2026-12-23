/-
The endofunctors of a composite given by the outer centres are induced.
-/
import Canon.Lemmas.TensorCat.CentreFunctor.BimoduleEnd
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.TensorCat.TC.Composite

/-!
# The outer centres on a composite

For a composite `c` presenting `P` as `M ⊠_B N`, a central object `a` of `A` and a central object
`z` of `C`:

* `TensorCat.FinBimodCat.Composite.isInducedIso_actCenter`: `a ⊙ₗ -` on `P` is induced by
  `a ⊙ₗ -` on `M` and the identity of `N`.
* `TensorCat.FinBimodCat.Composite.isInducedIso_actCenterRight`: `- ⊙ᵣ z` on `P` is induced by
  the identity of `M` and `- ⊙ᵣ z` on `N`.
* `TensorCat.FinBimodCat.Composite.isInducedIso_outerCentre`: hence so is
  `p ↦ (a ⊙ₗ p) ⊙ᵣ z`.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)

section Generic

variable {E : Type*} [Category* E] [MonoidalCategory E] {X Y : Type*} [Category* X] [Category* Y]

/-- A left linear functor exchanges two objects through the half-braiding of one of them. -/
theorem actCenter_lineator [MonoidalLeftAction E X] [MonoidalLeftAction E Y]
    (T : X ⥤ Y)
    [T.LeftLinear E] (a : Center E) (x : E) (m : X) :
    a.1 ⊴ₗ δₗ T x m ≫
        ((αₗ a.1 x (T.obj m)).inv ≫ (a.2.β x).hom ⊵ₗ T.obj m ≫ (αₗ x a.1 (T.obj m)).hom) ≫
          x ⊴ₗ μₗ T a.1 m =
      μₗ T a.1 (x ⊙ₗ m) ≫
        T.map ((αₗ a.1 x m).inv ≫ (a.2.β x).hom ⊵ₗ m ≫ (αₗ x a.1 m).hom) ≫
          δₗ T x (a.1 ⊙ₗ m) := by
  rw [← cancel_epi (δₗ T a.1 (x ⊙ₗ m)), Functor.LeftLinear.δₗ_comp_μₗ_assoc,
    ← cancel_mono (x ⊴ₗ δₗ T a.1 m)]
  simp only [Category.assoc, Functor.map_comp]
  rw [← δₗ_associativity, δₗ_naturality_left_assoc, ← reassoc_of% δₗ_associativity_inv,
    ← MonoidalLeftAction.actionHomRight_comp, Functor.LeftLinear.μₗ_comp_δₗ]
  simp

/-- A right linear functor exchanges two objects through the half-braiding of one of them. -/
theorem actCenterRight_lineator [MonoidalRightAction E X] [MonoidalRightAction E Y] (T : X ⥤ Y)
    [T.RightLinear E] (z : Center E) (n : X) (e : E) :
    δᵣ T n e ⊵ᵣ z.1 ≫
        ((αᵣ (T.obj n) e z.1).inv ≫ T.obj n ⊴ᵣ (z.2.β e).inv ≫ (αᵣ (T.obj n) z.1 e).hom) ≫
          μᵣ T n z.1 ⊵ᵣ e =
      μᵣ T (n ⊙ᵣ e) z.1 ≫
        T.map ((αᵣ n e z.1).inv ≫ n ⊴ᵣ (z.2.β e).inv ≫ (αᵣ n z.1 e).hom) ≫
          δᵣ T (n ⊙ᵣ z.1) e := by
  rw [← cancel_epi (δᵣ T (n ⊙ᵣ e) z.1), Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
    ← cancel_mono (δᵣ T n z.1 ⊵ᵣ e)]
  simp only [Category.assoc, Functor.map_comp]
  rw [← δᵣ_associativity, δᵣ_naturality_right_assoc, ← reassoc_of% δᵣ_associativity_inv,
    ← MonoidalRightAction.comp_actionHomLeft, Functor.RightLinear.μᵣ_comp_δᵣ]
  simp

end Generic

section Lineators

variable (x : A.carrier) (y : C.carrier)

/-- The left lineator of the composite is natural in both arguments of the product. -/
theorem μₗ_natural {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
    x ⊴ₗ ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
        μₗ (c.functor.functor.flip.obj n') x m' =
      μₗ (c.functor.functor.flip.obj n) x m ≫ (c.functor.functor.map (x ⊴ₗ f)).app n ≫
        (c.functor.functor.obj (x ⊙ₗ m')).map g := by
  obtain ⟨h1, -⟩ := c.isBimoduleBalanced
  rw [← cancel_epi (δₗ (c.functor.functor.flip.obj n) x m),
    Functor.LeftLinear.δₗ_comp_μₗ_assoc]
  change δₗ (c.functor.functor.flip.obj n) x m ≫
    x ⊴ₗ ((c.functor.functor.flip.obj n).map f ≫ (c.functor.functor.obj m').map g) ≫ _ = _
  rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, ← δₗ_naturality_right_assoc,
    ← reassoc_of% h1, Functor.LeftLinear.δₗ_comp_μₗ]
  simp

/-- The left lineator of the composite commutes with the balancing. -/
theorem μₗ_balancing (m : M.carrier) (d : B.carrier) (n : N.carrier) :
    x ⊴ₗ (c.functor.balancing m d n).hom ≫ μₗ (c.functor.functor.flip.obj (d ⊙ₗ n)) x m =
      μₗ (c.functor.functor.flip.obj n) x (m ⊙ᵣ d) ≫
        (c.functor.functor.map (BimoduleCategory.middleAssocIso x m d).inv).app n ≫
          (c.functor.balancing (x ⊙ₗ m) d n).hom := by
  obtain ⟨-, -, -, h4, -⟩ := c.isBimoduleBalanced
  rw [← cancel_mono (δₗ (c.functor.functor.flip.obj (d ⊙ₗ n)) x m)]
  simp only [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ]
  rw [h4, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact (Category.comp_id _).trans
    (Functor.LeftLinear.μₗ_comp_δₗ_assoc (c.functor.functor.flip.obj n) x (m ⊙ᵣ d) _).symm

/-- The left lineator commutes with the right one, up to the middle associator. -/
theorem μₗ_δᵣ (m : M.carrier) (n : N.carrier) :
    x ⊴ₗ δᵣ (c.functor.functor.obj m) n y ≫
        (BimoduleCategory.middleAssocIso x ((c.functor.functor.obj m).obj n) y).inv ≫
          μₗ (c.functor.functor.flip.obj n) x m ⊵ᵣ y =
      μₗ (c.functor.functor.flip.obj (n ⊙ᵣ y)) x m ≫
        δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n y := by
  obtain ⟨-, -, h3, -, -⟩ := c.isBimoduleBalanced
  rw [← cancel_epi (δₗ (c.functor.functor.flip.obj (n ⊙ᵣ y)) x m), reassoc_of% h3,
    Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
    Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft]
  exact (Category.comp_id _).trans
    (Functor.LeftLinear.δₗ_comp_μₗ_assoc (c.functor.functor.flip.obj (n ⊙ᵣ y)) x m _).symm

/-- The right lineator of the composite is natural in both arguments of the product. -/
theorem μᵣ_natural {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
    ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ⊵ᵣ y ≫
        μᵣ (c.functor.functor.obj m') n' y =
      μᵣ (c.functor.functor.obj m) n y ≫ (c.functor.functor.map f).app (n ⊙ᵣ y) ≫
        (c.functor.functor.obj m').map (g ⊵ᵣ y) := by
  obtain ⟨-, h2, -, -, -⟩ := c.isBimoduleBalanced
  rw [← cancel_epi (δᵣ (c.functor.functor.obj m) n y),
    Functor.RightLinear.δᵣ_comp_μᵣ_assoc, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    ← reassoc_of% h2, ← δᵣ_naturality_left_assoc, Functor.RightLinear.δᵣ_comp_μᵣ,
    Category.comp_id]

/-- The right lineator of the composite commutes with the balancing, up to the middle associator. -/
theorem μᵣ_balancing (m : M.carrier) (d : B.carrier) (n : N.carrier) :
    (c.functor.balancing m d n).hom ⊵ᵣ y ≫ μᵣ (c.functor.functor.obj m) (d ⊙ₗ n) y ≫
        (c.functor.functor.obj m).map (BimoduleCategory.middleAssocIso d n y).hom =
      μᵣ (c.functor.functor.obj (m ⊙ᵣ d)) n y ≫ (c.functor.balancing m d (n ⊙ᵣ y)).hom := by
  obtain ⟨-, -, -, -, h5⟩ := c.isBimoduleBalanced
  rw [← cancel_epi (δᵣ (c.functor.functor.obj (m ⊙ᵣ d)) n y), ← reassoc_of% h5,
    Functor.RightLinear.δᵣ_comp_μᵣ_assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The right lineator commutes with the inverse of the left one, up to the middle associator. -/
theorem δₗ_μᵣ (m : M.carrier) (n : N.carrier) :
    δₗ (c.functor.functor.flip.obj n) x m ⊵ᵣ y ≫
        (BimoduleCategory.middleAssocIso x ((c.functor.functor.obj m).obj n) y).hom ≫
          x ⊴ₗ μᵣ (c.functor.functor.obj m) n y =
      μᵣ (c.functor.functor.obj (x ⊙ₗ m)) n y ≫
        δₗ (c.functor.functor.flip.obj (n ⊙ᵣ y)) x m := by
  obtain ⟨-, -, h3, -, -⟩ := c.isBimoduleBalanced
  rw [← cancel_epi (δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n y), ← reassoc_of% h3,
    ← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.δᵣ_comp_μᵣ]
  exact ((congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_id _ _)).trans
    (Category.comp_id _)).trans
      (Functor.RightLinear.δᵣ_comp_μᵣ_assoc (c.functor.functor.obj (x ⊙ₗ m)) n y _).symm

/-- The functor takes an identity in the first argument to the identity. -/
theorem map_id_app_comp {m : M.carrier} {n : N.carrier} {p : P.carrier}
    (f : (c.functor.functor.obj m).obj n ⟶ p) :
    (c.functor.functor.map (𝟙 m)).app n ≫ f = f := by
  simp

end Lineators

/-- The comparison for `a ⊙ₗ -`: the left lineator of the universal functor. -/
def actCenterComparison (a : Center A.carrier) (m : M.carrier) (n : N.carrier) :
    (P.actCenterObj a).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c.functor.functor.obj ((M.actCenterObj a).toFunctor.obj m)).obj
        ((𝟙 N : N ⟶ N).toFunctor.obj n) :=
  Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) a.1 m

/-- `a ⊙ₗ -` on the composite is induced by `a ⊙ₗ -` and the identity. -/
theorem isInducedIso_actCenter (a : Center A.carrier) :
    c.IsInducedIso c (M.actCenterObj a) (𝟙 N) (P.actCenterObj a) (c.actCenterComparison a) := by
  refine ⟨fun f g => c.μₗ_natural a.1 f g, fun m d n => ?_, fun x m n => ?_, fun m n x => ?_⟩
  · refine Eq.trans ?_ (c.μₗ_balancing a.1 m d n)
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _))
  · exact actCenter_lineator (c.functor.functor.flip.obj n) a x m
  · refine (c.μₗ_δᵣ a.1 x m n).trans ?_
    exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.id_comp _)).symm

/-- The comparison for `- ⊙ᵣ z`: the right lineator of the universal functor. -/
def actCenterRightComparison (z : Center C.carrier) (m : M.carrier) (n : N.carrier) :
    (P.actCenterRightObj z).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c.functor.functor.obj ((𝟙 M : M ⟶ M).toFunctor.obj m)).obj
        ((N.actCenterRightObj z).toFunctor.obj n) :=
  Functor.RightLinear.μᵣIso (c.functor.functor.obj m) n z.1

/-- `- ⊙ᵣ z` on the composite is induced by the identity and `- ⊙ᵣ z`. -/
theorem isInducedIso_actCenterRight (z : Center C.carrier) :
    c.IsInducedIso c (𝟙 M) (N.actCenterRightObj z) (P.actCenterRightObj z)
      (c.actCenterRightComparison z) := by
  refine ⟨fun f g => c.μᵣ_natural z.1 f g, fun m d n => ?_, fun x m n => ?_, fun m n x => ?_⟩
  · exact (c.μᵣ_balancing z.1 m d n).trans (congrArg (_ ≫ ·) (c.map_id_app_comp _).symm)
  · exact (c.δₗ_μᵣ x z.1 m n).trans (congrArg (_ ≫ ·) (c.map_id_app_comp _).symm)
  · exact actCenterRight_lineator (c.functor.functor.obj m) z n x

/-- The comparison for `p ↦ (a ⊙ₗ p) ⊙ᵣ z`. -/
def outerCentreComparison (a : Center A.carrier) (z : Center C.carrier) (m : M.carrier)
    (n : N.carrier) :
    (P.actCenterObj a ≫ P.actCenterRightObj z).toFunctor.obj
        ((c.functor.functor.obj m).obj n) ≅
      (c.functor.functor.obj ((M.actCenterObj a ≫ 𝟙 M).toFunctor.obj m)).obj
        ((𝟙 N ≫ N.actCenterRightObj z).toFunctor.obj n) :=
  (P.actCenterRightObj z).toFunctor.mapIso (c.actCenterComparison a m n) ≪≫
    c.actCenterRightComparison z ((M.actCenterObj a).toFunctor.obj m) n

/-- `p ↦ (a ⊙ₗ p) ⊙ᵣ z` on the composite is induced by `a ⊙ₗ -` and `- ⊙ᵣ z`. -/
theorem isInducedIso_outerCentre (a : Center A.carrier) (z : Center C.carrier) :
    c.IsInducedIso c (M.actCenterObj a ≫ 𝟙 M) (𝟙 N ≫ N.actCenterRightObj z)
      (P.actCenterObj a ≫ P.actCenterRightObj z) (c.outerCentreComparison a z) :=
  IsInducedFunctorIso.comp (c.isInducedIso_actCenter a) (c.isInducedIso_actCenterRight z)

end TensorCat.FinBimodCat.Composite
