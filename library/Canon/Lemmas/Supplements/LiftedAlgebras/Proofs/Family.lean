import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianLiftImage

/-!
# Composite algebras with points

Let `q : V ⟶ N(Fin_*)` be a symmetric monoidal infinity-category with good relative tensor products
and `w : W ⟶ V` a coCartesian fibration which is symmetric monoidal over `N(Fin_*)`.  A *lifted
algebra* is an algebra of `W` over a composite algebra of `V` all of whose structure maps are
coCartesian over those of `V`.  The maps of lifted algebras are all maps over maps of algebras.  For
pairs of a category `M` and an object of it the points of an algebra are its unit and those of a
bimodule are arbitrary.

## Main definitions

* `Supplements.IsMonoidalFibration q w`: the assumptions on `w`.
* `Supplements.IsMonoidalFibration.liftedAlgebras`: the `Γ`-object of lifted algebras.
* `Supplements.IsMonoidalFibration.forget`: its map to the `Γ`-object of composite algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

/-- A coCartesian fibration `w` over a symmetric monoidal infinity-category with good relative
tensor products is symmetric monoidal. -/
structure IsMonoidalFibration {V W : SSet.{u}} (q : V ⟶ NFin.{u}) (w : W ⟶ V) : Prop where
  base : InfinityCat.IsSymmetricMonoidal q
  good : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r
  fibration : IsCoCartesianFibration w
  total : InfinityCat.IsSymmetricMonoidal (w ≫ q)

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}

/-- The fibration is a symmetric monoidal functor. -/
theorem IsMonoidalFibration.isCoCartesianEdge_app (h : IsMonoidalFibration q w) (e : W _⦋1⦌)
    (he : IsCoCartesianEdge (w ≫ q) e) : IsCoCartesianEdge q (w.app _ e) := by
  have := h.base.isCoCartesianFibration.1
  have := h.total.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  obtain ⟨f, hf₁, hfq, hf⟩ := h.base.isCoCartesianFibration.2 (w.app _ (W.δ 1 e))
    ((w ≫ q).app _ e) (by rw [← SSet.δ_naturality_apply]; rfl)
  obtain ⟨e₀, he₁, hew, he₀⟩ := h.fibration.2 (W.δ 1 e) f hf₁
  exact isCoCartesianEdge_app_of_lift w he (he₀.comp_of_app (hew.symm ▸ hf)) (hew.symm ▸ hf)
    he₁.symm ((congrArg (q.app _) hew).trans hfq)

variable {n : ℕ}

/-- The map of two variables of a map to a power. -/
abbrev powerValues (q : V ⟶ NFin.{u}) (k : SegalGamma) {O : SSet.{u}}
    (M : O ⟶ (deltaPower q n k : SSet.{u})) : gammaUnder.{u}.obj (op k) ⊗ O ⟶ V :=
  MonoidalClosed.uncurry (M ≫ (deltaPower q n k).ι ≫ fst _ _)

/-- Restriction of a map to a power restricts its map of two variables. -/
theorem powerValues_comp (k : SegalGamma) {O O' : SSet.{u}} (F : O' ⟶ O)
    (M : O ⟶ (deltaPower q n k : SSet.{u})) :
    powerValues q k (F ≫ M) = gammaUnder.{u}.obj (op k) ◁ F ≫ powerValues q k M := by
  rw [powerValues, Category.assoc, MonoidalClosed.uncurry_natural_left]

/-- A map of `Γ` restricts the map of two variables of a map to a power. -/
theorem powerValues_comp_deltaPowerMap {k k' : SegalGamma} (f : k ⟶ k') {O : SSet.{u}}
    (M : O ⟶ (deltaPower q n k : SSet.{u})) :
    powerValues q k' (M ≫ deltaPowerMap q n f) =
      gammaUnder.{u}.map f.op ▷ O ≫ powerValues q k M := by
  rw [powerValues, Category.assoc, deltaPowerMap_ι_assoc, whiskerRight_fst,
    ← MonoidalClosed.uncurry_pre_app]
  simp only [Category.assoc]

/-- Forgetting points composes the map of two variables with the fibration. -/
theorem powerValues_comp_deltaPowerPush {r : W ⟶ NFin.{u}} (hw : w ≫ q = r)
    (hc : ∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge q (w.app _ e)) (k : SegalGamma)
    {O : SSet.{u}} (M : O ⟶ (deltaPower r n k : SSet.{u})) :
    powerValues q k (M ≫ deltaPowerPush hw hc n k) = powerValues r k M ≫ w := by
  rw [powerValues, Category.assoc, deltaPowerPush_ι_assoc, whiskerRight_fst,
    ← MonoidalClosed.uncurry_natural_right]
  simp only [Category.assoc]

namespace IsMonoidalFibration

variable (h : IsMonoidalFibration q w)

/-- The map of powers that forgets points. -/
abbrev push (n : ℕ) (k : SegalGamma) :
    (deltaPower (w ≫ q) n k : SSet.{u}) ⟶ (deltaPower q n k : SSet.{u}) :=
  deltaPowerPush rfl h.isCoCartesianEdge_app n k

/-- An algebra with points is *lifted* if the algebra without them is composite and its structure
maps keep the points. -/
def IsLifted (k : SegalGamma) (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ (deltaPower (w ≫ q) n k : SSet.{u})) : Prop :=
  DeltaAlg.IsComposite (deltaPower.proj q n k) I (M ≫ h.push n k) ∧
    ∀ e, IsCoCartesianEdge w ((powerValues (w ≫ q) k M).app (op ⦋1⦌) e)

/-- Restrictions of lifted algebras are lifted. -/
theorem predStable_isLifted (hn : 1 ≤ n) (k : SegalGamma) :
    PredStable (deltaPower.proj (w ≫ q) n k) (h.IsLifted k) := by
  intro I J f M hM hP
  refine ⟨(exists_predStable_deltaPower h.base hn h.good).1 k f (M ≫ h.push n k)
    (by rw [Category.assoc, deltaPowerPush_proj, hM]) hP.1, fun e => ?_⟩
  exact (congrArg (fun a => IsCoCartesianEdge w (a.app _ e))
    (powerValues_comp (q := w ≫ q) k _ M)).mpr (hP.2 _)

/-- The maps of `Γ` keep lifted algebras. -/
theorem isLifted_comp_deltaPowerMap (hn : 1 ≤ n) {k k' : SegalGamma} (f : k ⟶ k')
    (I : Fin n → SimplexCategory) (M : NDelta.over.{u} I ⟶ (deltaPower (w ≫ q) n k : SSet.{u}))
    (hM : M ≫ deltaPower.proj (w ≫ q) n k = NDelta.overProj.{u} I) (hP : h.IsLifted k I M) :
    h.IsLifted k' I (M ≫ deltaPowerMap (w ≫ q) n f) := by
  refine ⟨?_, fun e => ?_⟩
  · rw [Category.assoc, deltaPowerMap_comp_deltaPowerPush, ← Category.assoc]
    exact (exists_predStable_deltaPower h.base hn h.good).2 f I (M ≫ h.push n k)
      (by rw [Category.assoc, deltaPowerPush_proj, hM]) hP.1
  · rw [powerValues_comp_deltaPowerMap]
    exact hP.2 _

variable (hn : 1 ≤ n)

/-- **The `Γ`-object of lifted algebras**, bimodules and so on, with all maps between them. -/
def liftedAlgebras : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  predFamily (X := deltaPowerFunctor (w ≫ q) n) (π := fun k => deltaPower.proj (w ≫ q) n k)
    (fun f => deltaPowerMap_proj (w ≫ q) n f) (h.predStable_isLifted hn)
    (h.isLifted_comp_deltaPowerMap hn)

/-- The `Γ`-object of composite algebras. -/
def algebras : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  predFamily (X := deltaPowerFunctor q n) (π := fun k => deltaPower.proj q n k)
    (fun f => deltaPowerMap_proj q n f) (exists_predStable_deltaPower h.base hn h.good).1
    (exists_predStable_deltaPower h.base hn h.good).2

/-- The map that forgets points. -/
def forget : h.liftedAlgebras hn ⟶ h.algebras hn :=
  predFamilyMap (X := deltaPowerFunctor (w ≫ q) n) (X' := deltaPowerFunctor q n)
    (fun f => deltaPowerMap_proj (w ≫ q) n f) (h.predStable_isLifted hn)
    (h.isLifted_comp_deltaPowerMap hn) (fun f => deltaPowerMap_proj q n f)
    (exists_predStable_deltaPower h.base hn h.good).1
    (exists_predStable_deltaPower h.base hn h.good).2
    { app := h.push n
      naturality := fun _ _ f => deltaPowerMap_comp_deltaPowerPush rfl h.isCoCartesianEdge_app n f }
    (fun k => deltaPowerPush_proj rfl h.isCoCartesianEdge_app n k) fun _ _ _ _ hP => hP.1

end IsMonoidalFibration

end Supplements

end
