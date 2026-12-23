import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowAlgebras
import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization.CoreEquivalence
import Canon.Lemmas.HigherCat.AlgDeltaUnique
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.PointedMorita.Proofs.GridRestriction
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# Spaces of chains of maps between constructible factorization algebras

A natural map between diagrams of infinity-categories that is an equivalence at every level gives a
natural weak equivalence of the spaces of chains.  The levels of the `Γ`-object of composite
algebras are such spaces of chains: they are weakly equivalent to those of every diagram of
infinity-categories of maps out of grids to which restriction to grids is an equivalence.

## Main definitions

* `FactorizationHomology.Stratification.rowAlgToGrids`: restriction of the composite algebras in the
  rows to grids.

## Main results

* `FactorizationHomology.Stratification.areWeaklyEquivalent_chains`
* `FactorizationHomology.Stratification.areWeaklyEquivalent_chains_of_isAlgRowsEmbedding`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory HigherCat
open CobordismProgram ComparisonTheorems.TCPresentation

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- Equivalences of infinity-categories give weak equivalences of spaces of chains. -/
theorem areWeaklyEquivalent_chains {E E' : SegalGamma × Stratification n m ⥤ SSet.{u}} (η : E ⟶ E')
    (h : ∀ x, InfinityCat.IsEquivalence (η.app x)) :
    AreWeaklyEquivalent (chains E) (chains E') :=
  .rel _ _ ⟨Functor.whiskerRight (NatTrans.prod' η (𝟙 (chainIndex n m))) _, fun x => by
    have e : (Functor.whiskerRight (NatTrans.prod' η (𝟙 (chainIndex n m)))
        (Functor.uncurry.obj classifyingSegalSpace)).app x =
          InfinityCat.coreMap ((ihom ((simplices n m).obj (op x))).map (η.app x)) :=
      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
    exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (e ▸ isWeakEquivalence_coreMap_of_isEquivalence ((h x).ihom_map _))⟩

/-- The space of chains of maps in an infinity-category, inside the simplicial set of all maps out
of a simplex. -/
def chainsι (E : SegalGamma × Stratification n m ⥤ SSet.{u}) :
    chains E ⟶ ihomDiagram (simplices n m) E where
  app x := (InfinityCat.core ((ihom _).obj (E.obj x))).ι
  naturality _ _ _ := rfl

/-- Restriction to grids, on the composite algebras of the row at `(0, …, 0)` with their maps in
another row. -/
def rowAlgToGrids (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (x : SegalGamma × Stratification n m) :
    (rowAlg π n x.1 x.2.shape ((rowIndex n m).obj x).unop : SSet.{u}) ⟶
      (ihomDiagram (grids n m) (rowIndex n m ⋙ 𝒱)).obj x :=
  (rowAlg π n x.1 x.2.shape ((rowIndex n m).obj x).unop).ι ≫
    Bridge.rowIncl π n x.1 x.2.shape ((rowIndex n m).obj x).unop ≫ toGrids x _

/-- **The levels of the `Γ`-object of composite algebras are spaces of chains** in the
infinity-categories `T x` of maps out of grids, if restriction to grids is an equivalence from the
composite algebras to `T x`. -/
theorem areWeaklyEquivalent_chains_of_isAlgRowsEmbedding {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
    (hι : IsAlgRowsEmbedding π ι) {T : SegalGamma × Stratification n m ⥤ SSet.{u}}
    {i : T ⟶ ihomDiagram (grids n m) (rowIndex n m ⋙ 𝒱)} (hi : ∀ x, Mono (i.app x))
    (κ : ∀ x : SegalGamma × Stratification n m,
      (rowAlg π n x.1 x.2.shape ((rowIndex n m).obj x).unop : SSet.{u}) ⟶ T.obj x)
    (hκ : ∀ x, κ x ≫ i.app x = rowAlgToGrids π x) (h : ∀ x, InfinityCat.IsEquivalence (κ x)) :
    AreWeaklyEquivalent ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Y) (chains T) := by
  let ε : (𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Y ⟶
      (𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj (rowsAmbient 𝒱 n) :=
    Functor.whiskerLeft _ (Functor.uncurry.map ι)
  let a := ε ≫ rowsAmbientToGrids
  let b := chainsι T ≫ ihomDiagramMap (simplices n m) i
  have hb : ∀ x, Mono (b.app x) := fun x => by
    have := hi x
    have : Mono ((chainsι T).app x) := by
      exact (inferInstance : Mono
        (InfinityCat.core ((ihom ((simplices n m).obj (op x))).obj (T.obj x))).ι)
    have : Mono ((ihomDiagramMap (simplices n m) i).app x) :=
      inferInstanceAs (Mono ((ihom _).map (i.app x)))
    exact mono_comp _ _
  have key : ∀ x, ∃ d : ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Y).obj x ⟶
      (chains T).obj x, d ≫ b.app x = a.app x ∧ HigherCat.IsWeakEquivalence d := fun x => by
    let R := rowAlg π n x.1 x.2.shape ((rowIndex n m).obj x).unop
    let K := (simplices.{u} n m).obj (op x)
    let j := R.ι ≫ Bridge.rowIncl π n x.1 x.2.shape ((rowIndex n m).obj x).unop
    have : Mono j := mono_comp _ _
    have := (ihom K).map_mono j
    let c : (InfinityCat.core ((ihom K).obj (R : SSet.{u})) : SSet.{u}) ⟶
        ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj (rowsAmbient 𝒱 n)).obj x :=
      (InfinityCat.core ((ihom K).obj (R : SSet.{u}))).ι ≫ (ihom K).map j
    have hc : Mono c :=
      mono_comp (InfinityCat.core ((ihom K).obj (R : SSet.{u}))).ι ((ihom K).map j)
    have hr : Subcomplex.range (ε.app x) = Subcomplex.range c :=
      (hι x.1 x.2.index).2.trans (Subcomplex.range_comp ((InfinityCat.core _).ι ≫ (ihom K).map R.ι)
        ((ihom K).map (Bridge.rowIncl π n x.1 x.2.shape ((rowIndex n m).obj x).unop))).symm
    have : Mono (ε.app x) := (hι x.1 x.2.index).1
    obtain ⟨θ, hθ⟩ := exists_iso_comp_eq_of_range_eq _ _ hr
    refine ⟨θ.hom ≫ InfinityCat.coreMap ((ihom K).map (κ x)), ?_, ?_⟩
    · have e : InfinityCat.coreMap ((ihom K).map (κ x)) ≫ b.app x =
          c ≫ rowsAmbientToGrids.app x := by
        have e₁ := InfinityCat.coreMap_ι_assoc ((ihom K).map (κ x)) ((ihom K).map (i.app x))
        have e₂ : (ihom K).map (κ x) ≫ (ihom K).map (i.app x) =
            (ihom K).map j ≫ (ihom K).map (toGrids x _) := by
          rw [← (ihom K).map_comp, ← (ihom K).map_comp, hκ]
          rfl
        exact e₁.trans (congrArg (_ ≫ ·) e₂)
      exact (Category.assoc _ _ _).trans ((congrArg (θ.hom ≫ ·) e).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ rowsAmbientToGrids.app x) hθ)))
    · exact (HigherCat.isWeakEquivalence_of_isIso θ.hom).comp ((Bridge.isWeakEquivalence_iff _).1
        (isWeakEquivalence_coreMap_of_isEquivalence ((h x).ihom_map _)))
  choose d hd hd' using key
  refine .rel _ _ ⟨{ app := d, naturality := fun x y f => (cancel_mono (b.app y)).1 ?_ }, hd'⟩
  rw [Category.assoc, hd, Category.assoc, b.naturality, reassoc_of% hd, a.naturality]

end FactorizationHomology.Stratification
