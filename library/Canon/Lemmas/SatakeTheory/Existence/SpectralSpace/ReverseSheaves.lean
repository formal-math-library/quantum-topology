import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily
import Canon.Lemmas.SatakeTheory.Existence.FamilyReversal
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Reverse

/-!
# Sheaves on the spaces of tuples do not see the orders of operations

An involution of spaces over the operations that turns the orders round gives one of the sheaves on
these spaces.  For the spaces of tuples with a point for each class of labels it exists, and it
fixes the sheaves over operations without orders.

## Main definitions

* `SatakeTheory.reverseSheaves g hω ha`: the involution of sheaves.
* `SatakeTheory.spectralReversal X W`: the involution for the spaces of tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

section

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {a : W ⟶ animatedAlgebras k} {g : W ⟶ W} (hω : g ≫ ω = ω ≫ nerveMap reverseOperation)
  (ha : g ≫ a = a)

@[reassoc]
theorem dgPointsOverMap_fst : dgPointsOverMap g ha ≫ pullback.fst a (toAnimated k) =
    pullback.fst a (toAnimated k) ≫ g :=
  pullback.lift_fst _ _ _

theorem dgPointsOverMap_snd : dgPointsOverMap g ha ≫ pullback.snd a (toAnimated k) =
    pullback.snd a (toAnimated k) :=
  pullback.lift_snd _ _ _

theorem dgPointsOverMap_comp_self (hg : g ≫ g = 𝟙 W) :
    dgPointsOverMap g ha ≫ dgPointsOverMap g ha = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, dgPointsOverMap_fst, dgPointsOverMap_fst_assoc, hg, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, dgPointsOverMap_snd, dgPointsOverMap_snd, Category.id_comp]

/-- The involution of sheaves on spaces over the operations. -/
def reverseSheaves : sheafFamily ω a ⟶ sheafFamily ω a :=
  reverseFamily (moduleFamilyProj k) (dgPointsOverMap g ha)
    (by rw [dgPointsOverMap_fst_assoc, hω, Category.assoc]) (dgPointsOverMap_snd ha)

/-- The involution lies over the one that turns the orders of operations round. -/
theorem reverseSheaves_proj : reverseSheaves hω ha ≫ sheafFamily.proj ω a =
    sheafFamily.proj ω a ≫ nerveMap reverseOrders :=
  reverseFamily_proj _ _ _ _

theorem reverseSheaves_comp_self (hg : g ≫ g = 𝟙 W) :
    reverseSheaves hω ha ≫ reverseSheaves hω ha = 𝟙 _ :=
  reverseFamily_comp_self _ _ _ (dgPointsOverMap_comp_self ha hg)

/-- Sheaves over chains without orders are fixed. -/
theorem reverseSheaves_app_eq (hfix : ∀ {m : SimplexCategoryᵒᵖ} (w : W.obj m),
      (nerveMap reverseOperation).app m (ω.app m w) = ω.app m w → g.app m w = w)
    {d : SimplexCategoryᵒᵖ} (x : (sheafFamily ω a).obj d)
    (h : (nerveMap reverseOrders).app d ((sheafFamily.proj ω a).app d x) =
      (sheafFamily.proj ω a).app d x) : (reverseSheaves hω ha).app d x = x :=
  reverseFamily_app_eq _ _ _ _ h fun w hw => variablePower.pullbackPoint_ext _ _
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsOverMap_fst ha) _) w).trans
      (hfix _ hw)) (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsOverMap_snd ha) _) w)

end

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  [SSet.Quasicategory (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))]

/-- **The involution for the spaces of tuples with a point for each class of labels.** -/
def spectralReversal : OrderReversal (indexFunctor
    (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))) :=
  familyReversal
    (reverseSheaves_proj (reverseSpectral_toOperation X W) (reverseSpectral_toAlgebras X W))
    (reverseSheaves_comp_self _ _ (reverseSpectral_comp_self X W))
    (reverseSheaves_app_eq _ _ fun {m} _ h => reverseSpectral_app_eq (n := m.unop.len) h)

end SatakeTheory

end
