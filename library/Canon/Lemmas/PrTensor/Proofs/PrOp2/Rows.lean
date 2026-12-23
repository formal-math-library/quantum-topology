/-
The rows of locally presentable linear categories are compatible with geometric realizations.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Fold
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.RowColimits
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.PrTensor.Proofs.PrOp2.TensorColimits

/-!
# The rows of locally presentable linear categories are compatible with geometric realizations

* `PrTensor.PrOp2.isCompatibleRows_realizations`: locally presentable linear categories have
  geometric realizations, the tensor product preserves them in each variable, and they are colimits
  in every row.
* `PrTensor.PrOp2.hasGoodRelativeTensorProducts`: locally presentable linear categories have good
  relative tensor products.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat HigherCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation

noncomputable section

namespace PrTensor.PrOp2

variable (k : Type w) [Field k]

/-- The functor from the infinity-category underlying the first row to the one underlying another
row. -/
def rowFunctor {l : SimplexCategory} (f : l ⟶ ⦋0⦌) :
    (underlying (rowProj k ⦋0⦌) : SSet.{w + 2}) ⟶ (underlying (rowProj k l) : SSet.{w + 2}) :=
  inv (toUnderlying k ⦋0⦌) ≫ (chainNerve (Pr.{w, w, w + 1} k)).map f.op ≫ toUnderlying k l

/-- The functors between the underlying infinity-categories are induced by the maps between the
rows. -/
theorem rowFunctor_comp_ι {l : SimplexCategory} (f : l ⟶ ⦋0⦌) :
    rowFunctor k f ≫ (underlying (rowProj k l)).ι =
      (underlying (rowProj k ⦋0⦌)).ι ≫ (chainNerve (PrOp2.{w} k)).map f.op := by
  refine (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq (toUnderlying k ⦋0⦌)).2 ?_)
  exact (Category.assoc _ _ _).trans (toUnderlying_comp_map f).symm

section

variable {K : SSet.{w + 2}} (hK : ∀ X : Diagrams K (Pr.{w, w, w + 1} k),
  ∃ (L : Pr.{w, w, w + 1} k) (c : X ⟶ Diagrams.const K L), Diagrams.IsBicolimit c ∧ Detects c)
include hK

/-- The tensor product of locally presentable linear categories preserves colimits in each variable,
if the diagrams of their shape have bicolimits that detect cocontinuity. -/
theorem isCompatibleWithColimitsOfShape_rowProj :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{w + 2}) (rowProj k ⦋0⦌) := by
  have hp : IsSymmetricMonoidal (rowProj k ⦋0⦌) := isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)
  refine isCompatibleWithColimitsOfShape_of_fold hp ((hasColimitsOfShape_chainNerve fun X =>
    let ⟨L, c, h⟩ := hK X; ⟨L, c, h.1⟩).of_iso (asIso (toUnderlying k ⦋0⦌))) fun y => ?_
  obtain ⟨z, rfl⟩ := ((isIso_iff_bijective ((toFirstRow k).app _)).1 inferInstance).2 y
  obtain ⟨V, rfl⟩ := exists_cellVertex_eq z
  obtain ⟨F, hF⟩ := hp.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.fold 2)
  choose G hG using fun i => hp.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.rho 2 i)
  refine ⟨inv (toFirstRow k) ≫ pairRow V, F, G, hF, hG, ?_, ?_, fun h x hh => ?_⟩
  · simpa using (areNaturallyEquivalent_pairRow_fst V (hG 0)).comp_left (inv (toFirstRow k))
  · simpa using (areNaturallyEquivalent_pairRow_snd V (hG 1)).comp_left (inv (toFirstRow k))
  · simpa using preservesColimitsOfShape_pairRow V hK hF _ _
      (hh.comp_iso (asIso (toFirstRow k)).symm)

/-- **The rows of locally presentable linear categories are compatible with colimits** of a shape
whose diagrams have bicolimits that detect cocontinuity. -/
theorem isCompatibleRows_of_isBicolimit : IsCompatibleRows K (rowsProj (PrOp2.proj k)) := by
  refine ⟨isCompatibleWithColimitsOfShape_rowProj k hK, fun l => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ m, l = fun _ => m :=
    ⟨l 0, funext fun i => congrArg l (Subsingleton.elim i 0)⟩
  refine ⟨rowFunctor k (toZero (fun _ : Fin 1 => l) 0), rowFunctor_comp_ι k _, fun h y hh => ?_⟩
  exact (preservesColimitsOfShape_chainNerve_map (fun X => let ⟨L, c, h⟩ := hK X; ⟨L, c, h.1⟩)
    _ _ _ (hh.comp_iso (asIso (toUnderlying k ⦋0⦌)).symm)).comp_iso (asIso (toUnderlying k l))

end

/-- The nerve of the opposite of `Δⁿ` is the nerve of a small category. -/
theorem nonempty_nerve_iso_NDelta (n : ℕ) :
    Nonempty (nerve (AsSmall.{w + 2} (AsSmall.{w} (Fin n → SimplexCategory)ᵒᵖ)) ≅
      NDelta.{w + 2} n) := by
  let F : AsSmall.{w + 2} (AsSmall.{w} (Fin n → SimplexCategory)ᵒᵖ) ⥤ (DeltaN.{w + 2} n)ᵒᵖ :=
    { obj x := op (DeltaN.of (AsSmall.down.obj (AsSmall.down.obj x)).unop)
      map f := (show DeltaN.of _ ⟶ DeltaN.of _ from
        (AsSmall.down.map (AsSmall.down.map f)).unop).op }
  let G : (DeltaN.{w + 2} n)ᵒᵖ ⥤ AsSmall.{w + 2} (AsSmall.{w} (Fin n → SimplexCategory)ᵒᵖ) :=
    { obj x := AsSmall.up.obj (AsSmall.up.obj (op x.unop.shape))
      map {x y} f := AsSmall.up.map (AsSmall.up.map
        (show y.unop.shape ⟶ x.unop.shape from f.unop).op) }
  exact ⟨{
    hom := { app := fun d => ↾fun x : ComposableArrows _ _ => (x ⋙ F : ComposableArrows _ _) }
    inv := { app := fun d => ↾fun x : ComposableArrows _ _ => (x ⋙ G : ComposableArrows _ _) }
    hom_inv_id := rfl
    inv_hom_id := rfl }⟩

/-- **The rows of locally presentable linear categories are compatible with geometric
realizations.** -/
theorem isCompatibleRows_realizations :
    IsCompatibleRows (nerve (DeltaCat.{w + 2} 1)ᵒᵖ) (rowsProj (PrOp2.proj k)) := by
  obtain ⟨e⟩ := nonempty_nerve_iso_NDelta.{w} 1
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := isCompatibleRows_of_isBicolimit k
    (exists_isBicolimit_detects (AsSmall.{w} (Fin 1 → SimplexCategory)ᵒᵖ))
  refine ⟨⟨fun Y hY => hasColimitsOfShape_of_iso_shape e.symm (h₁ Y hY),
    fun n Xs Y X r f hr hf i V G hG =>
      preservesColimitsOfShape_of_iso_shape e.symm (h₂ n Xs Y X r f hr hf i V G hG)⟩, fun l => ?_⟩
  obtain ⟨G, hG, hG'⟩ := h₃ l
  exact ⟨G, hG, preservesColimitsOfShape_of_iso_shape e.symm hG'⟩

/-- Locally presentable linear categories have good relative tensor products. -/
theorem hasGoodRelativeTensorProducts {D : SSet.{w + 2}} {r : D ⟶ NDelta.{w + 2} 1}
    (hr : IsDeltaOfSymmetric ((rowsProj (PrOp2.proj k)).app (op (zeroIndex 1))) r) :
    HasGoodRelativeTensorProducts r :=
  have : IsSymmetricMonoidal ((rowsProj (PrOp2.proj k)).app (op (zeroIndex 1))) :=
    isSymmetricMonoidal_rowsProj k _
  hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric (isCompatibleRows_realizations k).1 hr

end PrTensor.PrOp2

end
