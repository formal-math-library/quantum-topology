/-
Invertible bimodule categories over a fusion category are semisimple.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily
import Canon.Lemmas.TensorCat.KongZheng.Composites.Semisimple
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.Picard.BrauerPicard

/-!
# Invertible bimodule categories over fusion categories

* `TensorCat.FinBimodCat.IsInvertible.isSemisimple`: an invertible bimodule category over a
  fusion category is semisimple, being a retract through `C` by `X ↦ (X ⊠ W) ⊙ Y` for a
  generator `W ⊠ Y → 𝟙` of its inverse.
* `TensorCat.FinBimodCat.IsInvertible.isExactModuleCategory`: so it is an exact module category.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace FinBimodCat.IsInvertible

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- An invertible bimodule category over a fusion category is semisimple. -/
theorem isSemisimple (hC : IsFusion k C.carrier) {M : FinBimodCat k C C} (hM : M.IsInvertible) :
    IsSemisimple M.carrier := by
  have := hC
  obtain ⟨N, ⟨cP⟩, ⟨cQ⟩⟩ := hM
  obtain ⟨a, -, ⟨-, -, -, -, e, he, -⟩, -, -⟩ := Composite.exists_isAssociator cP
    (Composite.leftUnit M) cQ (Composite.rightUnit M)
  obtain ⟨W, Y, π₀, hπ⟩ := cQ.exists_epi_pure (𝟙_ C.carrier : (regular C).carrier)
  let q : C.carrier := (cQ.functor.functor.obj W).obj Y
  let π : q ⟶ 𝟙_ C.carrier := π₀
  have : Epi π := hπ
  have : IsSplitEpi π := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π
  let F : M.carrier ⥤ C.carrier := cP.functor.functor.flip.obj W
  let H : C.carrier ⥤ M.carrier :=
    (Composite.leftUnit M).functor.functor.flip.obj Y ⋙ a.toFunctor
  let Φ : C.carrier ⥤ M.carrier ⥤ M.carrier := (Composite.rightUnit M).functor.functor.flip
  let u : 𝟭 M.carrier ≅ Φ.obj (𝟙_ C.carrier) :=
    NatIso.ofComponents (fun X => (MonoidalRightAction.actionUnitIso X).symm)
      (fun {X X'} f => (MonoidalRightAction.actionUnitIso_inv_naturality f).symm)
  let t : F ⋙ H ≅ Φ.obj q :=
    NatIso.ofComponents (fun X => e X W Y) (fun {X X'} f => by
      have h := he f (𝟙 W) (𝟙 Y)
      simp only [CategoryTheory.Functor.map_id, Category.comp_id, NatTrans.id_app] at h
      exact h)
  have : PreservesFiniteColimits F := by
    obtain ⟨-, -, h⟩ := cP.functor.isRightExactBilinear.2 W
    exact h
  refine isSemisimple_of_retract_comp k F H
    (u.hom ≫ Φ.map (section_ π) ≫ t.inv) (t.hom ≫ Φ.map π ≫ u.inv) ?_
  have e₁ : Φ.map (section_ π) ≫ Φ.map π = 𝟙 _ := by
    rw [← Functor.map_comp, IsSplitEpi.id π, CategoryTheory.Functor.map_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% e₁, Iso.hom_inv_id]

/-- An invertible bimodule category over a fusion category is an exact module category. -/
theorem isExactModuleCategory (hC : IsFusion k C.carrier) {M : FinBimodCat k C C}
    (hM : M.IsInvertible) : IsExactModuleCategory k C.carrier M.carrier := by
  have := hC
  have := hM.isSemisimple hC
  have := actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  exact isExactModuleCategory_of_isSemisimple k C.carrier M.carrier

end FinBimodCat.IsInvertible

end TensorCat

end
