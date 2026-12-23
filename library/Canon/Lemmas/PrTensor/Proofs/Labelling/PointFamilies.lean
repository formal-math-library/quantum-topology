import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Diagram
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# Families of points of diagrams of spaces

A natural family of points of a diagram of simplicial sets is a natural family of maps from discrete
simplicial sets.  If a part of the diagram contains the points, the maps have values in this part.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Small.UTrans.ofPoints`,
  `BraidedDualizability.BrTensModel.Small.UTrans.ofPoints_app`: the family of maps and its values.
* `BraidedDualizability.BrTensModel.Small.UTrans.ofPartPoints`,
  `BraidedDualizability.BrTensModel.Small.UTrans.app_ofPartPoints`: the family of maps to a part
  that contains the points, and its values.
* `ComparisonTheorems.TCPresentation.IsAlgRowsEmbedding.injective_app`: a `Γ`-object of algebras is such a
  part.
-/

universe a b v u

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace BraidedDualizability.BrTensModel.Small.UTrans

section OfPoints

variable {J : Type u} [Category.{v} J] {V : J ⥤ Type a} {G : J ⥤ SSet.{b}}
  (f : ∀ p, V.obj p → (G.obj p) _⦋0⦌)
  (hf : ∀ ⦃p q : J⦄ (φ : p ⟶ q) (z : V.obj p), f q (V.map φ z) = (G.map φ).app (op ⦋0⦌) (f p z))

/-- A natural family of points of a diagram of simplicial sets, as a family of maps from discrete
simplicial sets. -/
def ofPoints : UTrans (V ⋙ Functor.const SimplexCategoryᵒᵖ) G where
  app p :=
    { app := fun m z => (G.obj p).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (f p z)
      naturality := fun g _ => (Functor.map_comp_apply (G.obj p) _ g _).symm ▸ rfl }
  natural := fun {_ q} φ _ z => (congrArg ((G.obj q).map _) (hf φ z)).trans
    (NatTrans.naturality_apply (G.map φ) _ _).symm

/-- The values of the family of maps. -/
theorem ofPoints_app (p : J) (z : V.obj p) :
    ((ofPoints f hf).app p).app (op ⦋0⦌) z = f p z :=
  (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => (G.obj p).map g.op (f p z))
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
      (Functor.map_id_apply (G.obj p) _ _)

end OfPoints

section Part

variable {n : ℕ} {V : Canon.SegalGamma × (Canon.MultiSimplex n)ᵒᵖ ⥤ Type a}
  {S R : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{b} n} (j : S ⟶ R)
  (hj : ∀ m K, Function.Injective (((j.app m).app K).app (op ⦋0⦌)))
  (f : ∀ p, V.obj p → ((toGammaSpace R).obj p) _⦋0⦌)
  (hf : ∀ ⦃p q : Canon.SegalGamma × (Canon.MultiSimplex n)ᵒᵖ⦄ (φ : p ⟶ q) (z : V.obj p),
    f q (V.map φ z) = ((toGammaSpace R).map φ).app (op ⦋0⦌) (f p z))
  (h : ∀ p z, f p z ∈ Set.range (((toGammaSpaceMap j).app p).app (op ⦋0⦌)))

include hj hf in
/-- The points of a part that give a natural family of points are natural. -/
theorem map_choose ⦃p q : Canon.SegalGamma × (Canon.MultiSimplex n)ᵒᵖ⦄ (φ : p ⟶ q)
    (z : V.obj p) :
    (h q (V.map φ z)).choose = ((toGammaSpace S).map φ).app (op ⦋0⦌) (h p z).choose :=
  hj _ _ ((h q _).choose_spec.trans ((hf φ z).trans
    ((congrArg (((toGammaSpace R).map φ).app (op ⦋0⦌)) (h p z).choose_spec).symm.trans
      (congrArg (fun ψ => ψ.app (op ⦋0⦌) (h p z).choose) ((toGammaSpaceMap j).naturality φ)).symm)))

/-- A natural family of points that a part of a diagram contains, as a family of maps to this
part. -/
def ofPartPoints : UTrans (V ⋙ Functor.const SimplexCategoryᵒᵖ) (toGammaSpace S) :=
  ofPoints (fun p z => (h p z).choose) (map_choose j hj f hf h)

/-- The values of the family of maps to a part. -/
theorem app_ofPartPoints (p : Canon.SegalGamma × (Canon.MultiSimplex n)ᵒᵖ) (z : V.obj p) :
    ((toGammaSpaceMap j).app p).app (op ⦋0⦌)
      (((ofPartPoints j hj f hf h).app p).app (op ⦋0⦌) z) = f p z :=
  (congrArg (((toGammaSpaceMap j).app p).app (op ⦋0⦌))
    (ofPoints_app _ (map_choose j hj f hf h) p z)).trans (h p z).choose_spec

end Part

end BraidedDualizability.BrTensModel.Small.UTrans

/-- The vertices of a `Γ`-object of algebras are points of the ambient `Γ`-object. -/
theorem ComparisonTheorems.TCPresentation.IsAlgRowsEmbedding.injective_app {n m : ℕ}
    {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{b}} {π : 𝒱 ⟶ (Functor.const _).obj InfinityCat.NFin}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{b} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
    (hι : IsAlgRowsEmbedding π ι) (γ : SegalGamma) (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    Function.Injective (((ι.app γ).app K).app (op ⦋0⦌)) := by
  have := (hι γ K.unop).1
  exact (mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 this) (op ⦋0⦌))
