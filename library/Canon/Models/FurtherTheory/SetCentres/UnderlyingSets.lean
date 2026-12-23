import Canon.Lemmas.ChainFactorization.ModuleInclusion
import Canon.Lemmas.FurtherTheory.SetCentres.CoCartesianPoints
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Models.FurtherTheory.SetCentres.SmashSlices

/-!
# Algebras over the little cubes in sets

An algebra over the little cubes in sets has an underlying set, its value at one cube.  Its value
at several cubes is the product.

## Main definitions and results

* `FurtherTheory.SetCentres.algebraSet B`: the underlying set of `B`.
* `FurtherTheory.SetCentres.IsFamilyAlgebra.isSegal`: the values at several cubes.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

variable {n : ℕ}

/-- A map to the families of sets that is an algebra over the unions of cubes. -/
structure IsFamilyAlgebra (β : nerve (RectFam.{1} n) ⟶ nerve TypeProd) : Prop where
  /-- It lies over the set of members. -/
  over : β ≫ TypeProd.proj = nerveMap (RectFam.index n)
  /-- It sends coCartesian morphisms to coCartesian ones. -/
  coCartesian {K K' : RectFam.{1} n} (g : K ⟶ K') : rectCoCartesian n g →
    IsCoCartesianEdge TypeProd.proj (β.app _ (ComposableArrows.mk₁ g))

/-- The module colour as a point over pointed finite sets. -/
def moduleVertex : (Δ[0] : SSet.{1}) ⟶ NFin.{1} :=
  SSet.const (nerveEquiv.symm ModuleFamily.module.{1}) ≫ moduleEnvelope

variable {β : nerve (RectFam.{1} n) ⟶ nerve TypeProd}

/-- An algebra lies over the smash product with the module colour. -/
theorem IsFamilyAlgebra.snd_over (h : IsFamilyAlgebra β) :
    (snd Δ[0] (nerve (RectFam.{1} n)) ≫ β) ≫ TypeProd.proj =
      smashProj moduleVertex (nerveMap (RectFam.index n)) := by
  rw [Category.assoc, h.over]
  exact congrArg (snd Δ[0] (nerve (RectFam.{1} n)) ≫ ·)
    (moduleInclusion_comp_smashProj (nerveMap (RectFam.index n))).symm

/-- The value of an algebra at several cubes is the product. -/
theorem IsFamilyAlgebra.isSegal (h : IsFamilyAlgebra β) :
    IsSegal (RectFam.index n) (rectCoCartesian n) (functorOfNerveMap β ⋙ total) :=
  isSegal_slice h.snd_over _ (stdSimplex.obj₀Equiv.symm 0) fun _ hf => h.coCartesian _ hf

variable (B : (FunTensor (cubeFamilies.proj.{1} n) TypeProd.proj : SSet.{1}) _⦋0⦌)

/-- An algebra over the little cubes as a map from the families of unions of cubes. -/
abbrev familyAlgebra : nerve (RectFam.{1} n) ⟶ nerve TypeProd :=
  rectNerve n ≫ (homVertexEquiv _ (nerve TypeProd)).symm B.1

/-- An algebra is symmetric monoidal. -/
theorem isFamilyAlgebra_familyAlgebra : IsFamilyAlgebra (familyAlgebra B) where
  over := by
    rw [Category.assoc, ((vertex_mem_fullSubcomplex_iff _).1 B.2.2).1, rectNerve_comp_proj]
  coCartesian _ hg := ((vertex_mem_fullSubcomplex_iff _).1 B.2.2).2 _ hg

/-- The underlying set of an algebra over the little cubes: its value at one cube. -/
abbrev algebraSet : Type :=
  total.obj ((functorOfNerveMap (familyAlgebra B)).obj (RectFam.cubes fun _ : Fin 1 => 1))

end FurtherTheory.SetCentres

end
