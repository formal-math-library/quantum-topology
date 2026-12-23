import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepModification
import Canon.Lemmas.SatakeTheory.HeckeKernel.ChainModification
import Canon.Lemmas.SatakeTheory.ModuleFibre.CurveFunctors

/-!
# The chains over an operation and the Hecke stack

The chains over one operation map to the Hecke stack by two cuts under a node, compatibly with the
bundles at the two cuts and with the points of the labels.

## Main definitions

* `SatakeTheory.HeckeKernel.toHecke`: the morphism to the Hecke stack.

## Main results

* `SatakeTheory.HeckeKernel.toHecke_source`, `SatakeTheory.HeckeKernel.toHecke_modified`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke

open SatakeTheory.ModuleFibre

namespace SatakeTheory.HeckeKernel

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι : Type u} [Fintype ι]
  {ρ : ModuleOperation.{u + 1}} {N : GlobalNode ρ} {l : ι → Fin ρ.tgt.size}

omit [Fintype ι] in
/-- The punctured labels of a node in a chain. -/
theorem nodeAt_punctured_subset (a : (curveFibre X G ρ).obj) (hl : N.punctured ⊆ Set.range l) :
    (nodeAt a N).punctured ⊆ Set.range fun i => labelAt a (l i) := by
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨i, rfl⟩ := hl hj
  exact ⟨i, rfl⟩

/-- Cuts under a node in a chain. -/
theorem cutAt_le_nodeAt (a : (curveFibre X G ρ).obj) {d : GlobalCut ρ} (hd : d.1 ≤ N) :
    (cutAt a d).1 ≤ nodeAt a N :=
  GlobalNode.lift_monotone _ hd

variable {d c : GlobalCut ρ} (hd : d.1 ≤ N) (hc : c.1 ≤ N) (hl : N.punctured ⊆ Set.range l)

/-- The point of the Hecke stack of a chain. -/
def toHeckeObj (a : (curveFibre X G ρ).obj) : HeckePoint X G ι :=
  chainPoint (cutAt_le_nodeAt a hd) (cutAt_le_nodeAt a hc) (nodeAt_punctured_subset a hl)

/-- The morphism of points of the Hecke stack of one of chains. -/
def toHeckeMap {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) :
    toHeckeObj hd hc hl a ⟶ toHeckeObj hd hc hl b :=
  chainPointMap φ.1 (cutAt_le_nodeAt a hd) (cutAt_le_nodeAt a hc)
    (nodeAt_punctured_subset a hl) (cutAt_le_nodeAt b hd) (cutAt_le_nodeAt b hc)
    (nodeAt_punctured_subset b hl) (congrArg Subtype.val (cutAt_lift φ d)).le
    (congrArg Subtype.val (cutAt_lift φ c)).le (nodeAt_lift φ N).le fun i => labelAt_eq φ (l i)

/-- The identity gives the identity. -/
theorem toHeckeMap_id (a : (curveFibre X G ρ).obj) :
    toHeckeMap hd hc hl (𝟙 a) = 𝟙 (toHeckeObj hd hc hl a) :=
  chainPointMap_id _ _ _ _ _ _ _

/-- Composites give composites. -/
theorem toHeckeMap_comp {a b e : (curveFibre X G ρ).obj} (φ : a ⟶ b) (ψ : b ⟶ e) :
    toHeckeMap hd hc hl (φ ≫ ψ) = toHeckeMap hd hc hl φ ≫ toHeckeMap hd hc hl ψ :=
  chainPointMap_comp φ.1 ψ.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **The chains over an operation map to the Hecke stack.** -/
def toHecke : (curveFibre X G ρ).toBasedCategory ⥤ᵇ (heckeStack X G ι).toBasedCategory where
  obj := toHeckeObj hd hc hl
  map := toHeckeMap hd hc hl
  map_id := toHeckeMap_id hd hc hl
  map_comp := toHeckeMap_comp hd hc hl
  w := rfl

/-- **Its first bundle is that at the first cut.** -/
theorem toHecke_source : (toHecke hd hc hl).comp (heckeSource X G ι) = cutFunctor d :=
  rfl

/-- **Its modified bundle is that at the second cut.** -/
theorem toHecke_modified : (toHecke hd hc hl).comp (heckeModified X G ι) = cutFunctor c :=
  rfl

end SatakeTheory.HeckeKernel

end
