/-
The Reshetikhin–Turaev formula and the evaluation of a framed link in the Kirby colour.
-/
import Canon.Lemmas.Links3.Proofs.ReshetikhinTuraev.ColourEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.LinkValue

/-!
# The Reshetikhin–Turaev formula of a framed link

The proofs give a framed link in space a number, a normalised sum over the colourings of a diagram
by simple objects. The sum is the evaluation of the framed link in the 3-sphere with the Kirby
colour on all components.

## Main results

* `Published3.Links.ColouredLink.linkValue_eq`: the number of a framed link is its evaluation in the
  Kirby colour times the factors of the formula.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon (SimpleClass SpatialFramedLink RibbonCategory IsFusionCategory gaussSumInv)
open Canon.GrothendieckRing (dualClass)
open HandleCalculus (SpatialModel weightedSum linkSum_eq)
open TensorCat (otherTwist)
open scoped Manifold

namespace Published3.Links.ColouredLink

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]
  {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {F : k}

/-- **The number that the Reshetikhin–Turaev formula gives to a framed link** in space is the
evaluation of the link in the 3-sphere with the Kirby colour on all components, times the factors of
the formula. -/
theorem linkValue_eq (D : k) {G : SpatialFramedLink} {a : Fin m ≃ Fin G.numComponents}
    (hG : SpatialModel L G a)
    (h : Published3.ReshetikhinTuraev.IsColourEvaluation k (otherTwist C) L
      (fun _ s => TensorCat.ribbonScalarDim k (otherTwist C) s.out) F) :
    Canon.Modular.linkValue k C D G =
      (D ^ (m + 1))⁻¹ * (gaussSumInv k C / D) ^ ((G.sigmaPos : ℤ) - G.sigmaNeg) * F := by
  obtain rfl : m = G.numComponents := Fin.equiv_iff_eq.1 ⟨a⟩
  obtain ⟨d, hd⟩ := G.exists_isNumberedDiagram
  rw [isColourEvaluation_iff.1 h, linkSum_eq _ hG hd,
    Canon.Modular.linkValue_eq D hd.isComponentLabelled hd.representsFramed,
    Canon.reshetikhinTuraevFormula]
  exact congrArg _ (congrArg (fun W : Fin G.numComponents → SimpleClass C → k => weightedSum W d)
    (funext fun _ => funext fun s => (Canon.qdim_dualClass s).symm.trans
      (TensorCat.qdim_eq_ribbonScalarDim k (TensorCat.isRibbon_otherTwist C) _)))

end Published3.Links.ColouredLink

end
