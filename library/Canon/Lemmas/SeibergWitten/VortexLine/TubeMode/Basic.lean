/-
Definitions and first lemmas: the zero modes of a vortex in a linear tube.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull

/-!
# The zero modes of a vortex in a linear tube: definitions and first lemmas

## Main definitions

* `SeibergWitten.VortexLine.secondPart`: the part `y` of a pair `(x, y)`.
-/

open Complex MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine

section Parts

/-- The part `y` of a pair of quaternions. -/
def secondPart (V : SpinorPair) : EuclideanSpace ℂ (Fin 2) :=
  (pairEquiv.symm V).2

variable (x y x' y' : EuclideanSpace ℂ (Fin 2)) (V : SpinorPair)

theorem pairValue_parts : pairValue (firstPart V) (secondPart V) = V :=
  pairEquiv.apply_symm_apply V

theorem firstPart_zero : firstPart 0 = 0 :=
  congrArg Prod.fst (map_zero pairEquiv.symm)

theorem secondPart_zero : secondPart 0 = 0 :=
  congrArg Prod.snd (map_zero pairEquiv.symm)

theorem norm_pairValue_sq : ‖pairValue x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, sq ‖(pairValue x y).fst‖, sq ‖(pairValue x y).snd‖,
    ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Quaternion.normSq_def']
  simp only [Complex.sq_norm, Complex.normSq_apply, pairValue_components]
  ring

theorem contDiff_firstPart : ContDiff ℝ ∞ firstPart :=
  contDiff_fst.comp pairEquiv.symm.contDiff

theorem contDiff_secondPart : ContDiff ℝ ∞ secondPart :=
  contDiff_snd.comp pairEquiv.symm.contDiff

end Parts

end SeibergWitten.VortexLine
