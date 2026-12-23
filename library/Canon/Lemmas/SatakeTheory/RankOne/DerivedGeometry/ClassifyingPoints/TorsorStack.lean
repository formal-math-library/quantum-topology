import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SectionDescent
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.TorsorEffective
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.TorsorHomDescent

/-!
# The prestack of locally trivial torsors is a classical stack

Torsors under an affine group and their morphisms descend along étale coverings.

## Main results

* `DerivedGeometry.hasClassicalEtaleDescent_torsors`.
-/

universe u

open CategoryTheory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- Morphisms of torsors descend. -/
theorem hasHomDescent_torsors : (ClassicalPrestack.torsors k H).HasHomDescent :=
  fun _ _ _ _ j q₀ q₁ hj hw hd g hg w hgw ↦
    LocallyTrivialTorsor.existsUnique_descendHom j q₀ q₁ hj hw hd g hg w hgw

/-- Cosimplicial torsors descend. -/
theorem hasEffectiveDescent_torsors : (ClassicalPrestack.torsors k H).HasEffectiveDescent :=
  fun t _ ε he hf hε hu ↦ LocallyTrivialTorsor.exists_descendedTorsor t ε he hf
    (fun r ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hε) r) hu

/-- **The prestack of locally trivial torsors has étale descent.** -/
theorem hasClassicalEtaleDescent_torsors :
    HasClassicalEtaleDescent (Over.mk (ClassicalPrestack.torsors k H).pointsProjection) :=
  ClassicalPrestack.hasClassicalEtaleDescent_pointsProjection
    (hasHomDescent_torsors k H) (hasEffectiveDescent_torsors k H)

end SatakeTheory.RankOne.DerivedGeometry
