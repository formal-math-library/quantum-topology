/-
Normal curves with the same edge numbers have the same class in the skein algebra.
-/
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Surface.NormalCurve.Unique

/-!
# Normal curves with the same edge numbers have the same class

Let `U` be an open subset of an oriented surface `S` with a smooth ideal triangulation.  Normal
curves of `U` with the same numbers of points on the edges are freely homotopic curve by curve,
so they have the same class in the skein algebra of `S`.

## Main results

* `Skein.curveClass_image_val_eq_of_isNormalCurve`: two normal curves of an ideal triangulation
  of an open subset of the surface, with the same numbers of points on the edges, have the same
  class in the skein algebra of the surface.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set

noncomputable section

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*}

/-- **Normal curves with the same edge numbers have the same class after filling.**  Let `U` be
an open subset of an oriented surface `S` and `lam` a smooth ideal triangulation of `U`.  Two
subsets of `U` in normal position with the same numbers of points on the edges have the same
class in the skein algebra of `S`. -/
theorem curveClass_image_val_eq_of_isNormalCurve
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {U : Opens S}
    {lam : IdealTriangulation U F E} (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U))
    {C C' : Set U} {k : E → ℤ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k) :
    curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  obtain ⟨n', γ', hγ', rfl, hk'⟩ := hC'
  have hkk : ∀ e, ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard =
      ((⋃ i, range (γ' i)) ∩ lam.edgeSet e).ncard := fun e => by
    exact_mod_cast (hk e).symm.trans (hk' e)
  obtain ⟨σ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic h hγ' hkk
  rw [image_val_iUnion_range, image_val_iUnion_range]
  exact curveClass_iUnion_range_eq_of_equiv_loopHomotopic o R A hγ.toIsCurveSystem.coe_opens
    hγ'.toIsCurveSystem.coe_opens σ hε fun i => (hH i).comp continuous_subtype_val

end Skein
