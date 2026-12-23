/-
The kernel of capping in every genus, from the range of the markings.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.Torus
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryMarking
import Canon.Lemmas.StableMappingClass.Closing.Proofs.Model
import Canon.Lemmas.StableMappingClass.Closing.Proofs.TwistKernel

/-!
# The kernel of capping in the model

Some surface of every genus has one boundary circle, so when the markings reach the whole
stabiliser of the relator, an automorphism fixing the relator and trivial modulo it is the
conjugation by a power of it.

## Main results

* `StableMappingClass.Assembly.twistKernel_of_range`: the property `TwistKernel`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Assembly

open Surface Surface.Johnson FundamentalGroup

/-- **The kernel of capping**, given the range of the markings. -/
theorem twistKernel_of_range {g : ℕ} (hg : 2 ≤ g)
    (hb : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (_ : IsOfType S g 1 0)
      (c : C(Circle, S)) (hc : range c = (𝓡∂ 2).boundary S)
      (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g)) (ε : ℤˣ), Injective c →
      μ (circleClass c) = surfaceRelator g ^ (ε : ℤ) →
      (markedAction (o := o) (hc.subset (mem_range_self 1)) μ).range = wordStabilizer g) :
    Closing.TwistKernel g := by
  obtain ⟨S, iT, iC, iM, o, -, -, hS⟩ := Closing.exists_oneBoundarySurface g
  obtain ⟨c, hci, hc⟩ := exists_boundaryCircle_of_isOfType o hS
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci fun z => hc.subset (mem_range_self z)
  exact Closing.twistKernel_of_le_range_markedAction (o := o) hS hg
    (hc.subset (mem_range_self 1)) μ (γ := circleLoop c) (fun t => hc.subset (mem_range_self _))
    hμ (hb S o hS c hc μ 1 hci (by simpa using hμ)).ge

end StableMappingClass.Assembly
