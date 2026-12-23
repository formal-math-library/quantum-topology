/-
The critical classes of monopole Floer theory are the zeros of the vector field on the space of
gauge orbits.
-/
import Canon.Lemmas.MonopoleFloer.CriticalKinds

/-!
# Critical classes as zeros on the quotient by gauge

The gauge orbits of the points of the blow-up form the blown-up configuration space `B^σ(Y, s)` of
monopole Floer theory.  A tame perturbation is the gradient of a gauge invariant function, so the
vector field vanishes at all points of an orbit or at none.  The classes of critical points are the
orbits where it vanishes.

## Main definitions

* `Supplements.Monopole.OrbitSpace he hu0`: the space of gauge orbits `B^σ(Y, s)`.
* `Supplements.Monopole.criticalClassEquiv`: the classes of critical points are the zeros in it.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer
open FurtherProofs.MonopoleKnot (equivalence_areGaugeEquivalent)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace Supplements.Monopole

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0)

/-- Points of the blow-up in one gauge orbit. -/
def orbitSetoid : Setoid {c : BlownUp Y // IsConfiguration e c} where
  r c c' := AreGaugeEquivalent he u c.1 c'.1
  iseqv := (equivalence_areGaugeEquivalent hu0).comap Subtype.val

/-- The blown-up configuration space `B^σ(Y, s)`: the gauge orbits of the points of the blow-up. -/
abbrev OrbitSpace : Type _ := Quotient (orbitSetoid he hu0)

variable [T2Space Y] [CompactSpace Y] {he} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hq : IsTame he u q)

include hu hu0 hq

/-- **The vector field vanishes at all points of a gauge orbit or at none.** -/
theorem blownGradient_eq_zero_iff {c c' : BlownUp Y} (hc : IsConfiguration e c)
    (h : AreGaugeEquivalent he u c c') :
    blownGradient he u q c' = 0 ↔ blownGradient he u q c = 0 := by
  have key {c c' : BlownUp Y} (hc : IsConfiguration e c) (h : AreGaugeEquivalent he u c c')
      (h0 : blownGradient he u q c = 0) : blownGradient he u q c' = 0 := by
    obtain ⟨g, hg, rfl⟩ := h
    exact (IsCriticalPoint.gauge hu hu0 hq hg ⟨hc, h0⟩).2
  obtain ⟨g, hg, rfl⟩ := id h
  exact ⟨key (isConfiguration_gauge_point hu0 (contMDiff_direction he u hu hu0) hg hc)
    ((equivalence_areGaugeEquivalent hu0).symm h), key hc h⟩

/-- **The classes of critical points are the zeros of the vector field** on the space of gauge
orbits: the class of a critical point is its orbit. -/
def criticalClassEquiv : CriticalClass he u q ≃
    {x : OrbitSpace he hu0 // ∀ c, Quotient.mk _ c = x → blownGradient he u q c.1 = 0} where
  toFun := Quot.lift (fun c => ⟨Quotient.mk _ ⟨c.1, c.2.1⟩, fun c' h =>
      (blownGradient_eq_zero_iff hu0 hu hq c.2.1 (Quotient.exact h.symm)).2 c.2.2⟩)
    fun c c' h => Subtype.ext (Quotient.sound h)
  invFun x := Quot.mk _ ⟨x.1.out.1, x.1.out.2, x.2 _ (Quotient.out_eq _)⟩
  left_inv := by
    rintro ⟨c⟩
    exact Quot.sound (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid he hu0) _)))
  right_inv x := Subtype.ext (Quotient.out_eq _)

/-- The class of a critical point is its gauge orbit. -/
theorem criticalClassEquiv_mk {c : BlownUp Y} (hc : IsCriticalPoint he u q c) :
    (criticalClassEquiv hu0 hu hq (Quot.mk _ ⟨c, hc⟩)).1 = Quotient.mk _ ⟨c, hc.1⟩ :=
  rfl

end Supplements.Monopole
