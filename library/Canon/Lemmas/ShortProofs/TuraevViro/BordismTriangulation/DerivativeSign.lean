/-
The sign of the derivatives of an injective map of a connected open set.
-/
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# Derivatives of an injective map

An injective continuous map of a connected open set of a space of dimension at least two has one
local degree, by invariance of domain, so at any two points where it is differentiable with
invertible derivative the two determinants have the same sign.  No differentiability is asked
between the points, as for the two sides of a face of a triangulation.

## Main results

* `ShortProofs.TuraevViroExtended.det_pos_iff_of_injOn`
-/

open Set Filter Module
open scoped Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivatives of an injective map of a connected open set have one sign. -/
theorem det_pos_iff_of_injOn (hE : 2 ≤ finrank ℝ E) {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) {g : E → E} (hc : ContinuousOn g U) (hi : InjOn g U) {p q : E}
    (hp : p ∈ U) (hq : q ∈ U) {A B : E →L[ℝ] E} (hA : HasFDerivAt g A p)
    (hB : HasFDerivAt g B q) (hA₀ : A.det ≠ 0) (hB₀ : B.det ≠ 0) : 0 < A.det ↔ 0 < B.det := by
  -- a reflection
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] E, LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) < 0 := by
    classical
    let b := finBasis ℝ E
    let i₀ : Fin (finrank ℝ E) := ⟨0, by omega⟩
    let w : Fin (finrank ℝ E) → ℝˣ := fun i => if i = i₀ then -1 else 1
    refine ⟨(b.equiv (b.unitsSMul w) (Equiv.refl _)).toContinuousLinearEquiv, ?_⟩
    show LinearMap.det ((b.equiv (b.unitsSMul w) (Equiv.refl _) : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) < 0
    have hdet := b.det_comp ((b.equiv (b.unitsSMul w) (Equiv.refl _) : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) b
    rw [b.det_self, mul_one, show ((b.equiv (b.unitsSMul w) (Equiv.refl _) : E ≃ₗ[ℝ] E) :
        E →ₗ[ℝ] E) ∘ b = b.unitsSMul w from funext fun i => by simp,
      Basis.det_unitsSMul_self] at hdet
    rw [← hdet]
    simp [w, Finset.prod_ite_eq', apply_ite ((↑) : ℝˣ → ℝ)]
  set P := {x | x ∈ U ∧ IsOrientationPreservingAt g x}
  set Q := {x | x ∈ U ∧ IsOrientationPreservingAt (L ∘ g) x}
  have hLc : ContinuousOn (L ∘ g) U := L.continuous.comp_continuousOn hc
  have hLi : InjOn (L ∘ g) U := L.injective.comp_injOn hi
  have hPo : IsOpen P := isOpen_iff_mem_nhds.2 fun x hx => Filter.inter_mem (hU.mem_nhds hx.1)
    (LocalDegree.eventually_isOrientationPreservingAt' hU hc hi hx.1 hx.2)
  have hQo : IsOpen Q := isOpen_iff_mem_nhds.2 fun x hx => Filter.inter_mem (hU.mem_nhds hx.1)
    (LocalDegree.eventually_isOrientationPreservingAt' hU hLc hLi hx.1 hx.2)
  have hcover : U ⊆ P ∪ Q := fun x hx =>
    (LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg hE hU hc hi hx L hL).imp
      (⟨hx, ·⟩) (⟨hx, ·⟩)
  have hdisj : U ∩ (P ∩ Q) = ∅ := eq_empty_of_forall_notMem fun x ⟨hx, hP, hQ⟩ =>
    LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hU hc hi hx L hL hP.2 hQ.2
  -- the degree is read from the derivative
  have hiff : ∀ {x : E} {D : E →L[ℝ] E}, x ∈ U → HasFDerivAt g D x → D.det ≠ 0 →
      (0 < D.det ↔ IsOrientationPreservingAt g x) := fun hx hD h0 =>
    ⟨fun h => isOrientationPreservingAt_of_hasFDerivAt hD
      (eventually_of_mem (hU.mem_nhds hx) fun y hy => hc.continuousAt (hU.mem_nhds hy)) h,
      fun h => h0.lt_or_gt.resolve_left fun hneg =>
        not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hD hneg h⟩
  rw [hiff hp hA hA₀, hiff hq hB hB₀]
  constructor <;> intro h
  · by_contra hn
    obtain ⟨x, hx⟩ := hconn P Q hPo hQo hcover ⟨p, hp, hp, h⟩
      ⟨q, hq, (hcover hq).resolve_left fun h' => hn h'.2⟩
    exact (hdisj ▸ hx : x ∈ (∅ : Set E))
  · by_contra hn
    obtain ⟨x, hx⟩ := hconn P Q hPo hQo hcover ⟨q, hq, hq, h⟩
      ⟨p, hp, (hcover hp).resolve_left fun h' => hn h'.2⟩
    exact (hdisj ▸ hx : x ∈ (∅ : Set E))

end ShortProofs.TuraevViroExtended
