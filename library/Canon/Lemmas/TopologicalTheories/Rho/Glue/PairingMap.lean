/-
Signatures of pairings under maps onto up to factors, and of negated pairings.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Adjoint
import Canon.Lemmas.TopologicalFour.LTwoSignature.StableSignature

/-!
# Maps of pairings

A map that keeps a pairing and reaches every row up to a nonzero factor keeps the signature, and
the negative of a pairing has the negative signature.

## Main results

* `FarTopology.Rho.hasPairingSignature_of_map_mul`: the map.
* `FarTopology.Rho.hasPairingSignature_neg`: the negative.
-/

open GroupRing TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rho

variable {Γ : Type} [Group Γ] {α β : Type*} {B : α → α → MonoidAlgebra ℂ Γ}
  {B' : β → β → MonoidAlgebra ℂ Γ} {s : ℝ}

/-- A map that keeps the pairing and reaches every row up to a nonzero factor on the left keeps
the signature. -/
theorem hasPairingSignature_of_map_mul [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (f : α → β)
    (hf : ∀ x x', B' (f x) (f x') = B x x')
    (hB' : ∀ x y, B' x y = adjointElement (B' y x))
    (hsurj : ∀ z, ∃ r ≠ 0, ∃ x, ∀ w, r * B' z w = B' (f x) w)
    (h : HasPairingSignature B s) : HasPairingSignature B' s := by
  obtain ⟨k, y, hy, hs⟩ := h
  refine ⟨k, f ∘ y, fun z => ?_, by simpa [hf] using hs⟩
  obtain ⟨r, hr, x, hx⟩ := hsurj z
  obtain ⟨c, hc, d, hd⟩ := hy x
  refine ⟨c * r, mul_ne_zero hc hr, d, fun w => ?_⟩
  obtain ⟨rw', hrw, x', hx'⟩ := hsurj w
  have hcol : ∀ v, B' v w * adjointElement rw' = B' v (f x') := fun v => by
    rw [hB' v w, ← adjointElement_mul, hx', ← hB' v (f x')]
  refine mul_right_cancel₀ (b := adjointElement rw')
    (fun h0 => hrw (adjointElement_eq_zero.1 h0)) ?_
  simp only [mul_assoc c r, hx w, mul_assoc, Finset.sum_mul, hcol, Function.comp_apply, hf, hd]

/-- The negative of a pairing has the negative signature. -/
theorem hasPairingSignature_neg (hB : ∀ x y, B x y = adjointElement (B y x))
    (h : HasPairingSignature B s) : HasPairingSignature (fun x y => -B x y) (-s) := by
  obtain ⟨k, y, hy, hs⟩ := h
  refine ⟨k, y, fun z => ?_, ?_⟩
  · obtain ⟨r, hr, d, hd⟩ := hy z
    exact ⟨r, hr, d, fun w => by simp [hd w, Finset.sum_neg_distrib]⟩
  · set A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) := fun i j => B (y i) (y j)
    have hA : adjointMatrix A = A := Matrix.ext fun i j => (hB _ _).symm
    have hneg : adjointMatrix (-A) = -A := Matrix.ext fun i j => by
      show adjointElement (-A j i) = -A i j
      rw [← adjointAddHom_apply, map_neg, adjointAddHom_apply]
      exact congrArg Neg.neg (hB _ _).symm
    have h1 := isL2Signature_l2Signature hneg (Equiv.refl _)
    rw [l2Signature_neg hA, l2Signature_eq (Equiv.refl _) hs] at h1
    exact h1

end FarTopology.Rho

end
