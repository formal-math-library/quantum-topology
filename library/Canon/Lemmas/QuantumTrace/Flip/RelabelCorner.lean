/-
The corner values of a triangulation under a relabelling of its faces and edges.
-/
import Canon.Lemmas.QuantumTrace.Naturality.Relabel

/-!
# Relabelling corner values

## Main results

* `Skein.IsQuantumTrace.relabel_cornerValue`: the relabelling map of Chekhov–Fock algebras, for
  faces with the same numbering of their sides, sends a corner value to the corner value of the
  corresponding face.
-/

namespace Skein.IsQuantumTrace

variable {R : Type*} [CommRing R] {F F' E E' : Type*} [Fintype F] [Fintype F'] (w : Rˣ)
  {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} (σ : E ≃ E') (τ : F ≃ F')
  (h : ∀ f k, side' (τ f) (k + (fun _ => (0 : Fin 3)) f) = σ (side f k))

/-- The relabelling map of Chekhov–Fock algebras, for faces with the same numbering of their
sides, sends a corner value to the corner value of the corresponding face. -/
theorem relabel_cornerValue (f : F) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ChekhovFock.relabel w side side' σ τ (fun _ => 0) h
        (cornerValue (R := R) w side f k ε₁ ε₂) = cornerValue w side' (τ f) k ε₁ ε₂ := by
  classical
  have hs : ∀ f k, side' (τ f) k = σ (side f k) := fun f k => by simpa using h f k
  have hsingle : ∀ (a : E) (n : ℤ), (Pi.single a n : E → ℤ) ∘ σ.symm = Pi.single (σ a) n := by
    intro a n
    funext x
    simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]
  unfold cornerValue
  split_ifs with hc
  · rw [map_zero]
  · rw [ChekhovFock.relabel_monomial, hs, hs, ← hsingle, ← hsingle]
    rfl

end Skein.IsQuantumTrace
