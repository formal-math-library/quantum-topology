/-
Signs pass to the crushed gluing.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Crushing.Rim

/-!
# Signs pass to the crushed gluing

In a deleted tetrahedron a chain leaves by a transposed face, so it changes the parity once
there and once more on the way to the next tetrahedron.  Hence a signing of a gluing, restricted
to the tetrahedra that survive, is a signing of the crushed gluing.  Nothing is needed about the
types of the squares.

## Main results

* `NormalSurfaces.isSigning_crush`: the signs restricted to the survivors.
* `NormalSurfaces.hasSigns_crushed`: a crushed gluing has signs when the gluing has.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {q : τ → Option (Fin 3)} {μ : τ → ZMod 2}

/-- Across a face the sign changes by the parity of the relabelling and one. -/
theorem IsSigning.sign_partner (hμ : IsSigning g μ) (f : τ × Fin 4) :
    μ (g.partner f).1 = μ f.1 + 1 + signBit (g.vertexMap f) := by
  rw [hμ f, signBit, add_assoc]
  rcases Int.units_eq_one_or (Perm.sign (g.vertexMap f)) with h | h <;>
    simp [h, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- A step through a deleted tetrahedron changes the sign by the parity of its relabelling. -/
theorem IsSigning.sign_chainStep (hμ : IsSigning g μ) {f : τ × Fin 4} (hf : q f.1 ≠ none) :
    μ (chainStep g q f).1 = μ f.1 + signBit (stepMap g q f) := by
  have hne : f.2 ≠ (chainTurn q f).2 := fun h =>
    hf ((chainTurn_eq_self q).1 (Prod.ext rfl h.symm))
  rw [chainStep, hμ.sign_partner, stepMap, signBit_mul, turnMap, signBit_swap hne,
    show (chainTurn q f).1 = f.1 from rfl]
  ring

/-- A chain through deleted tetrahedra changes the sign by the parity of its relabelling. -/
theorem IsSigning.sign_iterate (hμ : IsSigning g μ) : ∀ (m : ℕ) (f : τ × Fin 4),
    (∀ j < m, q ((chainStep g q)^[j] f).1 ≠ none) →
      μ ((chainStep g q)^[m] f).1 = μ f.1 + signBit (iterMap g q m f)
  | 0, f, _ => by simp [iterMap, signBit]
  | m + 1, f, hj => by
    rw [Function.iterate_succ_apply,
      IsSigning.sign_iterate hμ m _ fun j hlt =>
        Function.iterate_succ_apply (chainStep g q) j f ▸ hj (j + 1) (by omega),
      hμ.sign_chainStep (show q f.1 ≠ none from hj 0 m.succ_pos), iterMap, signBit_mul]
    ring

/-- **The signs restricted to the surviving tetrahedra are signs of the crushed gluing.** -/
theorem isSigning_crush [Finite τ] (hμ : IsSigning g μ) :
    IsSigning (crush g q) fun s : Survivor q => μ s.1 := by
  intro f
  have h := hμ.sign_iterate (chainLength g f) (g.partner (f.1.1, f.2)) fun j hj =>
    Nat.find_min (exists_chainEnd g f) hj
  show μ ((chainStep g q)^[chainLength g f] (g.partner (f.1.1, f.2))).1 =
    μ f.1.1 + if Perm.sign (crushMap g f) = 1 then 1 else 0
  rw [h, hμ.sign_partner, show (if Perm.sign (crushMap g f) = 1 then 1 else 0 : ZMod 2) =
    1 + signBit (crushMap g f) by
      rcases Int.units_eq_one_or (Perm.sign (crushMap g f)) with h' | h' <;>
        simp [signBit, h', show (1 : ZMod 2) + 1 = 0 from rfl],
    crushMap, signBit_mul]
  ring

/-- Signs go along when the tetrahedra are renumbered. -/
theorem IsSigning.reindex {τ' : Type} (hμ : IsSigning g μ) (e : τ ≃ τ') :
    IsSigning (g.reindex e) (μ ∘ e.symm) := fun f => by
  simp only [TetrahedralGluing.reindex, Function.comp_apply, Equiv.symm_apply_apply]
  exact hμ _

/-- **Crushing keeps signs.** -/
theorem hasSigns_crushed {n : ℕ} {g : TetrahedralGluing (Fin n)} (hs : HasSigns g)
    (x : Fin n × Fin 10 → ℕ) : HasSigns (crushed g x) := by
  obtain ⟨μ, hμ⟩ := hs
  exact ⟨_, (isSigning_crush hμ).reindex (survivorEquiv x)⟩

end NormalSurfaces
