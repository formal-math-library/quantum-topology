/-
Loops with conjugate classes in an exact augmented complex.
-/
import Canon.Lemmas.Torsion.AugmentedExact
import Canon.Lemmas.Torsion.BlockVectors

/-!
# Chains of conjugate loops

In an exact augmented complex over a ring, a chain of degree one with boundary `w (g - 1)` stands
for a loop with the element `g`.  Two such chains, with conjugate elements, give homologous chains
of blocks with the vectors fixed by them.

* `Torsion.exists_mulVec_eq_blockVec_sub`: the homology.
-/

open Matrix

namespace Torsion

universe u

variable {Λ : Type*} [Ring Λ] {F : Type u} [CommRing F] {k : ℕ}
  (Φ : Λ →+* Matrix (Fin k) (Fin k) F) (ε : Λ →+* ℤ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
  {D : ∀ n, Matrix (ι n) (ι (n + 1)) Λ}

/-- **Conjugate loops give homologous chains.**  If `x` and `x'` have the boundaries `w (g - 1)`
and `w' (g' - 1)`, `g' a = a g` and `g` fixes `P`, then `x'` with the vector `Φ a P` differs from
`x` with `P` by a boundary. -/
theorem exists_mulVec_eq_blockVec_sub (hD : IsAugmentedExact ε D) {x x' : ι 1 → Λ}
    {w w' : ι 0 → Λ} {g g' a : Λ} (hx : D 0 *ᵥ x = fun p => w p * (g - 1))
    (hx' : D 0 *ᵥ x' = fun p => w' p * (g' - 1)) (hw : ∑ p, ε (w p) = 1)
    (hw' : ∑ p, ε (w' p) = 1) (hga : g' * a = a * g) (ha : ε a = 1) {P : Fin k → F}
    (hP : Φ g *ᵥ P = P) :
    ∃ y, Matrix.comp _ _ _ _ F ((D 1).map Φ) *ᵥ y = blockVec Φ x' (Φ a *ᵥ P) - blockVec Φ x P := by
  obtain ⟨z, hz⟩ := hD.exact_zero (fun p => w' p * a - w p)
    (by simp only [map_sub, map_mul, ha, mul_one, Finset.sum_sub_distrib, hw, hw', sub_self])
  have hmul : ∀ (v : ι 1 → Λ) (b : Λ), D 0 *ᵥ (fun p => v p * b) = fun p => (D 0 *ᵥ v) p * b :=
    fun v b => funext fun p => by simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  obtain ⟨y, hy⟩ := hD.exact_succ 0 ((fun p => x' p * a) - x - fun p => z p * (g - 1)) (by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hmul, hmul, hx, hx', hz]
    funext p
    simp only [Pi.sub_apply, Pi.zero_apply, sub_mul, mul_sub, mul_assoc, hga, mul_one]
    abel)
  refine ⟨blockVec Φ y P, ?_⟩
  rw [comp_map_mulVec_blockVec, hy, blockVec_sub, blockVec_sub, blockVec_mul, blockVec_mul]
  have h0 : Φ (g - 1) *ᵥ P = 0 := by rw [map_sub, map_one, sub_mulVec, hP, one_mulVec, sub_self]
  have hz0 : blockVec Φ z (0 : Fin k → F) = 0 := by
    funext q
    simp [blockVec]
  rw [h0, hz0, sub_zero]

end Torsion
