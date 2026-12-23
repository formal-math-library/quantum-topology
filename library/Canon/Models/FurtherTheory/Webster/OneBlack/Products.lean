/-
Diagrams with one black strand over one another.
-/
import Canon.Models.FurtherTheory.Webster.OneBlack.Coordinates

/-!
# Products of diagrams with one black strand

The units of a diagram over a diagram add up, so a diagram over an element of `B_τ` moves its
coefficients.

## Main results

* `FurtherTheory.Webster.coefficient_braidingMul`: the coefficients of a product.
* `FurtherTheory.Webster.IsDiagram.mul`: a diagram over a diagram.
-/

universe u v

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram FoamCat.Webster
open FloerLinks.Webster (braidingMul braidingClass relabelPiece)
open KLR.BraidingBimoduleSanity (exponent exponent_append)
open KLR.StendhalTriple (onePos onePos_step pos_onePos)
open KLR.TensorProductAlgebra (lamSum lamSum_succ)
open StendhalAlgebra (Gen genTop genBottom idemAt dotAt upAt downAt)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam lam₁ : Fin l → I → ℕ} {σ τ π : Equiv.Perm (Fin l)} {i : I}

/-- The units of a list, read for the labels above a stack. -/
theorem exponent_relabel (ρ π : Equiv.Perm (Fin l))
    (D : List (Piece (lam ∘ ⇑ρ) ({i} : Multiset I))) :
    exponent i (ρ * π) (D.map (relabelPiece lam)) = exponent i π D := by
  induction D generalizing π with
  | nil => rfl
  | cons p D ih =>
    have ih := ih (π * p.redPerm)
    rcases p with (⟨x, r⟩ | ⟨x, r⟩ | ⟨m, r, r'⟩ | ⟨m, r, r'⟩) | ⟨m, r⟩ <;>
      exact congrArg (_ + ·) ((congrArg (fun ρ' => exponent i ρ' _) (mul_assoc _ _ _)).trans ih)

/-- A diagram has at least the units by which the weights on the left of the black strand grow. -/
theorem IsDiagram.lamSum_le {p r u : ℕ} {X : BraidingBimodule Q lam σ ({i} : Multiset I)}
    (h : IsDiagram p r u X) (hp : p ≤ l) (hr : r ≤ l) :
    lamSum lam i p ≤ lamSum (lam ∘ ⇑σ⁻¹) i r + u := by
  obtain ⟨D, h1, h2, rfl, -⟩ := h
  have h3 := leftWeight_le (μ := fun m => lam m i) (fun _ => le_rfl) 1 h1
  have h4 := TensorProductAlgebra.lamSum_pos lam i (onePos lam i p)
  have h5 := TensorProductAlgebra.lamSum_pos (lam ∘ ⇑σ⁻¹) i (onePos (lam ∘ ⇑σ⁻¹) i r)
  rw [pos_onePos hp] at h4
  rw [pos_onePos hr] at h5
  rw [one_mul, h2.1] at h3
  rw [h4, h5]
  exact h3

variable (e : τ * σ = π) (hl : lam₁ = lam ∘ ⇑σ⁻¹)
  (hlen : inversions π = inversions σ + inversions τ)

/-- A diagram over a stack that does not end where it begins is zero. -/
theorem braidingMul_eq_zero {p r u : ℕ} {X : BraidingBimodule Q lam σ ({i} : Multiset I)}
    (hX : IsDiagram p r u X) (hr : r ≤ l) {a b : StendhalTriple lam₁ ({i} : Multiset I)}
    (E : List (Piece lam₁ ({i} : Multiset I))) (hb : b.pos ≠ r) :
    braidingMul Q e hl hlen X (stackClass τ Q (a, E, b)) = 0 := by
  classical
  obtain ⟨D, h1, h2, rfl, rfl⟩ := hX
  refine (FloerLinks.Webster.braidingMul_toSpan Q e hl hlen h1 h2 _).trans ?_
  rw [FloerLinks.Webster.overRaw, LinearMap.comp_apply,
    FloerLinks.Webster.relabelRaw_single]
  simp only [prepend, Finsupp.linearCombination_single, one_smul]
  rw [if_neg, map_zero, map_zero]
  intro h
  refine hb ?_
  have h3 := congrArg StendhalTriple.pos (h.bottom_unique h1)
  rwa [pos_onePos hr] at h3

/-- **The coefficients of a diagram over an element.** -/
theorem coefficient_braidingMul {p₀ r u : ℕ}
    {X : BraidingBimodule Q lam σ ({i} : Multiset I)} (hX : IsDiagram p₀ r u X) (hp₀ : p₀ ≤ l)
    (hr : r ≤ l) (p q j : ℕ) (n : BraidingBimodule Q lam₁ τ ({i} : Multiset I)) :
    coefficient Q lam π i p q j (braidingMul Q e hl hlen X n) =
      if p = p₀ ∧ u ≤ j ∧ j < lamSum lam i p₀ then coefficient Q lam₁ τ i r q (j - u) n
      else 0 := by
  refine (LinearMap.congr_fun (f := (coefficient Q lam π i p q j).comp (braidingMul Q e hl hlen X))
    (g := if p = p₀ ∧ u ≤ j ∧ j < lamSum lam i p₀ then coefficient Q lam₁ τ i r q (j - u) else 0)
    (braidingBimodule_hom_ext fun a E b h1 h2 => ?_) n).trans (by split_ifs <;> rfl)
  rw [LinearMap.comp_apply]
  by_cases hb : b.pos = r
  · have hle := hX.lamSum_le hp₀ hr
    rw [← hl] at hle
    obtain ⟨D, h3, h4, rfl, rfl⟩ := hX
    have hbr : b.relabel lam = onePos lam i r := (eq_onePos_iff hr _).2 hb
    have h5 : IsStack (D ++ E.map (relabelPiece lam)) (a.relabel lam) (onePos lam i p₀) :=
      h3.append (hbr ▸ FloerLinks.Webster.isStack_relabel.2 h1)
    have h6 : IsReducedFor π (D ++ E.map (relabelPiece lam)) := by
      subst e
      exact (FloerLinks.Webster.isReducedFor_append_iff_left hlen
        (FloerLinks.Webster.isReducedFor_relabel.2 h2)).2 h4
    have h7 : exponent i 1 (D ++ E.map (relabelPiece lam)) = exponent i 1 D + exponent i 1 E := by
      subst hl
      rw [exponent_append, one_mul, h4.1, ← exponent_relabel σ⁻¹ 1 E, mul_one]
    refine (congrArg (coefficient Q lam π i p q j)
      (FloerLinks.Webster.braidingMul_toSpan_single Q e hl hlen h3 h4 E a b hbr)).trans ?_
    refine (coefficient_stackClass Q h5 h6 p q j).trans ?_
    rw [h7, pos_onePos hp₀]
    have ha : (a.relabel lam).pos = a.pos := rfl
    rw [ha]
    split_ifs with h8 h9 h9
    · rw [coefficient_stackClass Q h1 h2, if_pos ⟨hb, h8.2.1, by omega, by omega⟩]
    · exact absurd ⟨h8.1.symm, by omega, h8.1 ▸ h8.2.2.2⟩ h9
    · rw [coefficient_stackClass Q h1 h2, if_neg fun h => h8 ⟨h9.1.symm, h.2.1, by omega,
        h9.1 ▸ h9.2.2⟩]
    · rfl
  · rw [braidingMul_eq_zero e hl hlen hX hr E hb, map_zero]
    split_ifs
    · rw [coefficient_stackClass Q h1 h2, if_neg fun h => hb h.1]
    · rfl

/-- **A diagram over a diagram.** -/
theorem IsDiagram.mul {p r q u n : ℕ} {X : BraidingBimodule Q lam σ ({i} : Multiset I)}
    (hX : IsDiagram p r u X) {Y : BraidingBimodule Q lam₁ τ ({i} : Multiset I)}
    (hY : IsDiagram r q n Y) : IsDiagram p q (u + n) (braidingMul Q e hl hlen X Y) := by
  obtain ⟨D, h1, h2, rfl, rfl⟩ := hX
  obtain ⟨E, h3, h4, rfl, rfl⟩ := hY
  refine ⟨D ++ E.map (relabelPiece lam), ?_, ?_, ?_, ?_⟩
  · exact h1.append (FloerLinks.Webster.isStack_relabel.2 h3)
  · subst e
    exact (FloerLinks.Webster.isReducedFor_append_iff_left hlen
      (FloerLinks.Webster.isReducedFor_relabel.2 h4)).2 h2
  · subst hl
    rw [exponent_append, one_mul, h2.1, ← exponent_relabel σ⁻¹ 1 E, mul_one]
  · have hr : (onePos lam₁ i r).relabel lam = onePos lam i r := rfl
    exact (FloerLinks.Webster.braidingMul_toSpan_single Q e hl hlen h1 h2 E (onePos lam₁ i q)
      (onePos lam₁ i r) hr).symm

end FurtherTheory.Webster

end
