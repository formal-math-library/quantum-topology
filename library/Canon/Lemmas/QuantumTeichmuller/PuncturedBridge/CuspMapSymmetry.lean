/-
Trace and symmetry of the cusp map of a parabolic representation.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Lemmas.Hyperbolic.CuspMap

/-!
# Trace and symmetry of a cusp map

Let `W` be equivariant vectors of the cusps for a homomorphism `r` to `PSL(2, ℂ)`, up to sign.
A stabiliser of a cusp then has squared trace `4`.  If the equivariant cusp map `z` is the only
one and `r` composed with an automorphism `α` is its conjugate by `A`, a permutation of the
cusps equivariant along `α` moves `z` by `A`.

## Main results

* `Hyperbolic.trace_sq_eq_four_of_cuspVector`: the trace at a stabiliser.
* `Hyperbolic.apply_symm_eq_pslBoundary`: the image of the cusp map under the permutation.
-/

open Matrix
open scoped MatrixGroups

namespace Hyperbolic

variable {G C : Type*} [Group G] [MulAction G C]
  {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- A matrix with an eigenvector for the eigenvalue `1` or `-1` has squared trace `4`. -/
theorem trace_sq_eq_four_of_vecAct {A : SL(2, ℂ)} {W : ℂ × ℂ} (hW : W ≠ 0)
    (h : W = vecAct A W ∨ W = -vecAct A W) : (A 0 0 + A 1 1) ^ 2 = 4 := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  obtain ⟨ε, hε, e1, e2⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧
      A 0 0 * W.1 + A 0 1 * W.2 = ε * W.1 ∧ A 1 0 * W.1 + A 1 1 * W.2 = ε * W.2 := by
    rcases h with h | h
    · refine ⟨1, one_pow 2, ?_, ?_⟩ <;> rw [one_mul]
      · exact (congrArg Prod.fst h).symm
      · exact (congrArg Prod.snd h).symm
    · refine ⟨-1, by norm_num, ?_, ?_⟩
      · have h1 : W.1 = -(A 0 0 * W.1 + A 0 1 * W.2) := congrArg Prod.fst h
        linear_combination h1
      · have h1 : W.2 = -(A 1 0 * W.1 + A 1 1 * W.2) := congrArg Prod.snd h
        linear_combination h1
  have hchar : ε * (A 0 0 + A 1 1) = 2 := by
    rcases eq_or_ne W.1 0 with h1 | h1
    · have h2 : W.2 ≠ 0 := fun h2 => hW (Prod.ext h1 h2)
      refine mul_right_cancel₀ h2 ?_
      linear_combination A 1 0 * e1 + (ε - A 0 0) * e2 + W.2 * hd + W.2 * hε
    · refine mul_right_cancel₀ h1 ?_
      linear_combination (ε - A 1 1) * e1 + A 0 1 * e2 + W.1 * hd + W.1 * hε
  linear_combination (ε * (A 0 0 + A 1 1) + 2) * hchar - (A 0 0 + A 1 1) ^ 2 * hε

/-- A stabiliser of a cusp has squared trace `4`. -/
theorem trace_sq_eq_four_of_cuspVector {W : C → ℂ × ℂ} (hW : ∀ c, W c ≠ 0)
    (hr : ∀ g, ∃ A : SL(2, ℂ), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g ∧
      ∀ c, W (g • c) = vecAct A (W c) ∨ W (g • c) = -vecAct A (W c))
    (c : C) (g : G) (hg : g • c = c) (A : SL(2, ℂ))
    (hA : (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g) :
    (A 0 0 + A 1 1) ^ 2 = 4 := by
  obtain ⟨A', hA', hW'⟩ := hr g
  have h := trace_sq_eq_four_of_vecAct (hW c) (by simpa only [hg] using hW' c)
  rcases (Pleated.coe_eq_coe_iff _ _).1 (hA.trans hA'.symm) with e | e <;> rw [e] at h
  · exact h
  · simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply] at h
    linear_combination h

/-- A permutation of the cusps equivariant along an automorphism that `r` turns into a
conjugation by `A` moves the only equivariant cusp map by `A`. -/
theorem apply_symm_eq_pslBoundary {z : C → OnePoint ℂ}
    (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c))
    (huniq : ∀ z' : C → OnePoint ℂ, (∀ g c, z' (g • c) = pslBoundary (r g) (z' c)) → z' = z)
    {α : G ≃* G} {φ : C ≃ C} (hφ : ∀ g c, φ (g • c) = α g • φ c)
    {A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hA : ∀ g, r (α g) = A * r g * A⁻¹)
    (c : C) : z (φ c) = pslBoundary A (z c) := by
  have h := huniq (fun c => pslBoundary A⁻¹ (z (φ c))) fun g d => by
    rw [hφ, hz, hA, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul,
      mul_assoc A (r g), inv_mul_cancel_left]
  conv_rhs => rw [← h]
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

end Hyperbolic
