/-
Path sums in a quantum torus from the values of its form on partial exponents.
-/
import Canon.Lemmas.QuantumGroup.TypeAStraightening.PathEmbedding

/-!
# Path sums from a skew form

Sums of multiples of `e (P l r)` along paths satisfy `IsPathSum` as soon as the skew form vanishes
between distant paths and takes the values `±1` between neighbouring ones according to the
triangular relation of Schrader and Shapiro between the indices.
-/

namespace QuantumGroup.ClusterRealisation

open Skein Skein.QuantumTorus QuantumGroup.TypeAStraightening

/-- The index `r` of the next path is below the index `t`: strictly if `r` is negative. -/
def IsBelow (r t : ℤ) : Prop :=
  r ≤ t ∧ (r < 0 → r < t)

/-- The relation between indices is decidable. -/
instance decidableIsBelow (r t : ℤ) : Decidable (IsBelow r t) := by
  unfold IsBelow
  infer_instance

variable {k : Type*} [Field k] {v : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- For a skew form, two generators commute up to twice the value of the form. -/
theorem e_mul_e_skew (hω : ∀ a b, ω b a = -ω a b) (a b : Λ) :
    e v ω a * e v ω b = ((v ^ (2 * ω a b) : kˣ) : k) • (e v ω b * e v ω a) := by
  rw [e_mul_e, e_mul_e, smul_smul, ← Units.val_mul, ← zpow_add, hω a b, add_comm b a]
  congr 3
  ring

/-- Path sums from the values of the form: with `q = v ^ 2`, vanishing between distant paths and
`±1` between neighbours by `IsBelow`. -/
theorem isPathSum_of_form (hω : ∀ a b, ω b a = -ω a b) {φ : Λ →+ ℤ} {n : ℕ}
    {E : ℕ → QuantumTorus k v ω} {P : ℕ → ℤ → Λ} {c : ℕ → k} (hc : ∀ l < n, c l ≠ 0)
    (hE : ∀ l < n, E l = c l • ∑ r ∈ pathRange l, e v ω (P l r))
    (hφ : ∀ l < n, ∀ r ∈ pathRange l, ∀ r' ∈ pathRange l, r < r' → φ (P l r) < φ (P l r'))
    (hfar : ∀ l l', l + 1 < l' → l' < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange l',
      ω (P l t) (P l' r) = 0)
    (hnear : ∀ l, l + 1 < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange (l + 1),
      ω (P (l + 1) r) (P l t) = if IsBelow r t then 1 else -1) :
    IsPathSum φ (((v ^ 2 : kˣ) : k)) E P n := by
  refine ⟨⟨fun l r => c l • e v ω (P l r), fun _ t r => IsBelow r t,
    fun _ _ _ => decidableIsBelow _ _, fun _ _ _ h => h.1, fun _ i _ _ => ⟨le_rfl, by omega⟩,
    fun l hl r _ => ⟨c l, hc l hl, rfl⟩, hφ, ?_, ?_, ?_⟩⟩
  · intro l l' h1 h2 t ht r hr
    refine ((Commute.smul_left ?_ _).smul_right _)
    show _ = _
    rw [e_mul_e_skew hω, hfar l l' h1 h2 t ht r hr]
    simp
  · intro l hl t ht r hr
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [e_mul_e_skew hω (P (l + 1) r), hnear l hl t ht r hr, smul_smul]
    congr 1
    by_cases h : IsBelow r t
    · rw [if_pos h, if_pos h, mul_one]
      simp only [Units.val_pow_eq_pow_val, zpow_ofNat]
      ring
    · rw [if_neg h, if_neg h]
      simp only [mul_neg, mul_one, zpow_neg, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        zpow_ofNat]
      ring
  · intro l hl
    rw [hE l hl, Finset.smul_sum]

end QuantumGroup.ClusterRealisation
