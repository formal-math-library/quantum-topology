import Canon.Lemmas.Algebra.InvolutionFixedSimple
import Canon.Lemmas.Skein.QuantumTorusCenter
import Canon.Lemmas.Skein.QuantumTorusSymmetric
import Canon.Lemmas.QuantumTorus.OreDomain

/-!
# Simplicity of the quantum torus and of its symmetric part

Over a field `k`, for a unit `q` which is not a root of unity and a skew non-degenerate form
`ω`, the quantum torus `Skein.QuantumTorus k q ω` is a simple ring
(`Skein.QuantumTorus.isSimpleRing`): conjugation by the generator `e w` multiplies the
coordinate at `d` by `q ^ (2 * ω w d)`, so a two-sided ideal contains, with an element, an
element of smaller support, and finally a unit.

If moreover `2` is invertible in `k` and the lattice has unique sums, the symmetric part of the
quantum torus, the fixed ring of the involution `sigma`, is simple as well
(`Skein.QuantumTorus.isSimpleRing_symmetricSubalgebra`).  For the rank two torus with the
determinant form this is the algebra of Frohman and Gelca
(`Skein.QuantumTorus.isSimpleRing_symmetricSubalgebra_detForm`); its consequence used for the
skein algebra of the torus is that an algebra map out of it into a non-zero ring is injective.
-/

namespace Skein

namespace QuantumTorus

section Conjugation

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- For a skew form, conjugation by the generator `e w` multiplies the coordinate at `d` by
`q ^ (2 * ω w d)`. -/
theorem repr_e_mul_mul_e_neg (hskew : ∀ a b, ω a b = -ω b a) (w : Λ) (x : QuantumTorus R q ω)
    (d : Λ) :
    (basis q ω).repr (e q ω w * x * e q ω (-w)) d
      = ((q ^ (2 * ω w d) : Rˣ) : R) * (basis q ω).repr x d := by
  have hww : ω w w = 0 := by have := hskew w w; omega
  have h1 : d - w - -w = d := by abel
  have h2 : ω w (d - w) + ω d (-w) = 2 * ω w d := by
    rw [map_sub, map_neg, hww, hskew d w]; ring
  rw [mul_assoc, ← basis_apply (a := w), ← basis_apply (a := -w),
    TwistedCenter.repr_basis_mul (basis q ω) q ω basis_mul_basis,
    TwistedCenter.repr_mul_basis (basis q ω) q ω basis_mul_basis, ← mul_assoc, ← Units.val_mul,
    ← zpow_add, h1, h2]

end Conjugation

variable {k : Type*} [Field k] {q : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- Over a field, with `q` not a root of unity and `ω` skew and non-degenerate, a two-sided ideal
of the quantum torus that contains a non-zero element contains `1`. -/
theorem one_mem_of_ne_zero_mem (hskew : ∀ a b, ω a b = -ω b a)
    (hq : ∀ n : ℕ, 0 < n → (q : k) ^ n ≠ 1) (hω : ∀ a, a ≠ 0 → ∃ b, ω a b ≠ 0)
    (J : TwoSidedIdeal (QuantumTorus k q ω)) {x : QuantumTorus k q ω} (hx : x ∈ J)
    (hx0 : x ≠ 0) : (1 : QuantumTorus k q ω) ∈ J := by
  classical
  have hsmul : ∀ (c : k) (y : QuantumTorus k q ω), y ∈ J → c • y ∈ J := fun c y hy => by
    rw [Algebra.smul_def]
    exact J.mul_mem_left _ _ hy
  generalize hn : ((basis q ω).repr x).support.card = n
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨a, ha⟩ : ((basis q ω).repr x).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact fun h => hx0 ((basis q ω).repr.map_eq_zero_iff.mp h)
    by_cases hb : ∃ b ∈ ((basis q ω).repr x).support, b ≠ a
    · -- a conjugate of `x` minus a multiple of `x` has smaller support
      obtain ⟨b, hb, hba⟩ := hb
      obtain ⟨w, hw⟩ := hω (b - a) (sub_ne_zero.mpr hba)
      have hw' : ω w (b - a) ≠ 0 := by rw [hskew]; exact neg_ne_zero.mpr hw
      set z := e q ω w * x * e q ω (-w) - ((q ^ (2 * ω w a) : kˣ) : k) • x with hz
      have hzJ : z ∈ J :=
        J.sub_mem (J.mul_mem_right _ _ (J.mul_mem_left _ _ hx)) (hsmul _ _ hx)
      have hzrepr : ∀ d, (basis q ω).repr z d =
          (((q ^ (2 * ω w d) : kˣ) : k) - ((q ^ (2 * ω w a) : kˣ) : k)) *
            (basis q ω).repr x d := by
        intro d
        rw [hz, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
          repr_e_mul_mul_e_neg hskew, smul_eq_mul, sub_mul]
      have hza : (basis q ω).repr z a = 0 := by rw [hzrepr, sub_self, zero_mul]
      have hzb : (basis q ω).repr z b ≠ 0 := by
        rw [hzrepr]
        refine mul_ne_zero (fun h0 => ?_) (Finsupp.mem_support_iff.mp hb)
        have h1 : q ^ (2 * ω w b) = q ^ (2 * ω w a) := Units.ext (sub_eq_zero.mp h0)
        have h2 : q ^ (2 * ω w (b - a)) = 1 := by
          rw [map_sub, mul_sub, zpow_sub, h1, mul_inv_cancel]
        exact TwistedCenter.zpow_ne_one_of_pow_ne_one q hq _ (by omega) h2
      have hz0 : z ≠ 0 := fun h => hzb (by rw [h, map_zero, Finsupp.zero_apply])
      have hsub : ((basis q ω).repr z).support ⊆ ((basis q ω).repr x).support.erase a := by
        intro d hd
        rw [Finsupp.mem_support_iff] at hd
        rw [Finset.mem_erase, Finsupp.mem_support_iff]
        exact ⟨fun hda => hd (hda ▸ hza), fun h => hd (by rw [hzrepr, h, mul_zero])⟩
      have hcard : ((basis q ω).repr z).support.card < n := by
        rw [← hn]
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem ha)
      exact ih _ hcard hzJ hz0 rfl
    · -- `x` is a non-zero multiple of a generator, which is a unit
      obtain ⟨c, hc, rfl⟩ : ∃ c : k, c ≠ 0 ∧ x = c • e q ω a := by
        refine ⟨(basis q ω).repr x a, Finsupp.mem_support_iff.mp ha, ?_⟩
        apply (basis q ω).repr.injective
        rw [map_smul, repr_e]
        ext d
        by_cases hd : d = a
        · subst hd
          simp
        · have h0 : (basis q ω).repr x d = 0 := by
            by_contra h
            exact hb ⟨d, Finsupp.mem_support_iff.mpr h, hd⟩
          simp [h0, Ne.symm hd]
      have haa : ω a a = 0 := by have := hskew a a; omega
      have h1 : (1 : QuantumTorus k q ω) = c⁻¹ • (c • e q ω a * e q ω (-a)) := by
        rw [smul_mul_assoc, e_mul_e_neg, haa, neg_zero, zpow_zero, Units.val_one, one_smul,
          smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h1]
      exact hsmul _ _ (J.mul_mem_right _ _ hx)

/-- Over a field, the quantum torus of a skew non-degenerate form at a parameter `q` which is not
a root of unity is a simple ring. -/
theorem isSimpleRing (hskew : ∀ a b, ω a b = -ω b a) (hq : ∀ n : ℕ, 0 < n → (q : k) ^ n ≠ 1)
    (hω : ∀ a, a ≠ 0 → ∃ b, ω a b ≠ 0) : IsSimpleRing (QuantumTorus k q ω) :=
  .of_eq_bot_or_eq_top fun J => by
    rw [or_iff_not_imp_left, ← J.one_mem_iff]
    intro hJ
    obtain ⟨x, hx, hx0 : x ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hJ : ⊥ < J)
    exact one_mem_of_ne_zero_mem hskew hq hω J hx hx0

/-- Over a field in which `2` is invertible, the symmetric part of the quantum torus of a skew
non-degenerate form on a lattice with unique sums, at a parameter `q` which is not a root of
unity, is a simple ring. -/
theorem isSimpleRing_symmetricSubalgebra [UniqueSums Λ] (h2 : (2 : k) ≠ 0)
    (hskew : ∀ a b, ω a b = -ω b a) (hq : ∀ n : ℕ, 0 < n → (q : k) ^ n ≠ 1)
    (hω : ∀ a, a ≠ 0 → ∃ b, ω a b ≠ 0) : IsSimpleRing (symmetricSubalgebra q ω) :=
  have : Invertible (2 : k) := invertibleOfNonzero h2
  have : IsSimpleRing (QuantumTorus k q ω) := isSimpleRing hskew hq hω
  Canon.isSimpleRing_of_involution_fixed (sigma q ω) sigma_sigma (symmetricSubalgebra q ω)
    fun _ => mem_symmetricSubalgebra

/-- Over a field in which `2` is invertible, the symmetric part of the rank two quantum torus
with the determinant form, at a parameter `q` which is not a root of unity, is a simple ring. -/
theorem isSimpleRing_symmetricSubalgebra_detForm (h2 : (2 : k) ≠ 0) (q : kˣ)
    (hq : ∀ n : ℕ, 0 < n → (q : k) ^ n ≠ 1) :
    IsSimpleRing (symmetricSubalgebra q detForm) :=
  isSimpleRing_symmetricSubalgebra h2 (fun a b => detForm_swap b a) hq exists_detForm_ne_zero

/-- Over a field in which `2` is invertible and for `q` not a root of unity, every ring
homomorphism from the symmetric part of the rank two quantum torus with the determinant form to
a non-zero ring is injective. -/
theorem injective_of_ringHom_symmetricSubalgebra_detForm (h2 : (2 : k) ≠ 0) (q : kˣ)
    (hq : ∀ n : ℕ, 0 < n → (q : k) ^ n ≠ 1) {B : Type*} [Ring B] [Nontrivial B]
    (f : symmetricSubalgebra q detForm →+* B) : Function.Injective f :=
  have := isSimpleRing_symmetricSubalgebra_detForm h2 q hq
  f.injective

end QuantumTorus

end Skein
