import Canon.Algebra.ConjLinearAntiAutomorphism
import Canon.Lemmas.SharedLemmas.Switch.HeckeBead.Trace
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.Hecke.LimitTrace

/-!
# Positivity of the Markov trace at a root of unity, with the official quantum integers

At `q = exp (2 π i / ℓ)` the Markov trace of weight `(q - q ^ k) / ((1 + q) (1 - q ^ k))` has the
parameter `v ^ (k + 1) / [k]` on the generators, where `v = exp (π i / ℓ)` and `[k]` is the quantum
integer `balancedInt v k`. So it is the weighted trace of the path representation, which is
positive.

## Main results

* `HeckeAlgebraB.markovTrace_positive_of_root_switched`: positivity of the Markov trace.
-/

open scoped ComplexConjugate ComplexOrder Real

namespace SharedLemmas.HeckeBead

open HeckeAlgebraB

section MarkovTrace

variable {F : Type*} [Field F] {q : F}

/-- A Markov trace has the weight `η` exactly when it has the parameter `q - (1 + q) η` on the
last generators. -/
theorem isMarkovTrace_and_apply_idem_iff (hq : 1 + q ≠ 0) (η : F)
    (Tr : Limit F (q - 1) q →ₗ[F] F) :
    IsMarkovTrace q Tr ∧ Tr (toLimit _ _ 2 (idem q 0)) = η ↔
      Tr 1 = 1 ∧ (∀ x y : Limit F (q - 1) q, Tr (x * y) = Tr (y * x)) ∧
        ∀ (n : ℕ) (x : HeckeAlgebraB F (q - 1) q (n + 1)),
          Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (T _ _ (n := n + 2) (Fin.last n))) =
            (q - (1 + q) * η) * Tr (toLimit _ _ (n + 1) x) := by
  have h (ω : F) (n : ℕ) (x : HeckeAlgebraB F (q - 1) q (n + 1)) :
      Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (idem q (Fin.last n))) =
          ω * Tr (toLimit _ _ (n + 1) x) ↔
        Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (T _ _ (n := n + 2) (Fin.last n))) =
          (q - (1 + q) * ω) * Tr (toLimit _ _ (n + 1) x) := by
    rw [idem, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm,
      mul_one, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hq]
    constructor <;> intro h <;> linear_combination -h
  have h0 (ω : F) (h1 : Tr 1 = 1)
      (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB F (q - 1) q (n + 1)),
        Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (idem q (Fin.last n))) =
          ω * Tr (toLimit _ _ (n + 1) x)) : Tr (toLimit _ _ 2 (idem q 0)) = ω := by
    have := h3 0 1
    rwa [map_one, one_mul, h1, mul_one] at this
  constructor
  · rintro ⟨⟨h1, h2, ω, h3⟩, rfl⟩
    refine ⟨h1, h2, fun n x => (h _ n x).1 ?_⟩
    rw [h0 ω h1 h3, h3]
  · rintro ⟨h1, h2, h3⟩
    have h3' := fun n x => (h η n x).2 (h3 n x)
    exact ⟨⟨h1, h2, η, h3'⟩, h0 η h1 h3'⟩

end MarkovTrace

section Star

variable {q : ℂ} (hq : 1 + q ≠ 0)

/-- The star operation of the limit is an involution. -/
theorem involutive_limitStarAnti (hβ : conj q = q ∨ q * conj q = 1) :
    Function.Involutive (limitStarAnti q hq hβ) :=
  limitMap_limitMap _ _ fun _ => starAnti_starAnti hq hβ

/-- The star operation of the limit is a conjugate-linear anti-automorphism. -/
theorem isConjLinearAntiAutomorphism_limitStarAnti (hβ : conj q = q ∨ q * conj q = 1) :
    Algebra.IsConjLinearAntiAutomorphism (R := ℂ) (limitStarAnti q hq hβ) := by
  refine ⟨(involutive_limitStarAnti hq hβ).bijective, fun x y => ?_,
    limitMap_smul _ _ fun _ => starAnti_smul hq hβ, limitMap_mul _ _ fun _ => starAnti_mul hq hβ⟩
  obtain ⟨m, u, v, rfl, rfl⟩ := exists_toLimit_eq₂ _ _ x y
  rw [← map_add, limitStarAnti_toLimit, starAnti_add, map_add]
  rfl

variable (hq1 : q * conj q = 1)

/-- For `q` of modulus one the star operation inverts the generators. -/
theorem limitStarAnti_T_inverse (n : ℕ) (i : Fin (n - 1)) :
    limitStarAnti q hq (.inr hq1) (toLimit _ _ n (T _ _ i)) * toLimit _ _ n (T _ _ i) = 1 ∧
      toLimit _ _ n (T _ _ i) * limitStarAnti q hq (.inr hq1) (toLimit _ _ n (T _ _ i)) = 1 := by
  have hc : T (q - 1) q i * starGen q i = starGen q i * T (q - 1) q i := by
    simp [starGen, mul_add, add_mul]
  rw [limitStarAnti_toLimit, starAnti_T, ← map_mul, ← map_mul, hc, starGen_mul_T q hq hq1 i,
    map_one]
  exact ⟨rfl, rfl⟩

/-- A conjugate-linear anti-automorphism of the limit that inverts the generators is the star
operation. -/
theorem eq_limitStarAnti {s : Limit ℂ (q - 1) q → Limit ℂ (q - 1) q}
    (hs : Algebra.IsConjLinearAntiAutomorphism (R := ℂ) s)
    (hT : ∀ (n : ℕ) (i : Fin (n - 1)),
      s (toLimit _ _ n (T _ _ i)) * toLimit _ _ n (T _ _ i) = 1) :
    s = limitStarAnti q hq (.inr hq1) := by
  obtain ⟨hbij, hadd, hsmul, hmul⟩ := hs
  have h1 : s 1 = 1 := by
    obtain ⟨y, hy⟩ := hbij.2 1
    have h := hmul 1 y
    rwa [one_mul, hy, one_mul, eq_comm] at h
  funext y
  obtain ⟨m, x, rfl⟩ := exists_toLimit_eq _ _ y
  rw [limitStarAnti_toLimit]
  induction x using Induced.induction_left with
  | h1 => rw [starAnti_one, map_one, h1]
  | hadd x y hx hy => rw [starAnti_add, map_add, map_add, hadd, hx, hy]
  | hsmul c x hx => rw [starAnti_smul, map_smul, map_smul, hsmul, hx]
  | hmul i x hx =>
    rw [starAnti_mul, map_mul, map_mul, hmul, hx,
      left_inv_eq_right_inv (hT m i) (limitStarAnti_T_inverse hq hq1 m i).2, limitStarAnti_toLimit]

end Star

section Parameters

open HeckeAlgebraB.Bead

variable {l k : ℕ} [NeZero l]

/-- A proper power of the parameter is not one. -/
theorem root_pow_ne_one (hk : 1 ≤ k) (hkl : k < l) : root l ^ k ≠ 1 := by
  rw [root_eq_exp]
  exact (Complex.isPrimitiveRoot_exp l (NeZero.ne l)).pow_ne_one_of_pos_of_lt (by omega) hkl

/-- The parameter is not `-1`. -/
theorem one_add_root_ne_zero (hl : 3 ≤ l) : 1 + root l ≠ 0 := fun h =>
  root_pow_ne_one (k := 2) one_le_two hl (by linear_combination (root l - 1) * h)

/-- The weight of the trace as a quotient of sines. -/
theorem weight_eq_sin (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k)) =
      ((Real.sin ((k - 1) * π / l) / (2 * Real.cos (π / l) * Real.sin (k * π / l)) : ℝ) : ℂ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hv := (halfUnit l).ne_zero
  have hI := Complex.I_ne_zero
  have hr : root l = halfUnit l ^ 2 := by rw [sq]; exact half_mul_half.symm
  have hsin (m : ℕ) : (Real.sin (m * π / l) : ℂ) =
      (halfUnit l ^ m - ((halfUnit l : ℂ) ^ m)⁻¹) / (2 * Complex.I) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hI), mul_comm (m : ℝ), mul_comm, ← halfUnit_pow_sub,
      Units.val_inv_eq_inv_val, inv_pow]
  have hcos : (2 * Real.cos (π / l) : ℂ) = halfUnit l + (halfUnit l : ℂ)⁻¹ := by
    have h : ((π / l : ℝ) : ℂ) * Complex.I = π * Complex.I / l := by push_cast; ring
    rw [Complex.ofReal_cos, Complex.two_cos, neg_mul, Complex.exp_neg, h]
    rfl
  have h1 := one_add_root_ne_zero hl
  have h2 := sub_ne_zero.2 (root_pow_ne_one hk hkl)
  rw [Nat.cast_add_one, add_sub_cancel_right, ← Nat.cast_add_one, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, hsin, hsin, hcos]
  rw [add_comm, hr] at h1
  rw [hr, ← pow_mul, mul_comm, pow_mul] at h2
  rw [hr, ← neg_sub _ (1 : ℂ), ← pow_mul, mul_comm 2, pow_mul, add_comm (1 : ℂ)]
  field_simp
  ring

omit [NeZero l] in
/-- The quotient of sines is positive. -/
theorem sin_div_pos (hk : 2 ≤ k) (hkl : k < l) :
    0 < Real.sin ((k - 1) * π / l) / (2 * Real.cos (π / l) * Real.sin (k * π / l)) := by
  have hl : (2 : ℝ) < l := by exact_mod_cast hk.trans_lt hkl
  have hs := sin_pos (m := k - 1) (by omega) (by omega : k - 1 < l)
  rw [Nat.cast_pred (by omega), mul_comm π] at hs
  refine div_pos hs (mul_pos (mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩))
    (mul_comm π _ ▸ sin_pos (by omega) hkl))
  · have : 0 < π / l := by positivity
    linarith [Real.pi_pos]
  · exact div_lt_div_of_pos_left Real.pi_pos two_pos hl

/-- The parameter on the generators that belongs to the weight of the trace. -/
theorem root_sub_mul_weight (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    root l - (1 + root l) * ((root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k))) =
      halfUnit l ^ (k + 1) / balancedInt (halfUnit l) k := by
  have hv := (halfUnit l).ne_zero
  have h := balancedInt_natCast_mul_sub (halfUnit l) k
  have h1 := one_add_root_ne_zero hl
  have h2 := sub_ne_zero.2 (root_pow_ne_one hk hkl).symm
  have h3 := (balancedInt_pos hk hkl).ne'
  have hr : root l = halfUnit l ^ 2 := by rw [sq]; exact half_mul_half.symm
  rw [Units.val_inv_eq_inv_val, inv_pow] at h
  rw [hr] at h1 h2 ⊢
  field_simp at h ⊢
  linear_combination -(halfUnit l : ℂ) ^ k * h

end Parameters

end SharedLemmas.HeckeBead

namespace HeckeAlgebraB

open SharedLemmas.HeckeBead

/-- **Positivity of the Markov trace at `q = exp (2πi / ℓ)`.**  The trace is the weighted trace of
the path representation, whose weights are added up with the quantum integers `balancedInt`. -/
theorem markovTrace_positive_of_root_switched (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k < ℓ) (q : ℂ)
    (hq : q = Complex.exp (2 * π * Complex.I / ℓ)) :
    let ι := fun n => DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q)
      (fun _ _ h => incl (q - 1) q h) n
    let g : ∀ n, Fin (n - 1) → HeckeAlgebraB ℂ (q - 1) q n :=
      fun n i => q • 1 - (1 + q) • idem q i
    1 + q ≠ 0 ∧ q ^ k ≠ 1 ∧
    (q - q ^ k) / ((1 + q) * (1 - q ^ k)) =
      ((Real.sin ((k - 1) * π / ℓ) / (2 * Real.cos (π / ℓ) * Real.sin (k * π / ℓ)) : ℝ) : ℂ) ∧
    0 < Real.sin ((k - 1) * π / ℓ) / (2 * Real.cos (π / ℓ) * Real.sin (k * π / ℓ)) ∧
    ∃ (s : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →
        DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h))
      (tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ),
      (∀ s' : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →
          DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h),
        (Algebra.IsConjLinearAntiAutomorphism (R := ℂ) s' ∧
          ∀ (n : ℕ) (i : Fin (n - 1)),
            s' (ι n (g _ i)) * ι n (g _ i) = 1 ∧
              ι n (g _ i) * s' (ι n (g _ i)) = 1)
          ↔ s' = s) ∧
      Function.Involutive s ∧
      (∀ (n : ℕ) (i : Fin (n - 1)),
        ι n (idem q i) * ι n (idem q i) =
            ι n (idem q i) ∧
          s (ι n (idem q i)) = ι n (idem q i)) ∧
      (∀ tr' : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
        (IsMarkovTrace q tr' ∧ tr' (ι 2 (idem q 0)) =
          (q - q ^ k) / ((1 + q) * (1 - q ^ k))) ↔ tr' = tr) ∧
      ∀ x, 0 ≤ (tr (s x * x)).re ∧ (tr (s x * x)).im = 0 := by
  intro ι g
  have : NeZero ℓ := ⟨by omega⟩
  obtain rfl : q = Bead.root ℓ := hq.trans Bead.root_eq_exp.symm
  have hl : 3 ≤ ℓ := by omega
  have hk1 : 1 ≤ k := by omega
  have hone := one_add_root_ne_zero hl
  have hmod : Bead.root ℓ * conj (Bead.root ℓ) = 1 := by
    rw [Bead.root, Bead.conj_phase, mul_inv_cancel₀ (Bead.phase_ne_zero _)]
  have hg (n : ℕ) (i : Fin (n - 1)) : g n i = T (Bead.root ℓ - 1) (Bead.root ℓ) i := by
    simp only [g, idem, smul_smul, mul_inv_cancel₀ hone, one_smul, sub_sub_cancel]
  obtain ⟨tr, h1, h2, h3⟩ := exists_limit_trace (Bead.root ℓ - 1) (Bead.root ℓ)
    (halfUnit ℓ ^ (k + 1) / balancedInt (halfUnit ℓ) k)
  refine ⟨hone, root_pow_ne_one hk1 hkl, weight_eq_sin hl hk1 hkl, sin_div_pos hk hkl,
    limitStarAnti (Bead.root ℓ) hone (.inr hmod), tr, fun s' => ⟨fun h => ?_, ?_⟩,
    involutive_limitStarAnti hone _, fun n i => ⟨?_, ?_⟩, fun tr' => ?_, fun x => ?_⟩
  · exact eq_limitStarAnti hone hmod h.1 fun n i => hg n i ▸ (h.2 n i).1
  · rintro rfl
    refine ⟨isConjLinearAntiAutomorphism_limitStarAnti hone _, fun n i => ?_⟩
    rw [hg]
    exact limitStarAnti_T_inverse hone hmod n i
  · rw [← map_mul]
    exact congrArg (ι n) (Quadratic.idemOf_mul_self hone (T_mul_self _ _ i))
  · exact congrArg (ι n) (starAnti_idem hone _ i)
  · refine (isMarkovTrace_and_apply_idem_iff hone _ tr').trans ?_
    rw [root_sub_mul_weight hl hk1 hkl]
    exact ⟨fun h => limit_trace_unique h.1 h.2.1 h.2.2 h1 h2 h3, fun h => h ▸ ⟨h1, h2, h3⟩⟩
  · obtain ⟨m, y, rfl⟩ := exists_toLimit_eq _ _ x
    have h := isOcneanuTrace_nonneg hl hk1 hkl hone (.inr hmod)
      (isOcneanuTrace_of_limit_trace h1 h2 h3) y
    rw [limitStarAnti_toLimit, ← map_mul]
    exact ⟨(Complex.nonneg_iff.1 h).1, (Complex.nonneg_iff.1 h).2.symm⟩

end HeckeAlgebraB
