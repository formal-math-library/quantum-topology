import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.Length

/-!
# A lower bound for the growth of lengths

For a finite module `Q` over a noetherian local ring whose support has dimension at least `n` the
lengths of `Q / I ^ k Q` are not bounded by a multiple of `k ^ (n - 1)`.  The same holds modulo the
`k`-th powers of finitely many elements, where this is the length of the top Koszul cohomology.

## Main results

* `Koszul.exists_lt_length_quotient_smul_top`
* `Koszul.not_exists_length_mul_le`
-/

namespace Koszul

variable {B : Type*} [CommRing B]

section

variable {M : Type*} [AddCommGroup M] [Module B M]

/-- If an ideal `J` contains all `b` with `b • m = 0`, then `B / J` is not longer than the submodule
that `m` generates. -/
theorem length_quotient_le_length_range {J : Ideal B} (m : M) (h : ∀ b : B, b • m = 0 → b ∈ J) :
    Module.length B (B ⧸ J) ≤ Module.length B (LinearMap.range (LinearMap.toSpanSingleton B M m)) :=
  calc Module.length B (B ⧸ J)
    _ ≤ Module.length B (B ⧸ LinearMap.ker (LinearMap.toSpanSingleton B M m)) :=
        Module.length_le_of_surjective (Submodule.factor fun b hb => h b hb)
          (Submodule.factor_surjective _)
    _ = _ := (LinearMap.toSpanSingleton B M m).quotKerEquivRange.length_eq

/-- The **Artin–Rees lemma** for the multiples of one element `m`: a multiple in a high power of `I`
has its coefficient in a high power of `I`, up to any ideal `P` that contains all `b` with
`b • m = 0`. -/
theorem exists_mem_sup_pow_of_smul_mem [IsNoetherianRing B] [Module.Finite B M] (I P : Ideal B)
    (m : M) (h : ∀ b : B, b • m = 0 → b ∈ P) :
    ∃ c : ℕ, ∀ (k : ℕ) (b : B), b • m ∈ (I ^ (k + c) • ⊤ : Submodule B M) → b ∈ P ⊔ I ^ k := by
  obtain ⟨c, hc⟩ := I.exists_pow_inf_eq_pow_smul (B ∙ m)
  refine ⟨c, fun k b hb => ?_⟩
  have h₁ : b • m ∈ I ^ (k + c - c) • (I ^ c • ⊤ ⊓ (B ∙ m)) := by
    rw [← hc (k + c) (Nat.le_add_left c k)]
    exact ⟨hb, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m)⟩
  rw [Nat.add_sub_cancel] at h₁
  obtain ⟨a, ha, hab⟩ := Submodule.mem_smul_span_singleton.mp
    (Submodule.smul_mono le_rfl inf_le_right h₁)
  have h₂ : (b - a) • m = 0 := by rw [sub_smul, hab, sub_self]
  simpa using Submodule.add_mem_sup (h _ h₂) ha

end

/-- For primes `P₀ < P₁` the length of `B / (P₁ + I ^ k)` is at most the growth of the length of
`B / (P₀ + I ^ k)` in a fixed number of steps. -/
theorem exists_length_add_le [IsNoetherianRing B] (I : Ideal B) {P₀ P₁ : Ideal B} [P₀.IsPrime]
    (h : P₀ < P₁) :
    ∃ c : ℕ, ∀ k : ℕ, Module.length B (B ⧸ (P₀ ⊔ I ^ k)) +
      Module.length B (B ⧸ (P₁ ⊔ I ^ (k + c))) ≤ Module.length B (B ⧸ (P₀ ⊔ I ^ (k + c))) := by
  obtain ⟨x, hx, hx'⟩ := Set.exists_of_ssubset h
  obtain ⟨c, hc⟩ := exists_mem_sup_pow_of_smul_mem I P₀ (Ideal.Quotient.mk P₀ x) fun b hb => by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem] at hb
    exact (Ideal.IsPrime.mem_or_mem ‹_› hb).resolve_right hx'
  refine ⟨c, fun k => ?_⟩
  set J := P₀ ⊔ I ^ (k + c)
  set S := LinearMap.range (LinearMap.toSpanSingleton B (B ⧸ J) (Ideal.Quotient.mk J x))
  rw [Module.length_eq_add_of_exact S.subtype S.mkQ S.injective_subtype S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)]
  refine add_le_add (length_quotient_le_length_range _ fun b hb => hc k b ?_) ?_
  · rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem] at hb
    obtain ⟨p, hp, i, hi, hpi⟩ := Submodule.mem_sup.mp hb
    have : b • Ideal.Quotient.mk P₀ x = i • (1 : B ⧸ P₀) := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← hpi, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_add, Algebra.smul_def, mul_one,
        Ideal.Quotient.algebraMap_eq]
    exact this ▸ Submodule.smul_mem_smul hi trivial
  · have hJ : J ≤ P₁ ⊔ I ^ (k + c) := sup_le_sup_right h.le _
    refine Module.length_le_of_surjective (S.liftQ (Submodule.factor hJ) ?_) fun y => ?_
    · rintro _ ⟨b, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Ideal.mul_mem_left _ b (le_sup_left (a := P₁) hx))
    · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨S.mkQ (Submodule.Quotient.mk b), rfl⟩

variable [IsNoetherianRing B] [IsLocalRing B] {I : Ideal B}

/-- For the smallest prime `P` of a chain of `n + 1` primes the lengths of `B / (P + I ^ k)` are not
bounded by a multiple of `k ^ (n - 1)`. -/
theorem exists_lt_length_quotient_sup_pow (hI : I ≠ ⊤) (n : ℕ) :
    ∀ p : LTSeries (PrimeSpectrum B), p.length = n → ∀ C : ℕ, ∃ k : ℕ, 0 < k ∧
      ((C * k ^ n : ℕ) : ℕ∞) < k * Module.length B (B ⧸ (p.head.asIdeal ⊔ I ^ k)) := by
  induction n with
  | zero =>
    intro p _ C
    refine ⟨C + 1, Nat.succ_pos C, ?_⟩
    have : Nontrivial (B ⧸ (p.head.asIdeal ⊔ I ^ (C + 1))) := by
      refine Ideal.Quotient.nontrivial_iff.mpr (ne_of_lt (lt_of_le_of_lt (sup_le
        (IsLocalRing.le_maximalIdeal p.head.isPrime.ne_top)
        ((Ideal.pow_le_self C.succ_ne_zero).trans (IsLocalRing.le_maximalIdeal hI)))
        (IsLocalRing.maximalIdeal.isMaximal B).ne_top.lt_top))
    rw [pow_zero, mul_one]
    exact (Nat.cast_lt.mpr C.lt_succ_self).trans_le
      (ENat.self_le_mul_right _ (Module.length_pos (R := B)).ne')
  | succ n ih =>
    intro p hp C
    by_contra! hC
    have hp' : p.length ≠ 0 := hp ▸ n.succ_ne_zero
    have hlt : p.head.asIdeal < (p.tail hp').head.asIdeal := by
      rw [RelSeries.head_tail]
      exact p.strictMono (Fin.lt_def.mpr (by
        rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]; exact one_pos))
    obtain ⟨c, hc⟩ := exists_length_add_le I hlt
    have hg (k m : ℕ) (hkm : k ≤ m) :
        Module.length B (B ⧸ ((p.tail hp').head.asIdeal ⊔ I ^ k)) ≤
          Module.length B (B ⧸ ((p.tail hp').head.asIdeal ⊔ I ^ m)) :=
      Module.length_le_of_surjective
        (Submodule.factor (sup_le_sup_left (Ideal.pow_le_pow_right hkm) _))
        (Submodule.factor_surjective _)
    have hj (k j : ℕ) : j * Module.length B (B ⧸ ((p.tail hp').head.asIdeal ⊔ I ^ k)) ≤
        Module.length B (B ⧸ (p.head.asIdeal ⊔ I ^ (k + j * c))) := by
      induction j with
      | zero => simp
      | succ j hj =>
        rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul, ← add_assoc]
        exact (add_le_add hj (hg k _ (by omega))).trans (hc _)
    obtain ⟨k, hk, hk'⟩ := ih (p.tail hp') (by simp [RelSeries.tail_length, hp]) (C * (1 + c) ^ n)
    refine hk'.not_ge ((hj k k).trans ?_)
    have h₁ := hC (k + k * c) (by positivity)
    rw [show C * (k + k * c) ^ (n + 1) = (k + k * c) * (C * (1 + c) ^ n * k ^ n) by
      rw [pow_succ, show k + k * c = k * (1 + c) by ring, mul_pow]; ring, Nat.cast_mul] at h₁
    exact (ENat.mul_le_mul_left_iff (Nat.cast_ne_zero.mpr (by positivity))
      (ENat.natCast_ne_top _)).mp h₁

variable {Q : Type*} [AddCommGroup Q] [Module B Q] [Module.Finite B Q] {n : ℕ}

/-- **Growth of lengths.**  If the support of a finite module `Q` over a noetherian local ring has
dimension at least `n`, the lengths of `Q / J k Q`, with `J k` in the `k`-th power of a proper
ideal, are not bounded by a multiple of `k ^ (n - 1)`. -/
theorem exists_lt_length_quotient_smul_top (hI : I ≠ ⊤) (hn : n ≤ Module.supportDim B Q)
    {J : ℕ → Ideal B} (hJ : ∀ k, J k ≤ I ^ k) (C : ℕ) :
    ∃ k : ℕ, 0 < k ∧
      ((C * k ^ n : ℕ) : ℕ∞) < k * Module.length B (Q ⧸ (J k • ⊤ : Submodule B Q)) := by
  obtain ⟨p, hp⟩ := Order.le_krullDim_iff.mp hn
  let p' : LTSeries (PrimeSpectrum B) := p.map Subtype.val fun _ _ h => h
  have hp' : p'.head ∈ Module.support B Q := p.head.2
  obtain ⟨q, hq⟩ := Module.mem_support_iff_exists_annihilator.mp hp'
  obtain ⟨c, hc⟩ := exists_mem_sup_pow_of_smul_mem I p'.head.asIdeal q fun b hb =>
    hq ((Submodule.mem_annihilator_span_singleton _ _).mpr hb)
  have h (k : ℕ) : Module.length B (B ⧸ (p'.head.asIdeal ⊔ I ^ k)) ≤
      Module.length B (Q ⧸ (J (k + c) • ⊤ : Submodule B Q)) := by
    refine (length_quotient_le_length_range
      (Submodule.Quotient.mk q : Q ⧸ (J (k + c) • ⊤ : Submodule B Q)) fun b hb => ?_).trans
      (Module.length_le_of_injective _ (Submodule.injective_subtype _))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hb
    exact hc k b (Submodule.smul_mono_left (hJ _) hb)
  obtain ⟨k, hk, hk'⟩ := exists_lt_length_quotient_sup_pow hI n p' hp (C * (1 + c) ^ n)
  refine ⟨k + c, by omega, ?_⟩
  calc ((C * (k + c) ^ n : ℕ) : ℕ∞) ≤ ((C * (1 + c) ^ n * k ^ n : ℕ) : ℕ∞) := by
        rw [mul_assoc, ← mul_pow]
        exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))
    _ < _ := hk'
    _ ≤ _ := mul_le_mul' (Nat.cast_le.mpr (k.le_add_right c)) (h k)

/-- **Growth of the top Koszul cohomology.**  If the support of a finite module over a noetherian
local ring has dimension at least `n`, the lengths modulo the `k`-th powers of elements `w i` of the
maximal ideal are not bounded by a multiple of `k ^ (n - 1)`. -/
theorem not_exists_length_mul_le {ι : Type*} (w : ι → B)
    (hw : ∀ i, w i ∈ IsLocalRing.maximalIdeal B) (hn : n ≤ Module.supportDim B Q) :
    ¬ ∃ C : ℕ, ∀ k : ℕ, 0 < k → (k : ℕ∞) * Module.length B
      (Q ⧸ (Ideal.span (Set.range fun i => w i ^ k) • (⊤ : Submodule B Q))) ≤ (C * k ^ n : ℕ) := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk, hk'⟩ := exists_lt_length_quotient_smul_top
    (IsLocalRing.maximalIdeal.isMaximal B).ne_top hn
    (J := fun k => Ideal.span (Set.range fun i => w i ^ k))
    (fun k => Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => Ideal.pow_mem_pow (hw i) k)) C
  exact hk'.not_ge (hC k hk)

end Koszul
