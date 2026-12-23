import Canon.NumberTheory.NumberField.MaximalOrder
import Canon.Computability.Probabilistic.Algorithm
import Mathlib.Data.ENat.Lattice
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.RationalRoot

open Polynomial NumberField

namespace MaximalOrderSanity

local notation "α₀" => ((1 : ℚ), (-1 : ℚ))

theorem mem_span_of_int (a b : ℤ) :
    ((a : ℚ), (b : ℚ)) ∈ Submodule.span ℤ {(1 : ℚ × ℚ), ((1 : ℚ), (0 : ℚ))} := by
  have e : ((a : ℚ), (b : ℚ)) = b • (1 : ℚ × ℚ) + (a - b) • ((1 : ℚ), (0 : ℚ)) := by
    ext <;> simp
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem int_coords_of_isIntegral {x : ℚ × ℚ} (hx : IsIntegral ℤ x) :
    ∃ a b : ℤ, x = ((a : ℚ), (b : ℚ)) := by
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.map (AlgHom.fst ℤ ℚ ℚ))
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.map (AlgHom.snd ℤ ℚ ℚ))
  exact ⟨a, b, Prod.ext (by simpa using ha.symm) (by simpa using hb.symm)⟩

theorem mem_adjoin_alpha {x : ℚ × ℚ} (hx : x ∈ Algebra.adjoin ℤ {α₀}) :
    ∃ a b : ℤ, x = ((a : ℚ), (b : ℚ)) ∧ (2 : ℤ) ∣ a - b := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, -1, by simp, ⟨1, by norm_num⟩⟩
  | algebraMap r => exact ⟨r, r, by ext <;> simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl, hab⟩ := hx
    obtain ⟨c, d, rfl, hcd⟩ := hy
    refine ⟨a + c, b + d, by simp, ?_⟩
    rw [show a + c - (b + d) = a - b + (c - d) by ring]
    exact dvd_add hab hcd
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl, hab⟩ := hx
    obtain ⟨c, d, rfl, hcd⟩ := hy
    refine ⟨a * c, b * d, by simp, ?_⟩
    rw [show a * c - b * d = a * (c - d) + d * (a - b) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hcd a) (dvd_mul_of_dvd_right hab d)

theorem even_fst_mem_adjoin (z : ℤ) :
    ((((2 * z : ℤ)) : ℚ), (0 : ℚ)) ∈ Algebra.adjoin ℤ {α₀} := by
  have e : ((((2 * z : ℤ)) : ℚ), (0 : ℚ)) = z • ((1 : ℚ × ℚ) + α₀) := by
    ext <;> simp
    ring
  rw [e]
  exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _)
    (Algebra.subset_adjoin (Set.mem_singleton _))) z

theorem finrank_rat_prod : Module.finrank ℚ (ℚ × ℚ) = 2 := by
  simp [Module.finrank_prod]

theorem discr_alpha :
    Algebra.discr ℚ (fun i : Fin (Module.finrank ℚ (ℚ × ℚ)) => α₀ ^ (i : ℕ)) = 4 := by
  generalize hn : Module.finrank ℚ (ℚ × ℚ) = n
  rw [finrank_rat_prod] at hn
  subst hn
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  norm_num

/-- `disc(1, 0) = det [[2, 0], [0, 0]] = 0` in `ℚ × ℚ`: `0` is not primitive. -/
theorem discr_zero :
    Algebra.discr ℚ (fun i : Fin (Module.finrank ℚ (ℚ × ℚ)) => (0 : ℚ × ℚ) ^ (i : ℕ)) = 0 := by
  generalize hn : Module.finrank ℚ (ℚ × ℚ) = n
  rw [finrank_rat_prod] at hn
  subst hn
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply]

theorem isIntegral_one_zero : IsIntegral ℤ ((1 : ℚ), (0 : ℚ)) :=
  ⟨X ^ 2 - X, monic_X_pow_sub (by rw [degree_X]; norm_num), by simp⟩

theorem mem_bot_iff_dvd {p : ℕ} (hp : p.Prime) (m : ℕ) (n : ℤ) :
    (p : ℚ)⁻¹ ^ m * n ∈ (⊥ : Subring ℚ) ↔ (p : ℤ) ^ m ∣ n := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Subring.mem_bot]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h : (n : ℚ) = (p : ℚ) ^ m * k := by
      rw [hk, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0, one_pow, one_mul]
    exact_mod_cast h
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp0, one_pow, one_mul]⟩

theorem X_sq_sub_one_ne_zero : (X ^ 2 - 1 : ℚ[X]) ≠ 0 := fun h => by
  have := congrArg (eval 0) h
  simp at this

theorem even_of_mem_radical_two {A : Subring (ℚ × ℚ)}
    (hA : ∀ x ∈ A, ∃ a b : ℤ, x = ((a : ℚ), (b : ℚ))) {y : ℚ × ℚ}
    (hy : y ∈ ((Ideal.span {((2 : ℕ) : A)}).radical.toAddSubgroup).map A.subtype.toAddMonoidHom) :
    ∃ a b : ℤ, y = (((2 * a : ℤ) : ℚ), ((2 * b : ℤ) : ℚ)) := by
  obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.mp hy
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
  obtain ⟨u, v, huv⟩ := hA a a.2
  obtain ⟨s, t, hst⟩ := hA c c.2
  have hcoe : (c : ℚ × ℚ) * 2 = (a : ℚ × ℚ) ^ k := by
    have h := congrArg Subtype.val hc
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] at h
    simpa using h
  rw [huv, hst] at hcoe
  have h1 : (s : ℚ) * 2 = (u : ℚ) ^ k := by simpa using congrArg Prod.fst hcoe
  have h2 : (t : ℚ) * 2 = (v : ℚ) ^ k := by simpa using congrArg Prod.snd hcoe
  have hu : (2 : ℤ) ∣ u ^ k := ⟨s, by exact_mod_cast h1.symm.trans (mul_comm _ _)⟩
  have hv : (2 : ℤ) ∣ v ^ k := ⟨t, by exact_mod_cast h2.symm.trans (mul_comm _ _)⟩
  obtain ⟨w, rfl⟩ := Int.prime_two.dvd_of_dvd_pow hu
  obtain ⟨z, rfl⟩ := Int.prime_two.dvd_of_dvd_pow hv
  exact ⟨w, z, by simpa using huv⟩

theorem prime_eq_two_of_sq_dvd_discr {p : ℕ} (hp : p.Prime)
    (hd : (p : ℤ) ^ 2 ∣
      (Algebra.discr ℚ fun i : Fin (Module.finrank ℚ (ℚ × ℚ)) => α₀ ^ (i : ℕ)).num) : p = 2 := by
  rw [discr_alpha] at hd
  have h4 : (p : ℤ) ^ 2 ∣ 4 := by simpa using hd
  have h4 : p ^ 2 ∣ 4 := by exact_mod_cast h4
  have hle : p ^ 2 ≤ 4 := Nat.le_of_dvd (by norm_num) h4
  have h2 := hp.two_le
  nlinarith

/-- The one-instruction RAM program `HALT` is deterministic; the program `m[0] ← RAND` is not. -/
theorem isDeterministic_halt_not_rand :
    Computability.RandRAM.IsDeterministic
        (Computability.RandRAM.ofRAM [Computability.RAM.Instr.halt]) ∧
      ¬ Computability.RandRAM.IsDeterministic
        [Computability.RandRAM.Instr.rand (Computability.RAM.Dest.direct 0)] := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro ⟨Q, hQ⟩
  cases Q with
  | nil => simp [Computability.RandRAM.ofRAM] at hQ
  | cons i Q => simp [Computability.RandRAM.ofRAM] at hQ

/-- Everything the naive algorithm returns from an integral `α` is integral over `ℤ`. -/
theorem isIntegral_of_mem_naiveRingOfIntegers {K : Type*} [CommRing K] [Algebra ℚ K] {α : K}
    (hα : IsIntegral ℤ α) {x : K} (hx : x ∈ naiveRingOfIntegers α) : IsIntegral ℤ x := by
  have h : naiveRingOfIntegers α ≤ Subalgebra.toSubmodule (integralClosure ℤ K) := by
    refine Submodule.span_le.mpr ?_
    rintro y (⟨i, rfl⟩ | ⟨hy, -⟩)
    · exact hα.pow _
    · exact hy
  exact h hx

/-- In `ℚ × ℚ`, the naive algorithm from `α₀ = (1, −1)` returns `ℤ × ℤ = ℤ(1, 1) + ℤ(1, 0)`:
the representative `(2 + 2α₀)/4 = (1, 0)` of `ℤ[α₀]` in `¼ℤ[α₀]` is found. -/
theorem naiveRingOfIntegers_alpha :
    naiveRingOfIntegers α₀ = Submodule.span ℤ {(1 : ℚ × ℚ), ((1 : ℚ), (0 : ℚ))} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x (⟨i, rfl⟩ | ⟨hx, -⟩)
    · obtain ⟨a, b, e, -⟩ := mem_adjoin_alpha
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) (i : ℕ))
      beta_reduce
      rw [e]
      exact mem_span_of_int a b
    · obtain ⟨a, b, rfl⟩ := int_coords_of_isIntegral hx
      exact mem_span_of_int a b
  · refine Submodule.span_le.mpr ?_
    have h2 : 0 < Module.finrank ℚ (ℚ × ℚ) := by rw [finrank_rat_prod]; norm_num
    rintro x (rfl | rfl)
    · exact Submodule.subset_span (Or.inl (Set.mem_range.mpr ⟨⟨0, h2⟩, pow_zero _⟩))
    · refine Submodule.subset_span (Or.inr ?_)
      rw [Set.mem_ofPred_eq]
      refine ⟨isIntegral_one_zero, fun _ => ⟨2, ?_⟩, ?_⟩
      · rw [discr_alpha]; simp
      · dsimp only
        rw [discr_alpha, Fin.sum_univ_eq_sum_range (fun i => (((2 : ℕ) : ℚ) / 4) • α₀ ^ i),
          finrank_rat_prod]
        ext <;> simp [Finset.sum_range_succ]
        norm_num

/-- The decided degenerate case `d = 0`: from `α = 0` in `ℚ × ℚ` (`disc(1, 0) = 0`) no
representative is tested, and the output is the span `ℤ·1` of the powers `1, 0`. -/
theorem naiveRingOfIntegers_zero :
    naiveRingOfIntegers (0 : ℚ × ℚ) = Submodule.span ℤ {(1 : ℚ × ℚ)} := by
  have h2 : 0 < Module.finrank ℚ (ℚ × ℚ) := by rw [finrank_rat_prod]; norm_num
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x (⟨⟨_ | k, hk⟩, rfl⟩ | ⟨-, c, -⟩)
    · exact Submodule.subset_span (pow_zero _)
    · show (0 : ℚ × ℚ) ^ (k + 1) ∈ Submodule.span ℤ {(1 : ℚ × ℚ)}
      rw [zero_pow k.succ_ne_zero]
      exact Submodule.zero_mem _
    · have h := (c ⟨0, h2⟩).isLt
      have h0 : (Algebra.discr ℚ fun i : Fin (Module.finrank ℚ (ℚ × ℚ)) =>
          (0 : ℚ × ℚ) ^ (i : ℕ)).num.natAbs = 0 := by
        rw [discr_zero]; rfl
      omega
  · refine Submodule.span_le.mpr ?_
    rintro x rfl
    exact Submodule.subset_span (Or.inl (Set.mem_range.mpr ⟨⟨0, h2⟩, pow_zero _⟩))

/-- A round-two step never loses elements: `A ⊆ step_p(A)`. -/
theorem le_pohstZassenhausStep {K : Type*} [CommRing K] (p : ℕ) (A : Subring K) :
    A ≤ pohstZassenhausStep p A := by
  intro x hx
  rw [mem_pohstZassenhausStep]
  intro y hy
  obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.mp hy
  exact AddSubgroup.mem_map.mpr ⟨⟨x, hx⟩ * a, Ideal.mul_mem_left _ _ ha, by simp⟩

/-- The step at `2` enlarges `ℤ[α₀]` by `(1, 0)`, which multiplies the `2`-radical
`2ℤ × 2ℤ ⊆ ℤ[α₀]` into itself. -/
theorem one_zero_mem_pohstZassenhausStep :
    ((1 : ℚ), (0 : ℚ)) ∈ pohstZassenhausStep 2 (Algebra.adjoin ℤ {α₀}).toSubring := by
  rw [mem_pohstZassenhausStep]
  intro y hy
  obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.mp hy
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
  obtain ⟨u, v, huv, -⟩ := mem_adjoin_alpha a.2
  obtain ⟨s, t, hst, -⟩ := mem_adjoin_alpha c.2
  have hcoe : (c : ℚ × ℚ) * 2 = (a : ℚ × ℚ) ^ k := by
    have h := congrArg Subtype.val hc
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] at h
    simpa using h
  rw [huv, hst] at hcoe
  have h1 : (s : ℚ) * 2 = (u : ℚ) ^ k := by simpa using congrArg Prod.fst hcoe
  have h2 : (2 : ℤ) ∣ u ^ k := ⟨s, by exact_mod_cast h1.symm.trans (mul_comm _ _)⟩
  obtain ⟨w, rfl⟩ := Int.prime_two.dvd_of_dvd_pow h2
  refine AddSubgroup.mem_map.mpr ⟨⟨(((2 * w : ℤ) : ℚ), (0 : ℚ)), even_fst_mem_adjoin w⟩, ?_, ?_⟩
  · refine Ideal.mem_radical_iff.mpr ⟨2, Ideal.mem_span_singleton'.mpr
      ⟨⟨(((2 * (w * w) : ℤ) : ℚ), (0 : ℚ)), even_fst_mem_adjoin (w * w)⟩, ?_⟩⟩
    apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
    ext <;> simp
    ring
  · show (((2 * w : ℤ) : ℚ), (0 : ℚ)) = ((1 : ℚ), (0 : ℚ)) * (a : ℚ × ℚ)
    rw [huv]
    simp

/-- The decided degenerate case: the step at `p = 1` is the identity, since `√(1·A) = A ∋ 1`. -/
theorem pohstZassenhausStep_one {K : Type*} [CommRing K] (A : Subring K) :
    pohstZassenhausStep 1 A = A := by
  refine le_antisymm (fun x hx => ?_) (le_pohstZassenhausStep 1 A)
  have h1 : (1 : K) ∈ ((Ideal.span {((1 : ℕ) : A)}).radical.toAddSubgroup).map
      A.subtype.toAddMonoidHom :=
    AddSubgroup.mem_map.mpr ⟨1, Ideal.le_radical (Ideal.mem_span_singleton.mpr (by simp)), by simp⟩
  obtain ⟨a, -, ha⟩ := AddSubgroup.mem_map.mp (mem_pohstZassenhausStep.mp hx 1 h1)
  rw [mul_one] at ha
  rw [← ha]
  exact a.2

/-- The step at `2` of `ℤ[α₀]` excludes `(1/2, 0)`: it sends `(2, 0) = 1 + α₀` of the
`2`-radical to `(1, 0) ∉ ℤ[α₀]`. -/
theorem half_zero_not_mem_pohstZassenhausStep :
    ((1 / 2 : ℚ), (0 : ℚ)) ∉ pohstZassenhausStep 2 (Algebra.adjoin ℤ {α₀}).toSubring := by
  rw [mem_pohstZassenhausStep]
  intro h
  have hy : ((((2 * 1 : ℤ)) : ℚ), (0 : ℚ)) ∈
      (((Ideal.span {((2 : ℕ) : (Algebra.adjoin ℤ {α₀}).toSubring)}).radical.toAddSubgroup).map
        (Algebra.adjoin ℤ {α₀}).toSubring.subtype.toAddMonoidHom) := by
    refine AddSubgroup.mem_map.mpr ⟨⟨_, even_fst_mem_adjoin 1⟩, ?_, rfl⟩
    refine Ideal.mem_radical_iff.mpr
      ⟨2, Ideal.mem_span_singleton'.mpr ⟨⟨_, even_fst_mem_adjoin 1⟩, ?_⟩⟩
    apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
    ext <;> simp
    norm_num
  obtain ⟨a, -, ha⟩ := AddSubgroup.mem_map.mp (h _ hy)
  obtain ⟨u, v, huv, h2⟩ := mem_adjoin_alpha a.2
  have e : (a : ℚ × ℚ) = ((1 : ℚ), (0 : ℚ)) := by
    rw [show (a : ℚ × ℚ) = _ from ha]; ext <;> simp
  rw [e] at huv
  have hu : (u : ℚ) = 1 := by simpa using (congrArg Prod.fst huv).symm
  have hv : (v : ℚ) = 0 := by simpa using (congrArg Prod.snd huv).symm
  have hu : u = 1 := by exact_mod_cast hu
  have hv : v = 0 := by exact_mod_cast hv
  rw [hu, hv] at h2
  norm_num at h2

/-- The step at `2` of a subring `A ⊆ ℤ × ℤ` containing `(2, 0)` and `(0, 2)` stays in
`ℤ × ℤ`: `x·(2, 0)` and `x·(0, 2)` lie in the `2`-radical `⊆ 2ℤ × 2ℤ`. -/
theorem intCoords_of_mem_pohstZassenhausStep_two {A : Subring (ℚ × ℚ)}
    (hA : ∀ x ∈ A, ∃ a b : ℤ, x = ((a : ℚ), (b : ℚ)))
    (h20 : ((2 : ℚ), (0 : ℚ)) ∈ A) (h02 : ((0 : ℚ), (2 : ℚ)) ∈ A) :
    ∀ x ∈ pohstZassenhausStep 2 A, ∃ a b : ℤ, x = ((a : ℚ), (b : ℚ)) := by
  intro x hx
  have hrad : ∀ e : ℚ × ℚ, e * e = 2 * e → (he : e ∈ A) →
      e ∈ ((Ideal.span {((2 : ℕ) : A)}).radical.toAddSubgroup).map A.subtype.toAddMonoidHom := by
    intro e hee he
    refine AddSubgroup.mem_map.mpr ⟨⟨e, he⟩, Ideal.mem_radical_iff.mpr
      ⟨2, Ideal.mem_span_singleton'.mpr ⟨⟨e, he⟩, Subtype.ext ?_⟩⟩, rfl⟩
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
    rw [pow_two, hee]; push_cast; ring
  obtain ⟨a, b, hab⟩ := even_of_mem_radical_two hA (mem_pohstZassenhausStep.mp hx _
    (hrad _ (by ext <;> norm_num) h20))
  obtain ⟨c, d, hcd⟩ := even_of_mem_radical_two hA (mem_pohstZassenhausStep.mp hx _
    (hrad _ (by ext <;> norm_num) h02))
  refine ⟨a, d, Prod.ext ?_ ?_⟩
  · have := congrArg Prod.fst hab
    simp at this
    linarith
  · have := congrArg Prod.snd hcd
    simp at this
    linarith

/-- The step at a prime `p` fixes the diagonal `ℤ = ⊥ ⊆ ℚ × ℚ`: `x·p` lies in the `p`-radical
of `ℤ`, so `x·p = n` with `p ∣ n`, and `x = n/p ∈ ℤ`. -/
theorem pohstZassenhausStep_bot {p : ℕ} (hp : p.Prime) :
    pohstZassenhausStep p (⊥ : Subring (ℚ × ℚ)) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) (le_pohstZassenhausStep p ⊥)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hy : (p : ℚ × ℚ) ∈
      ((Ideal.span {((p : ℕ) : (⊥ : Subring (ℚ × ℚ)))}).radical.toAddSubgroup).map
        (⊥ : Subring (ℚ × ℚ)).subtype.toAddMonoidHom :=
    AddSubgroup.mem_map.mpr ⟨p, Ideal.le_radical (Ideal.mem_span_singleton_self _), by simp⟩
  obtain ⟨a, ha, hax⟩ := AddSubgroup.mem_map.mp (mem_pohstZassenhausStep.mp hx _ hy)
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp a.2
  obtain ⟨m, hm⟩ := Subring.mem_bot.mp c.2
  have hcoe : (c : ℚ × ℚ) * p = (a : ℚ × ℚ) ^ k := by
    have h := congrArg Subtype.val hc
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] at h
    exact h
  rw [← hn, ← hm] at hcoe
  have h1 : (m : ℚ) * p = (n : ℚ) ^ k := by simpa using congrArg Prod.fst hcoe
  have hdvd : (p : ℤ) ∣ n ^ k := ⟨m, by exact_mod_cast h1.symm.trans (mul_comm _ _)⟩
  obtain ⟨t, rfl⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd
  have hxa : x * (p : ℚ × ℚ) = (((p * t : ℤ) : ℚ × ℚ)) := by
    rw [hn]; exact hax.symm
  have hx1 : x.1 * p = p * t := by simpa using congrArg Prod.fst hxa
  have hx2 : x.2 * p = p * t := by simpa using congrArg Prod.snd hxa
  refine Subring.mem_bot.mpr ⟨t, Prod.ext ?_ ?_⟩
  · simpa using (mul_right_cancel₀ hp0 (hx1.trans (mul_comm _ _))).symm
  · simpa using (mul_right_cancel₀ hp0 (hx2.trans (mul_comm _ _))).symm

/-- The Pohst–Zassenhaus order contains the equation order `ℤ[α]` it starts from. -/
theorem adjoin_le_pohstZassenhausOrder {K : Type*} [CommRing K] [Algebra ℚ K] (α : K) :
    (Algebra.adjoin ℤ {α}).toSubring ≤ pohstZassenhausOrder α :=
  le_sup_left

/-- In `ℚ × ℚ`, the Pohst–Zassenhaus order of `α₀` contains `(1, 0) ∉ ℤ[α₀]`: since
`2² ∣ disc = 4`, the step at `2` is taken. -/
theorem one_zero_mem_pohstZassenhausOrder :
    ((1 : ℚ), (0 : ℚ)) ∈ pohstZassenhausOrder α₀ := by
  have hd : ((2 : ℕ) : ℤ) ^ 2 ∣
      (Algebra.discr ℚ fun i : Fin (Module.finrank ℚ (ℚ × ℚ)) => α₀ ^ (i : ℕ)).num := by
    rw [discr_alpha]; norm_num
  have h : pohstZassenhausStep 2 (Algebra.adjoin ℤ {α₀}).toSubring ≤ pohstZassenhausOrder α₀ :=
    le_sup_of_le_right (le_iSup₂_of_le 2 Nat.prime_two (le_iSup₂_of_le hd 1 le_rfl))
  exact h one_zero_mem_pohstZassenhausStep

/-- Exact value: in `ℚ × ℚ`, the Pohst–Zassenhaus order of `α₀ = (1, −1)` is
`ℤ × ℤ = {(a, b) : a, b ∈ ℤ}`. The only prime with `p² ∣ 4` is `2`; the `2`-radical of
`ℤ[α₀]` is `2ℤ × 2ℤ`, its multipliers are `ℤ × ℤ`, and the step at `2` fixes `ℤ × ℤ`. -/
theorem pohstZassenhausOrder_alpha :
    pohstZassenhausOrder α₀ = (⊥ : Subring ℚ).prod ⊥ := by
  have hS : ∀ x, x ∈ (⊥ : Subring ℚ).prod ⊥ ↔ ∃ a b : ℤ, x = ((a : ℚ), (b : ℚ)) := by
    rintro ⟨x, y⟩
    simp only [Subring.mem_prod, Subring.mem_bot, Prod.mk.injEq]
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨a, b, ha.symm, hb.symm⟩,
      fun ⟨a, b, ha, hb⟩ => ⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩⟩⟩
  have h20 : ((2 : ℚ), (0 : ℚ)) ∈ Algebra.adjoin ℤ {α₀} := by
    simpa using even_fst_mem_adjoin 1
  have h02 : ((0 : ℚ), (2 : ℚ)) ∈ Algebra.adjoin ℤ {α₀} := by
    have e : ((0 : ℚ), (2 : ℚ)) = 1 - α₀ := by ext <;> norm_num
    rw [e]
    exact Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Algebra.subset_adjoin (Set.mem_singleton _))
  have hit : ∀ n, (∀ x ∈ (pohstZassenhausStep 2)^[n] (Algebra.adjoin ℤ {α₀}).toSubring,
      ∃ a b : ℤ, x = ((a : ℚ), (b : ℚ))) ∧
      (Algebra.adjoin ℤ {α₀}).toSubring ≤ (pohstZassenhausStep 2)^[n]
        (Algebra.adjoin ℤ {α₀}).toSubring := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun x hx => ?_, le_rfl⟩
      obtain ⟨a, b, h, -⟩ := mem_adjoin_alpha hx
      exact ⟨a, b, h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨intCoords_of_mem_pohstZassenhausStep_two ih.1 (ih.2 h20) (ih.2 h02),
        ih.2.trans (le_pohstZassenhausStep 2 _)⟩
  apply le_antisymm
  · refine sup_le (fun x hx => (hS x).mpr ((hit 0).1 x hx)) (iSup₂_le fun p hp => iSup₂_le
      fun hd n => ?_)
    obtain rfl := prime_eq_two_of_sq_dvd_discr hp hd
    exact fun x hx => (hS x).mpr ((hit n).1 x hx)
  · intro x hx
    obtain ⟨a, b, rfl⟩ := (hS x).mp hx
    have e : ((a : ℚ), (b : ℚ)) = b • (1 : ℚ × ℚ) + (a - b) • ((1 : ℚ), (0 : ℚ)) := by
      ext <;> simp
    rw [e]
    exact Subring.add_mem _ (Subring.zsmul_mem _ (Subring.one_mem _) _)
      (Subring.zsmul_mem _ one_zero_mem_pohstZassenhausOrder _)

/-- The decided degenerate case `d = 0`: from `α = 0` in `ℚ × ℚ` every prime is joined
(`p² ∣ 0`), but `ℤ[0] = ℤ` and every step at a prime fixes `ℤ`, so the order is the diagonal
`ℤ = ⊥`. -/
theorem pohstZassenhausOrder_zero : pohstZassenhausOrder (0 : ℚ × ℚ) = ⊥ := by
  have h0 : (Algebra.adjoin ℤ {(0 : ℚ × ℚ)}).toSubring = ⊥ := by
    rw [Algebra.adjoin_singleton_zero]
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨n, rfl⟩ := Algebra.mem_bot.mp hx
    exact Subring.mem_bot.mpr ⟨n, by simp⟩
  refine le_antisymm (sup_le h0.le (iSup₂_le fun p hp => iSup₂_le fun _ n => ?_)) bot_le
  erw [h0, Function.iterate_fixed (pohstZassenhausStep_bot hp) n]

/-- Easiest instance: `A = ℤ` is nonsingular at `2`, and `ℤ_(2) = ℤ` in `ℚ`. -/
theorem pPrimaryPart_int_two :
    pPrimaryPart (A := (⊥ : Subring ℚ)) (C := ⊤) (Ideal.span {2}) = ⊥ := by
  ext β
  rw [mem_pPrimaryPart]
  constructor
  · rintro ⟨hβ, -⟩
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hβ
    exact Subring.mem_bot.mpr ⟨n, by simp⟩
  · intro hβ
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hβ
    refine ⟨by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℚ n)), 1, one_pos,
      fun c _ => Subring.mul_mem _ (c : ↥(⊥ : Subring ℚ)).2 hβ⟩

/-- The decided degenerate case `p = ⊥`: the condition `c·β ∈ A` for `c ∈ ⊥¹ = 0` always
holds, so `A_(⊥)` is `𝒪_K`, the elements integral over `ℤ`. -/
theorem pPrimaryPart_bot_iff {K : Type*} [CommRing K] {A : Subring K} {C : Subring A} (β : K) :
    β ∈ pPrimaryPart (⊥ : Ideal C) ↔ IsIntegral ℤ β := by
  rw [mem_pPrimaryPart]
  refine ⟨fun h => h.1, fun h => ⟨h, 1, one_pos, fun c hc => ?_⟩⟩
  rw [pow_one, Ideal.mem_bot] at hc
  subst hc; simp

/-- `(1, 0) ∈ ℤ[α₀]_(2)`: `2·(1, 0) = 1 + α₀ ∈ ℤ[α₀]`. -/
theorem one_zero_mem_pPrimaryPart_two :
    ((1 : ℚ), (0 : ℚ)) ∈ pPrimaryPart (A := (Algebra.adjoin ℤ {α₀}).toSubring) (C := ⊤)
      (Ideal.span {2}) := by
  rw [mem_pPrimaryPart]
  refine ⟨isIntegral_one_zero, 1, one_pos, fun c hc => ?_⟩
  rw [pow_one] at hc
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  have h2 : (((2 : ↥(⊤ : Subring ↥(Algebra.adjoin ℤ {α₀}).toSubring)) :
      ↥(Algebra.adjoin ℤ {α₀}).toSubring) : ℚ × ℚ) = 2 := by
    rw [show ((2 : ↥(⊤ : Subring ↥(Algebra.adjoin ℤ {α₀}).toSubring)) :
      ↥(Algebra.adjoin ℤ {α₀}).toSubring) = 2 from
        map_ofNat (⊤ : Subring ↥(Algebra.adjoin ℤ {α₀}).toSubring).subtype 2]
    exact map_ofNat (Algebra.adjoin ℤ {α₀}).toSubring.subtype 2
  have e : (((r * 2 : ↥(⊤ : Subring ↥(Algebra.adjoin ℤ {α₀}).toSubring)) :
      ↥(Algebra.adjoin ℤ {α₀}).toSubring) : ℚ × ℚ) * ((1 : ℚ), (0 : ℚ)) =
      ((r : ↥(Algebra.adjoin ℤ {α₀}).toSubring) : ℚ × ℚ) * (((2 * 1 : ℤ) : ℚ), (0 : ℚ)) := by
    ext <;> simp [h2]
  rw [e]
  exact Subring.mul_mem _ (r : ↥(Algebra.adjoin ℤ {α₀}).toSubring).2 (even_fst_mem_adjoin 1)

/-- `(1, 0) ∉ ℤ[α₀]_(3)`: `3ᵐ(1, 0) = (3ᵐ, 0) ∉ ℤ[α₀]` since `3ᵐ` is odd. -/
theorem one_zero_not_mem_pPrimaryPart_three :
    ((1 : ℚ), (0 : ℚ)) ∉ pPrimaryPart (A := (Algebra.adjoin ℤ {α₀}).toSubring) (C := ⊤)
      (Ideal.span {3}) := by
  rw [mem_pPrimaryPart]
  rintro ⟨-, m, -, hm⟩
  have h3 : (((3 : ↥(⊤ : Subring ↥(Algebra.adjoin ℤ {α₀}).toSubring)) :
      ↥(Algebra.adjoin ℤ {α₀}).toSubring) : ℚ × ℚ) = 3 := by
    rw [show ((3 : ↥(⊤ : Subring ↥(Algebra.adjoin ℤ {α₀}).toSubring)) :
      ↥(Algebra.adjoin ℤ {α₀}).toSubring) = 3 from
        map_ofNat (⊤ : Subring ↥(Algebra.adjoin ℤ {α₀}).toSubring).subtype 3]
    exact map_ofNat (Algebra.adjoin ℤ {α₀}).toSubring.subtype 3
  obtain ⟨a, b, hab, h2⟩ :=
    mem_adjoin_alpha (hm (3 ^ m) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self 3) m))
  have h1 : ((3 : ℚ) ^ m) = a := by simpa [h3] using congrArg Prod.fst hab
  have h0 : (0 : ℚ) = b := by simpa using congrArg Prod.snd hab
  have ha : a = 3 ^ m := by exact_mod_cast h1.symm
  have hb : b = 0 := by exact_mod_cast h0.symm
  rw [ha, hb, sub_zero] at h2
  have hodd : Odd ((3 : ℤ) ^ m) := Odd.pow ⟨1, by norm_num⟩
  exact Int.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)

/-- For `B = ℤ ⊆ ℚ`, `q = pℤ`, `y = 1/p`, the valuation is the `p`-adic valuation `v_p`. -/
theorem nonsingularPairValuation_eq_padicValInt {p : ℕ} [hp : Fact p.Prime] {n : ℤ}
    (hn : n ≠ 0) :
    nonsingularPairValuation (⊥ : Subring ℚ) (p : ℚ)⁻¹ ⟨n, intCast_mem _ n⟩ =
      (padicValInt p n : ℕ∞) := by
  unfold nonsingularPairValuation
  apply le_antisymm
  · refine iSup₂_le fun m hm => ?_
    have h := ((padicValInt_dvd_iff m n).mp ((mem_bot_iff_dvd hp.out m n).mp hm)).resolve_left hn
    exact_mod_cast h
  · exact le_iSup₂_of_le (padicValInt p n)
      ((mem_bot_iff_dvd hp.out _ n).mpr ((padicValInt_dvd_iff _ n).mpr (Or.inr le_rfl))) le_rfl

/-- `v₂(12) = 2` for the pair `(ℤ, 2ℤ)` with `y = 1/2`. -/
theorem nonsingularPairValuation_twelve :
    nonsingularPairValuation (⊥ : Subring ℚ) ((2 : ℕ) : ℚ)⁻¹ ⟨((12 : ℤ) : ℚ), intCast_mem _ 12⟩ =
      2 := by
  rw [nonsingularPairValuation_eq_padicValInt (by norm_num)]
  have h1 := (padicValInt_dvd_iff (p := 2) 2 12).mp (by norm_num)
  have h2 := mt (padicValInt_dvd_iff (p := 2) 3 12).mpr (by norm_num)
  have h : padicValInt 2 12 = 2 := by omega
  simp [h]

/-- `v(0) = ⊤` for every pair. -/
theorem nonsingularPairValuation_zero {K : Type*} [CommRing K] (B : Subring K) (y : K) :
    nonsingularPairValuation B y 0 = ⊤ := by
  unfold nonsingularPairValuation
  refine le_antisymm le_top ?_
  rw [← ENat.iSup_natCast]
  exact iSup_mono fun m => le_iSup_of_le (by simp [B.zero_mem] : y ^ m * ((0 : B) : K) ∈ B) le_rfl

theorem discr_X_sq_sub_one : (X ^ 2 - 1 : ℤ_[2][X]).discr = 4 := by
  rw [discr_of_degree_eq_two (by compute_degree!)]
  norm_num [coeff_X_pow, coeff_one]

/-- For `X² − 1` over `ℤ₂`: `disc = 4`, `ord₂ = 2`, so the search is modulo `2³`. -/
theorem padicDiscrPrecision_X_sq_sub_one :
    padicDiscrPrecision 2 (X ^ 2 - 1 : ℤ_[2][X]) = PadicInt.valuation (4 : ℤ_[2]) + 1 ∧
      PadicInt.valuation (4 : ℤ_[2]) + 1 = 3 := by
  have hv : PadicInt.valuation (4 : ℤ_[2]) = 2 := by
    have h := PadicInt.valuation_p_pow_mul (p := 2) 2 1 one_ne_zero
    norm_num at h
    exact h
  exact ⟨by rw [padicDiscrPrecision, discr_X_sq_sub_one], by rw [hv]⟩

/-- The decided degenerate case `m = 0`: `f = X` has the unit discriminant `1`, and the
precision is `0 + 1 = 1` (search in `ℤ/p`), not the zero ring `ℤ/p⁰`. -/
theorem padicDiscrPrecision_X (p : ℕ) [Fact p.Prime] : padicDiscrPrecision p X = 1 := by
  unfold padicDiscrPrecision
  simp [discr_of_degree_eq_one degree_X]

/-- `(X − 1)(X + 1)` is a factorization of `X² − 1` modulo `2³` of complementary degrees. -/
theorem X_sub_one_X_add_one_mem_factorizationsModPow :
    ((X - 1, X + 1) : (ZMod (2 ^ 3))[X] × (ZMod (2 ^ 3))[X]) ∈
      factorizationsModPow 2 3 (X ^ 2 - 1 : ℤ_[2][X]) := by
  have : Fact (1 < 2 ^ 3) := ⟨by norm_num⟩
  refine ⟨?_, ?_⟩
  · simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    ring
  · have h1 : (X - 1 : (ZMod (2 ^ 3))[X]).natDegree = 1 := by compute_degree!
    have h2 : (X + 1 : (ZMod (2 ^ 3))[X]).natDegree = 1 := by compute_degree!
    have h3 : (X ^ 2 - 1 : ℤ_[2][X]).natDegree = 2 := by compute_degree!
    simp only [h1, h2, h3]

/-- `(4X² + X − 1, 4X² + X + 1)` multiplies to `X² − 1` modulo `2³` (`8X³ + 16X⁴ ≡ 0`) but has
degrees `2 + 2 ≠ 2`: it is not in the search space. -/
theorem not_mem_factorizationsModPow_of_degree :
    ((C 4 * X ^ 2 + X - 1, C 4 * X ^ 2 + X + 1) : (ZMod (2 ^ 3))[X] × (ZMod (2 ^ 3))[X]) ∉
      factorizationsModPow 2 3 (X ^ 2 - 1 : ℤ_[2][X]) := by
  intro h
  have hdeg : (C 4 * X ^ 2 + X - 1 : (ZMod (2 ^ 3))[X]).natDegree +
      (C 4 * X ^ 2 + X + 1 : (ZMod (2 ^ 3))[X]).natDegree = (X ^ 2 - 1 : ℤ_[2][X]).natDegree :=
    h.2
  have h3 : (X ^ 2 - 1 : ℤ_[2][X]).natDegree = 2 := by compute_degree!
  have hg : 2 ≤ (C 4 * X ^ 2 + X - 1 : (ZMod (2 ^ 3))[X]).natDegree :=
    le_natDegree_of_ne_zero (by
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_X, coeff_one]; decide)
  have hh : 2 ≤ (C 4 * X ^ 2 + X + 1 : (ZMod (2 ^ 3))[X]).natDegree :=
    le_natDegree_of_ne_zero (by
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_X, coeff_one]; decide)
  omega

/-- Nonzero discriminant: the algorithm on `X² − 1` over `ℤ₂` returns its factorizations modulo
`2^{ord₂(4) + 1}`. -/
theorem padicDiscrFactorization_X_sq_sub_one :
    padicDiscrFactorization 2 (X ^ 2 - 1 : ℤ_[2][X]) = .inr (factorizationsModPow 2
      (padicDiscrPrecision 2 (X ^ 2 - 1 : ℤ_[2][X])) (X ^ 2 - 1 : ℤ_[2][X])) := by
  have hd : (X ^ 2 - 1 : ℤ_[2][X]).discr ≠ 0 := by rw [discr_X_sq_sub_one]; norm_num
  rw [padicDiscrFactorization, if_neg hd]

/-- Zero discriminant: on `X²` the algorithm returns `gcd(X², 2X) = X`. -/
theorem padicDiscrFactorization_X_sq :
    padicDiscrFactorization 2 (X ^ 2 : ℤ_[2][X]) = .inl X := by
  classical
  have hd : (X ^ 2 : ℤ_[2][X]).discr = 0 := by
    rw [discr_of_degree_eq_two (by compute_degree!)]
    simp [coeff_X_pow]
  have hder : derivative (X ^ 2 : ℚ_[2][X]) = C 2 * X := by
    rw [derivative_X_pow]; norm_num
  have hmod : (X ^ 2 : ℚ_[2][X]) % (C 2 * X) = 0 := by
    refine EuclideanDomain.mod_eq_zero.mpr ⟨C 2⁻¹ * X, ?_⟩
    rw [show C (2 : ℚ_[2]) * X * (C 2⁻¹ * X) = C (2 * 2⁻¹) * X ^ 2 by rw [C_mul]; ring,
      mul_inv_cancel₀ two_ne_zero, C_1, one_mul]
  rw [padicDiscrFactorization, if_pos hd, Polynomial.map_pow, Polynomial.map_X, hder]
  congr 1
  unfold euclidGcd
  rw [EuclideanDomain.gcd_val, hmod, EuclideanDomain.gcd_zero_left, leadingCoeff_C_mul_X,
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1, one_mul]

/-- For `f = X² − 1` over `ℚ` in `ℝ`, `β = 1/2` belongs to the root `1`:
`|1/2 − 1| < |1 − (−1)|`. -/
theorem rootBelongsTo_half_one : RootBelongsTo (X ^ 2 - 1 : ℚ[X]) (1 / 2 : ℝ) 1 := by
  refine ⟨?_, mem_aroots.mpr ⟨X_sq_sub_one_ne_zero, by simp⟩, fun α' hα' hne => ?_⟩
  · rw [show (X ^ 2 - 1 : ℚ[X]).map (algebraMap ℚ ℝ) = (X - C 1) * (X - C (-1)) by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        C_1, C_neg]
      ring]
    exact (Splits.X_sub_C 1).mul (Splits.X_sub_C (-1))
  have h := (mem_aroots.mp hα').2
  simp only [map_sub, map_pow, aeval_X, map_one] at h
  have h' : (α' - 1) * (α' + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact absurd (by linarith) hne
  · rw [show α' = -1 by linarith, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by norm_num),
      abs_of_pos (by norm_num)]
    norm_num

/-- The decided degenerate case `f = 0`: `0` has no roots in the sense of `aroots`, so nothing
belongs to anything. -/
theorem not_rootBelongsTo_zero (β α : ℝ) : ¬ RootBelongsTo (0 : ℚ[X]) β α := by
  simp [RootBelongsTo]

/-- `β = −2` does not belong to the root `1` of `X² − 1`: `|−2 − 1| = 3 ≥ 2 = |1 − (−1)|`. -/
theorem not_rootBelongsTo_neg_two_one : ¬ RootBelongsTo (X ^ 2 - 1 : ℚ[X]) (-2 : ℝ) 1 := by
  rintro ⟨-, -, h⟩
  have hm : (-1 : ℝ) ∈ (X ^ 2 - 1 : ℚ[X]).aroots ℝ :=
    mem_aroots.mpr ⟨X_sq_sub_one_ne_zero, by simp⟩
  have := h (-1) hm (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by norm_num),
    abs_of_pos (by norm_num)] at this
  norm_num at this

/-- `L` must split `f`: `X·(X² + 1)` does not split over `ℚ` (its factor `X² + 1` has no
rational root), so in `L = ℚ` the number `100` does not belong to the root `0`, although `0` is
the only root of `f` in `ℚ` and the condition on the other roots is empty there.
Catalogue: nt-def-a-root-belonging-to-another-root. -/
theorem not_rootBelongsTo_hundred_rat :
    ¬ RootBelongsTo (X * (X ^ 2 + 1) : ℚ[X]) (100 : ℚ) 0 := by
  rintro ⟨hs, -⟩
  have hq : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := fun h => by
    have := congrArg (eval 0) h
    norm_num at this
  have hf : (X * (X ^ 2 + 1) : ℚ[X]) ≠ 0 := mul_ne_zero X_ne_zero hq
  rw [show algebraMap ℚ ℚ = RingHom.id ℚ from Subsingleton.elim _ _, Polynomial.map_id] at hs
  have hd : (X ^ 2 + 1 : ℚ[X]).degree ≠ 0 := by
    rw [show (X ^ 2 + 1 : ℚ[X]).degree = 2 by compute_degree!]
    exact two_ne_zero
  obtain ⟨x, hx⟩ := (hs.of_dvd hf (dvd_mul_left _ _)).exists_eval_eq_zero hd
  simp only [eval_add, eval_pow, eval_X, eval_one] at hx
  nlinarith [sq_nonneg x]

/-- A sound object that still belongs: `X·(X² + 1)` splits over `ℂ` as `X·(X − i)·(X + i)`, and
`β = 1/2` belongs to the root `0`, since `|1/2 − 0| = 1/2 < 1 = |0 − (±i)|`. -/
theorem rootBelongsTo_half_complex :
    RootBelongsTo (X * (X ^ 2 + 1) : ℚ[X]) ((1 / 2 : ℝ) : ℂ) 0 := by
  have hf : (X * (X ^ 2 + 1) : ℚ[X]) ≠ 0 := fun h => by
    have := congrArg (eval 1) h
    norm_num at this
  refine ⟨?_, mem_aroots.mpr ⟨hf, by simp⟩, fun α' hα' hne => ?_⟩
  · have e : (X - C Complex.I) * (X - C (-Complex.I)) = (X ^ 2 + 1 : ℂ[X]) := by
      rw [C_neg, show (X ^ 2 + 1 : ℂ[X]) = X ^ 2 - C (Complex.I ^ 2) by
        rw [Complex.I_sq, C_neg, C_1, sub_neg_eq_add], C_pow]
      ring
    have hm : (X * (X ^ 2 + 1) : ℚ[X]).map (algebraMap ℚ ℂ) = X * (X ^ 2 + 1) := by simp
    rw [hm, ← e]
    exact Splits.X.mul ((Splits.X_sub_C _).mul (Splits.X_sub_C _))
  have h := (mem_aroots.mp hα').2
  simp only [map_mul, map_add, map_pow, aeval_X, map_one] at h
  have h2 : α' ^ 2 = -1 := by
    have := (mul_eq_zero.mp h).resolve_left hne
    linear_combination this
  have h3 : ‖α'‖ ^ 2 = 1 := by rw [← norm_pow, h2, norm_neg, norm_one]
  rw [sub_zero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]
  nlinarith [norm_nonneg α']

/-- A control that holds before and after the splitting clause: in `ℂ` the root `i` of
`X·(X² + 1)` lies at distance `1` from `0`, so `β = 100` does not belong to `0`. -/
theorem not_rootBelongsTo_hundred_cpx :
    ¬ RootBelongsTo (X * (X ^ 2 + 1) : ℚ[X]) (100 : ℂ) 0 := by
  rintro ⟨-, -, h⟩
  have hf : (X * (X ^ 2 + 1) : ℚ[X]) ≠ 0 := fun h => by
    have := congrArg (eval 1) h
    norm_num at this
  have hI : Complex.I ∈ (X * (X ^ 2 + 1) : ℚ[X]).aroots ℂ :=
    mem_aroots.mpr ⟨hf, by simp [Complex.I_sq]⟩
  have := h Complex.I hI Complex.I_ne_zero
  rw [sub_zero, zero_sub, norm_neg, Complex.norm_I] at this
  norm_num at this

end MaximalOrderSanity
