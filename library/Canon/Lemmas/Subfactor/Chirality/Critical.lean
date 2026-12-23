import Canon.Lemmas.Subfactor.Chirality.Branch
import Canon.Lemmas.Subfactor.Chirality.JonesDimensionUpper
import Canon.Lemmas.Subfactor.Chirality.Uniqueness
import Canon.Lemmas.Subfactor.Gap.Dual

/-!
# The lattices with the dimensions of a fork

Let the dimensions of the algebras `A 0 k` of a λ-lattice be those of the closed paths on a graph
that is a chain up to the depth `n - 1`, forks at `n` and has at most one further vertex: Catalan
numbers below `n`, one more at `n` and at most `catalan (n + 1) + m` at `n + 1`, at the modulus of
such a graph. Then the lattice has one new element with nothing new after depth `n + 1`, so it is
determined by the modulus and the phase `ω`, and `q ^ (2 n + 2)` is `ω` or `ω⁻¹` for the modulus
`q + q⁻¹`.

## Main definitions

* `LambdaLattice.HasCriticalDims L n m`: the hypotheses on the dimensions and on the modulus.

## Main results

* `LambdaLattice.HasCriticalDims.exists_isCritical`: the new element and its phase.
* `LambdaLattice.HasCriticalDims.isomorphic`: equal modulus and phase give isomorphic lattices.
* `LambdaLattice.HasCriticalDims.pow_eq_phase`: the phase in terms of the modulus.
-/

open Module Polynomial

namespace LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- The dimensions of the closed paths of a chain with a fork at depth `n`, and the modulus of
such a graph: that of a fork or of a fork with one leaf. -/
structure HasCriticalDims (L : LambdaLattice 𝔄) (n m : ℕ) : Prop where
  /-- The depth is at least two. -/
  two_le : 2 ≤ n
  /-- At most `2 n + 1` new dimensions at the depth `n + 1`. -/
  le_two_mul : m ≤ 2 * n + 1
  /-- The Chebyshev values do not vanish up to the depth `n + 1`. -/
  eval_ne_zero : ∀ j ≤ n + 1, (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0
  /-- Nor does the value at `m`. -/
  eval_m_ne_zero : (Chebyshev.S ℝ (m : ℤ)).eval L.modulus ≠ 0
  /-- Catalan numbers below the depth. -/
  finrank_lt : ∀ k < n, finrank ℂ (L.alg 0 k) = catalan k
  /-- One more dimension at the depth. -/
  finrank_self : finrank ℂ (L.alg 0 n) = catalan n + 1
  /-- At most `m` more at the next one. -/
  finrank_succ : finrank ℂ (L.alg 0 (n + 1)) ≤ catalan (n + 1) + m
  /-- The modulus. -/
  modulus_cases :
    L.modulus * (Chebyshev.S ℝ (n : ℤ)).eval L.modulus =
        2 * (Chebyshev.S ℝ ((n - 1 : ℕ) : ℤ)).eval L.modulus ∨
      L.modulus ^ 2 * (L.modulus * (Chebyshev.S ℝ (n : ℤ)).eval L.modulus -
          2 * (Chebyshev.S ℝ ((n - 1 : ℕ) : ℤ)).eval L.modulus) =
        L.modulus * (Chebyshev.S ℝ (n : ℤ)).eval L.modulus -
          (Chebyshev.S ℝ ((n - 1 : ℕ) : ℤ)).eval L.modulus

variable {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {n m : ℕ} {x : 𝔄} {x' : 𝔅} {ω : ℂ}

/-- A real multiple of an element killed by all caps. -/
theorem IsCapless.real_smul (h : L.IsCapless n x) (r : ℝ) : L.IsCapless n ((r : ℂ) • x) where
  mem := StarSubalgebra.smul_mem _ h.mem _
  star_eq := by rw [star_smul, h.star_eq, Complex.star_def, Complex.conj_ofReal]
  mul_e j hj hjn := by rw [smul_mul_assoc, h.mul_e j hj hjn, smul_zero]
  cond_right := by rw [map_smul, h.cond_right, smul_zero]
  cond_left := by rw [map_smul, h.cond_left, smul_zero]

/-- The side element is linear in the new element. -/
theorem cupSide_smul (L : LambdaLattice 𝔄) (n : ℕ) (c : ℂ) (x : 𝔄) :
    L.cupSide n (c • x) = c • L.cupSide n x := by
  rw [cupSide, cupSide, smul_mul_assoc, map_smul, smul_comm]

/-- The cup insertions are real-linear in the new element. -/
theorem cupAt_smul (L : LambdaLattice 𝔄) (n : ℕ) (r : ℝ) (x : 𝔄) (i : ℕ) :
    L.cupAt n ((r : ℂ) • x) i = (r : ℂ) • L.cupAt n x i := by
  have htop : ∀ j, L.cupTop n ((r : ℂ) • x) j = (r : ℂ) • L.cupTop n x j := fun j => by
    rw [cupTop, cupTop, smul_mul_assoc, smul_comm]
  unfold cupAt
  split_ifs
  · rw [htop, star_smul, Complex.star_def, Complex.conj_ofReal]
  · rw [htop]
  · rw [L.cupSide_smul]

/-- A non-zero real multiple of the new element serves as well. -/
theorem IsCritical.real_smul (h : L.IsCritical n x ω) {r : ℝ} (hr : r ≠ 0) :
    L.IsCritical n ((r : ℂ) • x) ω where
  two_le := h.two_le
  capless := h.capless.real_smul r
  ne_zero := smul_ne_zero (Complex.ofReal_ne_zero.2 hr) h.ne_zero
  alg_lt := h.alg_lt
  alg_self y hy := by
    obtain ⟨g, hg, c, rfl⟩ := h.alg_self y hy
    exact ⟨g, hg, c * (r : ℂ)⁻¹, by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr), mul_one]⟩
  side_mem := by
    have hle : Submodule.span ℂ (Set.range fun k : Fin (2 * n + 1) => L.cupAt n x (k + 1)) ≤
        Submodule.span ℂ (Set.range fun k : Fin (2 * n + 1) => L.cupAt n ((r : ℂ) • x) (k + 1)) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun k => by
        have h1 : L.cupAt n ((r : ℂ) • x) (k + 1) ∈ Submodule.span ℂ
            (Set.range fun k : Fin (2 * n + 1) => L.cupAt n ((r : ℂ) • x) (k + 1)) :=
          Submodule.subset_span ⟨k, rfl⟩
        have h2 := Submodule.smul_mem _ (r : ℂ)⁻¹ h1
        rwa [cupAt_smul, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr), one_smul] at h2)
    rw [cupSide_smul]
    exact Submodule.smul_mem _ _ (sup_le_sup le_rfl hle h.side_mem)
  star_side := by
    rw [cupSide_smul, star_smul, h.star_side, Complex.star_def, Complex.conj_ofReal, smul_comm]
  mul_conj := h.mul_conj
  gen := h.gen
  gen_one := h.gen_one

namespace HasCriticalDims

section

variable (h : L.HasCriticalDims n m)
include h

/-- The dual lattice has the same dimensions. -/
theorem dual : L.dual.HasCriticalDims n m := by
  have hk : ∀ k, finrank ℂ (L.dual.alg 0 k) = finrank ℂ (L.alg 0 k) := fun k => by
    rw [L.finrank_alg_succ 0 k (Nat.zero_le k)]
    exact finrank_comap_subtype (L.alg_succ_le_dualCarrier 0 k)
  exact ⟨h.two_le, h.le_two_mul, h.eval_ne_zero, h.eval_m_ne_zero,
    fun k hk' => (hk k).trans (h.finrank_lt k hk'), (hk n).trans h.finrank_self,
    (hk (n + 1)).trans_le h.finrank_succ, h.modulus_cases⟩

/-- The Temperley-Lieb part has the Catalan dimensions up to the depth `n + 1`. -/
theorem finrank_jonesAlg {k : ℕ} (hk : k ≤ n + 1) :
    finrank ℂ (L.jonesAlg 0 k) = catalan k :=
  L.finrank_jonesAlg_eq_catalan fun j hj => h.eval_ne_zero j (hj.trans hk)

/-- Below the depth there are the Jones projections only. -/
theorem alg_le_jonesAlg {k : ℕ} (hk : k < n) : L.alg 0 k ≤ L.jonesAlg 0 k := by
  have : FiniteDimensional ℂ (L.alg 0 k).toSubalgebra.toSubmodule := L.alg_finite 0 k
  have heq : (L.jonesAlg 0 k).toSubalgebra.toSubmodule = (L.alg 0 k).toSubalgebra.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (fun z hz => L.jonesAlg_le_alg _ _ hz) (by
      show finrank ℂ (L.alg 0 k) ≤ finrank ℂ (L.jonesAlg 0 k)
      rw [h.finrank_jonesAlg (by omega), h.finrank_lt k hk])
  exact fun z hz => heq.ge hz

/-- The next level is filled by the cup insertions. -/
theorem alg_succ_le_sup (hx : L.IsCapless n x) (hx0 : x ≠ 0)
    (hω : star (L.cupSide n x) = ω • L.cupSide n x) :
    (L.alg 0 (n + 1)).toSubalgebra.toSubmodule ≤
      (L.jonesAlg 0 (n + 1)).toSubalgebra.toSubmodule ⊔
        Submodule.span ℂ (Set.range fun k : Fin (2 * n + 1) => L.cupAt n x (k + 1)) := by
  refine (hx.alg_le_sup_cups h.two_le hx0 hω h.le_two_mul h.eval_m_ne_zero
    (by rw [h.finrank_jonesAlg le_rfl]; exact h.finrank_succ)).trans (sup_le_sup le_rfl ?_)
  refine Submodule.span_mono (Set.range_subset_iff.2 fun k => ?_)
  exact ⟨⟨k, lt_of_lt_of_le k.2 h.le_two_mul⟩, rfl⟩

/-- The new element, a branch, with its phase. -/
theorem exists_isBranch :
    ∃ x, L.IsBranch n x ∧
      ∃ ω : ℂ, star (L.cupSide n x) = ω • L.cupSide n x ∧ ω * (starRingEnd ℂ) ω = 1 := by
  have h2 := h.two_le
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hfin : FiniteDimensional ℂ (L.alg 1 (j + 1)).toSubalgebra.toSubmodule := L.alg_finite _ _
  have heq : (L.jonesAlg 1 (j + 1)).toSubalgebra.toSubmodule =
      (L.alg 1 (j + 1)).toSubalgebra.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (fun z hz => L.jonesAlg_le_alg _ _ hz) (by
      show finrank ℂ (L.alg 1 (j + 1)) ≤ finrank ℂ (L.jonesAlg 1 (j + 1))
      rw [← L.finrank_alg_succ 0 j (Nat.zero_le j), L.finrank_jonesAlg_succ,
        h.finrank_jonesAlg (by omega), h.finrank_lt j (by omega)])
  have hn : finrank ℂ (L.alg 0 (j + 1)) = finrank ℂ (L.jonesAlg 0 (j + 1)) + 1 := by
    rw [h.finrank_self, h.finrank_jonesAlg (by omega)]
  obtain ⟨x, hx, hx0, hself⟩ := L.exists_isCapless (Nat.succ_pos j)
    (by simpa using h.alg_le_jonesAlg (Nat.lt_succ_self j))
    (fun z hz => heq.ge hz) hn
  obtain ⟨ω, hω, hω1⟩ := hx.exists_phase (Nat.succ_pos j) hx0 hn.le
  exact ⟨x, ⟨Nat.succ_pos j, hx, hx0, fun i hi => h.eval_ne_zero i (hi.trans (Nat.le_succ _)),
    hself, h.alg_succ_le_sup hx hx0 hω⟩, ω, hω, hω1⟩

/-- From the depth on, every level is generated by the one before and its Jones projection. -/
theorem alg_succ_le_adjoin {k : ℕ} (hk : n ≤ k) :
    L.alg 0 (k + 1) ≤ StarAlgebra.adjoin ℂ (insert (L.e k) (L.alg 0 k : Set 𝔄)) := by
  obtain ⟨x, hx, -⟩ := h.exists_isBranch
  have h2 := h.two_le
  rcases Nat.eq_or_lt_of_le hk with rfl | hk'
  · set B := StarAlgebra.adjoin ℂ (insert (L.e n) (L.alg 0 n : Set 𝔄))
    have hA : L.alg 0 n ≤ B :=
      fun z hz => StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ hz)
    have he : ∀ i, 1 ≤ i → i ≤ n → L.e i ∈ B := fun i hi hin => by
      rcases Nat.eq_or_lt_of_le hin with rfl | hin'
      · exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _)
      · exact hA (L.e_mem_alg_zero hi hin')
    have hG : L.jonesAlg 0 (n + 1) ≤ B :=
      StarAlgebra.adjoin_le fun _ ⟨i, h₁, h₂, hi⟩ => hi ▸ he i h₁ (by omega)
    have hasc : ∀ j ≤ n, L.asc (n - j) j ∈ B := by
      intro j
      induction j with
      | zero => intro _; exact one_mem _
      | succ j ih =>
        intro hj
        rw [asc_sub_succ hj]
        exact mul_mem (he _ (by omega) (by omega)) (ih (by omega))
    have htop : ∀ j ≤ n, L.cupTop n x j ∈ B := fun j hj =>
      StarSubalgebra.smul_mem _ (mul_mem (hA hx.capless.mem) (star_mem (hasc j hj))) _
    intro z hz
    obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.1 (hx.alg_succ (show z ∈ _ from hz))
    refine add_mem (hG hg) ?_
    have : Submodule.span ℂ (Set.range fun i : Fin (2 * n + 1) => L.cupAt n x (i + 1)) ≤
        B.toSubalgebra.toSubmodule := Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by
      show L.cupAt n x (i + 1) ∈ B
      unfold cupAt
      split_ifs
      · exact star_mem (htop _ (by omega))
      · exact htop _ (by omega)
      · omega)
    exact this hw
  · have hleaf : (L.wenzlTrace n : ℂ) = 2 * (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1) ∨
        (L.wenzlTrace n : ℂ) - 2 * (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1) =
          (L.modulus : ℂ)⁻¹ ^ 2 *
            ((L.wenzlTrace n : ℂ) - (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1)) := by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have hc := h.modulus_cases
      simp only [Nat.add_sub_cancel] at hc ⊢
      have hd := L.modulus_pos.ne'
      refine hc.imp (fun e => ?_) fun e => ?_
      · have : L.wenzlTrace (j + 1) = 2 * L.modulus⁻¹ ^ 2 * L.wenzlTrace j := by
          rw [wenzlTrace, wenzlTrace, pow_succ]
          field_simp
          linear_combination e
        exact_mod_cast this
      · have : L.wenzlTrace (j + 1) - 2 * L.modulus⁻¹ ^ 2 * L.wenzlTrace j =
            L.modulus⁻¹ ^ 2 * (L.wenzlTrace (j + 1) - L.modulus⁻¹ ^ 2 * L.wenzlTrace j) := by
          rw [wenzlTrace, wenzlTrace, pow_succ]
          field_simp
          linear_combination e
        exact_mod_cast this
    have hone : ∀ i, n + 2 ≤ i → (1 : 𝔄) ∈ L.basicIdeal i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hx.one_mem_basicIdeal hleaf
      | succ i _ ih => exact L.basicIdeal_le_succ i ih
    intro z hz
    have hz' : z ∈ L.basicIdeal (k + 1) := by
      simpa using L.mul_mem_basicIdeal' hz (hone (k + 1) (by omega))
    have hspan : Submodule.span ℂ {a | ∃ u ∈ L.alg 0 k, ∃ v ∈ L.alg 0 k, a = u * L.e k * v} ≤
        (StarAlgebra.adjoin ℂ
          (insert (L.e k) (L.alg 0 k : Set 𝔄))).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      show u * L.e k * v ∈ StarAlgebra.adjoin ℂ (insert (L.e k) (L.alg 0 k : Set 𝔄))
      exact mul_mem (mul_mem (StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ hu))
        (StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _)))
        (StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ hv))
    exact hspan (L.basicIdeal_succ_le_span k hz')

/-- **The new element and its phase.** -/
theorem exists_isCritical : ∃ x ω, L.IsCritical n x ω := by
  obtain ⟨x, hx, ω, hω, hω1⟩ := h.exists_isBranch
  refine ⟨x, ω, h.two_le, hx.capless, hx.ne_zero, fun k hk => h.alg_le_jonesAlg hk, hx.alg_self,
    hx.alg_succ (show L.cupSide n x ∈ _ from L.alg_mono _ _ _ _ (Nat.zero_le 1) le_rfl
      IsCapless.side_mem), hω, hω1, fun k hk => h.alg_succ_le_adjoin hk, fun k hk a ha => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set B := StarAlgebra.adjoin ℂ (insert (L.e (j + 1)) (L.alg 1 (j + 1) : Set 𝔄))
  have hle : StarAlgebra.adjoin ℂ
      (insert (L.dual.e j) (L.dual.alg 0 j : Set L.dualCarrier)) ≤
        B.comap L.dualCarrier.subtype := by
    refine StarAlgebra.adjoin_le ?_
    rintro z (rfl | hz)
    · show ((L.dual.e j : L.dualCarrier) : 𝔄) ∈ B
      rw [L.dual_e (by have := h.two_le; omega)]
      exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _)
    · exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ hz)
  exact hle (h.dual.alg_succ_le_adjoin (k := j) (by omega)
    (show (⟨a, L.alg_succ_le_dualCarrier 0 (j + 1) ha⟩ : L.dualCarrier) ∈ L.dual.alg 0 (j + 1)
      from ha))

/-- The new element is a branch. -/
theorem isBranch (hx : L.IsCritical n x ω) : L.IsBranch n x :=
  ⟨by have := h.two_le; omega, hx.capless, hx.ne_zero,
    fun j hj => h.eval_ne_zero j (hj.trans (Nat.le_succ n)), hx.alg_self,
    h.alg_succ_le_sup hx.capless hx.ne_zero hx.star_side⟩

/-- **The phase in terms of the modulus.** -/
theorem pow_eq_phase (hx : L.IsCritical n x ω) {q : ℂ} (hq : q ≠ 0) (hqq : q ≠ q⁻¹)
    (hdq : (L.modulus : ℂ) = q + q⁻¹) : q ^ (2 * n + 2) = ω ∨ q ^ (2 * n + 2) = ω⁻¹ :=
  hx.capless.pow_eq_phase h.two_le hx.ne_zero hx.star_side hx.mul_conj
    (by rw [h.finrank_jonesAlg le_rfl]; exact h.finrank_succ.trans (by have := h.le_two_mul; omega))
    hq hqq hdq

end

/-- **Uniqueness from the dimensions.** Two lattices with the dimensions of the same fork, the
same modulus and the same phase are isomorphic. -/
theorem isomorphic {m' : ℕ} (h : L.HasCriticalDims n m) (h' : L'.HasCriticalDims n m')
    (hd : L.modulus = L'.modulus) (hx : L.IsCritical n x ω) (hx' : L'.IsCritical n x' ω) :
    L.Isomorphic L' := by
  have h2 := h.two_le
  obtain ⟨t, ht, hT⟩ := L.tr_star_mul_self_pos x hx.ne_zero
  rw [hx.capless.star_eq] at hT
  obtain ⟨t', ht', hT'⟩ := L'.tr_star_mul_self_pos x' hx'.ne_zero
  rw [hx'.capless.star_eq] at hT'
  have hr : √(t' / t) ≠ 0 := (Real.sqrt_pos.2 (div_pos ht' ht)).ne'
  have key : ∀ r : ℝ, r ^ 2 = t' / t →
      L.tr (((r : ℂ) • x) * ((r : ℂ) • x)) = L'.tr (x' * x') := by
    intro r hr2
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul, hT, hT', ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← pow_two, hr2, div_mul_cancel₀ _ ht.ne']
  have hsq : √(t' / t) ^ 2 = t' / t := Real.sq_sqrt (div_pos ht' ht).le
  have hx₁ := hx.real_smul hr
  have e₁ := (h.isBranch hx₁).moment_eq
  have e₂ := (h'.isBranch hx').moment_eq
  have hw : ∀ j, L.wenzlTrace j = L'.wenzlTrace j := fun j => by rw [wenzlTrace, wenzlTrace, hd]
  rw [key _ hsq, hw, hw, hd] at e₁
  have hM : (L'.wenzlTrace n : ℂ) * (L'.modulus : ℂ)⁻¹ ^ 2 * L'.wenzlTrace (n - 1) *
      ((L'.wenzlTrace n : ℂ) - (L'.modulus : ℂ)⁻¹ ^ 2 * L'.wenzlTrace (n - 1)) ≠ 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have hd0 := L'.modulus_pos.ne'
    have hS0 := h'.eval_ne_zero j (by omega)
    have hS1 := h'.eval_ne_zero (j + 1) (by omega)
    have hS2 := h'.eval_ne_zero (j + 1 + 1) le_rfl
    rw [Nat.add_sub_cancel]
    have hne : L'.wenzlTrace (j + 1) * L'.modulus⁻¹ ^ 2 * L'.wenzlTrace j *
        (L'.wenzlTrace (j + 1) - L'.modulus⁻¹ ^ 2 * L'.wenzlTrace j) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hS1 (pow_ne_zero _ hd0))
        (pow_ne_zero _ (inv_ne_zero hd0))) (div_ne_zero hS0 (pow_ne_zero _ hd0))) ?_
      have : L'.wenzlTrace (j + 1) - L'.modulus⁻¹ ^ 2 * L'.wenzlTrace j =
          (Chebyshev.S ℝ ((j + 1 + 1 : ℕ) : ℤ)).eval L'.modulus / L'.modulus ^ (j + 1 + 1) := by
        rw [show ((j + 1 + 1 : ℕ) : ℤ) = (j : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two,
          eval_sub, eval_mul, eval_X, wenzlTrace, wenzlTrace, Nat.cast_add, Nat.cast_one,
          pow_succ, pow_succ]
        field_simp
        ring
      rw [this]
      exact div_ne_zero hS2 (pow_ne_zero _ hd0)
    exact_mod_cast hne
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_right_cancel₀ hM (e₁.trans e₂.symm)) with h3 | h3
  · exact hx₁.isomorphic hx' hd (key _ hsq) h3
  · refine (hx.real_smul (neg_ne_zero.2 hr)).isomorphic hx' hd (key _ (by rw [neg_sq, hsq])) ?_
    rw [Complex.ofReal_neg, neg_smul, neg_mul_neg, mul_neg, map_neg, h3, neg_neg]

end HasCriticalDims

end LambdaLattice
