import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.RowJones

/-!
# The Jones projections of a reduced λ-lattice

Let `p` be a nonzero projection of `A 0 k` of a standard λ-lattice, of trace `t`, and let
`P 0 = p, P 1, …` be successive conjugates of it, `P j` in `A (j k) (j k + k)`. The products
`Q n = P 0 ⋯ P n` are the units of the reduced tower and the compressions
`f j = t⁻¹ • P j * F j * P j` of the `k`-step Jones projections are its Jones projections: they
obey the Temperley-Lieb relations with parameter `λ ^ k / t²` on `Q n` and have the Markov
property against it. This is the algebra behind the reduced subfactor `N p ⊆ p M p`.
-/

namespace SmallIndexSubfactors

open LambdaLattice

universe u

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A sequence of projections of trace `t`, the `j`-th in `A (j k) (j k + k)`, each the conjugate
of the one before it. -/
structure IsConjugateChain (L : LambdaLattice 𝔄) (k : ℕ) (t : ℝ) (P : ℕ → 𝔄) : Prop where
  /-- The trace is positive. -/
  pos : 0 < t
  /-- The place of the projections. -/
  mem : ∀ j, P j ∈ L.alg (j * k) (j * k + k)
  /-- They are projections. -/
  proj : ∀ j, IsStarProjection (P j)
  /-- They have trace `t`. -/
  tr_eq : ∀ j, L.tr (P j) = (t : ℂ)
  /-- Each agrees with the next on the Jones projection of their rows. -/
  conj : ∀ j, P (j + 1) * rowJones L (j * k) k = P j * rowJones L (j * k) k

/-- Every nonzero projection of `A 0 k` of a standard λ-lattice starts a chain of conjugates. -/
theorem exists_isConjugateChain {L : LambdaLattice 𝔄} (hst : L.IsStandard) {k : ℕ} {p : 𝔄}
    (hp : p ∈ L.alg 0 k) (hpp : IsStarProjection p) {t : ℝ} (ht : 0 < t) (htr : L.tr p = t) :
    ∃ P : ℕ → 𝔄, IsConjugateChain L k t P ∧ P 0 = p := by
  classical
  have hstep : ∀ (j : ℕ) (a : 𝔄), ∃ b : 𝔄,
      a ∈ L.alg (j * k) (j * k + k) ∧ IsStarProjection a →
        b ∈ L.alg ((j + 1) * k) ((j + 1) * k + k) ∧ IsStarProjection b ∧
          b * rowJones L (j * k) k = a * rowJones L (j * k) k ∧ L.tr b = L.tr a := by
    intro j a
    by_cases h : a ∈ L.alg (j * k) (j * k + k) ∧ IsStarProjection a
    · obtain ⟨b, hb, hbb, hbf, hbt⟩ := exists_conj_rowJones k (j * k) L hst a h.1 h.2
      refine ⟨b, fun _ => ⟨?_, hbb, hbf, hbt⟩⟩
      rw [Nat.succ_mul]
      exact L.alg_mono _ _ _ _ le_rfl (by omega) hb
    · exact ⟨a, fun h' => absurd h' h⟩
  choose next hnext using hstep
  let P : ℕ → 𝔄 := fun j => Nat.rec p next j
  have h : ∀ j, P j ∈ L.alg (j * k) (j * k + k) ∧ IsStarProjection (P j) ∧ L.tr (P j) = t := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, hpp, htr⟩
      rw [Nat.zero_mul, Nat.zero_add]
      exact hp
    | succ j ih =>
      obtain ⟨h1, h2, -, h4⟩ := hnext j (P j) ⟨ih.1, ih.2.1⟩
      exact ⟨h1, h2, h4.trans ih.2.2⟩
  exact ⟨P, ⟨ht, fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2,
    fun j => (hnext j (P j) ⟨(h j).1, (h j).2.1⟩).2.2.1⟩, rfl⟩

/-- The compression of the `k`-step Jones projection by a projection of the chain, normalised:
the Jones projection of the reduced tower. -/
noncomputable def chainJones (L : LambdaLattice 𝔄) (k : ℕ) (t : ℝ) (P : ℕ → 𝔄) (j : ℕ) : 𝔄 :=
  (t : ℂ)⁻¹ • (P j * rowJones L (j * k) k * P j)

/-- The product of the first `n + 1` projections of a chain: the unit of the reduced tower. -/
def chainUnit (P : ℕ → 𝔄) : ℕ → 𝔄
  | 0 => P 0
  | n + 1 => chainUnit P n * P (n + 1)

/-- The expectation of an element of `A m n` onto `A 0 m` is its trace. -/
theorem cond_zero_eq_tr_smul (L : LambdaLattice 𝔄) {m n : ℕ} (hmn : m ≤ n) {x : 𝔄}
    (hx : x ∈ L.alg m n) : L.cond 0 m x = L.tr x • (1 : 𝔄) := by
  rw [← L.cond_self m x, ← L.cond_cond 0 m m n (Nat.zero_le m) le_rfl hmn x, L.cond_of_mem hx]

namespace IsConjugateChain

variable {L : LambdaLattice 𝔄} {k : ℕ} {t : ℝ} {P : ℕ → 𝔄}

/-- The place of a projection of the chain, with the upper index as a multiple of `k`. -/
theorem mem' (h : IsConjugateChain L k t P) (j : ℕ) :
    P j ∈ L.alg (j * k) ((j + 1) * k) := by
  rw [Nat.succ_mul]
  exact h.mem j

/-- The Jones projection of a row lies in `A (j k) ((j + 2) k)`. -/
theorem rowJones_mem' (_h : IsConjugateChain L k t P) (j : ℕ) :
    rowJones L (j * k) k ∈ L.alg (j * k) ((j + 2) * k) := by
  rw [Nat.add_mul]
  exact rowJones_mem L (j * k) k

/-- The projections of a chain commute. -/
theorem commute_projections (h : IsConjugateChain L k t P) (hst : L.IsStandard) (i j : ℕ) :
    Commute (P i) (P j) := by
  have key : ∀ a b, a < b → Commute (P a) (P b) := fun a b hab =>
    hst _ _ _ _ (Nat.mul_le_mul_right k hab) (Nat.mul_le_mul_right k (Nat.le_succ a))
      (Nat.mul_le_mul_right k (Nat.le_succ b)) _ (h.mem' a) _ (h.mem' b)
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j hij
  · exact Commute.refl _
  · exact (key j i hij).symm

/-- A Jones projection of a row commutes with the projections of the chain outside its range. -/
theorem commute_rowJones (h : IsConjugateChain L k t P) (hst : L.IsStandard) {i j : ℕ}
    (hij : i < j ∨ j + 2 ≤ i) : Commute (rowJones L (j * k) k) (P i) := by
  rcases hij with hij | hij
  · exact Eq.symm (hst _ _ _ _ (Nat.mul_le_mul_right k hij)
      (Nat.mul_le_mul_right k (Nat.le_succ i))
      (Nat.mul_le_mul_right k (show j ≤ j + 2 by omega)) _ (h.mem' i) _ (h.rowJones_mem' j))
  · exact hst _ _ _ _ (Nat.mul_le_mul_right k hij)
      (Nat.mul_le_mul_right k (show j ≤ j + 2 by omega))
      (Nat.mul_le_mul_right k (Nat.le_succ i)) _ (h.rowJones_mem' j) _ (h.mem' i)

/-- `F P F = t F` for a projection `P` of the chain and the Jones projection `F` of its row. -/
theorem rowJones_mul_mul (h : IsConjugateChain L k t P) (j : ℕ) :
    rowJones L (j * k) k * P j * rowJones L (j * k) k = (t : ℂ) • rowJones L (j * k) k := by
  rw [rowJones_mul_mul_rowJones L _ k
      (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (h.mem j)),
    cond_zero_eq_tr_smul L (Nat.le_add_right _ k) (h.mem j), h.tr_eq, smul_mul_assoc, one_mul]

/-- A Jones projection of the reduced tower lies in `A (j k) ((j + 2) k)`. -/
theorem chainJones_mem (h : IsConjugateChain L k t P) (j : ℕ) :
    chainJones L k t P j ∈ L.alg (j * k) ((j + 2) * k) := by
  have hP : P j ∈ L.alg (j * k) ((j + 2) * k) :=
    L.alg_mono _ _ _ _ le_rfl (Nat.mul_le_mul_right k (by omega)) (h.mem' j)
  exact (L.alg _ _).smul_mem (mul_mem (mul_mem hP (h.rowJones_mem' j)) hP) _

/-- The Jones projections of the reduced tower are self-adjoint idempotents. -/
theorem isStarProjection_chainJones (h : IsConjugateChain L k t P) (j : ℕ) :
    IsStarProjection (chainJones L k t P j) := by
  refine isStarProjection_inv_smul h.pos.ne' ?_ ?_
  · rw [star_mul, star_mul, star_rowJones, (h.proj j).isSelfAdjoint.star_eq, mul_assoc]
  · calc P j * rowJones L (j * k) k * P j * (P j * rowJones L (j * k) k * P j)
        = P j * (rowJones L (j * k) k * (P j * P j) * rowJones L (j * k) k) * P j := by
          simp only [mul_assoc]
      _ = (t : ℂ) • (P j * rowJones L (j * k) k * P j) := by
          rw [(h.proj j).isIdempotentElem.eq, h.rowJones_mul_mul, mul_smul_comm, smul_mul_assoc]

/-- `f j * P j = f j`. -/
theorem chainJones_mul (h : IsConjugateChain L k t P) (j : ℕ) :
    chainJones L k t P j * P j = chainJones L k t P j := by
  rw [chainJones, smul_mul_assoc, mul_assoc _ (P j) (P j), (h.proj j).isIdempotentElem.eq]

/-- `f j * P (j + 1) = f j`. -/
theorem chainJones_mul_succ (h : IsConjugateChain L k t P) (hst : L.IsStandard) (j : ℕ) :
    chainJones L k t P j * P (j + 1) = chainJones L k t P j := by
  have hF : rowJones L (j * k) k * P (j + 1) = rowJones L (j * k) k * P j := by
    have h1 := congrArg star (h.conj j)
    rwa [star_mul, star_mul, star_rowJones, (h.proj j).isSelfAdjoint.star_eq,
      (h.proj (j + 1)).isSelfAdjoint.star_eq] at h1
  rw [chainJones, smul_mul_assoc, mul_assoc _ (P j), (h.commute_projections hst j (j + 1)).eq,
    ← mul_assoc, mul_assoc (P j) _ (P (j + 1)), hF, ← mul_assoc (P j),
    mul_assoc _ (P j) (P j), (h.proj j).isIdempotentElem.eq]

/-- `P j * f j = f j`. -/
theorem mul_chainJones (h : IsConjugateChain L k t P) (j : ℕ) :
    P j * chainJones L k t P j = chainJones L k t P j := by
  have h1 := congrArg star (h.chainJones_mul j)
  rwa [star_mul, (h.isStarProjection_chainJones j).isSelfAdjoint.star_eq,
    (h.proj j).isSelfAdjoint.star_eq] at h1

/-- `P (j + 1) * f j = f j`. -/
theorem succ_mul_chainJones (h : IsConjugateChain L k t P) (hst : L.IsStandard) (j : ℕ) :
    P (j + 1) * chainJones L k t P j = chainJones L k t P j := by
  have h1 := congrArg star (h.chainJones_mul_succ hst j)
  rwa [star_mul, (h.isStarProjection_chainJones j).isSelfAdjoint.star_eq,
    (h.proj (j + 1)).isSelfAdjoint.star_eq] at h1

/-- A Jones projection of the reduced tower commutes with every projection of the chain. -/
theorem commute_chainJones (h : IsConjugateChain L k t P) (hst : L.IsStandard) (i j : ℕ) :
    Commute (chainJones L k t P j) (P i) := by
  by_cases hi : i = j
  · subst hi
    exact (h.chainJones_mul i).trans (h.mul_chainJones i).symm
  by_cases hi' : i = j + 1
  · subst hi'
    exact (h.chainJones_mul_succ hst j).trans (h.succ_mul_chainJones hst j).symm
  · have hc := h.commute_projections hst j i
    exact (((hc.mul_left (h.commute_rowJones hst (by omega))).mul_left hc).smul_left _)

/-- Jones projections of the reduced tower with indices at least two apart commute. -/
theorem commute_chainJones_chainJones (h : IsConjugateChain L k t P) (hst : L.IsStandard)
    {i j : ℕ} (hij : i + 2 ≤ j) : Commute (chainJones L k t P i) (chainJones L k t P j) :=
  hst _ _ _ _ (Nat.mul_le_mul_right k hij) (Nat.mul_le_mul_right k (by omega))
    (Nat.mul_le_mul_right k (by omega)) _ (h.chainJones_mem i) _ (h.chainJones_mem j)

/-- The Temperley-Lieb relation of the reduced tower, on the projection `P j`. -/
theorem chainJones_succ_mul_mul (h : IsConjugateChain L k t P) (hst : L.IsStandard) (j : ℕ) :
    chainJones L k t P (j + 1) * chainJones L k t P j * chainJones L k t P (j + 1) =
      (((L.modulus : ℂ)⁻¹ ^ 2) ^ k / (t : ℂ) ^ 2) • (P j * chainJones L k t P (j + 1)) := by
  set F := rowJones L (j * k) k with hF
  set F' := rowJones L ((j + 1) * k) k with hF'
  have hcond : L.cond 0 ((j + 1) * k) F = (((L.modulus : ℂ)⁻¹ ^ 2) ^ k) • (1 : 𝔄) := by
    refine L.cond_eq_of_tr_mul_eq ((L.alg _ _).smul_mem (one_mem _) _) fun z hz => ?_
    rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul, L.tr_mul_comm,
      tr_mul_rowJones L _ k (by rwa [← Nat.succ_mul])]
  have hFFF : F' * F * F' = (((L.modulus : ℂ)⁻¹ ^ 2) ^ k) • F' := by
    rw [rowJones_mul_mul_rowJones L _ k, hcond, smul_mul_assoc, one_mul]
    refine L.alg_mono _ _ _ _ (Nat.zero_le _) ?_ (h.rowJones_mem' j)
    exact le_of_eq (by ring)
  have hPF : Commute (P j) F' := (h.commute_rowJones hst (Or.inl (Nat.lt_succ_self j))).symm
  have hPP := h.commute_projections hst j (j + 1)
  have hX : P (j + 1) * chainJones L k t P j * P (j + 1) = chainJones L k t P j := by
    rw [h.succ_mul_chainJones hst, h.chainJones_mul_succ hst]
  calc chainJones L k t P (j + 1) * chainJones L k t P j * chainJones L k t P (j + 1)
      = ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • (P (j + 1) * F' *
          (P (j + 1) * chainJones L k t P j * P (j + 1)) * F' * P (j + 1)) := by
        conv_lhs => arg 1; arg 1; rw [chainJones]
        conv_lhs => arg 2; rw [chainJones]
        rw [smul_mul_assoc, smul_mul_smul_comm]
        simp only [mul_assoc, ← hF']
    _ = ((t : ℂ)⁻¹ * (t : ℂ)⁻¹ * (t : ℂ)⁻¹) •
          (P (j + 1) * (F' * P j) * F * (P j * F') * P (j + 1)) := by
        rw [hX, chainJones]
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, ← hF]
    _ = ((t : ℂ)⁻¹ * (t : ℂ)⁻¹ * (t : ℂ)⁻¹) •
          (P (j + 1) * P j * (F' * F * F') * (P j * P (j + 1))) := by
        rw [← hPF.eq, hPF.eq]
        congr 1
        simp only [mul_assoc]
        rw [← mul_assoc F' (P j), ← hPF.eq, mul_assoc]
    _ = ((t : ℂ)⁻¹ * (t : ℂ)⁻¹ * ((L.modulus : ℂ)⁻¹ ^ 2) ^ k) •
          (P j * chainJones L k t P (j + 1)) := by
        have e : P j * (P (j + 1) * F' * P (j + 1)) =
            P (j + 1) * P j * F' * (P j * P (j + 1)) := by
          calc P j * (P (j + 1) * F' * P (j + 1))
              = P j * P j * P (j + 1) * F' * P (j + 1) := by
                rw [(h.proj j).isIdempotentElem.eq]; simp only [mul_assoc]
            _ = P j * (P (j + 1) * P j) * F' * P (j + 1) := by
                rw [← hPP.eq]; simp only [mul_assoc]
            _ = P j * P (j + 1) * F' * P j * P (j + 1) := by
                rw [← mul_assoc, mul_assoc _ (P j) F', hPF.eq]; simp only [mul_assoc]
            _ = _ := by rw [hPP.eq]; simp only [mul_assoc]; rw [hPP.eq]
        rw [hFFF, chainJones, ← hF', mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul,
          smul_smul, e]
        congr 1
        ring
    _ = _ := by
        congr 1
        field_simp

/-! ### The units of the reduced tower -/

/-- The unit `Q n` lies in `A 0 ((n + 1) k)`. -/
theorem chainUnit_mem (h : IsConjugateChain L k t P) (n : ℕ) :
    chainUnit P n ∈ L.alg 0 ((n + 1) * k) := by
  induction n with
  | zero => exact L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (h.mem' 0)
  | succ n ih =>
    exact mul_mem (L.alg_mono _ _ _ _ le_rfl (Nat.mul_le_mul_right k (by omega)) ih)
      (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (h.mem' (n + 1)))

/-- An element that commutes with every projection of the chain commutes with the units. -/
theorem commute_chainUnit (_h : IsConjugateChain L k t P) {x : 𝔄} (hx : ∀ i, Commute x (P i))
    (n : ℕ) : Commute x (chainUnit P n) := by
  induction n with
  | zero => exact hx 0
  | succ n ih => exact ih.mul_right (hx _)

/-- The units are projections. -/
theorem isStarProjection_chainUnit (h : IsConjugateChain L k t P) (hst : L.IsStandard) (n : ℕ) :
    IsStarProjection (chainUnit P n) := by
  induction n with
  | zero => exact h.proj 0
  | succ n ih =>
    exact ih.mul (h.proj _)
      (h.commute_chainUnit (fun i => h.commute_projections hst (n + 1) i) n).symm.eq

/-- The unit absorbs the projections of the chain up to its index. -/
theorem mul_chainUnit (h : IsConjugateChain L k t P) (hst : L.IsStandard) {i n : ℕ}
    (hin : i ≤ n) : P i * chainUnit P n = chainUnit P n := by
  induction n with
  | zero =>
    rw [Nat.le_zero.1 hin]
    exact (h.proj 0).isIdempotentElem.eq
  | succ n ih =>
    change P i * (chainUnit P n * P (n + 1)) = chainUnit P n * P (n + 1)
    rcases Nat.lt_or_ge i (n + 1) with hi | hi
    · rw [← mul_assoc, ih (by omega)]
    · have hi' : i = n + 1 := by omega
      rw [hi', ← mul_assoc,
        (h.commute_chainUnit (fun l => h.commute_projections hst (n + 1) l) n).eq, mul_assoc,
        (h.proj _).isIdempotentElem.eq]

/-- The trace against a longer unit: `tr (Q (l + r) * z) = t ^ r * tr (Q l * z)` for `z` in
`A 0 ((l + 1) k)`. -/
theorem tr_chainUnit_mul (h : IsConjugateChain L k t P) (hst : L.IsStandard) {l : ℕ} (r : ℕ)
    {z : 𝔄} (hz : z ∈ L.alg 0 ((l + 1) * k)) :
    L.tr (chainUnit P (l + r) * z) = (t : ℂ) ^ r * L.tr (chainUnit P l * z) := by
  induction r with
  | zero => rw [Nat.add_zero, pow_zero, one_mul]
  | succ r ih =>
    have hle : (l + 1) * k ≤ (l + r + 1) * k := Nat.mul_le_mul_right k (by omega)
    have hz' : z ∈ L.alg 0 ((l + r + 1) * k) := L.alg_mono _ _ _ _ le_rfl hle hz
    have hc : z * P (l + r + 1) = P (l + r + 1) * z :=
      hst _ _ _ _ le_rfl (Nat.zero_le _) (Nat.mul_le_mul_right k (Nat.le_succ _)) z hz' _
        (h.mem' _)
    change L.tr (chainUnit P (l + r) * P (l + r + 1) * z) = _
    rw [mul_assoc, ← hc, ← mul_assoc, L.tr_mul_of_mem_of_mem (Nat.zero_le _)
      (Nat.mul_le_mul_right k (Nat.le_succ _)) (mul_mem (h.chainUnit_mem _) hz') (h.mem' _),
      ih, h.tr_eq, pow_succ]
    ring

/-- The trace of a unit is `t ^ (n + 1)`. -/
theorem tr_chainUnit (h : IsConjugateChain L k t P) (hst : L.IsStandard) (n : ℕ) :
    L.tr (chainUnit P n) = (t : ℂ) ^ (n + 1) := by
  have h1 := h.tr_chainUnit_mul hst (l := 0) n (one_mem _)
  rw [mul_one, mul_one, Nat.zero_add, show chainUnit P 0 = P 0 from rfl, h.tr_eq] at h1
  rw [h1, pow_succ]

/-- The Markov property of the reduced tower: for `x` in `A 0 ((n + 1) k)` that commutes with
`P n`, and any `r`, `tr (Q (n + 1 + r) * (x * f n)) = (λ ^ k / t²) * tr (Q (n + 1 + r) * x)`. -/
theorem tr_chainUnit_mul_chainJones (h : IsConjugateChain L k t P) (hst : L.IsStandard)
    {n : ℕ} (r : ℕ) {x : 𝔄} (hx : x ∈ L.alg 0 ((n + 1) * k)) (hxP : Commute x (P n)) :
    L.tr (chainUnit P (n + 1 + r) * (x * chainJones L k t P n)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ k / (t : ℂ) ^ 2 * L.tr (chainUnit P (n + 1 + r) * x) := by
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
  have hx' : x ∈ L.alg 0 ((n + 1 + 1) * k) :=
    L.alg_mono _ _ _ _ le_rfl (Nat.mul_le_mul_right k (Nat.le_succ _)) hx
  have hmem : x * chainJones L k t P n ∈ L.alg 0 ((n + 1 + 1) * k) :=
    mul_mem hx' (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (h.chainJones_mem n))
  have hQP : chainUnit P n * P n = chainUnit P n := by
    rw [← (h.commute_chainUnit (fun i => h.commute_projections hst n i) n).eq]
    exact h.mul_chainUnit hst le_rfl
  have hPx : P (n + 1) * x = x * P (n + 1) :=
    (hst _ _ _ _ le_rfl (Nat.zero_le _) (Nat.mul_le_mul_right k (Nat.le_succ _)) x hx _
      (h.mem' _)).symm
  have hR : L.tr (chainUnit P (n + 1) * x) = L.tr (chainUnit P n * x) * (t : ℂ) := by
    rw [h.tr_chainUnit_mul hst (l := n) 1 hx, pow_one, mul_comm]
  have hL : L.tr (chainUnit P (n + 1) * (x * chainJones L k t P n)) =
      (t : ℂ)⁻¹ * (((L.modulus : ℂ)⁻¹ ^ 2) ^ k * L.tr (chainUnit P n * x)) := by
    have h1 : chainUnit P (n + 1) * (x * chainJones L k t P n) =
        chainUnit P n * x * chainJones L k t P n := by
      change chainUnit P n * P (n + 1) * (x * chainJones L k t P n) = _
      rw [mul_assoc (chainUnit P n), ← mul_assoc (P (n + 1)), hPx, mul_assoc x,
        h.succ_mul_chainJones hst, mul_assoc]
    have h2 : chainUnit P n * x * P n = chainUnit P n * x := by
      rw [mul_assoc, hxP.eq, ← mul_assoc, hQP]
    have h3 : chainUnit P n * x * chainJones L k t P n =
        (t : ℂ)⁻¹ • (chainUnit P n * x * rowJones L (n * k) k * P n) := by
      rw [chainJones, mul_smul_comm]
      congr 1
      rw [← mul_assoc, ← mul_assoc, h2]
    have h4 : chainUnit P n * x ∈ L.alg 0 (n * k + k) := by
      rw [← Nat.succ_mul]
      exact mul_mem (h.chainUnit_mem n) hx
    rw [h1, h3, map_smul, smul_eq_mul, L.tr_mul_comm, ← mul_assoc, ← mul_assoc,
      h.mul_chainUnit hst le_rfl, tr_mul_rowJones L (n * k) k h4]
  rw [h.tr_chainUnit_mul hst r hmem, h.tr_chainUnit_mul hst r hx', hL, hR]
  field_simp

end IsConjugateChain

end SmallIndexSubfactors
