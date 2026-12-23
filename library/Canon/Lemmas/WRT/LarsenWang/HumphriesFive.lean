/-
Density at the index five for curves in the pattern of a Humphries system.
-/
import Canon.Lemmas.WRT.LarsenWang.ChainDensity
import Canon.Lemmas.WRT.LarsenWang.ChainShift
import Canon.Lemmas.WRT.LarsenWang.TorusDensity
import Canon.Surface.HumphriesSystem

/-!
# The twists of a Humphries pattern at the index five

At `r = 5` a curve operator is the same as the projection to its colour `1`, and its twist is a
multiple of `1 + (ω - 1) p`. For two curves crossing once the projections satisfy the
Temperley–Lieb relations: the braid relation makes `p q p - τ p` symmetrical in `p`, `q`, so it
maps into the common range of both, which is zero. In a chain of four curves the projections of
the first and the third are different, as the fourth commutes with one of them only.

## Main results

* `WRT.LarsenWang.forall_unitary_mem_of_humphries_five`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix JonesRep Polynomial Surface
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {A : ℂˣ}

/-- The projection to the colour `1` of a curve operator with two colours. -/
def topProj (A : ℂˣ) (x : Matrix n n ℂ) : Matrix n n ℂ :=
  aeval x (Lagrange.basis (Finset.range 2) (fun i : ℕ => colourValue A i) 1)

/-- The properties of the projection to the colour `1`: it is an orthogonal projection, the
operator and each polynomial in it are combinations of it and `1`. -/
lemma topProj_spec (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * 2 + 1))) {x : Matrix n n ℂ}
    (hx : IsCurveOperator A 2 (Matrix.toEuclideanLin x)) :
    star (topProj A x) = topProj A x ∧ topProj A x * topProj A x = topProj A x ∧
      Matrix.toEuclideanLin (topProj A x) = colourProj A 2 (Matrix.toEuclideanLin x) 1 ∧
      ∀ P : ℂ[X], aeval x P = P.eval (colourValue A (0 : ℕ)) • 1 +
        (P.eval (colourValue A (1 : ℕ)) - P.eval (colourValue A (0 : ℕ))) • topProj A x := by
  obtain ⟨L, hL⟩ : ∃ L, L = Lagrange.basis (Finset.range 2) (fun i : ℕ => colourValue A i) 1 :=
    ⟨_, rfl⟩
  have hinj : Set.InjOn (fun i : ℕ => colourValue A i) (Finset.range 2 : Finset ℕ) :=
    fun i hi j hj h => colourValue_inj hA (Finset.mem_range.1 hi).le (Finset.mem_range.1 hj).le h
  have h0 : L.eval (colourValue A (0 : ℕ)) = 0 := by
    rw [hL]
    exact Lagrange.eval_basis_of_ne (v := fun i : ℕ => colourValue A i) one_ne_zero (by simp)
  have h1 : L.eval (colourValue A (1 : ℕ)) = 1 := by
    rw [hL]
    exact Lagrange.eval_basis_self (v := fun i : ℕ => colourValue A i) hinj (by simp)
  have hp : Matrix.toEuclideanLin (topProj A x) = colourProj A 2 (Matrix.toEuclideanLin x) 1 := by
    rw [topProj, toEuclideanLin_aeval, colourProj, if_pos one_lt_two]
  have hz : ∀ P : ℂ[X], P.eval (colourValue A (0 : ℕ)) = 0 → P.eval (colourValue A (1 : ℕ)) = 0 →
      aeval x P = 0 := fun P e e' => aeval_eq_zero_of_forall_colour hx fun k hk => by
    interval_cases k
    exacts [e, e']
  refine ⟨?_, ?_, hp, fun P => ?_⟩
  · exact (Matrix.isSymmetric_toEuclideanLin_iff.1 (hp ▸ hx.isSymmetric_colourProj hA 1)).eq
  · rw [topProj, ← hL, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact hz _ (by rw [eval_sub, eval_mul, h0]; ring) (by rw [eval_sub, eval_mul, h1]; ring)
  · have h := hz (P - C (P.eval (colourValue A (0 : ℕ))) -
      C (P.eval (colourValue A (1 : ℕ)) - P.eval (colourValue A (0 : ℕ))) * L)
      (by rw [eval_sub, eval_sub, eval_mul, eval_C, eval_C, h0]; ring)
      (by rw [eval_sub, eval_sub, eval_mul, eval_C, eval_C, h1]; ring)
    rw [map_sub, map_sub, map_mul, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_sub, sub_eq_zero] at h
    rw [h, hL, topProj]

/-- **The Temperley–Lieb relations** of two curves crossing once, from the braid relation. -/
lemma topProj_mul_topProj_mul (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * 2 + 1))) {ω τ : ℂ}
    (hω : ω ≠ 1) (hτ : τ * (ω - 1) ^ 2 = -ω) {x y : Matrix n n ℂ}
    (h : IsTorusPair A 2 (Matrix.toEuclideanLin x) (Matrix.toEuclideanLin y))
    (hb : (1 + (ω - 1) • topProj A x) * (1 + (ω - 1) • topProj A y) * (1 + (ω - 1) • topProj A x) =
      (1 + (ω - 1) • topProj A y) * (1 + (ω - 1) • topProj A x) * (1 + (ω - 1) • topProj A y)) :
    topProj A x * topProj A y * topProj A x = τ • topProj A x ∧
      topProj A y * topProj A x * topProj A y = τ • topProj A y := by
  obtain ⟨-, hp, hpl, hxp⟩ := topProj_spec hA h.left
  obtain ⟨-, hq, hql, hyq⟩ := topProj_spec hA h.right
  obtain ⟨p, hpdef⟩ : ∃ p, p = topProj A x := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = topProj A y := ⟨_, rfl⟩
  rw [← hpdef] at hb hp hxp hpl ⊢
  rw [← hqdef] at hb hq hyq hql ⊢
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = p * q * p - τ • p := ⟨_, rfl⟩
  have hZ' : Z = q * p * q - τ • q := by
    have e : (ω - 1) ^ 3 • (p * q * p - τ • p - (q * p * q - τ • q)) = 0 := by
      simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_add, hp, hq] at hb
      linear_combination (norm := module) hb - ((ω - 1) * hτ) • (p - q)
    rw [hZ, ← sub_eq_zero]
    exact (smul_eq_zero.1 e).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hω))
  have hpZ : p * Z = Z := by
    rw [hZ, mul_sub, mul_smul_comm, hp, ← mul_assoc, ← mul_assoc, hp]
  have hqZ : q * Z = Z := by
    rw [hZ', mul_sub, mul_smul_comm, hq, ← mul_assoc, ← mul_assoc, hq]
  have hval : ∀ {u r : Matrix n n ℂ}, aeval u (Polynomial.X : ℂ[X]) =
      colourValue A (0 : ℕ) • 1 + (colourValue A (1 : ℕ) - colourValue A (0 : ℕ)) • r →
      r * Z = Z → ∀ v, Matrix.toEuclideanLin u (Matrix.toEuclideanLin Z v) =
        colourValue A (1 : ℕ) • Matrix.toEuclideanLin Z v := fun {u r} e e' v => by
    have h' : u * Z = colourValue A (1 : ℕ) • Z := by
      rw [← aeval_X (R := ℂ) u, e, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, e', ← add_smul,
        add_sub_cancel]
    rw [← LinearMap.smul_apply, ← map_smul, ← h']
    exact (LinearMap.congr_fun (map_mul (Matrix.toLpLinAlgEquiv (n := n) (R := ℂ) 2) u Z) v).symm
  have hZ0 : Z = 0 := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v => ?_)
    rw [map_zero, LinearMap.zero_apply]
    refine h.eq_zero_of_step_down hA (k := 0) (by norm_num)
      (hval (by simpa using hxp Polynomial.X) hpZ v) ?_
    rw [hval (by simpa using hyq Polynomial.X) hqZ v, map_smul,
      h.left.colourProj_of_eigen hA (j := 1) (by norm_num)
        (hval (by simpa using hxp Polynomial.X) hpZ v), if_neg zero_ne_one, smul_zero]
  exact ⟨sub_eq_zero.1 (hZ.symm.trans hZ0), sub_eq_zero.1 (hZ'.symm.trans hZ0)⟩

/-- The projections of two adjacent curves have one rank. -/
lemma trace_eq_of_braid {t t' u p q : Matrix n n ℂ} {s : ℂ} (hs : s ≠ 0) (htdef : t = 1 + s • p)
    (htdef' : t' = 1 + s • q) (hu : u = t * t') (hu' : star u * u = 1)
    (hb : t * t' * t = t' * t * t') : p.trace = q.trace := by
  have h1 : u * t = t' * u := by rw [hu, hb, mul_assoc]
  rw [htdef, htdef', mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    add_right_inj] at h1
  have h2 : q = u * p * star u := by
    rw [smul_right_injective _ hs h1, mul_assoc, mul_eq_one_comm.1 hu', mul_one]
  rw [h2, Matrix.trace_mul_cycle, hu', one_mul]

/-- The projections of the first and the third curve of a chain are different, when a fourth
curve crosses the third only. -/
lemma ne_of_fourth {p₁ p₃ d : Matrix n n ℂ} {τ : ℂ} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1)
    (hi3 : p₃ * p₃ = p₃) (hid : d * d = d) (h3d : p₃ * d * p₃ = τ • p₃)
    (h1d : p₁ * d = d * p₁) (h3 : p₃ ≠ 0) : p₁ ≠ p₃ := by
  rintro rfl
  have h4 : p₁ * d = τ • p₁ := by
    rw [← h3d, mul_assoc p₁ d p₁, ← h1d, ← mul_assoc, hi3]
  have h5 : p₁ * d = (τ * τ) • p₁ := by
    rw [← hid, ← mul_assoc, h4, smul_mul_assoc, h4, smul_smul]
  rw [h4] at h5
  exact hτ1 (mul_left_cancel₀ hτ0 ((mul_one τ).trans (smul_left_injective ℂ h3 h5))).symm

omit [DecidableEq n] in
/-- Different commuting orthogonal projections of one rank do not contain one another. -/
lemma mul_ne_of_ne {p₁ p₃ : Matrix n n ℂ} (hs1 : star p₁ = p₁) (hs3 : star p₃ = p₃)
    (hi1 : p₁ * p₁ = p₁) (hi3 : p₃ * p₃ = p₃) (hcomm : p₁ * p₃ = p₃ * p₁)
    (htr : p₁.trace = p₃.trace) (hne : p₁ ≠ p₃) : p₃ * p₁ ≠ p₃ := by
  intro h
  have he : star (p₁ - p₃) * (p₁ - p₃) = p₁ - p₃ := by
    rw [star_sub, hs1, hs3, mul_sub, sub_mul, sub_mul, hi1, hi3, hcomm, h]
    abel
  refine hne (sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 ?_))
  rw [← star_eq_conjTranspose, he, Matrix.trace_sub, htr, sub_self]

/-- **Density at the index five.** Curve operators in the pattern of a Humphries system of genus
`g ≥ 2`, whose twists lie in the closed multiplicative star-stable set `H` of unitary matrices and
have scalar commutant, make it the unitary group. -/
theorem forall_unitary_mem_of_humphries_five {H : Set (Matrix n n ℂ)} (hcl : IsClosed H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hu : ∀ u ∈ H, star u * u = 1)
    (hstar : ∀ u ∈ H, star u ∈ H) (hsc : ∀ c : ℂ, ‖c‖ = 1 → c • (1 : Matrix n n ℂ) ∈ H)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * 2 + 1))) {ζ c : ℂ} (hζ : IsPrimitiveRoot ζ 5)
    {Q : ℂ[X]} (hc : c ≠ 0)
    (hQ : ∀ k < (2 : ℕ), Q.eval (colourValue A k) = c * ζ ^ (2 * k + 1) ^ 2)
    {g : ℕ} (hg : 2 ≤ g) {X : ℕ → Matrix n n ℂ}
    (hx : ∀ i ∈ Finset.range (2 * g + 1), aeval (X i) Q ∈ H)
    (hirr : ∀ M, (∀ i ∈ Finset.range (2 * g + 1), M * aeval (X i) Q = aeval (X i) Q * M) →
      ∃ s : ℂ, M = s • 1)
    (hpair : ∀ i ∈ Finset.range (2 * g + 1), ∀ j ∈ Finset.range (2 * g + 1), humphriesMeets i j →
      IsTorusPair A 2 (Matrix.toEuclideanLin (X i)) (Matrix.toEuclideanLin (X j)))
    (hbraid : ∀ i ∈ Finset.range (2 * g + 1), ∀ j ∈ Finset.range (2 * g + 1), humphriesMeets i j →
      aeval (X i) Q * aeval (X j) Q * aeval (X i) Q =
        aeval (X j) Q * aeval (X i) Q * aeval (X j) Q)
    (hcomm : ∀ i ∈ Finset.range (2 * g + 1), ∀ j ∈ Finset.range (2 * g + 1),
      ¬ humphriesMeets i j → Commute (X i) (X j))
    (htop : ∃ i ∈ Finset.range (2 * g + 1), ∃ v, v ≠ 0 ∧
      Matrix.toEuclideanLin (X i) v = colourValue A (2 - 1 : ℕ) • v)
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : U ∈ H := by
  -- the parameters
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = ζ ^ 8 := ⟨_, rfl⟩
  have hω : IsPrimitiveRoot ω 5 := hωdef ▸ hζ.pow_of_coprime _ (by norm_num)
  have hω0 : ω ≠ 0 := hω.ne_zero (by norm_num)
  have hω1 : ω ≠ 1 := hω.ne_one (by norm_num)
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = -ω / (ω - 1) ^ 2 := ⟨_, rfl⟩
  have hτ : τ * (ω - 1) ^ 2 = -ω := by
    rw [hτdef, div_mul_cancel₀]
    exact pow_ne_zero _ (sub_ne_zero.2 hω1)
  have hτ' : τ * (2 - ω - ω⁻¹) = 1 := by field_simp; linear_combination -hτ
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul_eq_one hτ'
  have hτ1 : τ ≠ 1 := fun h => by
    rw [h, one_mul] at hτ'
    have hw := sum_inv_sq_of_isPrimitiveRoot hω
    rw [show ω + ω⁻¹ = 1 by linear_combination -hτ'] at hw
    norm_num at hw
  -- the projections
  have hnb : ∀ i ∈ Finset.range (2 * g + 1),
      ∃ j ∈ Finset.range (2 * g + 1), humphriesMeets i j := fun i hi => by
    rw [Finset.mem_range] at hi
    rcases lt_trichotomy i 1 with h | h | h
    · exact ⟨4, Finset.mem_range.2 (by omega), by unfold humphriesMeets; omega⟩
    · exact ⟨2, Finset.mem_range.2 (by omega), by unfold humphriesMeets; omega⟩
    · exact ⟨i - 1, Finset.mem_range.2 (by omega), by unfold humphriesMeets; omega⟩
  have hop : ∀ i ∈ Finset.range (2 * g + 1), IsCurveOperator A 2 (Matrix.toEuclideanLin (X i)) :=
    fun i hi => by obtain ⟨j, hj, h⟩ := hnb i hi; exact (hpair i hi j hj h).left
  let p : Fin (2 * g + 1) → Matrix n n ℂ := fun i => topProj A (X i)
  have hmem : ∀ i : Fin (2 * g + 1), (i : ℕ) ∈ Finset.range (2 * g + 1) :=
    fun i => Finset.mem_range.2 i.2
  have hps : ∀ i, star (p i) = p i := fun i => (topProj_spec hA (hop _ (hmem i))).1
  have hpp : ∀ i, p i * p i = p i := fun i => (topProj_spec hA (hop _ (hmem i))).2.1
  have htw : ∀ i : Fin (2 * g + 1), aeval (X i) Q = (c * ζ) • (1 + (ω - 1) • p i) := fun i => by
    rw [(topProj_spec hA (hop _ (hmem i))).2.2.2 Q, hQ 0 two_pos, hQ 1 one_lt_two, smul_add,
      smul_smul, hωdef]
    norm_num
    ring_nf
    rfl
  -- the twists are in the set
  obtain ⟨i₀, hi₀, v, hv0, hv⟩ := htop
  have hp0 : p ⟨i₀, Finset.mem_range.1 hi₀⟩ ≠ 0 := fun h => hv0 (by
    have e := (hop i₀ hi₀).colourProj_of_eigen hA (j := 1) (by norm_num) hv 1
    rw [if_pos rfl, ← (topProj_spec hA (hop i₀ hi₀)).2.2.1,
      show topProj A (X i₀) = 0 from h, map_zero, LinearMap.zero_apply] at e
    exact e.symm)
  have hk : ‖c * ζ‖ = 1 := by
    have h := star_mul_self_of_mul_eq_smul (hu _ (hx i₀ hi₀)) (a := c * ζ * ω) (Z := p ⟨i₀, _⟩)
      (by rw [htw ⟨i₀, Finset.mem_range.1 hi₀⟩, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc,
        hpp, smul_add, smul_smul, ← add_smul]; ring_nf) hp0
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at h
    have h' : ‖c * ζ * ω‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast h
    rw [norm_mul, hω.norm'_eq_one (by norm_num), mul_one] at h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
  have hk0 : c * ζ ≠ 0 := mul_ne_zero hc (hζ.ne_zero (by norm_num))
  have hT : ∀ i, 1 + (ω - 1) • p i ∈ H := fun i => by
    have h := hmul _ (hsc (c * ζ)⁻¹ (by rw [norm_inv, hk, inv_one])) _ (hx _ (hmem i))
    rwa [smul_mul_assoc, one_mul, htw, inv_smul_smul₀ hk0] at h
  have hb : ∀ i j : Fin (2 * g + 1), humphriesMeets i j →
      (1 + (ω - 1) • p i) * (1 + (ω - 1) • p j) * (1 + (ω - 1) • p i) =
        (1 + (ω - 1) • p j) * (1 + (ω - 1) • p i) * (1 + (ω - 1) • p j) := fun i j h => by
    have e := hbraid _ (hmem i) _ (hmem j) h
    simp only [htw, smul_mul_assoc, mul_smul_comm, smul_smul] at e
    exact smul_right_injective _ (mul_ne_zero hk0 (mul_ne_zero hk0 hk0)) e
  have htl : ∀ i j : Fin (2 * g + 1), humphriesMeets i j → p i * p j * p i = τ • p i :=
    fun i j h => (topProj_mul_topProj_mul hA hω1 hτ (hpair _ (hmem i) _ (hmem j) h) (hb i j h)).1
  have hcp : ∀ i j : Fin (2 * g + 1), ¬ humphriesMeets i j → p i * p j = p j * p i :=
    fun i j h => by
      have e := hcomm _ (hmem i) _ (hmem j) h
      exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
        (Polynomial.aeval_mem_adjoin_singleton ℂ (X i))
        (Algebra.commute_of_mem_adjoin_singleton_of_commute
          (Polynomial.aeval_mem_adjoin_singleton ℂ (X j)) e).symm).symm.eq
  have hsymm : ∀ i j, humphriesMeets i j → humphriesMeets j i := fun i j h => by
    unfold humphriesMeets at h ⊢; omega
  have htr : ∀ i j : Fin (2 * g + 1), humphriesMeets i j → (p i).trace = (p j).trace :=
    fun i j h => trace_eq_of_braid (sub_ne_zero.2 hω1) rfl rfl rfl
      (hu _ (hmul _ (hT i) _ (hT j))) (hb i j h)
  have hnz : ∀ i j : Fin (2 * g + 1), humphriesMeets i j → p i = 0 → p j = 0 := fun i j h h0 => by
    have e := htl j i (hsymm _ _ h)
    rw [h0, mul_zero, zero_mul] at e
    exact (smul_eq_zero.1 e.symm).resolve_left hτ0
  have hne0 : ∀ i, p i ≠ 0 := by
    have hiff : ∀ (i : ℕ) (hi : i < 2 * g + 1),
        p ⟨i, hi⟩ = 0 ↔ p ⟨4, by omega⟩ = 0 := by
      have h1 : ∀ i j : Fin (2 * g + 1), humphriesMeets i j → (p i = 0 ↔ p j = 0) :=
        fun i j h => ⟨hnz i j h, hnz j i (hsymm _ _ h)⟩
      have hline : ∀ k : ℕ, 1 ≤ k → ∀ hk : k < 2 * g + 1,
          p ⟨k, hk⟩ = 0 ↔ p ⟨1, by omega⟩ = 0 := by
        intro k hk'
        induction k, hk' using Nat.le_induction with
        | base => exact fun _ => Iff.rfl
        | succ k _ ih =>
          exact fun _ => (h1 _ ⟨k, by omega⟩ (by simp [humphriesMeets]; omega)).trans
            (ih (by omega))
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact h1 _ _ (by simp [humphriesMeets])
      · exact (hline i h hi).trans (hline 4 (by omega) (by omega)).symm
    exact fun i h => hp0 ((hiff _ _).2 ((hiff i i.2).1 h))
  -- the chains
  let ch : Option (Fin (2 * g - 2)) → Fin 3 → Fin (2 * g + 1) := fun a l => match a with
    | none => ![⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩] l
    | some k => ⟨k + 1 + l, by omega⟩
  have hch : ∀ a, humphriesMeets (ch a 0) (ch a 1) ∧ humphriesMeets (ch a 1) (ch a 2) ∧
      ¬ humphriesMeets (ch a 0) (ch a 2) := by
    rintro (_ | k) <;> simp [ch, humphriesMeets]
  refine forall_unitary_mem_of_chains hcl hmul hu hstar hsc hω hτ' hps hpp hT ?_ (c := ch)
    (fun a => htl _ _ (hch a).1) (fun a => htl _ _ (hsymm _ _ (hch a).1))
    (fun a => htl _ _ (hsymm _ _ (hch a).2.1))
    (fun a => hcp _ _ (hch a).2.2) ?_ ?_ ?_ hU
  · refine fun M hM => hirr M fun i hi => ?_
    rw [htw ⟨i, Finset.mem_range.1 hi⟩, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
      one_mul, mul_smul_comm, smul_mul_assoc, hM]
  · intro a
    refine mul_ne_of_ne (hps _) (hps _) (hpp _) (hpp _) (hcp _ _ (hch a).2.2)
      ((htr _ _ (hch a).1).trans (htr _ _ (hch a).2.1)) ?_
    rcases a with _ | ⟨k, hk⟩
    · exact (ne_of_fourth hτ0 hτ1 (hpp _) (hpp ⟨2, by omega⟩)
        (htl _ _ (by simp [ch, humphriesMeets])) (hcp _ _ (by simp [ch, humphriesMeets]))
        (hne0 _)).symm
    · rcases Nat.eq_zero_or_pos k with rfl | h
      · exact ne_of_fourth hτ0 hτ1 (hpp _) (hpp ⟨4, by omega⟩)
          (htl _ _ (by simp [ch, humphriesMeets])) (hcp _ _ (by simp [ch, humphriesMeets]))
          (hne0 _)
      · exact (ne_of_fourth hτ0 hτ1 (hpp _) (hpp ⟨k, by omega⟩)
          (htl _ _ (by simp [ch, humphriesMeets]; omega))
          (hcp _ _ (by simp [ch, humphriesMeets]; omega)) (hne0 _)).symm
  · intro a b
    have h1 : 1 < 2 * g - 2 := by omega
    have hnone : Relation.EqvGen (fun a b => ch a 0 = ch b 1 ∨ ch a 0 = ch b 2 ∨
        ch a 2 = ch b 1 ∨ ch a 2 = ch b 2) none (some ⟨1, h1⟩) :=
      .rel _ _ (Or.inl (by simp [ch]))
    have hsome : ∀ k (hk : k < 2 * g - 2), Relation.EqvGen (fun a b => ch a 0 = ch b 1 ∨
        ch a 0 = ch b 2 ∨ ch a 2 = ch b 1 ∨ ch a 2 = ch b 2) (some ⟨0, by omega⟩)
        (some ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => .refl _
      | succ k ih =>
        exact fun _ => .trans _ _ _ (ih (by omega))
          (.rel _ _ (Or.inr (Or.inr (Or.inl (by simp [ch])))))
    have hall : ∀ a, Relation.EqvGen (fun a b => ch a 0 = ch b 1 ∨ ch a 0 = ch b 2 ∨
        ch a 2 = ch b 1 ∨ ch a 2 = ch b 2) (some ⟨0, by omega⟩) a := by
      rintro (_ | ⟨k, hk⟩)
      exacts [.trans _ _ _ (hsome 1 h1) (.symm _ _ hnone), hsome k hk]
    exact .trans _ _ _ (.symm _ _ (hall a)) (hall b)
  · intro i
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · exact ⟨none, Or.inr (Fin.ext (by simp [ch, h]))⟩
    · by_cases h2 : (i : ℕ) ≤ 2 * g - 2
      · exact ⟨some ⟨(i : ℕ) - 1, by omega⟩, Or.inl (Fin.ext (by simp [ch]; omega))⟩
      · exact ⟨some ⟨(i : ℕ) - 3, by omega⟩, Or.inr (Fin.ext (by simp [ch]; omega))⟩

end WRT.LarsenWang
