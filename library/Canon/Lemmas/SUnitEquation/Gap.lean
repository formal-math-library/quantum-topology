import Canon.Lemmas.SUnitEquation.Chain
import Canon.Lemmas.SUnitEquation.Determinant
import Canon.Lemmas.SUnitEquation.CompoundAlgebra
import Canon.Lemmas.SUnitEquation.CompoundBox

/-!
# The gap theorem

Let `L` be a system of linear forms with integer coefficients, one square system for each place
in `S` or infinite, and let `c` be exponents of sum `0`, so that the boxes `Q ^ c` have volume
`1`. The gap theorem says that for `Q` large, if the minima of index `p - 1` and `p` of a minimal
chain of the box `Q ^ c` differ by the factor `Q ^ (-δ)`, then the span of the first `p` points
of the chain lies in one of finitely many proper subspaces.

The proof has two steps.

* *A gap before the last minimum.* If the last two minima differ by the factor `Q ^ (-δ)`, then
  the span `H` of all but the last point of the chain is one of finitely many subspaces.
  Davenport's lemma, with factors `ρ k` of product `1` chosen so that all `ρ k * μ k` but the last
  are equal to one number `ρ₀`, gives a box of volume `1` whose minima but the last are about
  `ρ₀`, a negative power of `Q`, and in which the points of gauge about `ρ₀` lie in `H`. The
  minima are between two fixed powers of `Q` (standard basis vectors and the determinant bound),
  so the `ρ k` are powers of `Q` with bounded exponents; rounding these on a grid turns the new
  box into one of finitely many parametric boxes, to each of which the theorem of the
  next-to-last minimum applies.
* *Compounds.* By Mahler's lemma a gap between the minima of index `p - 1` and `p` becomes a gap
  before the last minimum of the compound of order `q`, `p + q` the number of coordinates, and
  the wedges of `q` points the first of which lies in the span of the first `p` points of the
  chain lie in the span of all but the last point of a chain of the compound box.

## Main statements

* `SUnitEquation.exists_abs_log_mu_le`: the logarithms of the minima of a parametric box of
  volume `1` are bounded by a multiple of `log Q`.
* `SUnitEquation.exists_finset_flag_mem_of`: a gap before the last minimum, from the weak form
  of Minkowski's second theorem, Davenport's lemma and the theorem of the next-to-last minimum.
* `SUnitEquation.exists_finset_of_gap_of`: the gap theorem, from Mahler's lemma for the system
  and the same three statements for its compound.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι]

/-! ### Boxes -/

/-- A point of the box `A` enlarged by `t` lies in the box `A'` enlarged by `t'` if the bounds
`t * A v i` are at most the bounds `t' * A' v i`. -/
theorem InBox.of_forall_mul_le {L : Place K S → Matrix ι ι ℤ} {A A' : Place K S → ι → ℝ}
    {t t' : ℝ} {x : ι → K} (h : InBox L A t x) (hA : ∀ v i, t * A v i ≤ t' * A' v i) :
    InBox L A' t' x :=
  ⟨h.1, fun v i => (h.2 v i).trans (hA v i)⟩

/-! ### The minima of a parametric box of volume one are polynomially bounded -/

/-- A standard basis vector lies in every box all of whose bounds exceed the sum of the absolute
values of the coefficients of the forms. -/
private theorem inBox_single [DecidableEq ι] (L : Place K S → Matrix ι ι ℤ)
    (A : Place K S → ι → ℝ) (t : ℝ)
    (ht : ∀ v i, 1 + ∑ v : Place K S, ∑ i, ∑ j, abv v (L v i j : K) ≤ t * A v i) (j₀ : ι) :
    InBox L A t (Pi.single j₀ (1 : K)) := by
  refine ⟨fun i => ?_, fun v i => ?_⟩
  · by_cases h : i = j₀
    · subst h
      rw [Pi.single_eq_same]
      exact IsSInteger.one
    · rw [Pi.single_eq_of_ne h]
      exact IsSInteger.zero
  · have h1 : formAbv L v i (Pi.single j₀ (1 : K)) = abv v (L v i j₀ : K) := by
      simp [formAbv, Pi.single_apply]
    rw [h1]
    refine le_trans ?_ (ht v i)
    have h2 : abv v (L v i j₀ : K) ≤ ∑ j, abv v (L v i j : K) :=
      Finset.single_le_sum (f := fun j => abv v (L v i j : K))
        (fun j _ => abv_nonneg v _) (Finset.mem_univ _)
    have h3 : ∑ j, abv v (L v i j : K) ≤ ∑ i, ∑ j, abv v (L v i j : K) :=
      Finset.single_le_sum (f := fun i => ∑ j, abv v (L v i j : K))
        (fun i _ => Finset.sum_nonneg fun j _ => abv_nonneg v _) (Finset.mem_univ _)
    have h4 : ∑ i, ∑ j, abv v (L v i j : K) ≤
        ∑ v : Place K S, ∑ i, ∑ j, abv v (L v i j : K) :=
      Finset.single_le_sum (f := fun v : Place K S => ∑ i, ∑ j, abv v (L v i j : K))
        (fun v _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          abv_nonneg v _) (Finset.mem_univ _)
    linarith

/-- The minima of a box are at most `t` as soon as all bounds of the box enlarged by `t` exceed a
constant depending on the forms only: the standard basis vectors lie in such a box. -/
theorem exists_forall_mu_le (L : Place K S → Matrix ι ι ℤ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Place K S → ι → ℝ) (t : ℝ), (∀ v i, C ≤ t * A v i) →
      ∀ (c : MinimalChain L A) (k : Fin (Fintype.card ι)), c.mu k ≤ t := by
  classical
  refine ⟨1 + ∑ v : Place K S, ∑ i, ∑ j, abv v (L v i j : K), ?_, ?_⟩
  · have : 0 ≤ ∑ v : Place K S, ∑ i, ∑ j, abv v (L v i j : K) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        abv_nonneg v _
    linarith
  · intro A t ht c k
    obtain ⟨e⟩ : Nonempty (Fin (Fintype.card ι) ≃ ι) := ⟨(Fintype.equivFin ι).symm⟩
    have hk : (k : ℕ) + 1 ≤ Fintype.card ι := k.2
    have hli : LinearIndependent K (fun j : ι => (Pi.single j (1 : K) : ι → K)) := by
      have h := (Pi.basisFun K ι).linearIndependent
      have h2 : (⇑(Pi.basisFun K ι) : ι → ι → K) = fun j => Pi.single j (1 : K) := by
        funext j
        simp
      rwa [h2] at h
    exact c.mu_le_of_linearIndependent k (fun a => Pi.single (e (Fin.castLE hk a)) (1 : K))
      (hli.comp (fun a => e (Fin.castLE hk a)) (e.injective.comp (Fin.castLE_injective hk)))
      fun a => inBox_single L A t ht _

/-- For a parametric box of volume one, the logarithms of the minima are bounded by a constant
multiple of `log Q`. -/
theorem exists_abs_log_mu_le [DecidableEq ι] (L : Place K S → Matrix ι ι ℤ)
    (hL : ∀ v, (L v).det ≠ 0)
    (c : Place K S → ι → ℝ) (hc : ∑ v, ∑ i, c v i = 0) :
    ∃ a Q₁ : ℝ, 0 ≤ a ∧ 1 < Q₁ ∧ ∀ Q : ℝ, Q₁ ≤ Q →
      ∀ ch : MinimalChain L (fun v i => Q ^ c v i), ∀ k,
        |Real.log (ch.mu k)| ≤ a * Real.log Q := by
  obtain ⟨C, hC1, hC⟩ := exists_forall_mu_le L
  obtain ⟨c₁, hc₁, hN1⟩ := exists_pos_le_of_linearIndependent L hL
  set a₀ : ℝ := ∑ v, ∑ i, |c v i| with ha₀
  have ha₀0 : 0 ≤ a₀ :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hca : ∀ v i, -a₀ ≤ c v i := by
    intro v i
    have h1 : |c v i| ≤ ∑ i, |c v i| :=
      Finset.single_le_sum (f := fun i => |c v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, |c v i| ≤ a₀ :=
      Finset.single_le_sum (f := fun v => ∑ i, |c v i|)
        (fun v _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ v)
    have := neg_abs_le (c v i)
    linarith
  refine ⟨(a₀ + 1) * (Fintype.card ι : ℝ), max (max C 2) (Real.exp |Real.log c₁|),
    by positivity, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) ((le_max_right C 2).trans (le_max_left _ _))
  intro Q hQ ch k
  have hQC : C ≤ Q := (le_max_left C 2).trans ((le_max_left _ _).trans hQ)
  have hQ2 : 2 ≤ Q := (le_max_right C 2).trans ((le_max_left _ _).trans hQ)
  have hQe : Real.exp |Real.log c₁| ≤ Q := (le_max_right _ _).trans hQ
  have hQ0 : 0 < Q := by linarith
  have hℓ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hA : ∀ v i, 0 < Q ^ c v i := fun v i => Real.rpow_pos_of_pos hQ0 _
  have hν : ∀ k, 0 < ch.mu k := fun k => ch.mu_pos hL hA k
  -- the upper bound, from the standard basis vectors
  have hup : ∀ k, Real.log (ch.mu k) ≤ (a₀ + 1) * Real.log Q := by
    intro k
    have h1 : ch.mu k ≤ C * Q ^ a₀ := by
      refine hC _ _ (fun v i => ?_) ch k
      have h : (1 : ℝ) ≤ Q ^ (a₀ + c v i) :=
        Real.one_le_rpow (by linarith) (by linarith [hca v i])
      calc C = C * 1 := (mul_one C).symm
        _ ≤ C * Q ^ (a₀ + c v i) := mul_le_mul_of_nonneg_left h (by linarith)
        _ = C * Q ^ a₀ * Q ^ c v i := by rw [Real.rpow_add hQ0]; ring
    have h2 : Real.log (ch.mu k) ≤ Real.log (C * Q ^ a₀) := Real.log_le_log (hν k) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0] at h2
    have h3 : Real.log C ≤ Real.log Q := Real.log_le_log (by linarith) hQC
    linarith
  -- the lower bound for the product of the minima, from the determinant bound
  have hvol : ∏ v, ∏ i, Q ^ c v i = 1 := by
    simp_rw [← Real.rpow_sum_of_pos hQ0]
    rw [hc, Real.rpow_zero]
  have hprod := hN1 (fun v i => Q ^ c v i) hA ch.pt ch.mu ch.linearIndependent ch.inBox
  rw [hvol, mul_one] at hprod
  have hsum : -Real.log Q ≤ ∑ j, Real.log (ch.mu j) := by
    have h1 : Real.log c₁ ≤ Real.log ((∏ j, ch.mu j) ^ Fintype.card (Place K S)) :=
      Real.log_le_log hc₁ hprod
    rw [Real.log_pow, Real.log_prod (fun j _ => (hν j).ne')] at h1
    have hs : (1 : ℝ) ≤ Fintype.card (Place K S) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Place K S))
    have h2 : |Real.log c₁| ≤ Real.log Q := (Real.le_log_iff_exp_le hQ0).2 hQe
    by_contra hcon
    rw [not_le] at hcon
    have h3 : (Fintype.card (Place K S) : ℝ) * ∑ j, Real.log (ch.mu j) ≤
        ∑ j, Real.log (ch.mu j) := by nlinarith
    have := neg_abs_le (Real.log c₁)
    linarith
  have hk : Real.log (ch.mu k) =
      ∑ j, Real.log (ch.mu j) - ∑ j ∈ Finset.univ.erase k, Real.log (ch.mu j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    ring
  have hM1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fin.pos k : 0 < Fintype.card ι)
  have herase : ∑ j ∈ Finset.univ.erase k, Real.log (ch.mu j) ≤
      ((Fintype.card ι : ℝ) - 1) * ((a₀ + 1) * Real.log Q) := by
    have h := Finset.sum_le_card_nsmul (Finset.univ.erase k) (fun j => Real.log (ch.mu j))
      ((a₀ + 1) * Real.log Q) (fun j _ => hup j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (Fin.pos k), Nat.cast_one] at h
    exact h
  have h5 : 0 ≤ a₀ * Real.log Q := mul_nonneg ha₀0 hℓ.le
  have h6 : 0 ≤ ((Fintype.card ι : ℝ) - 1) * ((a₀ + 1) * Real.log Q) :=
    mul_nonneg (sub_nonneg.2 hM1) (by positivity)
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith [hup k]

/-! ### Real estimates for the gap theorem -/

/-- For positive real numbers `C` and `e`, if `C ^ (1 / e) ≤ Q` then `C ≤ Q ^ e`. -/
private theorem le_rpow_of_rpow_le {C Q e : ℝ} (hC : 0 < C) (he : 0 < e) (h : C ^ (1 / e) ≤ Q) :
    C ≤ Q ^ e := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) h he.le
  rwa [← Real.rpow_mul hC.le, one_div, inv_mul_cancel₀ he.ne', Real.rpow_one] at h1

/-- The mesh of the grid is fine enough for the sum of the rounded exponents. -/
private theorem grid_bound {s M δ G : ℝ} (hs : 0 < s) (hM : 0 < M) (hδ : 0 < δ)
    (hG : 8 * s * M ^ 2 / δ ≤ G) : s * (M / G) ≤ δ / (2 * M) / 4 := by
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  rw [div_le_iff₀ hδ] at hG
  rw [← mul_div_assoc, div_le_iff₀ hG0, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- A bound for `ρ₀` from a bound for its `M`-th power. -/
private theorem le_of_pow_le {M : ℕ} (hM : 0 < M) {ρ₀ C Q δ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hC : 1 ≤ C)
    (hQ : 0 < Q) (h : ρ₀ ^ M ≤ Q ^ (-δ) * C) : ρ₀ ≤ C * Q ^ (-(δ / (M : ℝ))) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : (ρ₀ ^ M) ^ ((M : ℝ)⁻¹) ≤ (Q ^ (-δ) * C) ^ ((M : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg hρ₀ _) h (inv_nonneg.2 hM'.le)
  rw [Real.pow_rpow_inv_natCast hρ₀ hM.ne', Real.mul_rpow (Real.rpow_nonneg hQ.le _) (by linarith),
    ← Real.rpow_mul hQ.le] at h1
  have h3 : C ^ ((M : ℝ)⁻¹) ≤ C := by
    have hinv : ((M : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
    have h := Real.rpow_le_rpow_of_exponent_le hC hinv
    rwa [Real.rpow_one] at h
  have h4 : -δ * (M : ℝ)⁻¹ = -(δ / (M : ℝ)) := by ring
  rw [h4] at h1
  calc ρ₀ ≤ Q ^ (-(δ / (M : ℝ))) * C ^ ((M : ℝ)⁻¹) := h1
    _ ≤ Q ^ (-(δ / (M : ℝ))) * C := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hQ.le _)
    _ = C * Q ^ (-(δ / (M : ℝ))) := mul_comm _ _

/-- If a point of gauge at most `C * ρ₀ * Q ^ g` had gauge at least `c * ρ₀ * x` with
`x ≥ Q ^ δ` and `g ≤ δ / 2`, then `Q ^ (δ / 2)` would be at most `C / c`. -/
private theorem rpow_half_le {c C ρ₀ Q δ x g : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hρ₀ : 0 < ρ₀)
    (hQ : 1 < Q) (hg : g ≤ δ / 2) (hx : Q ^ δ ≤ x) (h : c * (ρ₀ * x) ≤ C * ρ₀ * Q ^ g) :
    Q ^ (δ / 2) ≤ C / c := by
  have hQ0 : 0 < Q := by linarith
  have h4 : Q ^ g ≤ Q ^ (δ / 2) := Real.rpow_le_rpow_of_exponent_le hQ.le hg
  have h5 : Q ^ δ = Q ^ (δ / 2) * Q ^ (δ / 2) := by
    rw [← Real.rpow_add hQ0]
    congr 1
    ring
  have hq : 0 < Q ^ (δ / 2) := Real.rpow_pos_of_pos hQ0 _
  have h7 : c * (ρ₀ * Q ^ δ) ≤ C * ρ₀ * Q ^ (δ / 2) :=
    calc c * (ρ₀ * Q ^ δ) ≤ c * (ρ₀ * x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hρ₀.le) hc.le
      _ ≤ C * ρ₀ * Q ^ g := h
      _ ≤ C * ρ₀ * Q ^ (δ / 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [h5] at h7
  have hpos : 0 < ρ₀ * Q ^ (δ / 2) := mul_pos hρ₀ hq
  have h8 : c * Q ^ (δ / 2) * (ρ₀ * Q ^ (δ / 2)) ≤ C * (ρ₀ * Q ^ (δ / 2)) := by
    calc c * Q ^ (δ / 2) * (ρ₀ * Q ^ (δ / 2)) = c * (ρ₀ * (Q ^ (δ / 2) * Q ^ (δ / 2))) := by
          ring
      _ ≤ C * ρ₀ * Q ^ (δ / 2) := h7
      _ = C * (ρ₀ * Q ^ (δ / 2)) := by ring
  rw [le_div_iff₀ hc, mul_comm]
  exact le_of_mul_le_mul_right h8 hpos

/-- **The factors of Davenport's lemma for a gap before the last minimum.** For increasing
positive reals `ν 0 ≤ ⋯ ≤ ν (M - 1)` there are decreasing factors `ρ k` of product `1` such that
the `ρ k * ν k` are all equal to one number `ρ₀`, except the last one, which is `ρ₀` times the
ratio of the last two `ν k`. -/
private theorem exists_factors {M : ℕ} (ν : Fin M → ℝ) (hν : ∀ k, 0 < ν k) (hmono : Monotone ν)
    (j j' : Fin M) (hj : (j : ℕ) + 2 = M) (hj' : (j' : ℕ) + 1 = M) {b : ℝ}
    (hlog : ∀ k, |Real.log (ν k)| ≤ b) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ ρ : Fin M → ℝ, (∀ k, 0 < ρ k) ∧ Antitone ρ ∧
      Monotone (fun k => ρ k * ν k) ∧ (∀ k, k ≠ j' → ρ k * ν k = ρ₀) ∧
      ρ j' * ν j' = ρ₀ * (ν j' / ν j) ∧ ∏ k, ρ k = 1 ∧
      ρ₀ ^ M * ν j' = ν j * ∏ k, ν k ∧ ∀ k, |Real.log (ρ k)| ≤ 2 * b := by
  have hM0 : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have hlast : ∀ k : Fin M, k ≠ j' → k ≤ j := by
    intro k hk
    have h : (k : ℕ) ≠ j' := fun h => hk (Fin.ext h)
    rw [Fin.le_def]
    omega
  have hle_last : ∀ k : Fin M, k ≤ j' := by
    intro k
    rw [Fin.le_def]
    omega
  have hjj' : j ≤ j' := hle_last j
  -- the numbers `ν k`, the last one replaced by the one before it
  set ν' : Fin M → ℝ := fun k => min (ν k) (ν j) with hν'
  have hν'pos : ∀ k, 0 < ν' k := fun k => lt_min (hν k) (hν j)
  have hν'mono : Monotone ν' := hmono.min monotone_const
  have hν'eq : ∀ k, k ≠ j' → ν' k = ν k := fun k hk => min_eq_left (hmono (hlast k hk))
  have hν'j' : ν' j' = ν j := min_eq_right (hmono hjj')
  have hP'pos : 0 < ∏ k, ν' k := Finset.prod_pos fun k _ => hν'pos k
  set ρ₀ : ℝ := (∏ k, ν' k) ^ ((M : ℝ)⁻¹) with hρ₀
  have hρ₀pos : 0 < ρ₀ := Real.rpow_pos_of_pos hP'pos _
  have hρ₀M : ρ₀ ^ M = ∏ k, ν' k := Real.rpow_inv_natCast_pow hP'pos.le hM0.ne'
  have hρμ : ∀ k, k ≠ j' → ρ₀ / ν' k * ν k = ρ₀ := by
    intro k hk
    rw [hν'eq k hk, div_mul_cancel₀ _ (hν k).ne']
  have hρμj' : ρ₀ / ν' j' * ν j' = ρ₀ * (ν j' / ν j) := by
    rw [hν'j']
    ring
  have hratio : 1 ≤ ν j' / ν j := (one_le_div (hν j)).2 (hmono hjj')
  have hlogν' : ∀ k, |Real.log (ν' k)| ≤ b := by
    intro k
    rcases min_choice (ν k) (ν j) with h | h
    · simp only [hν']
      rw [h]
      exact hlog k
    · simp only [hν']
      rw [h]
      exact hlog j
  have hlogρ₀ : Real.log ρ₀ = (M : ℝ)⁻¹ * ∑ k, Real.log (ν' k) := by
    rw [hρ₀, Real.log_rpow hP'pos, Real.log_prod (fun k _ => (hν'pos k).ne')]
  have hlogρ₀' : |Real.log ρ₀| ≤ b := by
    rw [hlogρ₀, abs_mul, abs_of_pos (inv_pos.2 hMpos)]
    have h1 : |∑ k, Real.log (ν' k)| ≤ ∑ k, |Real.log (ν' k)| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k : Fin M, |Real.log (ν' k)| ≤ (M : ℝ) * b := by
      have h := Finset.sum_le_card_nsmul Finset.univ (fun k => |Real.log (ν' k)|) b
        (fun k _ => hlogν' k)
      rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [inv_mul_le_iff₀ hMpos]
    linarith
  refine ⟨ρ₀, hρ₀pos, fun k => ρ₀ / ν' k, fun k => div_pos hρ₀pos (hν'pos k),
    fun k k' hkk' => div_le_div_of_nonneg_left hρ₀pos.le (hν'pos k) (hν'mono hkk'), ?_, hρμ, hρμj',
    ?_, ?_, ?_⟩
  · intro k k' hkk'
    show ρ₀ / ν' k * ν k ≤ ρ₀ / ν' k' * ν k'
    by_cases hk' : k' = j'
    · rw [hk', hρμj']
      by_cases hk : k = j'
      · rw [hk, hρμj']
      · rw [hρμ k hk]
        exact le_mul_of_one_le_right hρ₀pos.le hratio
    · have hk : k ≠ j' := fun h => hk' (le_antisymm (hle_last k') (h ▸ hkk'))
      rw [hρμ k hk, hρμ k' hk']
  · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hρ₀M,
      div_self hP'pos.ne']
  · rw [hρ₀M, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j'), hν'j',
      ← Finset.mul_prod_erase _ ν (Finset.mem_univ j'),
      Finset.prod_congr rfl fun k hk => hν'eq k (Finset.ne_of_mem_erase hk)]
    ring
  · intro k
    rw [Real.log_div hρ₀pos.ne' (hν'pos k).ne']
    have h := abs_sub (Real.log ρ₀) (Real.log (ν' k))
    linarith [hlogν' k]

/-- **Rounding the exponents of the factors on a grid.** Positive reals `ρ k` of product `1`
whose logarithms are at most `b * log Q` are, up to the factor `Q ^ (1 / G)`, the powers of `Q`
with exponents `- n k / G` for integers `n k` bounded in terms of `b` and `G`, the sum of which
is at most the number of the `ρ k`. -/
private theorem exists_round {M : ℕ} {Q : ℝ} (hQ : 1 < Q) (ρ : Fin M → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hprod : ∏ k, ρ k = 1) {b : ℝ} (hb : ∀ k, |Real.log (ρ k)| ≤ b * Real.log Q) {G : ℕ}
    (hG : 0 < G) :
    ∃ n : Fin M → ℤ,
      (∀ k, n k ∈ Finset.Icc (-((⌈b * (G : ℝ)⌉₊ + 1 : ℕ) : ℤ)) ((⌈b * (G : ℝ)⌉₊ + 1 : ℕ) : ℤ)) ∧
      (∀ k, (ρ k)⁻¹ ≤ Q ^ ((n k : ℝ) / G)) ∧
      (∀ k, Q ^ ((n k : ℝ) / G) ≤ Q ^ (1 / (G : ℝ)) * (ρ k)⁻¹) ∧
      ∑ k, (n k : ℝ) / G ≤ (M : ℝ) / G := by
  have hQ0 : 0 < Q := by linarith
  have hℓ : 0 < Real.log Q := Real.log_pos hQ
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  set r : Fin M → ℝ := fun k => -Real.log (ρ k) / Real.log Q with hr
  have hQr : ∀ k, Q ^ r k = (ρ k)⁻¹ := by
    intro k
    rw [Real.rpow_def_of_pos hQ0]
    simp only [hr]
    rw [mul_div_cancel₀ _ hℓ.ne', Real.exp_neg, Real.exp_log (hρ k)]
  have hrsum : ∑ k, r k = 0 := by
    simp only [hr]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Real.log_prod (fun k _ => (hρ k).ne'), hprod,
      Real.log_one, neg_zero, zero_div]
  have hrabs : ∀ k, |r k| ≤ b := by
    intro k
    simp only [hr]
    rw [abs_div, abs_neg, abs_of_pos hℓ, div_le_iff₀ hℓ]
    exact hb k
  have hn1 : ∀ k, r k ≤ ((⌈(G : ℝ) * r k⌉ : ℤ) : ℝ) / G := fun k => by
    rw [le_div_iff₀ hGpos, mul_comm]
    exact Int.le_ceil _
  have hn2 : ∀ k, ((⌈(G : ℝ) * r k⌉ : ℤ) : ℝ) / G ≤ r k + 1 / G := fun k => by
    rw [div_le_iff₀ hGpos, add_mul, one_div, inv_mul_cancel₀ hGpos.ne', mul_comm (r k)]
    exact (Int.ceil_lt_add_one _).le
  refine ⟨fun k => ⌈(G : ℝ) * r k⌉, fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · have h1 : |(G : ℝ) * r k| ≤ b * G := by
      rw [abs_mul, abs_of_pos hGpos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hrabs k) hGpos.le
    have h2 : b * (G : ℝ) ≤ ((⌈b * (G : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (b * (G : ℝ))]
    rw [Finset.mem_Icc]
    constructor
    · have h3 : ((-((⌈b * (G : ℝ)⌉₊ + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (G : ℝ) * r k := by
        rw [Int.cast_neg, Int.cast_natCast]
        linarith [neg_abs_le ((G : ℝ) * r k)]
      exact Int.cast_le.1 (h3.trans (Int.le_ceil _))
    · refine Int.ceil_le.2 ?_
      rw [Int.cast_natCast]
      linarith [le_abs_self ((G : ℝ) * r k)]
  · rw [← hQr]
    exact Real.rpow_le_rpow_of_exponent_le hQ.le (hn1 k)
  · rw [← hQr, ← Real.rpow_add hQ0]
    exact Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith [hn2 k])
  · calc ∑ k, ((⌈(G : ℝ) * r k⌉ : ℤ) : ℝ) / G ≤ ∑ k, (r k + 1 / G) :=
          Finset.sum_le_sum fun k _ => hn2 k
      _ = (M : ℝ) / G := by
          rw [Finset.sum_add_distrib, hrsum, zero_add, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring

/-! ### A gap before the last minimum -/

/-- **A gap before the last minimum**, from the weak form of Minkowski's second theorem (`hN4`),
Davenport's lemma (`hN5`) and the theorem of the next-to-last minimum (`hNLM`) for the system
`L`. If the exponents have sum `0`, then for `Q` large the span of all but the last point of a
minimal chain of the box `Q ^ c` whose last two minima differ by the factor `Q ^ (-δ)` is one of
finitely many subspaces. -/
theorem exists_finset_flag_mem_of [DecidableEq ι] (L : Place K S → Matrix ι ι ℤ)
    (hL : ∀ v, (L v).det ≠ 0) (c : Place K S → ι → ℝ) (hc : ∑ v, ∑ i, c v i = 0) {δ : ℝ}
    (hδ : 0 < δ) (j j' : Fin (Fintype.card ι)) (hj : (j : ℕ) + 2 = Fintype.card ι)
    (hj' : (j' : ℕ) + 1 = Fintype.card ι)
    (hN4 : ∃ C₂ : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) → ∀ c : MinimalChain L A,
      (∏ k, c.mu k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i ≤ C₂)
    (hN5 : ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ C₃ : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) →
      ∀ (c : MinimalChain L A) (ρ : Fin (Fintype.card ι) → ℝ), (∀ k, 0 < ρ k) → Antitone ρ →
        Monotone (fun k => ρ k * c.mu k) →
        ∃ τ : Place K S → (Fin (Fintype.card ι) ≃ ι),
          (∀ (k : Fin (Fintype.card ι)) (x : ι → K) (t : ℝ),
            InBox L (fun v i => A v i / ρ ((τ v).symm i)) t x → x ∉ c.flag k →
            c₃ * (ρ k * c.mu k) ≤ t) ∧
          ∀ (c' : MinimalChain L (fun v i => A v i / ρ ((τ v).symm i)))
            (k : Fin (Fintype.card ι)),
            c₃ * (ρ k * c.mu k) ≤ c'.mu k ∧ c'.mu k ≤ C₃ * (ρ k * c.mu k))
    (hNLM : ∀ (c : Place K S → ι → ℝ) (δ : ℝ), 0 < δ → ∑ v, ∑ i, c v i ≤ δ / 4 →
      ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (ι → K)),
        ∀ Q : ℝ, Q₀ ≤ Q → ∀ (r : ℕ) (_ : r + 1 = Fintype.card ι) (y : Fin r → ι → K),
          LinearIndependent K y → (∀ a, InBox L (fun v i => Q ^ c v i) (Q ^ (-δ)) (y a)) →
          Submodule.span K (Set.range y) ∈ 𝒯) :
    ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (ι → K)),
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ A : Place K S → ι → ℝ, (∀ v i, A v i = Q ^ c v i) →
        ∀ ch : MinimalChain L A, ch.mu j ≤ Q ^ (-δ) * ch.mu j' → ch.flag j' ∈ 𝒯 := by
  classical
  have hM0 : 0 < Fintype.card ι := by omega
  have hMpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hM0
  have hspos : (0 : ℝ) < (Fintype.card (Place K S) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Place K S))
  obtain ⟨a, Q₁, ha, hQ₁, hlog⟩ := exists_abs_log_mu_le L hL c hc
  obtain ⟨C₂, hC₂⟩ := hN4
  obtain ⟨c₃, hc₃, C₃, hdav⟩ := hN5
  have hC₂'1 : 1 ≤ max C₂ 1 := le_max_right _ _
  have hC₃'1 : 1 ≤ max C₃ 1 := le_max_right _ _
  -- the exponent of the shrinking of the new boxes, and the mesh of the grid
  have hδ''0 : 0 < δ / (2 * (Fintype.card ι : ℝ)) := by positivity
  have hδ''2 : δ / (2 * (Fintype.card ι : ℝ)) + -(δ / (Fintype.card ι : ℝ)) =
      -(δ / (2 * (Fintype.card ι : ℝ))) := by
    field_simp
    ring
  obtain ⟨G, hG0, hG1, hG2⟩ : ∃ G : ℕ, 0 < G ∧ 2 / δ ≤ (G : ℝ) ∧
      8 * (Fintype.card (Place K S) : ℝ) * (Fintype.card ι : ℝ) ^ 2 / δ ≤ (G : ℝ) := by
    obtain ⟨G, hG⟩ := exists_nat_ge
      (max (2 / δ) (8 * (Fintype.card (Place K S) : ℝ) * (Fintype.card ι : ℝ) ^ 2 / δ))
    refine ⟨G + 1, Nat.succ_pos _, ?_, ?_⟩
    · push_cast
      linarith [le_max_left (2 / δ)
        (8 * (Fintype.card (Place K S) : ℝ) * (Fintype.card ι : ℝ) ^ 2 / δ)]
    · push_cast
      linarith [le_max_right (2 / δ)
        (8 * (Fintype.card (Place K S) : ℝ) * (Fintype.card ι : ℝ) ^ 2 / δ)]
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG0
  have hGδ : 1 / (G : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hGpos (by norm_num)]
    rw [div_le_iff₀ hδ] at hG1
    linarith
  -- the finitely many systems of exponents
  let cd : (Place K S → (Fin (Fintype.card ι) ≃ ι)) × (Fin (Fintype.card ι) → ℤ) →
      Place K S → ι → ℝ := fun d v i => c v i + (d.2 ((d.1 v).symm i) : ℝ) / (G : ℝ)
  have key : ∀ d, ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (ι → K)),
      ∑ v, ∑ i, cd d v i ≤ δ / (2 * (Fintype.card ι : ℝ)) / 4 → ∀ Q : ℝ, Q₀ ≤ Q →
        ∀ (r : ℕ) (_ : r + 1 = Fintype.card ι) (y : Fin r → ι → K), LinearIndependent K y →
          (∀ a, InBox L (fun v i => Q ^ cd d v i) (Q ^ (-(δ / (2 * (Fintype.card ι : ℝ))))) (y a)) →
          Submodule.span K (Set.range y) ∈ 𝒯 := by
    intro d
    by_cases h : ∑ v, ∑ i, cd d v i ≤ δ / (2 * (Fintype.card ι : ℝ)) / 4
    · obtain ⟨Q₀, 𝒯, h'⟩ := hNLM (cd d) _ hδ''0 h
      exact ⟨Q₀, 𝒯, fun _ => h'⟩
    · exact ⟨0, ∅, fun h' => absurd h' h⟩
  choose Q₀d 𝒯d hd using key
  set 𝒟 : Finset ((Place K S → (Fin (Fintype.card ι) ≃ ι)) × (Fin (Fintype.card ι) → ℤ)) :=
    Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc
      (-((⌈2 * a * (G : ℝ)⌉₊ + 1 : ℕ) : ℤ)) ((⌈2 * a * (G : ℝ)⌉₊ + 1 : ℕ) : ℤ)) with h𝒟
  refine ⟨max (max Q₁ (∑ d ∈ 𝒟, |Q₀d d|))
    (max ((max C₃ 1 * max C₂ 1) ^ (1 / (δ / (2 * (Fintype.card ι : ℝ)))))
      ((max C₃ 1 / c₃ + 1) ^ (1 / (δ / 2)))), 𝒟.biUnion 𝒯d, ?_⟩
  intro Q hQ A hA ch hgap
  obtain rfl : A = fun v i => Q ^ c v i := funext fun v => funext fun i => hA v i
  -- the size of `Q`
  have hQ₁' : Q₁ ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ)
  have hQ1 : 1 < Q := hQ₁.trans_le hQ₁'
  have hQ0 : 0 < Q := by linarith
  have hQd : ∀ d ∈ 𝒟, Q₀d d ≤ Q := fun d hd' =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun d => |Q₀d d|)
      (fun d _ => abs_nonneg _) hd').trans ((le_max_right _ _).trans ((le_max_left _ _).trans hQ)))
  have hQa : max C₃ 1 * max C₂ 1 ≤ Q ^ (δ / (2 * (Fintype.card ι : ℝ))) :=
    le_rpow_of_rpow_le (by positivity) hδ''0
      ((le_max_left _ _).trans ((le_max_right _ _).trans hQ))
  have hQb : max C₃ 1 / c₃ + 1 ≤ Q ^ (δ / 2) :=
    le_rpow_of_rpow_le (by positivity) (by positivity)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hA : ∀ v i, 0 < Q ^ c v i := fun v i => Real.rpow_pos_of_pos hQ0 _
  have hν : ∀ k, 0 < ch.mu k := fun k => ch.mu_pos hL hA k
  have hvol : ∏ v, ∏ i, Q ^ c v i = 1 := by
    simp_rw [← Real.rpow_sum_of_pos hQ0]
    rw [hc, Real.rpow_zero]
  have hjne : j ≠ j' := by
    intro h
    rw [h] at hj
    omega
  -- the factors of Davenport's lemma, and the new box
  obtain ⟨ρ₀, hρ₀pos, ρ, hρpos, hρanti, hρμmono, hρμ, hρμj', hρprod, hρ₀M, hρlog⟩ :=
    exists_factors ch.mu hν ch.mu_mono j j' hj hj' (hlog Q hQ₁' ch)
  obtain ⟨τ, hP1, hP2⟩ := hdav (fun v i => Q ^ c v i) hA ch ρ hρpos hρanti hρμmono
  -- rounding the exponents of the factors on the grid
  obtain ⟨n, hnN, hn1, hn2, hnsum⟩ := exists_round hQ1 ρ hρpos hρprod (b := 2 * a)
    (fun k => by rw [mul_assoc]; exact hρlog k) hG0
  have hd𝒟 : (τ, n) ∈ 𝒟 := by
    rw [h𝒟, Finset.mem_product]
    exact ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 hnN⟩
  have hcd : ∀ v i, Q ^ cd (τ, n) v i = Q ^ c v i * Q ^ ((n ((τ v).symm i) : ℝ) / G) :=
    fun v i => Real.rpow_add hQ0 _ _
  have hsumcd : ∑ v, ∑ i, cd (τ, n) v i ≤ δ / (2 * (Fintype.card ι : ℝ)) / 4 := by
    have h1 : ∀ v, ∑ i, cd (τ, n) v i = ∑ i, c v i + ∑ k, (n k : ℝ) / G := by
      intro v
      rw [← Equiv.sum_comp (τ v).symm (fun k => (n k : ℝ) / G), ← Finset.sum_add_distrib]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, hc, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hnsum hspos.le).trans (grid_bound hspos hMpos hδ hG2)
  have hbox_le : ∀ v i, Q ^ c v i / ρ ((τ v).symm i) ≤ Q ^ cd (τ, n) v i := by
    intro v i
    rw [hcd, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hn1 _) (hA v i).le
  have hbox_ge : ∀ v i,
      Q ^ cd (τ, n) v i ≤ Q ^ (1 / (G : ℝ)) * (Q ^ c v i / ρ ((τ v).symm i)) := by
    intro v i
    rw [hcd]
    calc Q ^ c v i * Q ^ ((n ((τ v).symm i) : ℝ) / G)
        ≤ Q ^ c v i * (Q ^ (1 / (G : ℝ)) * (ρ ((τ v).symm i))⁻¹) :=
          mul_le_mul_of_nonneg_left (hn2 _) (hA v i).le
      _ = Q ^ (1 / (G : ℝ)) * (Q ^ c v i / ρ ((τ v).symm i)) := by ring
  have hA2 : ∀ v i, 0 < Q ^ c v i / ρ ((τ v).symm i) := fun v i => div_pos (hA v i) (hρpos _)
  have hA3 : ∀ v i, 0 < Q ^ cd (τ, n) v i := fun v i => Real.rpow_pos_of_pos hQ0 _
  obtain ⟨c2⟩ := nonempty_minimalChain L hL _ hA2
  obtain ⟨c3⟩ := nonempty_minimalChain L hL _ hA3
  -- the minimum of index `j` of the box with rounded exponents is small
  have hc2j : c2.mu j ≤ max C₃ 1 * ρ₀ := by
    have h := (hP2 c2 j).2
    rw [hρμ j hjne] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ₀pos.le)
  have hc3j : c3.mu j ≤ max C₃ 1 * ρ₀ := by
    have hle : (j : ℕ) + 1 ≤ Fintype.card ι := by omega
    refine c3.mu_le_of_linearIndependent j (fun a => c2.pt (Fin.castLE hle a))
      (c2.linearIndependent.comp _ (Fin.castLE_injective hle)) fun a => ?_
    refine (c2.inBox (Fin.castLE hle a)).of_forall_mul_le fun v i => ?_
    have h1 : c2.mu (Fin.castLE hle a) ≤ c2.mu j :=
      c2.mu_mono (by rw [Fin.le_def]; simp only [Fin.val_castLE]; omega)
    exact mul_le_mul (h1.trans hc2j) (hbox_le v i) (hA2 v i).le (by positivity)
  have hPle : ∏ k, ch.mu k ≤ max C₂ 1 := by
    have h := hC₂ (fun v i => Q ^ c v i) hA ch
    rw [hvol, mul_one] at h
    by_contra hcon
    rw [not_le] at hcon
    have h1 : 1 < ∏ k, ch.mu k := hC₂'1.trans_lt hcon
    have h2 : ∏ k, ch.mu k ≤ (∏ k, ch.mu k) ^ Fintype.card (Place K S) :=
      le_self_pow₀ h1.le Fintype.card_pos.ne'
    linarith [le_max_left C₂ 1]
  have hρ₀le : ρ₀ ≤ max C₂ 1 * Q ^ (-(δ / (Fintype.card ι : ℝ))) := by
    refine le_of_pow_le hM0 hρ₀pos.le hC₂'1 hQ0 ?_
    have h1 : ρ₀ ^ Fintype.card ι * ch.mu j' ≤ Q ^ (-δ) * max C₂ 1 * ch.mu j' := by
      calc ρ₀ ^ Fintype.card ι * ch.mu j' = ch.mu j * ∏ k, ch.mu k := hρ₀M
        _ ≤ Q ^ (-δ) * ch.mu j' * max C₂ 1 :=
          mul_le_mul hgap hPle (Finset.prod_nonneg fun k _ => (hν k).le)
            (mul_nonneg (Real.rpow_nonneg hQ0.le _) (hν j').le)
        _ = Q ^ (-δ) * max C₂ 1 * ch.mu j' := by ring
    exact le_of_mul_le_mul_right h1 (hν j')
  have hsmall : max C₃ 1 * ρ₀ ≤ Q ^ (-(δ / (2 * (Fintype.card ι : ℝ)))) := by
    calc max C₃ 1 * ρ₀ ≤ max C₃ 1 * (max C₂ 1 * Q ^ (-(δ / (Fintype.card ι : ℝ)))) :=
          mul_le_mul_of_nonneg_left hρ₀le (by positivity)
      _ = (max C₃ 1 * max C₂ 1) * Q ^ (-(δ / (Fintype.card ι : ℝ))) := by ring
      _ ≤ Q ^ (δ / (2 * (Fintype.card ι : ℝ))) * Q ^ (-(δ / (Fintype.card ι : ℝ))) :=
          mul_le_mul_of_nonneg_right hQa (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ (-(δ / (2 * (Fintype.card ι : ℝ)))) := by rw [← Real.rpow_add hQ0, hδ''2]
  -- all but the last point of a minimal chain of the box with rounded exponents
  have hr1 : (j' : ℕ) ≤ Fintype.card ι := by omega
  have hyli : LinearIndependent K (fun a : Fin (j' : ℕ) => c3.pt (Fin.castLE hr1 a)) :=
    c3.linearIndependent.comp _ (Fin.castLE_injective hr1)
  have hyj : ∀ a : Fin (j' : ℕ), c3.mu (Fin.castLE hr1 a) ≤ max C₃ 1 * ρ₀ := fun a =>
    (c3.mu_mono (by rw [Fin.le_def]; simp only [Fin.val_castLE]; omega)).trans hc3j
  have hybox : ∀ a : Fin (j' : ℕ), InBox L (fun v i => Q ^ cd (τ, n) v i)
      (Q ^ (-(δ / (2 * (Fintype.card ι : ℝ))))) (c3.pt (Fin.castLE hr1 a)) := fun a =>
    (c3.inBox (Fin.castLE hr1 a)).of_forall_mul_le fun v i =>
      mul_le_mul_of_nonneg_right ((hyj a).trans hsmall) (hA3 v i).le
  have hyflag : ∀ a : Fin (j' : ℕ), c3.pt (Fin.castLE hr1 a) ∈ ch.flag j' := by
    intro a
    by_contra hcon
    have h1 : InBox L (fun v i => Q ^ c v i / ρ ((τ v).symm i))
        (max C₃ 1 * ρ₀ * Q ^ (1 / (G : ℝ))) (c3.pt (Fin.castLE hr1 a)) :=
      (c3.inBox (Fin.castLE hr1 a)).of_forall_mul_le fun v i => by
        calc c3.mu (Fin.castLE hr1 a) * Q ^ cd (τ, n) v i
            ≤ (max C₃ 1 * ρ₀) * (Q ^ (1 / (G : ℝ)) * (Q ^ c v i / ρ ((τ v).symm i))) :=
              mul_le_mul (hyj a) (hbox_ge v i) (hA3 v i).le (by positivity)
          _ = max C₃ 1 * ρ₀ * Q ^ (1 / (G : ℝ)) * (Q ^ c v i / ρ ((τ v).symm i)) := by ring
    have h2 := hP1 j' _ _ h1 hcon
    rw [hρμj'] at h2
    have h3 : Q ^ δ ≤ ch.mu j' / ch.mu j := by
      rw [le_div_iff₀ (hν j)]
      calc Q ^ δ * ch.mu j ≤ Q ^ δ * (Q ^ (-δ) * ch.mu j') :=
            mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg hQ0.le _)
        _ = ch.mu j' := by
            rw [← mul_assoc, ← Real.rpow_add hQ0, add_neg_cancel, Real.rpow_zero, one_mul]
    have h9 := rpow_half_le hc₃ (by positivity) hρ₀pos hQ1 hGδ h3 h2
    linarith
  have hspan : Submodule.span K (Set.range fun a : Fin (j' : ℕ) => c3.pt (Fin.castLE hr1 a)) =
      ch.flag j' := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact hyflag a
    · rw [finrank_span_eq_card hyli, Fintype.card_fin, ch.finrank_flag _ hr1]
  rw [← hspan]
  exact Finset.mem_biUnion.2
    ⟨(τ, n), hd𝒟, hd (τ, n) hsumcd Q (hQd _ hd𝒟) j' hj' _ hyli hybox⟩

/-! ### The gap theorem -/

/-- (GAP) **Gap theorem**, from Mahler's lemma for the system `L` (`hCP`) and, for its compound
of order `q`, the weak form of Minkowski's second theorem (`hN4`), Davenport's lemma (`hN5`) and
the theorem of the next-to-last minimum (`hNLM`). Let `p + q` be the number of coordinates. If
the exponents have sum `0`, then for `Q` large and every minimal chain of the box `Q ^ c` whose
minima of index `p - 1` and `p` differ by the factor `Q ^ (-δ)`, the span of the first `p` points
lies in one of finitely many proper subspaces. -/
theorem exists_finset_of_gap_of [LinearOrder ι] (L : Place K S → Matrix ι ι ℤ)
    (hL : ∀ v, (L v).det ≠ 0) (c : Place K S → ι → ℝ) (hc : ∑ v, ∑ i, c v i = 0) {δ : ℝ}
    (hδ : 0 < δ) {p q : ℕ} (hq : 0 < q) (hpq : p + q = Fintype.card ι)
    (k k' : Fin (Fintype.card ι)) (hk : (k : ℕ) + 1 = p) (hk' : (k' : ℕ) = p)
    (hCP : ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) →
      ∀ c : MinimalChain L A, c.mu k < κ * c.mu k' →
        ∀ (c' : MinimalChain (fun v => compound q (L v)) (compoundBox q A))
          (j j' : Fin (Fintype.card (Sub ι q))), (j : ℕ) + 2 = Fintype.card (Sub ι q) →
          (j' : ℕ) + 1 = Fintype.card (Sub ι q) →
          c'.mu j * c.mu k' ≤ C * (c'.mu j' * c.mu k) ∧
          ∀ y : Fin q → ι → K, y ⟨0, hq⟩ ∈ c.flag p → wedge q y ∈ c'.flag j')
    (hN4 : ∃ C₂ : ℝ, ∀ (A : Place K S → Sub ι q → ℝ), (∀ v σ, 0 < A v σ) →
      ∀ c : MinimalChain (fun v => compound q (L v)) A,
        (∏ k, c.mu k) ^ Fintype.card (Place K S) * ∏ v, ∏ σ, A v σ ≤ C₂)
    (hN5 : ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ C₃ : ℝ, ∀ (A : Place K S → Sub ι q → ℝ), (∀ v σ, 0 < A v σ) →
      ∀ (c : MinimalChain (fun v => compound q (L v)) A)
        (ρ : Fin (Fintype.card (Sub ι q)) → ℝ), (∀ k, 0 < ρ k) → Antitone ρ →
        Monotone (fun k => ρ k * c.mu k) →
        ∃ τ : Place K S → (Fin (Fintype.card (Sub ι q)) ≃ Sub ι q),
          (∀ (k : Fin (Fintype.card (Sub ι q))) (x : Sub ι q → K) (t : ℝ),
            InBox (fun v => compound q (L v)) (fun v σ => A v σ / ρ ((τ v).symm σ)) t x →
            x ∉ c.flag k → c₃ * (ρ k * c.mu k) ≤ t) ∧
          ∀ (c' : MinimalChain (fun v => compound q (L v))
              (fun v σ => A v σ / ρ ((τ v).symm σ))) (k : Fin (Fintype.card (Sub ι q))),
            c₃ * (ρ k * c.mu k) ≤ c'.mu k ∧ c'.mu k ≤ C₃ * (ρ k * c.mu k))
    (hNLM : ∀ (c : Place K S → Sub ι q → ℝ) (δ : ℝ), 0 < δ → ∑ v, ∑ σ, c v σ ≤ δ / 4 →
      ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (Sub ι q → K)),
        ∀ Q : ℝ, Q₀ ≤ Q → ∀ (r : ℕ) (_ : r + 1 = Fintype.card (Sub ι q))
          (y : Fin r → Sub ι q → K), LinearIndependent K y →
          (∀ a, InBox (fun v => compound q (L v)) (fun v σ => Q ^ c v σ) (Q ^ (-δ)) (y a)) →
          Submodule.span K (Set.range y) ∈ 𝒯) :
    ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (ι → K)), (∀ T ∈ 𝒯, T ≠ ⊤) ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ ch : MinimalChain L (fun v i => Q ^ c v i),
        ch.mu k ≤ Q ^ (-δ) * ch.mu k' → ∃ T ∈ 𝒯, ch.flag p ≤ T := by
  classical
  -- the indices of the last two minima of the compound
  have hR2 : 2 ≤ Fintype.card (Sub ι q) := two_le_card_sub (by omega) hq hpq
  obtain ⟨j, hj⟩ : ∃ j : Fin (Fintype.card (Sub ι q)), (j : ℕ) + 2 = Fintype.card (Sub ι q) :=
    ⟨⟨Fintype.card (Sub ι q) - 2, by omega⟩,
      by show Fintype.card (Sub ι q) - 2 + 2 = Fintype.card (Sub ι q); omega⟩
  obtain ⟨j', hj'⟩ : ∃ j : Fin (Fintype.card (Sub ι q)), (j : ℕ) + 1 = Fintype.card (Sub ι q) :=
    ⟨⟨Fintype.card (Sub ι q) - 1, by omega⟩,
      by show Fintype.card (Sub ι q) - 1 + 1 = Fintype.card (Sub ι q); omega⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hL' : ∀ v, (compound q (L v)).det ≠ 0 := fun v => det_compound_ne_zero (hL v) q
  obtain ⟨κ, hκ, C, hCP⟩ := hCP
  obtain ⟨Q₀, 𝒯, h𝒯⟩ := exists_finset_flag_mem_of (fun v => compound q (L v)) hL'
    (fun v σ => ∑ i ∈ σ.1, c v i) (sum_compound_exponents_eq_zero q c hc) (half_pos hδ) j j' hj hj'
    hN4 hN5 hNLM
  -- the proper subspace attached to a hyperplane of the compound space
  have hT : ∀ H : Submodule K (Sub ι q → K), ∃ T : Submodule K (ι → K), T ≠ ⊤ ∧
      (H ≠ ⊤ → ∀ y : ι → K, (∀ z : Fin q → ι → K, z ⟨0, hq⟩ = y → wedge q z ∈ H) → y ∈ T) := by
    intro H
    by_cases hH : H = ⊤
    · exact ⟨⊥, bot_ne_top, fun h => absurd hH h⟩
    · obtain ⟨T, hT, h⟩ := exists_submodule_ne_top_of_wedge hq H hH
      exact ⟨T, hT, fun _ => h⟩
  choose T hT1 hT2 using hT
  refine ⟨max (max Q₀ 2) (max ((κ⁻¹ + 1) ^ (1 / δ)) ((max C 1) ^ (1 / (δ / 2)))), 𝒯.image T,
    ?_, ?_⟩
  · intro T' hT'
    obtain ⟨H, -, rfl⟩ := Finset.mem_image.1 hT'
    exact hT1 H
  intro Q hQ ch hgap
  have hQ₀ : Q₀ ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ)
  have hQ2 : 2 ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans hQ)
  have hQ0 : 0 < Q := by linarith
  have hA : ∀ v i, 0 < Q ^ c v i := fun v i => Real.rpow_pos_of_pos hQ0 _
  have hμ : ∀ k, 0 < ch.mu k := fun k => ch.mu_pos hL hA k
  -- the gap is smaller than the constant of Mahler's lemma
  have hQκ : Q ^ (-δ) < κ := by
    have h1 : κ⁻¹ + 1 ≤ Q ^ δ :=
      le_rpow_of_rpow_le (by positivity) hδ ((le_max_left _ _).trans ((le_max_right _ _).trans hQ))
    rw [Real.rpow_neg hQ0.le]
    exact inv_lt_of_inv_lt₀ hκ (by linarith)
  have hgap' : ch.mu k < κ * ch.mu k' :=
    hgap.trans_lt (mul_lt_mul_of_pos_right hQκ (hμ k'))
  -- a minimal chain of the compound box
  have hA' : ∀ v σ, 0 < compoundBox q (fun v i => Q ^ c v i) v σ := fun v σ =>
    Finset.prod_pos fun i _ => hA v i
  obtain ⟨c'⟩ := nonempty_minimalChain (fun v => compound q (L v)) hL' _ hA'
  have hμ' : ∀ k, 0 < c'.mu k := fun k => c'.mu_pos hL' hA' k
  obtain ⟨h1, h2⟩ := hCP (fun v i => Q ^ c v i) hA ch hgap' c' j j' hj hj'
  -- its last two minima differ by the factor `Q ^ (-(δ / 2))`
  have hgapc : c'.mu j ≤ Q ^ (-(δ / 2)) * c'.mu j' := by
    have h3 : c'.mu j * ch.mu k' ≤ (max C 1 * Q ^ (-δ) * c'.mu j') * ch.mu k' := by
      calc c'.mu j * ch.mu k' ≤ C * (c'.mu j' * ch.mu k) := h1
        _ ≤ max C 1 * (c'.mu j' * (Q ^ (-δ) * ch.mu k')) :=
          mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left hgap (hμ' j').le)
            (mul_nonneg (hμ' j').le (hμ k).le) (by positivity)
        _ = (max C 1 * Q ^ (-δ) * c'.mu j') * ch.mu k' := by ring
    have h4 : c'.mu j ≤ max C 1 * Q ^ (-δ) * c'.mu j' := le_of_mul_le_mul_right h3 (hμ k')
    have h5 : max C 1 ≤ Q ^ (δ / 2) :=
      le_rpow_of_rpow_le (by positivity) (by positivity)
        ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
    have h6 : max C 1 * Q ^ (-δ) ≤ Q ^ (-(δ / 2)) := by
      calc max C 1 * Q ^ (-δ) ≤ Q ^ (δ / 2) * Q ^ (-δ) :=
            mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hQ0.le _)
        _ = Q ^ (-(δ / 2)) := by
            rw [← Real.rpow_add hQ0]
            congr 1
            ring
    exact h4.trans (mul_le_mul_of_nonneg_right h6 (hμ' j').le)
  -- the span of all but the last point is one of finitely many hyperplanes
  have hmem : c'.flag j' ∈ 𝒯 :=
    h𝒯 Q hQ₀ _ (fun v σ => congrFun (congrFun (compoundBox_rpow q hQ0 c) v) σ) c' hgapc
  have hne : c'.flag j' ≠ ⊤ := by
    intro h
    have h1 := c'.finrank_flag j' (by omega)
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    omega
  exact ⟨T (c'.flag j'), Finset.mem_image_of_mem T hmem, fun y hy =>
    hT2 _ hne y fun z hz => h2 z (by rw [hz]; exact hy)⟩

end SUnitEquation
