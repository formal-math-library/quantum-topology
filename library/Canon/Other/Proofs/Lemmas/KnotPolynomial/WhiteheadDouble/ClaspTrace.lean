import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Intertwining
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Fusion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.WeightTrace

/-!
# The weight traces of a clasp

Two strands coloured by a weight module turn back at a clasp. With forms on the module for the two
turns, the clasp is a map of the tensor square, and its traces on the weight spaces are single
traces on the module, of products of powers of the raising and lowering operators. So they depend
only on the module up to isomorphism and are additive.

## Main results

* `Canon.WhiteheadDouble.weightTrace_claspMatrix`
* `Canon.WhiteheadDouble.claspTrace_eq_of_isomorphic`, `Canon.WhiteheadDouble.claspTrace_sum`
* `Canon.WhiteheadDouble.sum_coeff_chebyshev_mul_claspTrace`
-/

noncomputable section

open Matrix Finset

namespace Canon.WhiteheadDouble

open QHolonomicity QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

variable (A) in
/-- Forms `c` and `d` for turns above and below that are inverse, pair opposite weights, and turn
the raising and the lowering operator into minus their antipodes. -/
structure IsTurnPair (M : WeightModule K ι) (c d : Matrix ι ι K) : Prop where
  wt_above : ∀ p q, c p q ≠ 0 → M.wt p + M.wt q = 0
  wt_below : ∀ p q, d p q ≠ 0 → M.wt p + M.wt q = 0
  mul_eq_one : c * d = 1
  below_swap : ∀ p q, d p q = d q p * (((-A ^ 2) ^ M.wt p : Kˣ) : K)
  raise_turn : c * M.raiseᵀ * d = -(M.weightPow A 2 * M.raise)
  lower_turn : c * M.lowerᵀ * d = -(M.lower * M.weightPow A (-2))

variable (A) in
/-- The clasp of two strands turning back, from the pair of bottom ends to the pair of top ends,
the left one first: a turn `c` between the strands at the bottom, two crossings of one kind, a
turn `d` at the top. -/
def claspMatrix (pos : Bool) (M : WeightModule K ι) (c d : Matrix ι ι K) :
    Matrix (ι × ι) (ι × ι) K :=
  of fun x y => ∑ p, ∑ q, ∑ p', ∑ q', c p q * d p' q' *
    (crossingMatrix A pos M (p', x.1) (p, y.1) * crossingMatrix A pos M (x.2, q') (y.2, q))

variable (A) in
/-- The trace of a clasp of two strands on the weight space `μ`, as a sum of traces on the module
over the powers of the raising operator below `L`. -/
def claspTrace (L : ℕ) (M : WeightModule K ι) (μ : ℤ) : K :=
  ∑ kl ∈ (range L ×ˢ range L).filter fun kl => 2 * ((kl.2 : ℤ) - kl.1) = μ,
    braidingCoeff A kl.1 * braidingCoeff A kl.2 *
      (M.raise ^ kl.1 * M.lower ^ kl.1 * (M.raise ^ kl.2 * M.lower ^ kl.2) *
        diagonal fun p => (((-A ^ 2) ^ M.wt p *
          A ^ (2 * M.wt p * (M.wt p - kl.1 - kl.2)) : Kˣ) : K)).trace

omit [DecidableEq ι] in
theorem sum_six_reorder (f : ι → ι → ι → ι → ι → ι → K) :
    ∑ a, ∑ b, ∑ p, ∑ q, ∑ p', ∑ q', f a b p q p' q' =
      ∑ p', ∑ p, ∑ a, ∑ q', ∑ q, ∑ b, f a b p q p' q' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2.2.1, x.2.2.1, x.1, x.2.2.2.2.2, x.2.2.2.1, x.2.1)
      invFun := fun y => (y.2.2.1, y.2.2.2.2.2, y.2.1, y.2.2.2.2.1, y.1, y.2.2.2.1) } _ _
    fun x => rfl

/-- The R-matrix as a sum over the powers of the raising operator. -/
theorem rMatrix_eq_sum {M : WeightModule K ι} {N : WeightModule K κ} {L : ℕ}
    (hL : M.raise ^ L = 0) (u : ι) (l : κ) (u' : ι) (l' : κ) :
    rMatrix A M N u l u' l' = ∑ k ∈ range L, braidingCoeff A k * (M.raise ^ k) u' u *
      (N.lower ^ k) l' l * ((A ^ (M.wt u * N.wt l) : Kˣ) : K) := by
  by_cases h : ∃ k ∈ range L, (M.raise ^ k) u' u ≠ 0
  · obtain ⟨k, hk, hne⟩ := h
    rw [rMatrix_eq_of_ne_zero A hne, sum_eq_single k (fun j _ hj => ?_) fun h => absurd hk h]
    by_contra hj'
    have h1 := M.wt_raise_pow j u' u fun h0 => hj' (by rw [h0, mul_zero, zero_mul, zero_mul])
    have h2 := M.wt_raise_pow k u' u hne
    omega
  · push Not at h
    rw [sum_eq_zero fun k hk => by rw [h k hk]; ring, rMatrix]
    set k := ((M.wt u' - M.wt u) / 2).toNat
    by_cases hk : k ∈ range L
    · rw [h k hk]; ring
    · rw [show M.raise ^ k = M.raise ^ L * M.raise ^ (k - L) by
        rw [← pow_add]; congr 1; simp only [mem_range, not_lt] at hk; omega, hL]
      simp

theorem IsTurnPair.turn_mul {M : WeightModule K ι} {c d : Matrix ι ι K}
    (h : IsTurnPair A M c d) (X Y : Matrix ι ι K) :
    c * (X * Y)ᵀ * d = c * Yᵀ * d * (c * Xᵀ * d) := by
  rw [transpose_mul]
  calc c * (Yᵀ * Xᵀ) * d = c * Yᵀ * (d * c) * Xᵀ * d := by
        rw [mul_eq_one_comm.1 h.mul_eq_one, Matrix.mul_one, Matrix.mul_assoc c Yᵀ]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem IsTurnPair.turn_pow {M : WeightModule K ι} {c d : Matrix ι ι K}
    (h : IsTurnPair A M c d) (X : Matrix ι ι K) :
    ∀ k : ℕ, c * (X ^ k)ᵀ * d = (c * Xᵀ * d) ^ k
  | 0 => by simp [h.mul_eq_one]
  | k + 1 => by rw [pow_succ, h.turn_mul, h.turn_pow X k, ← pow_succ']

omit [DecidableEq κ] [Fintype κ] in
/-- The turn of `F ^ l * E ^ l` is `E ^ l * F ^ l`. -/
theorem IsTurnPair.turn_lower_raise {M : WeightModule K ι} {c d : Matrix ι ι K}
    (h : IsTurnPair A M c d) (l : ℕ) :
    c * (M.lower ^ l * M.raise ^ l)ᵀ * d = M.raise ^ l * M.lower ^ l := by
  rw [h.turn_mul, h.turn_pow, h.turn_pow, h.raise_turn, h.lower_turn]
  induction l with
  | zero => simp
  | succ l ih =>
    calc (-(M.weightPow A 2 * M.raise)) ^ (l + 1) * (-(M.lower * M.weightPow A (-2))) ^ (l + 1)
        = -(M.weightPow A 2 * M.raise) *
            ((-(M.weightPow A 2 * M.raise)) ^ l * (-(M.lower * M.weightPow A (-2))) ^ l) *
              -(M.lower * M.weightPow A (-2)) := by
          rw [pow_succ', pow_succ]; simp only [Matrix.mul_assoc]
      _ = M.weightPow A 2 * (M.raise * (M.raise ^ l * M.lower ^ l) * M.lower) *
            M.weightPow A (-2) := by
          rw [ih, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          simp only [Matrix.mul_assoc]
      _ = M.raise ^ (l + 1) * M.lower ^ (l + 1) := by
        rw [show M.raise * (M.raise ^ l * M.lower ^ l) * M.lower =
          M.raise ^ (l + 1) * M.lower ^ (l + 1) by
            rw [pow_succ' M.raise, pow_succ M.lower]; simp only [Matrix.mul_assoc]]
        refine Matrix.ext fun i j => ?_
        rw [weightPow, weightPow, mul_diagonal, diagonal_mul]
        by_cases h0 : (M.raise ^ (l + 1) * M.lower ^ (l + 1)) i j = 0
        · simp [h0]
        obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply (M :=
            M.raise ^ (l + 1))
          (N := M.lower ^ (l + 1)) ▸ h0)
        have h1 := M.wt_raise_pow _ _ _ (left_ne_zero_of_mul hx)
        have h2 := M.wt_lower_pow _ _ _ (right_ne_zero_of_mul hx)
        rw [show M.wt j = M.wt i by omega, mul_right_comm, ← Units.val_mul, ← zpow_add,
          ← add_mul]
        simp

/-- The weight traces of a clasp are single traces on the module. -/
theorem weightTrace_claspMatrix {M : WeightModule K ι} {c d : Matrix ι ι K}
    (h : IsTurnPair A M c d) {L : ℕ} (hL : M.raise ^ L = 0) (μ : ℤ) :
    weightTrace (M.tensor A M) (claspMatrix A true M c d) μ = claspTrace A L M μ := by
  set R := fun (k : ℕ) (u l u' l' : ι) => braidingCoeff A k * (M.raise ^ k) u' u *
    (M.lower ^ k) l' l * ((A ^ (M.wt u * M.wt l) : Kˣ) : K) with hR
  set T := fun (k l : ℕ) (a b p q p' q' : ι) =>
    c p q * d p' q' * (R k a p p' a * R l q b b q') with hT
  have hsupp : ∀ k l a b p q p' q', T k l a b p q p' q' ≠ 0 →
      M.wt a + M.wt b = 2 * ((l : ℤ) - k) := by
    intro k l a b p q p' q' hne
    simp only [hT, hR] at hne
    have hc := h.wt_above p q (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hne)
    have h3 := M.wt_lower_pow _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul h1))
    have h4 := M.wt_raise_pow _ _ _
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h2)))
    omega
  have hfix : ∀ k l, ∑ a, ∑ b, ∑ p, ∑ q, ∑ p', ∑ q', T k l a b p q p' q' =
      braidingCoeff A k * braidingCoeff A l *
        (M.raise ^ k * M.lower ^ k * (M.raise ^ l * M.lower ^ l) *
          diagonal fun p => (((-A ^ 2) ^ M.wt p *
            A ^ (2 * M.wt p * (M.wt p - k - l)) : Kˣ) : K)).trace := by
    intro k l
    have hpow : ∀ a b p q p' q', T k l a b p q p' q' = braidingCoeff A k * braidingCoeff A l *
        ((M.raise ^ k) p' a * (M.lower ^ k) a p *
          (c p q * ((M.lower ^ l) q' b * (M.raise ^ l) b q) * d q' p') *
            (((-A ^ 2) ^ M.wt p' * A ^ (2 * M.wt p' * (M.wt p' - k - l)) : Kˣ) : K)) := by
      intro a b p q p' q'
      simp only [hT, hR]
      rw [h.below_swap p' q', Units.val_mul]
      by_cases h0 : (M.raise ^ k) p' a * (M.lower ^ k) a p * c p q * (M.raise ^ l) b q = 0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        rcases mul_eq_zero.1 h0 with h0 | h0
        rcases mul_eq_zero.1 h0 with h0 | h0
        all_goals rw [h0]; ring
      obtain ⟨⟨⟨ha, ha'⟩, hc⟩, hb⟩ :=
        And.imp_left (And.imp_left mul_ne_zero_iff.1) <|
          And.imp_left mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h0)
      have h1 := M.wt_raise_pow _ _ _ ha
      have h2 := M.wt_lower_pow _ _ _ ha'
      have h3 := h.wt_above p q hc
      have h4 := M.wt_raise_pow _ _ _ hb
      have hp : M.wt p = M.wt p' := by omega
      rw [show A ^ (2 * M.wt p' * (M.wt p' - k - l)) =
          A ^ (M.wt a * M.wt p) * A ^ (M.wt q * M.wt b) by
        rw [← zpow_add, show M.wt a = M.wt p' - 2 * k by omega, show M.wt q = -M.wt p' by omega,
          show M.wt b = -M.wt p' + 2 * l by omega, hp]
        congr 1; ring, Units.val_mul]
      ring
    simp only [hpow, ← Finset.mul_sum]
    congr 1
    rw [Matrix.trace]
    simp only [diag_apply, mul_diagonal]
    rw [show (∑ a, ∑ b, ∑ p, ∑ q, ∑ p', ∑ q', (M.raise ^ k) p' a * (M.lower ^ k) a p *
          (c p q * ((M.lower ^ l) q' b * (M.raise ^ l) b q) * d q' p') *
            (((-A ^ 2) ^ M.wt p' * A ^ (2 * M.wt p' * (M.wt p' - k - l)) : Kˣ) : K)) =
        ∑ p', ∑ p, (∑ a, (M.raise ^ k) p' a * (M.lower ^ k) a p) *
          (∑ q', (∑ q, c p q * ∑ b, (M.lower ^ l) q' b * (M.raise ^ l) b q) * d q' p') *
            (((-A ^ 2) ^ M.wt p' * A ^ (2 * M.wt p' * (M.wt p' - k - l)) : Kˣ) : K) from ?_]
    · refine sum_congr rfl fun p' _ => ?_
      rw [Matrix.mul_apply, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [← h.turn_lower_raise l]
      simp only [Matrix.mul_apply, transpose_apply]
    · rw [sum_six_reorder]
      refine sum_congr rfl fun p' _ => sum_congr rfl fun p _ => ?_
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun q' _ => ?_
      rw [sum_mul, mul_sum, sum_mul]
      refine sum_congr rfl fun q _ => ?_
      rw [mul_sum, sum_mul, mul_sum, sum_mul]
  rw [weightTrace, claspTrace]
  calc ∑ x with (M.tensor A M).wt x = μ, claspMatrix A true M c d x x
      = ∑ x : ι × ι with M.wt x.1 + M.wt x.2 = μ,
          ∑ kl ∈ range L ×ˢ range L, ∑ p, ∑ q, ∑ p', ∑ q', T kl.1 kl.2 x.1 x.2 p q p' q' := by
        refine sum_congr rfl fun x _ => ?_
        rw [claspMatrix, Matrix.of_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun p _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun q _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun p' _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun q' _ => ?_
        simp only [crossingMatrix, braiding, if_true, Matrix.of_apply, rMatrix_eq_sum hL]
        rw [sum_mul_sum, ← sum_product', mul_sum]
    _ = ∑ kl ∈ range L ×ˢ range L, if 2 * ((kl.2 : ℤ) - kl.1) = μ then
          ∑ a, ∑ b, ∑ p, ∑ q, ∑ p', ∑ q', T kl.1 kl.2 a b p q p' q' else 0 := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun kl _ => ?_
        rw [sum_filter, ← Fintype.sum_prod_type (f := fun x : ι × ι =>
          ∑ p, ∑ q, ∑ p', ∑ q', T kl.1 kl.2 x.1 x.2 p q p' q')]
        have hz : ∀ x : ι × ι, M.wt x.1 + M.wt x.2 ≠ 2 * ((kl.2 : ℤ) - kl.1) →
            ∑ p, ∑ q, ∑ p', ∑ q', T kl.1 kl.2 x.1 x.2 p q p' q' = 0 := fun x hx =>
          sum_eq_zero fun p _ => sum_eq_zero fun q _ => sum_eq_zero fun p' _ =>
            sum_eq_zero fun q' _ => by_contra fun h0 => hx (hsupp _ _ _ _ _ _ _ _ h0)
        split_ifs with hμ
        · refine sum_congr rfl fun x _ => ?_
          split_ifs with hx
          · rfl
          · exact (hz x (hμ ▸ hx)).symm
        · refine sum_eq_zero fun x _ => ?_
          split_ifs with hx
          · exact hz x (hx ▸ Ne.symm hμ)
          · rfl
    _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun kl _ => ?_
        rw [hfix]

/-- The clasp trace depends on the module up to isomorphism only. -/
theorem claspTrace_eq_of_isomorphic (A : Kˣ) (L : ℕ) {M : WeightModule K ι} {N : WeightModule K κ}
    (h : Isomorphic N M) (μ : ℤ) : claspTrace A L M μ = claspTrace A L N μ := by
  obtain ⟨g, f, ⟨hw, hr, hl⟩, hgf, hfg⟩ := h
  refine sum_congr rfl fun kl _ => congrArg₂ (· * ·) rfl ?_
  set φ : ℤ → K := fun w => (((-A ^ 2) ^ w * A ^ (2 * w * (w - kl.1 - kl.2)) : Kˣ) : K)
  set PN := N.raise ^ kl.1 * N.lower ^ kl.1 * (N.raise ^ kl.2 * N.lower ^ kl.2) *
    diagonal fun p => φ (N.wt p)
  set PM := M.raise ^ kl.1 * M.lower ^ kl.1 * (M.raise ^ kl.2 * M.lower ^ kl.2) *
    diagonal fun p => φ (M.wt p)
  have hd : g * diagonal (fun p => φ (N.wt p)) = diagonal (fun p => φ (M.wt p)) * g := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : g i j = 0
    · simp [hij]
    · rw [hw i j hij, mul_comm]
  have hmul : ∀ {X X' : Matrix κ κ K} {Y Y' : Matrix ι ι K}, g * X = Y * g → g * X' = Y' * g →
      g * (X * X') = Y * Y' * g := fun {X X' Y Y'} e e' => by
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, e', ← Matrix.mul_assoc]
  have he : g * PN = PM * g :=
    hmul (hmul (hmul (pow_comm_of_mul_eq hr _) (pow_comm_of_mul_eq hl _))
      (hmul (pow_comm_of_mul_eq hr _) (pow_comm_of_mul_eq hl _))) hd
  calc PM.trace = (PM * (g * f)).trace := by rw [hgf, Matrix.mul_one]
    _ = (PM * g * f).trace := by rw [← Matrix.mul_assoc PM g f]
    _ = (g * PN * f).trace := by rw [he]
    _ = (f * g * PN).trace := by rw [Matrix.trace_mul_cycle]
    _ = PN.trace := by rw [hfg, Matrix.one_mul]

/-- The clasp trace is additive. -/
theorem claspTrace_sum (A : Kˣ) (L : ℕ) {S : Type*} [Fintype S] [DecidableEq S] {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] (M : ∀ s, WeightModule K (ι s)) (μ : ℤ) :
    claspTrace A L (WeightModule.sum M) μ = ∑ s, claspTrace A L (M s) μ := by
  simp only [claspTrace]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun kl _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [WeightModule.sum, blockDiagonal'_pow', ← blockDiagonal'_mul, Matrix.trace,
    diag_apply, mul_diagonal, Fintype.sum_sigma, blockDiagonal'_apply_eq]

open Polynomial in
/-- A function of the dimension whose sums over the summands of the tensor powers of the
fundamental module are known is their Chebyshev combination. -/
theorem sum_coeff_chebyshev_mul (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {f g : ℕ → K}
    (h0 : f 0 = 0)
    (hg : ∀ (m : ℕ) {S : Type} [Fintype S] [DecidableEq S] (d : S → ℕ),
      Isomorphic (WeightModule.sum fun s => irreducible A (d s)) (tensorPower A m) →
        g m = ∑ s, f (d s))
    (n : ℕ) : (Chebyshev.S ℤ (n : ℤ)).sum (fun j c => (c : K) * g j) = f (n + 1) := by
  let Φ : ℤ[X] →+ K :=
    { toFun := fun P => P.sum fun j c => (c : K) * g j
      map_zero' := Polynomial.sum_zero_index _
      map_add' := fun P Q =>
        Polynomial.sum_add_index P Q _ (fun j => by simp) fun j c c' => by push_cast; ring }
  suffices key : ∀ d : ℕ, Φ (Chebyshev.S ℤ ((d : ℤ) - 1)) = f d by
    have := key (n + 1)
    rwa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
  intro d
  induction d using Nat.strong_induction_on with | _ d ih => ?_
  rcases d with _ | m
  · simp [h0, Φ]
  obtain ⟨S, _, _, dim, hiso, ⟨s₀, hs₀, hlt⟩, hX⟩ := exists_isomorphic_tensorPower (A := A) hA m
  have hX' := congrArg Φ hX
  rw [map_sum, ← monomial_one_right_eq_X_pow] at hX'
  simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.sum_monomial_index, Int.cast_zero,
    zero_mul, Int.cast_one, one_mul] at hX'
  rw [hg m dim hiso, ← add_sum_erase _ _ (mem_univ s₀), ← add_sum_erase _ _ (mem_univ s₀)] at hX'
  rw [← hs₀]
  refine (add_right_cancel (hX'.trans ?_)).symm
  refine congrArg (_ + ·) (sum_congr rfl fun s hs => ?_)
  exact ih (dim s) (Nat.lt_succ_of_le (hlt s (ne_of_mem_erase hs)))

/-- On irreducible modules the clasp trace is the Chebyshev combination of those on the tensor
powers of the fundamental module. -/
theorem sum_coeff_chebyshev_mul_claspTrace (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (L n : ℕ)
    (μ : ℤ) :
    (Polynomial.Chebyshev.S ℤ (n : ℤ)).sum
        (fun j c => (c : K) * claspTrace A L (tensorPower A j) μ) =
      claspTrace A L (irreducible A (n + 1)) μ :=
  sum_coeff_chebyshev_mul hA (f := fun d => claspTrace A L (irreducible A d) μ)
    (by simp [claspTrace, Matrix.trace])
    (fun m S _ _ d h => by
      rw [claspTrace_eq_of_isomorphic A L h μ, claspTrace_sum]) n

end Canon.WhiteheadDouble
