import Canon.Lemmas.WRT.LarsenWang.Colours
import Canon.Lemmas.WRT.LarsenWang.Density
import Canon.Lemmas.WRT.LarsenWang.Pure
import Canon.Lemmas.WRT.LarsenWang.TorusEmbedding
import Canon.Lemmas.WRT.LarsenWang.Transfer
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Density from twists about curves crossing once

Let `r = 2m + 1 ≥ 7` be prime and let twists, with scalar commutant, act on the colours of their
curve operators by the multiples of a primitive root to the exponents `(2k+1)²`. If the curves
are connected by pairs crossing once whose blocks have a length two and reach the top colour, and
these twists lie in a closed multiplicative star-stable set of unitary matrices with the scalars,
this set is the unitary group.

## Main results

* `WRT.LarsenWang.exists_seeds_of_torusPair`: the two seeds of such a pair
* `WRT.LarsenWang.forall_unitary_mem_of_torusPairs`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix JonesRep Polynomial
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A twist with a pure seed that it moves and on whose projections it is a scalar. -/
def HasSeed (W : Submodule ℂ (Matrix n n ℂ)) (t A B E : Matrix n n ℂ) : Prop :=
  IsSeed W A B E ∧ (∃ u ∈ W, u ≠ 0 ∧ A * u * (1 - A - B) = u) ∧ IsScalarOn t A B ∧
    t * E ≠ E * t

/-- Conjugation by a unitary element that preserves `W` moves a seed of a twist to a seed of the
conjugate twist. -/
lemma HasSeed.conj {W : Submodule ℂ (Matrix n n ℂ)} {t t' A B E u : Matrix n n ℂ}
    (h : HasSeed W t A B E) (hu : star u * u = 1) (htu : t' * u = u * t)
    (hW : ∀ X ∈ W, u * X * star u ∈ W) :
    HasSeed W t' (u * A * star u) (u * B * star u) (u * E * star u) := by
  obtain ⟨hS, ⟨v, hv, hv0, hve⟩, ⟨a, b, ha, ha', hb, hb'⟩, hne⟩ := h
  have hmul : ∀ X Y, u * X * star u * (u * Y * star u) = u * (X * Y) * star u := fun X Y => by
    simp only [mul_assoc]
    rw [← mul_assoc (star u) u, hu, one_mul]
  have hstar : ∀ X, star (u * X * star u) = u * star X * star u := fun X => by
    simp only [star_mul, star_star, mul_assoc]
  have hu' : u * star u = 1 := mul_eq_one_comm.1 hu
  have hleft : ∀ X, t' * (u * X * star u) = u * (t * X) * star u := fun X => by
    simp only [← mul_assoc, htu]
  have hright : ∀ X, u * X * star u * t' = u * (X * t) * star u := fun X => by
    have h' : star u * t' = t * star u := by
      rw [← mul_one (star u * t'), ← hu', ← mul_assoc, mul_assoc (star u) t', htu, ← mul_assoc,
        hu, one_mul]
    rw [mul_assoc, h', ← mul_assoc, mul_assoc u X t]
  have hinj : ∀ X Y, u * X * star u = u * Y * star u → X = Y := fun X Y e => by
    have e' := congrArg (fun Z => star u * Z * u) e
    simp only [← mul_assoc, hu, one_mul] at e'
    simpa only [mul_assoc, hu, mul_one] using e'
  refine ⟨⟨?_, ?_, ?_, ?_, hW _ hS.mem, ?_⟩, ⟨_, hW v hv, fun e => hv0 ?_, ?_⟩,
    ⟨a, b, ?_, ?_, ?_, ?_⟩, fun e => hne (hinj _ _ ?_)⟩
  · rw [hstar, hmul, hS.mul_star]
  · rw [hstar, hmul, hS.adj_mul]
  · rw [hmul, hS.idem]
  · rw [hmul, hS.orth, mul_zero, zero_mul]
  · rw [← sub_mul, ← mul_sub]
    exact hW _ hS.diff_mem
  · exact hinj v 0 (by rw [e, mul_zero, zero_mul])
  · rw [show 1 - u * A * star u - u * B * star u = u * (1 - A - B) * star u by
      rw [mul_sub, mul_sub, sub_mul, sub_mul, mul_one, hu'], hmul, hmul, hve]
  · rw [hleft, ha, mul_smul_comm, smul_mul_assoc]
  · rw [hright, ha', mul_smul_comm, smul_mul_assoc]
  · rw [hleft, hb, mul_smul_comm, smul_mul_assoc]
  · rw [hright, hb', mul_smul_comm, smul_mul_assoc]
  · rw [← hleft, ← hright, e]

/-- The matrix of a polynomial in an operator. -/
lemma toEuclideanLin_aeval (x : Matrix n n ℂ) (P : ℂ[X]) :
    Matrix.toEuclideanLin (aeval x P) = aeval (Matrix.toEuclideanLin x) P :=
  (aeval_algHom_apply (Matrix.toLpLinAlgEquiv 2).toAlgHom x P).symm

variable {A : ℂˣ} {m : ℕ} {ζ c : ℂ} {Q : ℂ[X]}

/-- A polynomial in a curve operator vanishes with its values at the colours. -/
lemma aeval_eq_zero_of_forall_colour {x : Matrix n n ℂ}
    (hx : IsCurveOperator A m (Matrix.toEuclideanLin x)) {P : ℂ[X]}
    (hP : ∀ k < m, P.eval (colourValue A k) = 0) : aeval x P = 0 :=
  Matrix.toEuclideanLin.injective (by
    rw [toEuclideanLin_aeval, hx.aeval_eq_zero P hP, map_zero])

/-- The curve operator is a polynomial in its twist. -/
lemma exists_aeval_eq {r : ℕ} [Fact r.Prime] (hr : r = 2 * m + 1) (hζ : IsPrimitiveRoot ζ r)
    (hc : c ≠ 0) (hQ : ∀ k < m, Q.eval (colourValue A k) = c * ζ ^ (2 * k + 1) ^ 2) :
    ∃ R : ℂ[X], ∀ x : Matrix n n ℂ, IsCurveOperator A m (Matrix.toEuclideanLin x) →
      aeval (aeval x Q) R = x := by
  have hinj : Set.InjOn (fun k => c * ζ ^ (2 * k + 1) ^ 2) (Finset.range m : Finset ℕ) := by
    intro i hi j hj e
    have e' := (pow_eq_pow_iff_natCast hζ (by omega) _ _).1 (mul_left_cancel₀ hc e)
    push_cast at e'
    exact congrArg Fin.val (exponent_injective (r := r) (L := m) (by omega)
      (i := ⟨i, Finset.mem_range.1 hi⟩) (j := ⟨j, Finset.mem_range.1 hj⟩) e')
  refine ⟨Lagrange.interpolate (Finset.range m) (fun k => c * ζ ^ (2 * k + 1) ^ 2)
    fun k => colourValue A k, fun x hx => ?_⟩
  rw [← aeval_comp, ← sub_eq_zero]
  nth_rewrite 2 [← aeval_X (R := ℂ) x]
  rw [← map_sub]
  refine aeval_eq_zero_of_forall_colour hx fun k hk => ?_
  rw [eval_sub, eval_comp, hQ k hk, eval_X, sub_eq_zero]
  exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.2 hk)

/-- **The seeds of two curves crossing once**, one for each of their twists, the first twist
moving the second seed. -/
theorem exists_seeds_of_torusPair {H : Set (Matrix n n ℂ)} (hcl : IsClosed H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hu : ∀ u ∈ H, star u * u = 1)
    (hstar : ∀ u ∈ H, star u ∈ H) {r : ℕ} [Fact r.Prime] (hr : r = 2 * m + 1) (h7 : 7 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hζ : IsPrimitiveRoot ζ r) (hc : c ≠ 0)
    (hQ : ∀ k < m, Q.eval (colourValue A k) = c * ζ ^ (2 * k + 1) ^ 2)
    {T : Set (Matrix n n ℂ)} (hW : IsTwisted r T (Submodule.span ℂ (lieSet H)))
    {x y : Matrix n n ℂ} (hx : aeval x Q ∈ H) (hy : aeval y Q ∈ H) (hxT : aeval x Q ∈ T)
    (hyT : aeval y Q ∈ T)
    (h : IsTorusPair A m (Matrix.toEuclideanLin x) (Matrix.toEuclideanLin y))
    (hbr : aeval x Q * aeval y Q * aeval x Q = aeval y Q * aeval x Q * aeval y Q)
    (h2 : ∃ v, v ≠ 0 ∧ Matrix.toEuclideanLin x v = colourValue A (1 : ℕ) • v ∧
      colourProj A m (Matrix.toEuclideanLin x) 2 (Matrix.toEuclideanLin y v) = 0)
    (htop : ∃ v, v ≠ 0 ∧ Matrix.toEuclideanLin x v = colourValue A (m - 1 : ℕ) • v) :
    ∃ P P' : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ,
      HasSeed (Submodule.span ℂ (lieSet H)) (aeval x Q) P.1 P.2.1 P.2.2 ∧
        HasSeed (Submodule.span ℂ (lieSet H)) (aeval y Q) P'.1 P'.2.1 P'.2.2 ∧
          aeval x Q * P'.2.2 ≠ P'.2.2 * aeval x Q := by
  classical
  obtain ⟨ι, _, L, J, Φ, hΦ, hΦx, hΦy, hJ1, hJ, e₀, he₀⟩ :=
    exists_blockEmbedding hA (by omega) h h2 htop
  -- the twists in the blocks
  set tw : ℕ → ℂ := fun k => Q.eval (colourValue A k) with htw
  set τ := colourDiag L tw with hτdef
  set τ' := aeval J Q with hτ'def
  have hΦτ : Φ τ = aeval x Q := by
    rw [← hΦx]
    show Φ.toAlgHom τ = aeval (Φ.toAlgHom _) Q
    rw [aeval_algHom_apply, aeval_algHom_apply, hτdef]
    congr 2
    funext k
    rw [aeval_fn_apply]
    simp [htw, coe_aeval_eq_eval]
  have hΦτ' : Φ τ' = aeval y Q := by
    rw [← hΦy]
    exact (aeval_algHom_apply Φ.toAlgHom J Q).symm
  obtain ⟨R, hR⟩ := exists_aeval_eq (n := n) hr hζ hc hQ
  have hJR : aeval τ' R = J := hΦ (by
    rw [hΦy, show Φ (aeval τ' R) = aeval (Φ.toAlgHom τ') R from
      (aeval_algHom_apply Φ.toAlgHom τ' R).symm]
    show aeval (Φ τ') R = y
    rw [hΦτ', hR y h.right])
  set a := c * ζ with ha
  set b := c * ζ ^ 9 with hb
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hb0 : b ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hζ0)
  have hω : IsPrimitiveRoot (a / b) r := by
    rw [show a / b = (ζ ^ 8)⁻¹ by rw [ha, hb]; field_simp]
    refine (hζ.pow_of_coprime 8 ?_).inv
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact Nat.Coprime.pow_left 3 ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega))
  have hab : a ≠ b := fun e => hω.ne_one (by omega) (by rw [e, div_self hb0])
  have hω2 : (a / b) ^ 2 ≠ 1 := hω.pow_ne_one_of_pos_of_lt two_ne_zero (by omega)
  have hsum : a + b ≠ 0 := fun e => hω2 (by
    rw [eq_neg_of_add_eq_zero_left e, neg_div, div_self hb0]; norm_num)
  have hτ1 : τ.1 = diagonal ![a, b] := by
    rw [hτdef, colourDiag_fst]
    congr 1
    funext i
    fin_cases i
    · simpa [htw, ha] using hQ 0 (by omega)
    · simpa [htw, hb] using hQ 1 (by omega)
  have hz : ∀ e (i : Fin (L e)), tw i = c * ζ ^ (2 * (i : ℕ) + 1) ^ 2 := fun e i =>
    hQ i (lt_of_lt_of_le i.2 (hJ e).2.1)
  have hτH : Φ τ ∈ H := hΦτ ▸ hx
  have hτ'H : Φ τ' ∈ H := hΦτ' ▸ hy
  have hunit : ∀ {X}, Φ X ∈ H → star X * X = 1 := fun {X} hX => hΦ (by
    rw [map_mul, map_star, map_one]; exact hu _ hX)
  have hbr' : τ * τ' * τ = τ' * τ * τ' := hΦ (by
    simp only [map_mul, hΦτ, hΦτ']; exact hbr)
  have hbr1 : τ.1 * τ'.1 * τ.1 = τ'.1 * τ.1 * τ'.1 := congrArg Prod.fst hbr'
  have hu1 : star τ.1 * τ.1 = 1 := congrArg Prod.fst (hunit hτH)
  have hu1' : star τ'.1 * τ'.1 = 1 := congrArg Prod.fst (hunit hτ'H)
  have htr : τ.1.trace = a + b := by rw [hτ1, trace_diagonal, Fin.sum_univ_two]; simp
  have hdet : τ.1.det = a * b := by rw [hτ1, det_diagonal, Fin.prod_univ_two]; simp
  have hJfst : aeval τ'.1 R = J.1 := by
    conv_rhs => rw [← hJR]
    exact aeval_algHom_apply (AlgHom.fst ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) τ' R
  have hne : τ.1 * τ'.1 ≠ τ'.1 * τ.1 := fun e => by
    rw [hτ1] at e hbr1
    have e01 := congrFun (congrFun e 0) 1
    have e10 := congrFun (congrFun e 1) 0
    simp [diagonal_mul, mul_diagonal] at e01 e10
    have h01 : τ'.1 0 1 = 0 := by
      by_contra h0
      exact hab (mul_right_cancel₀ h0 (by linear_combination e01))
    have h10 : τ'.1 1 0 = 0 := by
      by_contra h0
      exact hab (mul_right_cancel₀ h0 (by linear_combination -e10))
    have hcomm : τ'.1 * J.1 = J.1 * τ'.1 := by
      rw [← hJfst]
      exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
        (Polynomial.aeval_mem_adjoin_singleton ℂ τ'.1) (Commute.refl τ'.1)).eq
    have hd : τ'.1 0 0 = τ'.1 1 1 := by
      have h := congrFun (congrFun hcomm 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01] at h
      exact mul_right_cancel₀ hJ1 (by linear_combination h)
    have h0 : τ'.1 0 0 ≠ 0 := fun h0 => by
      have h := congrFun (congrFun hu1' 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h10] at h
    have e00 := congrFun (congrFun hbr1 0) 0
    have e11 := congrFun (congrFun hbr1 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hd, h01, h10] at e00 e11
    have ha' : a = τ'.1 0 0 := mul_left_cancel₀
      (mul_ne_zero h0 (mul_ne_zero hc hζ0)) (by rw [ha] at e00 ⊢; linear_combination e00)
    have hb' : b = τ'.1 0 0 := mul_left_cancel₀
      (mul_ne_zero h0 hb0) (by linear_combination e11)
    exact hab (ha'.trans hb'.symm)
  have hkill : ∀ e, ∀ M : Matrix (Fin (L e)) (Fin (L e)) ℂ, M.trace = 0 →
      M * τ'.2 e = τ'.2 e * M → (∀ i j, M i j ≠ 0 →
        tw (i : ℕ) / tw (j : ℕ) = 1 ∨ tw (i : ℕ) / tw (j : ℕ) = a / b ∨
          tw (i : ℕ) / tw (j : ℕ) = b / a) → M = 0 := fun e M hM hMc hs => by
    obtain ⟨hL2, hLm, hJ0, hJne⟩ := hJ e
    refine kill_of_jacobi (r := r) hL2 (by omega) h7 hζ hc ha hb (hz e) hJ0 hJne (fun N hN => ?_)
      hM hMc hs
    have hJsnd : aeval (τ'.2 e) R = J.2 e := by
      conv_rhs => rw [← hJR]
      exact aeval_algHom_apply ((Pi.evalAlgHom ℂ (fun e => Matrix (Fin (L e)) (Fin (L e)) ℂ) e).comp
        (AlgHom.snd ℂ (Matrix (Fin 2) (Fin 2) ℂ)
          (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ))) τ' R
    rw [← hJsnd]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
      (Polynomial.aeval_mem_adjoin_singleton ℂ (τ'.2 e)) hN).eq
  have hS := isSeed_span_lieSet hcl hmul hstar hu hΦ hτH hτ'H hne hτ1 hsum
    (z := fun e (i : Fin (L e)) => tw i) (fun e => by rw [hτdef, colourDiag_snd]) hω2
    (fun μ ν hμ hν k hk => pow_ne_pow_of_braid h7 hu1 hu1' hne hbr1 htr hdet hω hμ hν hk) hkill
  -- diagonal matrices on the units of the first factor
  have hl : ∀ (f : ℕ → ℂ) (i j : Fin 2),
      colourDiag L f * (Matrix.single i j 1, 0) = f i • (Matrix.single i j 1, 0) := fun f i j => by
    refine Prod.ext ?_ (by simp)
    rw [Prod.fst_mul, colourDiag_fst, Prod.smul_fst]
    ext p q
    by_cases hp : i = p
    · subst hp
      simp [diagonal_mul, Matrix.single]
    · simp [diagonal_mul, Matrix.single, hp]
  have hr' : ∀ (f : ℕ → ℂ) (i j : Fin 2),
      (Matrix.single i j 1, 0) * colourDiag L f = f j • (Matrix.single i j 1, 0) := fun f i j => by
    refine Prod.ext ?_ (by simp)
    rw [Prod.fst_mul, colourDiag_fst, Prod.smul_fst]
    ext p q
    by_cases hq : j = q
    · subst hq
      simp [mul_diagonal, Matrix.single, mul_comm]
    · simp [mul_diagonal, Matrix.single, hq]
  have htw0 : tw 0 = a := by simpa [htw, ha] using hQ 0 (by omega)
  have htw1 : tw 1 = b := by simpa [htw, hb] using hQ 1 (by omega)
  have hsc : IsScalarOn (aeval x Q) (Φ (Matrix.single 0 0 1, 0)) (Φ (Matrix.single 1 1 1, 0)) := by
    refine ⟨a, b, ?_, ?_, ?_, ?_⟩ <;>
      simp only [← hΦτ, ← map_mul, hτdef, hl, hr', map_smul, Fin.val_zero, Fin.val_one, htw0, htw1]
  have hmove : aeval x Q * Φ (Matrix.single 0 1 1, 0) ≠
      Φ (Matrix.single 0 1 1, 0) * aeval x Q := by
    rw [← hΦτ, ← map_mul, ← map_mul, hτdef, hl, hr']
    intro e
    have e' := congrFun (congrFun (congrArg Prod.fst (hΦ e)) 0) 1
    simp [htw0, htw1] at e'
    exact hab e'
  -- the unpaired colour
  obtain ⟨l, hl2, hlm, hl10⟩ := exists_unpaired hr h7
  let D : Fin m → Matrix n n ℂ := fun k => Φ (colourDiag L (Pi.single (k : ℕ) 1))
  have hcongr : ∀ f g : ℕ → ℂ, (∀ k < m, f k = g k) → colourDiag L f = colourDiag L g := by
    intro f g hfg
    refine Prod.ext ?_ (funext fun e => ?_)
    · rw [colourDiag_fst, colourDiag_fst]
      exact congrArg diagonal (funext fun i => hfg i (by omega))
    · rw [colourDiag_snd, colourDiag_snd]
      exact congrArg diagonal (funext fun i => hfg i (lt_of_lt_of_le i.2 (hJ e).2.1))
  have hlin : ∀ g : Fin m → ℂ, (∑ k, g k • D k) =
      Φ (colourDiag L fun i => if hi : i < m then g ⟨i, hi⟩ else 0) := fun g => by
    simp only [D, ← map_smul, ← map_sum]
    refine congrArg Φ (hcongr _ _ fun i hi => ?_)
    rw [dif_pos hi, Finset.sum_apply, Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hk => by
      rw [Pi.smul_apply, Pi.single_eq_of_ne (fun e => hk (Fin.ext e.symm)), smul_zero]) (by simp)]
    simp
  have hpure : ∃ u ∈ Submodule.span ℂ (lieSet H), u ≠ 0 ∧ Φ (Matrix.single 0 0 1, 0) * u *
      (1 - Φ (Matrix.single 0 0 1, 0) - Φ (Matrix.single 1 1 1, 0)) = u := by
    obtain ⟨a', b', h1, h2', h3, h4⟩ := hsc
    have hPA : ∀ (i : Fin 2), D ⟨l, hlm⟩ * Φ (Matrix.single i i 1, 0) = 0 := fun i => by
      simp only [D, ← map_mul, hl, Pi.single_eq_of_ne (show (i : ℕ) ≠ l by omega), zero_smul,
        map_zero]
    refine hS.exists_pure hW ?_ hxT (a := a) (b := b) ?_ ?_ ?_ ?_
      (lam := fun k : Fin m => tw k) (P := D) ?_ ?_ ?_ ?_ (l := ⟨l, hlm⟩) ?_ (hPA 0) (hPA 1)
      fun k _ e => ?_
    · intro e
      have e' := congrFun (congrFun (congrArg Prod.fst (hΦ (e.trans (map_zero Φ).symm))) 0) 0
      simp at e'
    all_goals try simp only [← hΦτ, ← map_mul, hτdef, hl, hr', map_smul, Fin.val_zero,
      Fin.val_one, htw0, htw1]
    · intro k
      simp only [D, ← map_star, Prod.star_def, colourDiag]
      refine congrArg Φ (Prod.ext ?_ (funext fun e => ?_))
      · show star (diagonal _) = diagonal _
        rw [star_eq_conjTranspose, diagonal_conjTranspose]
        congr 1
        funext i
        simp [Pi.single_apply, apply_ite]
      · show star (diagonal _) = diagonal _
        rw [star_eq_conjTranspose, diagonal_conjTranspose]
        congr 1
        funext i
        simp [Pi.single_apply, apply_ite]
    · intro j k
      simp only [D, ← map_mul]
      split_ifs with hjk
      · subst hjk
        rw [← Pi.single_mul, one_mul]
      · rw [show (Pi.single (j : ℕ) 1 * Pi.single (k : ℕ) 1 : ℕ → ℂ) = 0 from funext fun i => by
          by_cases hi : i = j
          · subst hi
            simp [Fin.val_ne_of_ne hjk]
          · simp [hi], map_zero, map_zero]
    · have h1 := hlin 1
      simp only [Pi.one_apply, one_smul] at h1
      rw [h1, hcongr _ 1 fun i hi => by rw [dif_pos hi]; rfl, map_one, map_one]
    · rw [hlin]
      exact congrArg Φ (hcongr _ _ fun i hi => by rw [dif_pos hi])
    · intro e
      have e' := congrFun (congrFun (congrFun (congrArg Prod.snd
        (hΦ (e.trans (map_zero Φ).symm))) e₀) ⟨l, he₀ ▸ hlm⟩) ⟨l, he₀ ▸ hlm⟩
      simp [colourDiag_snd] at e'
    · -- the colour has no partner
      rw [show tw l = c * ζ ^ (2 * l + 1) ^ 2 from hQ l hlm,
        show tw (k : ℕ) = c * ζ ^ (2 * (k : ℕ) + 1) ^ 2 from hQ k k.2, ha, hb,
        mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc,
        div_eq_div_iff (pow_ne_zero _ hζ0) (pow_ne_zero _ hζ0), ← pow_succ', ← pow_add,
        pow_eq_pow_iff_natCast hζ (by omega)] at e
      refine hl10 k k.2 ?_
      push_cast at e
      linear_combination -e
  refine ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨hS, hpure, hsc, hmove⟩, HasSeed.conj (u := aeval x Q * aeval y Q)
    ⟨hS, hpure, hsc, hmove⟩ (hu _ (hmul _ hx _ hy)) ?_ (fun X hX => ?_), ?_⟩
  · rw [← mul_assoc, ← hbr]
  · have h := hW.conj _ hxT _ (hW.conj _ hyT X hX)
    rwa [star_mul, show aeval x Q * aeval y Q * X * (star (aeval y Q) * star (aeval x Q)) =
      aeval x Q * (aeval y Q * X * star (aeval y Q)) * star (aeval x Q) by simp only [mul_assoc]]
  · -- a matrix with two eigenvalues commutes with no nilpotent unit
    show aeval x Q * (aeval x Q * aeval y Q * Φ (Matrix.single 0 1 1, 0) *
      star (aeval x Q * aeval y Q)) ≠ _
    simp only [← hΦτ, ← hΦτ', ← map_mul, ← map_star]
    intro e
    have e1 := congrArg Prod.fst (hΦ e)
    simp only [Prod.fst_mul, Prod.fst_star] at e1
    set u := τ.1 * τ'.1
    have huu : star u * u = 1 := by
      rw [star_mul, ← mul_assoc, mul_assoc (star τ'.1), hu1, mul_one, hu1']
    set M := star u * τ.1 * u with hMdef
    have hM : M * Matrix.single 0 1 1 = Matrix.single 0 1 1 * M := by
      have e2 := congrArg (fun Z => star u * Z * u) e1
      simp only [mul_assoc, huu, mul_one] at e2
      simp only [← mul_assoc, huu, one_mul] at e2
      simpa only [hMdef, mul_assoc] using e2
    have hM' : M.trace = a + b ∧ M.det = a * b := by
      constructor
      · rw [hMdef, trace_mul_cycle, mul_eq_one_comm.1 huu, one_mul, htr]
      · have hd := congrArg Matrix.det huu
        rw [det_mul, det_one] at hd
        rw [hMdef, det_mul, det_mul, mul_right_comm, hd, one_mul, hdet]
    have h10 := congrFun (congrFun hM 0) 0
    have h00 := congrFun (congrFun hM 0) 1
    simp [Matrix.mul_apply, Matrix.single] at h10 h00
    obtain ⟨hMt, hMd⟩ := hM'
    rw [trace_fin_two] at hMt
    rw [det_fin_two, ← h10] at hMd
    refine hab (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_ : a - b = 0))
    linear_combination (M 0 0 + M 1 1 + a + b) * hMt.symm + 4 * hMd -
      (M 0 0 - M 1 1) * h00.symm

/-- Points over a connected graph are linked when points over one vertex are and each edge has
linked points over its ends. -/
lemma eqvGen_of_connected {κ ι : Type*} {adj : ι → ι → Prop}
    (hconn : ∀ i j, Relation.EqvGen adj i j)
    {f : κ → ι} (hf : Function.Surjective f) {R : κ → κ → Prop}
    (hsame : ∀ s s', f s = f s' → R s s')
    (hadj : ∀ i j, adj i j → ∃ s s', f s = i ∧ f s' = j ∧ R s s') (s s' : κ) :
    Relation.EqvGen R s s' := by
  suffices h : ∀ i j, Relation.EqvGen adj i j → ∀ s s', f s = i → f s' = j →
      Relation.EqvGen R s s' from h _ _ (hconn (f s) (f s')) s s' rfl rfl
  intro i j h
  induction h with
  | rel i j h =>
    intro s s' hs hs'
    obtain ⟨u, u', hu, hu', hR⟩ := hadj i j h
    exact .trans _ _ _ (.rel _ _ (hsame _ _ (hs.trans hu.symm)))
      (.trans _ _ _ (.rel _ _ hR) (.rel _ _ (hsame _ _ (hu'.trans hs'.symm))))
  | refl i => exact fun s s' hs hs' => .rel _ _ (hsame _ _ (hs.trans hs'.symm))
  | symm i j _ ih => exact fun s s' hs hs' => .symm _ _ (ih s' s hs' hs)
  | trans i j k _ _ ih ih' =>
    intro s s' hs hs'
    obtain ⟨u, hu⟩ := hf j
    exact .trans _ _ _ (ih s u hs hu) (ih' u s' hu hs')

/-- **Density from pairs of curves crossing once.** At a prime `r = 2m + 1 ≥ 7`, a closed
multiplicative star-stable set of unitary matrices with the scalars that contains twists with
scalar commutant, about curves connected by pairs crossing once, is the unitary group. -/
theorem forall_unitary_mem_of_torusPairs {H : Set (Matrix n n ℂ)} (hcl : IsClosed H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hu : ∀ u ∈ H, star u * u = 1)
    (hstar : ∀ u ∈ H, star u ∈ H)
    (hsc : ∀ c : ℂ, ‖c‖ = 1 → c • (1 : Matrix n n ℂ) ∈ H)
    (hp : (2 * m + 1).Prime) (h7 : 7 ≤ 2 * m + 1)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hζ : IsPrimitiveRoot ζ (2 * m + 1))
    (hc : c ≠ 0) (hQ : ∀ k < m, Q.eval (colourValue A k) = c * ζ ^ (2 * k + 1) ^ 2)
    {ι : Type*} [Nontrivial ι] {x : ι → Matrix n n ℂ} (hx : ∀ i, aeval (x i) Q ∈ H)
    (hirr : ∀ M, (∀ i, M * aeval (x i) Q = aeval (x i) Q * M) → ∃ s : ℂ, M = s • 1)
    {adj : ι → ι → Prop} (hconn : ∀ i j, Relation.EqvGen adj i j)
    (hpair : ∀ i j, adj i j →
      IsTorusPair A m (Matrix.toEuclideanLin (x i)) (Matrix.toEuclideanLin (x j)))
    (hbraid : ∀ i j, adj i j →
      aeval (x i) Q * aeval (x j) Q * aeval (x i) Q = aeval (x j) Q * aeval (x i) Q * aeval (x j) Q)
    (htwo : ∀ i j, adj i j → ∃ v, v ≠ 0 ∧
      Matrix.toEuclideanLin (x i) v = colourValue A (1 : ℕ) • v ∧
      colourProj A m (Matrix.toEuclideanLin (x i)) 2 (Matrix.toEuclideanLin (x j) v) = 0)
    (htop : ∀ i j, adj i j → ∃ v, v ≠ 0 ∧
      Matrix.toEuclideanLin (x i) v = colourValue A (m - 1 : ℕ) • v)
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : U ∈ H := by
  have := Fact.mk hp
  let T := Set.range fun i => aeval (x i) Q
  have hinc : ∀ i, ∃ e : {p : ι × ι // adj p.1 p.2}, i = e.1.1 ∨ i = e.1.2 := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    have key : ∀ a b, Relation.EqvGen adj a b → a = b ∨
        ((∃ e : {p : ι × ι // adj p.1 p.2}, a = e.1.1 ∨ a = e.1.2) ∧
          ∃ e : {p : ι × ι // adj p.1 p.2}, b = e.1.1 ∨ b = e.1.2) := fun a b h => by
      induction h with
      | rel a b h => exact Or.inr ⟨⟨⟨(a, b), h⟩, Or.inl rfl⟩, ⟨⟨(a, b), h⟩, Or.inr rfl⟩⟩
      | refl a => exact Or.inl rfl
      | symm a b _ h => exact h.imp Eq.symm And.symm
      | trans a b c _ _ h h' =>
        rcases h with rfl | h
        · exact h'
        · rcases h' with rfl | h'
          · exact Or.inr h
          · exact Or.inr ⟨h.1, h'.2⟩
    exact ((key i j (hconn i j)).resolve_left hj.symm).1
  have hcurve : ∀ i, IsCurveOperator A m (Matrix.toEuclideanLin (x i)) := fun i => by
    obtain ⟨e, rfl | rfl⟩ := hinc i
    exacts [(hpair _ _ e.2).left, (hpair _ _ e.2).right]
  have hT : T ⊆ H := Set.range_subset_iff.2 hx
  have hirr' : ∀ M, (∀ t ∈ T, M * t = t * M) → ∃ s : ℂ, M = s • 1 := fun M hM =>
    hirr M fun i => hM _ ⟨i, rfl⟩
  have hord : ∀ t ∈ T, ∃ s : ℂ, s ≠ 0 ∧ t ^ (2 * m + 1) = s • 1 := by
    rintro _ ⟨i, rfl⟩
    refine ⟨c ^ (2 * m + 1), pow_ne_zero _ hc, ?_⟩
    rw [← sub_eq_zero, ← map_pow, ← Algebra.algebraMap_eq_smul_one, ← aeval_C, ← map_sub]
    refine aeval_eq_zero_of_forall_colour (hcurve i) fun k hk => ?_
    rw [eval_sub, eval_pow, eval_C, hQ k hk, mul_pow, ← pow_mul, mul_comm ((2 * k + 1) ^ 2),
      pow_mul, hζ.pow_eq_one, one_pow, mul_one, sub_self]
  have hpoly : ∀ t ∈ T, ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree < 2 * m + 1 ∧ aeval t p = 0 := by
    rintro _ ⟨i, rfl⟩
    refine ⟨∏ k ∈ Finset.range m, (Polynomial.X - C (c * ζ ^ (2 * k + 1) ^ 2)),
      (monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _).ne_zero, ?_, ?_⟩
    · rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    · rw [← aeval_comp]
      refine aeval_eq_zero_of_forall_colour (hcurve i) fun k hk => ?_
      rw [eval_comp, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 hk) (by simp [hQ k hk])
  have hW := isTwisted_span_lieSet hcl hmul hu hstar hp hT hirr' hord hpoly
  choose P P' hP hP' hPP' using fun e : {p : ι × ι // adj p.1 p.2} =>
    exists_seeds_of_torusPair hcl hmul hu hstar rfl h7 hA hζ hc hQ hW (hx e.1.1) (hx e.1.2)
      ⟨_, rfl⟩ ⟨_, rfl⟩ (hpair _ _ e.2) (hbraid _ _ e.2) (htwo _ _ e.2) (htop _ _ e.2)
  -- a seed for each end of each pair
  let κ := {p : ι × ι // adj p.1 p.2} × Bool
  let end' : κ → ι := fun s => if s.2 then s.1.1.2 else s.1.1.1
  let S : κ → Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ := fun s => if s.2 then P' s.1 else P s.1
  have hS : ∀ s, HasSeed (Submodule.span ℂ (lieSet H)) (aeval (x (end' s)) Q)
      (S s).1 (S s).2.1 (S s).2.2 := by
    rintro ⟨e, _ | _⟩
    exacts [hP e, hP' e]
  have hend : ∀ i, ∃ s : κ, end' s = i := fun i => by
    obtain ⟨e, h | h⟩ := hinc i
    exacts [⟨(e, false), h.symm⟩, ⟨(e, true), h.symm⟩]
  obtain ⟨i₀, -⟩ := exists_pair_ne ι
  have : Nonempty κ := ⟨(hend i₀).choose⟩
  have hlink : ∀ s s' : κ, end' s = end' s' → ∃ t ∈ T,
      IsScalarOn t (S s).1 (S s).2.1 ∧ t * (S s').2.2 ≠ (S s').2.2 * t := fun s s' h =>
    ⟨_, ⟨end' s, rfl⟩, (hS s).2.2.1, by
      show aeval (x (end' s)) Q * _ ≠ _
      rw [h]
      exact (hS s').2.2.2⟩
  refine forall_unitary_mem_of_seeds hcl hmul hu hstar hsc hp hT hirr' hord hpoly
    (fun s => (hS s).1) (fun s => (hS s).2.1) (eqvGen_of_connected hconn hend
      (fun s s' h => Or.inr (Or.inr (hlink s s' h))) fun i j h =>
        ⟨(⟨(i, j), h⟩, false), (⟨(i, j), h⟩, true), rfl, rfl, Or.inr (Or.inr
          ⟨_, ⟨i, rfl⟩, (hP ⟨(i, j), h⟩).2.2.1, hPP' ⟨(i, j), h⟩⟩)⟩) ?_ hU
  · rintro _ ⟨i, rfl⟩
    obtain ⟨s, rfl⟩ := hend i
    exact ⟨s, (hS s).2.2.1⟩

end WRT.LarsenWang

end
