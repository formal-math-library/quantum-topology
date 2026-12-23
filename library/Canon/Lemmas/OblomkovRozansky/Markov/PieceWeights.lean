/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InverseRelation
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingPieces
import Canon.Lemmas.OblomkovRozansky.Markov.SectionPiece
import Canon.Lemmas.OblomkovRozansky.Markov.UnitBase

/-!
# The weights of the pieces of a level of a first crossing

The character of a product of a line of the monomials of a first crossing and a piece of what
stands beside it.  For a negative crossing the line of degree zero and the piece with the first
coordinate give the character of the class of the fibres, for a positive one the line of top
degree and the piece without it that of the constant; all others lie strictly between the two at
the first entry of the torus.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.pieceTorus`: the character.

## Main results

* `OblomkovRozansky.Markov.pieceTorus_negative`, `OblomkovRozansky.Markov.pieceTorus_positive`.
* `OblomkovRozansky.Markov.pieceTorus_negative_entryTorus`,
  `OblomkovRozansky.Markov.pieceTorus_positive_entryTorus`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- A twist depends on the parity only modulo `2`. -/
theorem twistCharacter_congr (χ : ScaledTorus n ℓ →* ℂˣ) {e e' : ℕ} (h : e % 2 = e' % 2) :
    twistCharacter χ e = twistCharacter χ e' :=
  MonoidHom.ext fun x => congrArg (χ x.1 * ·) (by
    rw [← map_pow, ← map_pow, Int.units_pow_eq_pow_mod_two, h, ← Int.units_pow_eq_pow_mod_two])

namespace Markov

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {m v : ℕ}

variable (m) in
/-- The torus of the closure in that of the configurations. -/
def closureTorus : ScaledTorus (m + 2) 1 →* StrongGroup (GL (Fin (m + 2)) ℂ) (m + 2) 2 :=
  (closureStrong (m + 2)).comp (MonoidHom.inr Unit (ScaledTorus (m + 2) 1))

theorem closureTorus_apply (s : ScaledTorus (m + 2) 1) :
    closureTorus m s = closureStrong (m + 2) ((1 : Unit), s) :=
  rfl

variable (m) in
/-- The character of the piece without the first coordinate. -/
def headTwist : ScaledTorus (m + 2) 1 →* ℂˣ :=
  (sectionTwist (m + 1)).comp (torusIncl Unit (m + 2) 1)

variable (m) in
/-- The character of the first coordinate. -/
def cornerTwist : ScaledTorus (m + 2) 1 →* ℂˣ :=
  (cornerCharacter (m + 1)).comp (torusIncl Unit (m + 2) 1)

/-- The character of a monomial of a crossing and a piece. -/
def pieceTorus (i : Fin (m + 1 + 1 - 1)) (χ₀ : StrongGroup (GL (Fin (m + 2)) ℂ) (m + 2) 2 →* ℂˣ)
    (A : Finset (Root (m + 2) 2)) (κ : ScaledTorus (m + 2) 1 →* ℂˣ) :
    ScaledTorus (m + 2) 1 →* ℂˣ :=
  (χ₀ * ∏ q ∈ A, crossingRowCharacter i q).comp (closureTorus m) * κ

theorem pieceTorus_apply (i : Fin (m + 1 + 1 - 1))
    (χ₀ : StrongGroup (GL (Fin (m + 2)) ℂ) (m + 2) 2 →* ℂˣ) (A : Finset (Root (m + 2) 2))
    (κ : ScaledTorus (m + 2) 1 →* ℂˣ) (s : ScaledTorus (m + 2) 1) :
    pieceTorus i χ₀ A κ s = χ₀ (closureStrong (m + 2) ((1 : Unit), s)) *
      (∏ q ∈ A, crossingRowWeight i q (closureStrong (m + 2) ((1 : Unit), s))) * κ s := by
  simp only [pieceTorus, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.finsetProd_apply,
    closureTorus_apply, ← coe_crossingRowCharacter]

theorem cornerTwist_apply (s : ScaledTorus (m + 2) 1) :
    cornerTwist m s = (s.2.1 * s.1 0 0)⁻¹ :=
  cornerCharacter_strongIncl (n := m + 1) ((1 : Unit), s)

theorem bottomRatio_eq_prod (x : StrongGroup (GL (Fin (m + 2)) ℂ) (m + 2) 2) :
    bottomRatio (m + 1) x =
      ∏ j : Fin (m + 1), x.2.1 1 j.succ * (x.2.1 1 0)⁻¹ * (x.2.2.1⁻¹ ^ 2 * x.2.2.2⁻¹) := by
  simp only [bottomRatio, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply,
    MonoidHom.inv_apply, torusEntry_apply, scaleCharacter_apply, muCharacter_apply,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

theorem bottomRatio_closureTorus (s : ScaledTorus (m + 2) 1) :
    bottomRatio (m + 1) (closureTorus m s) =
      ∏ j : Fin (m + 1), s.1 0 j.succ * (s.1 0 0)⁻¹ * (s.2.1⁻¹ ^ 2 * s.2.2⁻¹) :=
  bottomRatio_eq_prod _

/-- The bottom of a negative crossing beside the twist of the word. -/
theorem crossingBottom_mul_headTwist (i : Fin (m + 1 + 1 - 1)) (s : ScaledTorus (m + 2) 1) :
    crossingBottom i (closureTorus m s) * headTwist m s =
      bottomRatio (m + 1) (closureTorus m s) * bottomRatio (m + 1) (closureTorus m s) *
        s.2.1⁻¹ := by
  have hu : unitBottom (closureTorus m s) = bottomRatio (m + 1) (closureTorus m s) *
      closureCharacter (m + 1) (dropHom Unit (m + 1) 1 (torusIncl Unit (m + 2) 1 s)) := by
    rw [show dropHom Unit (m + 1) 1 (torusIncl Unit (m + 2) 1 s) =
        strongIncl Unit (m + 1) 1 (dropStrong Unit (m + 1) 1 ((1 : Unit), s)) from
      dropHom_strongIncl _, closureCharacter_strongIncl]
    have hr : ratioShift (m + 1)
        (torusIncl _ (m + 2) 2 ((fun _ => s.1 0, s.2) : ScaledTorus (m + 2) 2)) = 1 := by
      simp [ratioShift, MonoidHom.finsetProd_apply, MonoidHom.div_apply,
        copyEntry_strongIncl, torusIncl]
    refine (unitBottom_eq_ratioShift_mul (n := m + 1)
      ((fun _ => s.1 0, s.2) : ScaledTorus (m + 2) 2)).trans ?_
    rw [hr, one_mul, mul_comm, bottomRatio_closureTorus, bottomRatio_eq_prod]
    rfl
  have ht : headTwist m s = bottomRatio (m + 1) (closureTorus m s) *
      (closureCharacter (m + 1) (dropHom Unit (m + 1) 1 (torusIncl Unit (m + 2) 1 s)))⁻¹ := by
    show bottomRatio (m + 1) (strongProj _ (m + 2) 2
      (strongIncl _ (m + 2) 2 (closureTorus m s))) * _ = _
    rw [strongProj_strongIncl]
    rfl
  have hb : (closureTorus m s).2.1 0 (leftStrand i) *
      ((closureTorus m s).2.1 1 (leftStrand i))⁻¹ = 1 :=
    mul_inv_cancel _
  rw [crossingBottom, hb, one_mul, hu, ht]
  show _ * s.2.1⁻¹ * _ = _
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

variable {i : Fin (m + 1 + 1 - 1)}

/-- The first column of `X̃` undoes one ratio. -/
theorem prod_vanX_mul_bottomRatio (s : ScaledTorus (m + 2) 1) :
    (∏ q ∈ vanX (m + 1), crossingRowWeight i q (closureTorus m s)) *
      bottomRatio (m + 1) (closureTorus m s) = 1 := by
  rw [← map_vanXRoot_univ, Finset.prod_map, bottomRatio_closureTorus, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  have h0 : (vanXRoot (m + 1)).toEmbedding j ≠ crossingRoot i := fun h =>
    zero_ne_one (congrArg Root.copy h)
  rw [crossingRowWeight, if_neg h0, unitRowWeight,
    if_pos (show ((vanXRoot (m + 1)).toEmbedding j).copy = 0 from rfl)]
  show s.2.2 * s.2.1 ^ 2 * s.1 0 0 * (s.1 0 j.succ)⁻¹ * _ = 1
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_one]
  field_simp

/-- The weight of a generator of the first column of `u`. -/
theorem crossingRowWeight_line {S : RowMonomial i v} {q : Root (m + 2) 2} (hq : q ∈ S.1)
    (s : ScaledTorus (m + 2) 1) :
    crossingRowWeight i q (closureTorus m s) = s.2.2 * s.1 0 0 * (s.1 0 q.col)⁻¹ := by
  obtain ⟨hc, hr, hne⟩ := copy_of_mem_line hq
  rw [crossingRowWeight, if_neg hne, unitRowWeight, if_neg (by rw [hc]; exact one_ne_zero), hr]
  rfl

/-- **The character of a line and a piece of a negative crossing.** -/
theorem pieceTorus_crossingBottom (S : RowMonomial i v) (κ : ScaledTorus (m + 2) 1 →* ℂˣ)
    (s : ScaledTorus (m + 2) 1) :
    pieceTorus i (crossingBottomCharacter i) (lineMonomial S) (headTwist m * κ) s =
      bottomRatio (m + 1) (closureTorus m s) * s.2.1⁻¹ *
        (∏ q ∈ S.1, s.2.2 * s.1 0 0 * (s.1 0 q.col)⁻¹) * κ s := by
  rw [pieceTorus_apply, MonoidHom.mul_apply, lineMonomial,
    Finset.prod_union S.disjoint_vanX.symm,
    congrFun (coe_crossingBottomCharacter i) _, ← closureTorus_apply,
    Finset.prod_congr rfl fun q hq => crossingRowWeight_line hq s]
  calc _ = crossingBottom i (closureTorus m s) * headTwist m s *
      (∏ q ∈ vanX (m + 1), crossingRowWeight i q (closureTorus m s)) *
        (∏ q ∈ S.1, s.2.2 * s.1 0 0 * (s.1 0 q.col)⁻¹) * κ s :=
        (show ∀ a x y h k : ℂˣ, a * (x * y) * (h * k) = a * h * x * y * k from
          fun a x y h k => by ac_rfl) _ _ _ _ _
    _ = _ := by
      rw [crossingBottom_mul_headTwist,
        show ∀ r a x : ℂˣ, r * r * a * x = r * a * (x * r) from fun r a x => by ac_rfl,
        prod_vanX_mul_bottomRatio, mul_one]

theorem pieceTorus_mul_positive (hi : i.val = 0) (A : Finset (Root (m + 2) 2))
    (κ : ScaledTorus (m + 2) 1 →* ℂˣ) (s : ScaledTorus (m + 2) 1) :
    pieceTorus i (positiveBottomCharacter i) A κ s =
      pieceTorus i (crossingBottomCharacter i) A κ s * (s.1 0 0 * (s.1 0 1)⁻¹) := by
  rw [pieceTorus_apply, pieceTorus_apply, positiveBottomCharacter, MonoidHom.mul_apply]
  have hl : leftStrand (n := m + 1 + 1) i = 0 := leftStrand_eq_zero hi
  have hr : rightStrand (n := m + 1 + 1) i = 1 := rightStrand_eq_one hi
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, torusEntry_apply, hl, hr]
  show _ * (s.1 0 0 * (s.1 0 1)⁻¹) * _ * _ = _
  ac_rfl

/-! ### At the first entry of the torus -/

theorem bottomRatio_entryTorus (u : ℂˣ) :
    bottomRatio (m + 1) (closureTorus m (entryTorus m u)) = (u ^ (m + 1))⁻¹ := by
  rw [bottomRatio_closureTorus]
  simp [entryTorus, Fin.succ_ne_zero]

theorem pieceTorus_crossingBottom_entryTorus (S : RowMonomial i v)
    (κ : ScaledTorus (m + 2) 1 →* ℂˣ) (u : ℂˣ) :
    pieceTorus i (crossingBottomCharacter i) (lineMonomial S) (headTwist m * κ) (entryTorus m u) =
      u ^ ((v : ℤ) - (m + 1)) * κ (entryTorus m u) := by
  rw [pieceTorus_crossingBottom, bottomRatio_entryTorus,
    Finset.prod_congr rfl fun q hq => show _ = u by
      obtain ⟨-, hr, -⟩ := copy_of_mem_line hq
      simp [entryTorus, Fin.ne_zero_of_lt q.row_lt_col],
    Finset.prod_const, S.2.2, zpow_sub, zpow_natCast,
    show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by simp,
    zpow_natCast]
  rw [show (entryTorus m u).2.1⁻¹ = 1 from inv_one, mul_one, mul_comm ((u ^ (m + 1))⁻¹)]

theorem cornerTwist_entryTorus (u : ℂˣ) : cornerTwist m (entryTorus m u) = u⁻¹ := by
  simp [cornerTwist_apply, entryTorus]

/-- A negative crossing, at the first entry. -/
theorem pieceTorus_negative_entryTorus (S : RowMonomial i v) (u : ℂˣ) :
    pieceTorus i (crossingBottomCharacter i) (lineMonomial S) (headTwist m) (entryTorus m u) =
        u ^ ((v : ℤ) - (m + 1)) ∧
      pieceTorus i (crossingBottomCharacter i) (lineMonomial S) (headTwist m * cornerTwist m)
        (entryTorus m u) = u ^ ((v : ℤ) - (m + 2)) := by
  refine ⟨?_, ?_⟩
  · rw [← mul_one (headTwist m)]
    exact (pieceTorus_crossingBottom_entryTorus S 1 u).trans (mul_one _)
  · rw [pieceTorus_crossingBottom_entryTorus, cornerTwist_entryTorus, ← zpow_sub_one]
    congr 1
    ring

/-- A positive crossing, at the first entry. -/
theorem pieceTorus_positive_entryTorus (hi : i.val = 0) (S : RowMonomial i v) (u : ℂˣ) :
    pieceTorus i (positiveBottomCharacter i) (lineMonomial S) (headTwist m) (entryTorus m u) =
        u ^ ((v : ℤ) - m) ∧
      pieceTorus i (positiveBottomCharacter i) (lineMonomial S) (headTwist m * cornerTwist m)
        (entryTorus m u) = u ^ ((v : ℤ) - (m + 1)) := by
  have h := pieceTorus_negative_entryTorus S u
  rw [pieceTorus_mul_positive hi, pieceTorus_mul_positive hi, h.1, h.2]
  simp only [entryTorus, ↓reduceIte, one_ne_zero, inv_one, mul_one, ← zpow_add_one]
  exact ⟨congrArg _ (by ring), congrArg _ (by ring)⟩

/-! ### The two characters -/

/-- **A negative crossing.** -/
theorem pieceTorus_negative (S : RowMonomial i 0) :
    pieceTorus i (crossingBottomCharacter i) (lineMonomial S) (headTwist m * cornerTwist m) =
      negativeTorus m := by
  refine MonoidHom.ext fun s => ?_
  rw [pieceTorus_crossingBottom, Finset.card_eq_zero.1 S.2.2, Finset.prod_empty, mul_one,
    cornerTwist_apply, bottomRatio_closureTorus, negativeTorus]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  show _ = (s.1 0 0 ^ (m + 2) * (∏ j : Fin (m + 1), s.1 0 j.succ)⁻¹)⁻¹ *
    (s.2.1 ^ (-((2 * m + 4 : ℕ) : ℤ)) * s.2.2 ^ (-((m + 1 : ℕ) : ℤ)))
  apply Units.ext
  simp only [zpow_neg, zpow_natCast, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, inv_pow, pow_succ, pow_mul, mul_inv_rev, inv_inv]
  ring

/-- The generators of the first column of `u` below the crossing. -/
def vanURoot (j : Fin m) : Root (m + 2) 2 :=
  ⟨1, 0, j.succ.succ, Fin.succ_pos _⟩

theorem vanURoot_injective : Function.Injective (vanURoot (m := m)) := fun _ _ h =>
  Fin.succ_injective _ (Fin.succ_injective _ (congrArg Root.col h))

theorem image_vanURoot (hi : i.val = 0) : Finset.univ.image (vanURoot (m := m)) = vanU i := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_vanU, mem_crossingRoots, not_or]
  have hl : leftStrand (n := m + 1 + 1) i = 0 := leftStrand_eq_zero hi
  have hr : rightStrand (n := m + 1 + 1) i = 1 := rightStrand_eq_one hi
  refine ⟨?_, fun ⟨⟨hc, hne⟩, hrow⟩ => ?_⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨one_ne_zero, fun h => ?_⟩, rfl⟩
    have h' := congrArg Root.col h
    simp only [crossingRoot, hr, vanURoot] at h'
    exact Fin.succ_ne_zero j (Fin.succ_injective _ h')
  · obtain ⟨c, hcol⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt a.row_lt_col)
    have hc0 : c ≠ 0 := fun h => hne (Root.ext' (Fin.eq_one_of_ne_zero _ hc)
      (hrow.trans hl.symm) (hcol.symm.trans ((congrArg Fin.succ h).trans hr.symm)))
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hc0
    exact ⟨j, Root.ext' (Fin.eq_one_of_ne_zero _ hc).symm hrow.symm hcol⟩

theorem card_vanU (hi : i.val = 0) : (vanU i).card = m := by
  rw [← image_vanURoot hi, Finset.card_image_of_injective _ vanURoot_injective, Finset.card_univ,
    Fintype.card_fin]

theorem RowMonomial.degree_le (hi : i.val = 0) (S : RowMonomial i v) : v ≤ m :=
  S.2.2 ▸ (Finset.card_le_card S.2.1).trans_eq (card_vanU hi)

theorem RowMonomial.eq_vanU (hi : i.val = 0) (S : RowMonomial i m) : S.1 = vanU i :=
  Finset.eq_of_subset_of_card_le S.2.1 (by rw [card_vanU hi, S.2.2])

/-- **A positive crossing.** -/
theorem pieceTorus_positive (hi : i.val = 0) (S : RowMonomial i m) :
    pieceTorus i (positiveBottomCharacter i) (lineMonomial S) (headTwist m) = positiveTorus m := by
  refine MonoidHom.ext fun s => ?_
  rw [pieceTorus_mul_positive hi, ← mul_one (headTwist m), pieceTorus_crossingBottom,
    MonoidHom.one_apply, mul_one, S.eq_vanU hi, ← image_vanURoot hi,
    Finset.prod_image fun _ _ _ _ h => vanURoot_injective h, bottomRatio_closureTorus,
    Fin.prod_univ_succ]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib]
  show _ = s.2.1 ^ (-((2 * m + 3 : ℕ) : ℤ)) * s.2.2 ^ (-((1 : ℕ) : ℤ))
  apply Units.ext
  simp only [zpow_neg, zpow_natCast, pow_one, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, inv_pow, vanURoot, Fin.succ_zero_eq_one]
  field_simp [Units.ne_zero]
  have hP := (∏ x : Fin m, s.1 0 x.succ.succ).ne_zero
  set P : ℂ := ((∏ x : Fin m, s.1 0 x.succ.succ : ℂˣ) : ℂ)
  field_simp
  ring

end Markov

end OblomkovRozansky

end
