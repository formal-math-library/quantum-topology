import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.GroupLaw
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Derivation
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Graded
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Stable
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.LoweringTower

/-!
# Bott–Samelson modules over the rationals

The Bott–Samelson modules of a word, repeated periodically, form a lowering tower: the derivative
in the first coordinate is the lowering operator. So their weight spaces over `ℚ` are no larger
than those of the positive enveloping algebra.

## Main statements

* `Canon.BottSamelson.pderiv_mem_bottSamelson`: the derivative preserves the modules.
* `Canon.BottSamelson.finrank_le_weightPiece`: the bound.
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.BottSamelson

variable {I : Type*} (C : GeneralizedCartanMatrix I) [DecidableEq I]
  {R : Type*} [CommRing R] {n : ℕ} (l : I → ℤ)

omit [DecidableEq I] in
lemma isWeightedHomogeneous_dropFirst {w : Fin (n + 1) → I} {ν : I →₀ ℕ}
    {P : MvPolynomial (Fin (n + 1)) R} (hP : IsWeightedHomogeneous (letterWeight w) P ν) :
    IsWeightedHomogeneous (letterWeight (Fin.tail w)) (dropFirst P) ν := fun m hm => by
  rw [dropFirst_eq_coeffFirst, coeff_coeffFirst] at hm
  rw [← hP hm, weight_cons_tail]
  simp

omit [DecidableEq I] in
lemma weightedHomogeneousComponent_dropFirst (w : Fin (n + 1) → I) (ν : I →₀ ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) :
    weightedHomogeneousComponent (letterWeight (Fin.tail w)) ν (dropFirst P) =
      dropFirst (weightedHomogeneousComponent (letterWeight w) ν P) := by
  classical
  ext m
  simp only [dropFirst_eq_coeffFirst, coeff_coeffFirst, coeff_weightedHomogeneousComponent,
    weight_cons_tail, Finsupp.cons_zero, Finsupp.tail_cons, zero_smul, zero_add]

lemma coeffFirst_pderiv (a : ℕ) (P : MvPolynomial (Fin (n + 1)) R) :
    coeffFirst a (pderiv 0 P) = (a + 1) • coeffFirst (a + 1) P := by
  ext m
  rw [coeff_coeffFirst, coeff_pderiv, coeff_smul, coeff_coeffFirst,
    show m.cons a + Finsupp.single 0 1 = m.cons (a + 1) by
      ext k; cases k using Fin.cases <;> simp]
  simp [mul_comm]

variable {w : Fin (n + 1) → I}

omit [DecidableEq I] in
lemma isWeightedHomogeneous_pderiv {ν : I →₀ ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hP : IsWeightedHomogeneous (letterWeight w) P (ν + Finsupp.single (w 0) 1)) :
    IsWeightedHomogeneous (letterWeight w) (pderiv 0 P) ν := fun m hm => by
  rw [coeff_pderiv] at hm
  have h := hP (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h
  exact add_right_cancel h

omit [DecidableEq I] in
lemma pderiv_eq_zero_of_weight {ν : I →₀ ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hν : ν (w 0) = 0) (hP : IsWeightedHomogeneous (letterWeight w) P ν) : pderiv 0 P = 0 := by
  ext m
  rw [coeff_pderiv, hP.coeff_eq_zero, zero_mul, coeff_zero]
  intro h
  rw [map_add, Finsupp.weight_single, one_smul] at h
  simpa [letterWeight, hν] using DFunLike.congr_fun h (w 0)

/-- A value of `e_j` at a monomial comes from monomials of content lower by `α_j`. -/
lemma coeff_dividedE_one_eq_zero {m' : ℕ} (w : Fin m' → I) (j : I) (m : Fin m' →₀ ℕ)
    {G : MvPolynomial (Fin m') R}
    (h : ∀ m₁, Finsupp.weight (letterWeight w) m =
      Finsupp.weight (letterWeight w) m₁ + Finsupp.single j 1 → coeff m₁ G = 0) :
    coeff m (dividedE C w l j 1 G) = 0 := by
  rw [G.as_sum, map_sum, coeff_sum]
  refine sum_eq_zero fun m₁ hm₁ => ?_
  by_contra hne
  have := isWeightedHomogeneous_dividedE (R := R) C (l := l) (j := j) (p := 1)
    (isWeightedHomogeneous_monomial (letterWeight w) m₁ (coeff m₁ G) rfl) hne
  rw [one_smul] at this
  exact mem_support_iff.1 hm₁ (h m₁ this)

/-- The derivative in the first coordinate in the second chart. -/
lemma coeff_chart_pderiv
    (P : MvPolynomial (Fin (n + 1)) R) (d : ℤ) :
    (chart C (Fin.tail w) l (w 0) (pderiv 0 P)).coeff d =
      -dividedE C (Fin.tail w) l (w 0) 1 ((chart C (Fin.tail w) l (w 0) P).coeff (d - 2)) -
        (d - 1) • (chart C (Fin.tail w) l (w 0) P).coeff (d - 1) := by
  set i := w 0
  set u := Fin.tail w
  set N := (finSuccEquiv R n P).natDegree + (finSuccEquiv R n (pderiv 0 P)).natDegree + 1
  let X : ℤ → ℕ → MvPolynomial (Fin n) R := fun e b =>
    if 0 ≤ e + b then (-1) ^ (e + b).toNat * dividedE C u l i (e + b).toNat (coeffFirst b P) else 0
  have h1 : (chart C u l i (pderiv 0 P)).coeff d = ∑ b ∈ range (N + 1), b • X (d - 1) b := by
    rw [coeff_chart C u l (N := N) (by omega), sum_range_succ' _ N, zero_smul, add_zero]
    refine sum_congr rfl fun a _ => ?_
    simp only [X, show d - 1 + ((a + 1 : ℕ) : ℤ) = d + a by push_cast; ring, coeffFirst_pderiv]
    split_ifs
    · rw [map_nsmul, mul_smul_comm]
    · rw [smul_zero]
  have h2 : dividedE C u l i 1 ((chart C u l i P).coeff (d - 2)) =
      -∑ b ∈ range (N + 1), (d - 1 + b) • X (d - 1) b := by
    rw [coeff_chart C u l (N := N + 1) (by omega), map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [X]
    rcases lt_trichotomy 0 (d - 1 + (b : ℤ)) with h | h | h
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, d - 2 + (b : ℤ) = q := ⟨(d - 2 + b).toNat, by omega⟩
      rw [if_pos (show 0 ≤ d - 2 + (b : ℤ) by omega), if_pos h.le, hq,
        show d - 1 + (b : ℤ) = ((q + 1 : ℕ) : ℤ) by push_cast; omega, Int.toNat_natCast,
        Int.toNat_natCast, natCast_zsmul]
      rcases neg_one_pow_eq_or (MvPolynomial (Fin n) R) q with h' | h' <;>
        simp [pow_succ, h', dividedE_one_dividedE, u, i]
    · rw [if_neg (show ¬0 ≤ d - 2 + (b : ℤ) by omega), ← h]
      simp
    · rw [if_neg (show ¬0 ≤ d - 2 + (b : ℤ) by omega), if_neg (not_le.2 h)]
      simp
  rw [h1, h2, coeff_chart C u l (N := N + 1) (d := d - 1) (by omega), neg_neg, smul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sub_smul, add_sub_cancel_left, natCast_zsmul]

/-- The derivative in the first coordinate preserves the Bott–Samelson module. -/
theorem pderiv_mem_bottSamelson
    {P : MvPolynomial (Fin (n + 1)) R} (hP : P ∈ bottSamelson C l w) :
    pderiv 0 P ∈ bottSamelson C l w := by
  rw [mem_bottSamelson_succ, cech_eq_zero_iff] at hP ⊢
  refine ⟨fun a => ?_, fun m d hd => ?_⟩
  · rw [coeffFirst_pderiv]
    exact nsmul_mem (hP.1 _) _
  · rw [coeff_chart_pderiv C l, coeff_sub, coeff_neg, coeff_smul,
      hP.2 m (d - 1) (by omega), smul_zero, sub_zero, neg_eq_zero]
    refine coeff_dividedE_one_eq_zero C l _ _ _ fun m₁ hm₁ => hP.2 m₁ _ ?_
    rw [DividedPresentation.pairing_eq_stringWeight] at hd ⊢
    rw [hm₁] at hd
    unfold DividedPresentation.stringWeight at hd ⊢
    rw [Finsupp.sum_add_index' (by simp) (fun a b c => by push_cast; ring),
      Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, C.a_self] at hd
    omega

/-- Forgetting the first letter commutes with `e_j`. -/
lemma dropFirst_dividedE_one (u : Fin (n + 1) → I) (j : I) (P : MvPolynomial (Fin (n + 1)) R) :
    dropFirst (dividedE C u l j 1 P) = dividedE C (Fin.tail u) l j 1 (dropFirst P) := by
  simpa [Fin.cons_self_tail] using dropFirst_dividedE C (Fin.tail u) l (u 0) j 1 P

/-! ### The periodic tower of a word -/

variable (w)

/-- The colour of each stage: the letters of `w` from the last, periodically. -/
def towerLetter (k : ℕ) : I := w (Fin.rev ⟨k % (n + 1), Nat.mod_lt k n.succ_pos⟩)

/-- The word of each stage. -/
def towerWord (k : ℕ) : Fin k → I := fun i => towerLetter w (k - 1 - i)

omit [DecidableEq I] in
lemma towerWord_zero (k : ℕ) : towerWord w (k + 1) 0 = towerLetter w k := by
  simp [towerWord]

omit [DecidableEq I] in
lemma tail_towerWord (k : ℕ) : Fin.tail (towerWord w (k + 1)) = towerWord w k :=
  funext fun i => congrArg (towerLetter w) (by simp; omega)

omit [DecidableEq I] in
lemma towerWord_self : towerWord w (n + 1) = w := funext fun i => congrArg w (Fin.ext (by
  have := i.isLt
  simp only [Fin.val_rev]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega))

variable (hsurj : ∀ {k : ℕ} (u : Fin (k + 1) → I) (Q : MvPolynomial (Fin k) ℚ),
    Q ∈ bottSamelson C l (Fin.tail u) → ∃ P ∈ bottSamelson C l u, dropFirst P = Q)

include hsurj

/-- The periodic tower of a word. -/
def tower : LoweringTower C l where
  letter := towerLetter w
  Stage k := bottSamelson (R := ℚ) C l (towerWord w k)
  piece k ν := (weightedHomogeneousSubmodule ℚ (letterWeight (towerWord w k)) ν).comap
    (bottSamelson (R := ℚ) C l (towerWord w k)).subtype
  res k := ((dropFirst (n := k)).toLinearMap.domRestrict
      (bottSamelson (R := ℚ) C l (towerWord w (k + 1)))).codRestrict _ fun P =>
    tail_towerWord w k ▸ dropFirst_mem_bottSamelson C l P.2
  e k j := (dividedE C (towerWord w k) l j 1).restrict
    fun P hP => dividedE_mem_bottSamelson C l _ hP j 1
  f k := (pderiv 0).toLinearMap.restrict fun P hP => pderiv_mem_bottSamelson C l hP
  iSup_piece k := by
    rw [eq_top_iff]
    rintro ⟨P, hP⟩ -
    have hfin := weightedHomogeneousComponent_finsupp (w := letterWeight (towerWord w k)) P
    have e : (⟨P, hP⟩ : bottSamelson (R := ℚ) C l (towerWord w k)) =
        ∑ ν ∈ hfin.toFinset, ⟨_, weightedHomogeneousComponent_mem_bottSamelson C l _ hP ν⟩ :=
      Subtype.ext (by
      rw [Submodule.coe_sum]
      change P = _
      rw [← finsum_eq_sum _ hfin]
      exact (sum_weightedHomogeneousComponent _ P).symm)
    rw [e]
    exact sum_mem fun ν _ => Submodule.mem_iSup_of_mem ν
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := letterWeight _) (φ := P) ν)
  res_mem {k ν v} hv := by
    have := isWeightedHomogeneous_dropFirst (R := ℚ) hv
    rw [tail_towerWord] at this
    exact this
  res_surjective {k ν v} hv := by
    obtain ⟨P, hP, e⟩ := hsurj (towerWord w (k + 1)) v.1 (by rw [tail_towerWord]; exact v.2)
    refine ⟨⟨_, weightedHomogeneousComponent_mem_bottSamelson C l _ hP ν⟩,
      weightedHomogeneousComponent_isWeightedHomogeneous _ _, Subtype.ext ?_⟩
    change dropFirst (weightedHomogeneousComponent _ ν P) = v.1
    rw [← weightedHomogeneousComponent_dropFirst, e, tail_towerWord]
    exact IsWeightedHomogeneous.weightedHomogeneousComponent_same hv
  e_mem {k j ν v} hv := by
    simpa using isWeightedHomogeneous_dividedE C (l := l) (j := j) (p := 1) hv
  res_e k j v := Subtype.ext ((dropFirst_dividedE_one C l _ j v.1).trans
    (congrArg (fun u => dividedE C u l j 1 (dropFirst v.1)) (tail_towerWord w k)))
  f_mem {k ν v} hv := by
    rw [← towerWord_zero] at hv
    exact isWeightedHomogeneous_pderiv (R := ℚ) hv
  f_eq_zero {k ν v} h hv :=
    Subtype.ext (pderiv_eq_zero_of_weight (R := ℚ) (by rwa [towerWord_zero]) hv)
  e_f_ne {k j} hj v := Subtype.ext
    (dividedE_one_pderiv_of_ne (R := ℚ) C l (by rwa [towerWord_zero]) v.1)
  e_f_self {k ν v} hv := Subtype.ext (by
    have h := dividedE_one_pderiv_self (R := ℚ) C l hv
    rw [towerWord_zero, ← Int.cast_smul_eq_zsmul ℚ] at h
    exact h)
  e_nilpotent {k ν v} hv := by
    obtain ⟨N, hN⟩ := exists_totalDegree_le (R := ℚ) C l (towerWord w (k + 1))
    refine ⟨N + 1, ?_⟩
    set E := (dividedE C (towerWord w (k + 1)) l (towerLetter w k) 1).restrict
      fun (P : MvPolynomial (Fin (k + 1)) ℚ)
        (hP : P ∈ bottSamelson C l (towerWord w (k + 1))) =>
        dividedE_mem_bottSamelson C l _ hP (towerLetter w k) 1
    have hm : ∀ r : ℕ, IsWeightedHomogeneous (letterWeight (towerWord w (k + 1)))
        ((E ^ r) v).1 (ν + Finsupp.single (towerLetter w k) r) := by
      intro r
      induction r with
      | zero => simpa using hv
      | succ r ih =>
        rw [pow_succ', Module.End.mul_apply, Finsupp.single_add, ← add_assoc]
        simpa [E] using isWeightedHomogeneous_dividedE C (l := l)
          (j := towerLetter w k) (p := 1) ih
    refine Subtype.ext ?_
    ext m
    by_contra hne
    have hdeg : m.sum (fun _ e => e) ≤ N := (le_totalDegree (mem_support_iff.2 hne)).trans
      (hN _ ((E ^ (N + 1)) v).2)
    have hc := DFunLike.congr_fun (hm (N + 1) hne) (towerLetter w k)
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.weight_apply, Finsupp.sum_apply] at hc
    have hle : m.sum (fun p e => (e • letterWeight (towerWord w (k + 1)) p) (towerLetter w k)) ≤
        m.sum (fun _ e => e) := Finset.sum_le_sum fun p _ => by
      simp only [letterWeight, Finsupp.smul_single, Finsupp.single_apply]
      split_ifs <;> simp
    omega
  eq_zero {k ν v} _ hf hr := Subtype.ext <| MvPolynomial.ext _ _ fun m => by
    rw [← Finsupp.cons_tail m, ← coeff_coeffFirst]
    rcases Nat.eq_zero_or_pos (m 0) with h | h
    · rw [h, ← dropFirst_eq_coeffFirst, show dropFirst v.1 = 0 from congrArg Subtype.val hr]
      simp
    · obtain ⟨a, ha⟩ : ∃ a, m 0 = a + 1 := ⟨m 0 - 1, by omega⟩
      have := congrArg (coeff m.tail) (coeffFirst_pderiv (R := ℚ) a v.1)
      rw [show pderiv 0 v.1 = 0 from congrArg Subtype.val hf, map_zero, coeff_zero,
        coeff_smul] at this
      rw [ha]
      exact (smul_eq_zero.1 this.symm).resolve_left a.succ_ne_zero
  piece_zero_eq_bot {ν} hν := by
    rw [eq_bot_iff]
    intro v hv
    refine Subtype.ext (MvPolynomial.ext _ _ fun m => ?_)
    by_contra hne
    exact hν ((hv hne).symm.trans (by simp [Subsingleton.elim m 0]))
  piece_zero_le := ⟨⟨1, by simp⟩, fun v _ => Submodule.mem_span_singleton.2
    ⟨constantCoeff v.1, Subtype.ext (MvPolynomial.ext _ _ fun m => by
      simp [Subsingleton.elim m 0, constantCoeff_eq])⟩⟩
  recurring k N := by
    refine ⟨k + (n + 1) * N, Nat.le_trans (Nat.le_mul_of_pos_left N n.succ_pos)
      (Nat.le_add_left _ _), congrArg w (congrArg Fin.rev (Fin.ext ?_))⟩
    exact Nat.add_mul_mod_self_left k (n + 1) N

omit w in
/-- The weight spaces of a Bott–Samelson module over `ℚ` are no larger than those of the positive
enveloping algebra. -/
theorem finrank_le_weightPiece (w : Fin n → I) (ν : I →₀ ℕ) :
    Module.Finite ℚ ↥((weightedHomogeneousSubmodule ℚ (letterWeight w) ν).comap
        (bottSamelson (R := ℚ) C l w).subtype) ∧
      Module.finrank ℚ ↥((weightedHomogeneousSubmodule ℚ (letterWeight w) ν).comap
          (bottSamelson (R := ℚ) C l w).subtype) ≤
        Module.finrank ℚ (PositiveEnvelopingAlgebra.weightPiece C ν) := by
  rcases n with _ | n
  · have h1 : Module.finrank ℚ (bottSamelson (R := ℚ) C l w) ≤ 1 := by
      refine finrank_le_one ⟨1, by simp⟩ fun v => ⟨constantCoeff v.1, Subtype.ext ?_⟩
      ext m
      simp [Subsingleton.elim m 0, constantCoeff_eq]
    have : Module.Finite ℚ (bottSamelson (R := ℚ) C l w) :=
      Module.Finite.iff_fg.2 (fg_bottSamelson C l w)
    refine ⟨inferInstance, ?_⟩
    rcases eq_or_ne ν 0 with rfl | hν
    · refine (Submodule.finrank_le _).trans (h1.trans (Nat.one_le_iff_ne_zero.2 fun h0 => ?_))
      have h : (1 : PositiveEnvelopingAlgebra C) ∈ (⊥ : Submodule ℚ _) :=
        (Submodule.finrank_eq_zero.1 h0).le (Submodule.subset_span ⟨[], rfl, rfl⟩)
      let ψ : PositiveEnvelopingAlgebra C →ₐ[ℚ] ℚ :=
        PositiveEnvelopingAlgebra.lift (fun _ => 0) fun i j _ => by
          simp [GeneralizedCartanMatrix.serre]
      simpa using congrArg ψ ((Submodule.mem_bot ℚ).1 h)
    · rw [show (weightedHomogeneousSubmodule ℚ (letterWeight w) ν).comap
          (bottSamelson (R := ℚ) C l w).subtype = ⊥ from eq_bot_iff.2 fun v hv =>
        Subtype.ext (MvPolynomial.ext _ _ fun m => by_contra fun hne =>
          hν ((hv hne).symm.trans (by simp [Subsingleton.elim m 0])))]
      simp
  · have h : Module.Finite ℚ ↥((weightedHomogeneousSubmodule ℚ
        (letterWeight (towerWord w (n + 1))) ν).comap
          (bottSamelson (R := ℚ) C l (towerWord w (n + 1))).subtype) ∧
        Module.finrank ℚ ↥((weightedHomogeneousSubmodule ℚ
          (letterWeight (towerWord w (n + 1))) ν).comap
            (bottSamelson (R := ℚ) C l (towerWord w (n + 1))).subtype) ≤
          Module.finrank ℚ (PositiveEnvelopingAlgebra.weightPiece C ν) :=
      (tower C l w @hsurj).finrank_piece_le (n + 1) ν
    rw [towerWord_self] at h
    exact h

end Canon.BottSamelson

end
