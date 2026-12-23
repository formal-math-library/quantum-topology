/-
Changing one coset of a generic quadruple along a gallery.
-/
import Canon.Lemmas.Ptolemy.DecorationIndependenceFiveTerm

/-!
# Moves of one coset

Two cosets fixed by the same elements need not be in general position, so the five-term relation
does not compare the classes of generic quadruples through them. They are joined, up to a
diagonal scaling, by moves that change one step of the flag; a move changes the class of a
quadruple by a coboundary in the other three cosets.

Route: the source changes decorations by diagonal matrices after a subdivision. Here a move is
compared by the identity of `Ptolemy.sum_omit_eq_zero` for five configurations of which two share
all but one step; every intermediate coset is fixed by what fixes both ends.

## Main results

* `Ptolemy.cosetClass_move`: the effect of one move.
* `Ptolemy.exists_homologous_scaled`: any coset is reached up to a scaling.
-/

noncomputable section

open Finset Matrix

namespace Ptolemy

variable {n : ℕ}

/-- The cosets of `N` in `SL(n, ℂ)`. -/
abbrev Coset (n : ℕ) : Type :=
  SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n

/-- A coset put in front of three. -/
abbrev quad (y : Coset n) (r : Fin 3 → Coset n) : Fin 4 → Coset n :=
  ![y, r 0, r 1, r 2]

/-- Four cosets are generic: all their coordinates are nonzero. -/
def QuadGeneric (q : Fin 4 → Coset n) : Prop :=
  ∀ t : Fin 4 → ℕ, ∑ i, t i = n → cosetDet q t ≠ 0

/-! ### Replacing columns -/

/-- Replacing a column by a multiple of itself plus earlier columns. -/
lemma seqDet_replace {U V : ℕ → Fin n → ℂ} {p : ℕ} (hp : p < n) {b : ℂ}
    (h : ∀ j, j ≠ p → V j = U j)
    (hv : V p - b • U p ∈ Submodule.span ℂ (U '' Set.Iio p)) : seqDet V = b * seqDet U := by
  have e : seqDet V = seqDet (Function.update U p (b • U p)) := by
    refine seqDet_eq_of_sub_mem_span fun k _ => ?_
    rcases eq_or_ne k p with rfl | hk
    · rw [Function.update_self]
      refine Submodule.span_mono (Set.image_subset_iff.2 fun l hl => ?_) hv
      exact ⟨l, hl, Function.update_of_ne (Set.mem_Iio.1 hl).ne _ _⟩
    · simp [Function.update_of_ne hk, h k hk]
  rw [e, seqDet, seqDet]
  conv_rhs => rw [← updateCol_eq_self (Matrix.of fun r (k : Fin n) => U k r) ⟨p, hp⟩]
  rw [← det_updateCol_smul]
  congr 1
  ext r k
  simp only [updateCol_apply, of_apply]
  split_ifs with hk
  · simp [hk]
  · rw [Function.update_of_ne fun e => hk (Fin.ext e)]

/-- Two columns changed by a matrix of determinant one. -/
lemma seqDet_move {U V : ℕ → Fin n → ℂ} {p : ℕ} (hp : p + 2 ≤ n) {b : ℂ} (hb : b ≠ 0)
    (h : ∀ j, j ≠ p → j ≠ p + 1 → V j = U j) (h1 : V (p + 1) = -b⁻¹ • U p)
    (hv : V p - b • U (p + 1) ∈ Submodule.span ℂ (U '' Set.Iio (p + 1))) :
    seqDet V = seqDet U := by
  set W : ℕ → Fin n → ℂ := Function.update U p (-b⁻¹ • U p) with hW
  set V' : ℕ → Fin n → ℂ := Function.update W (p + 1) (V p) with hV'
  have e1 : seqDet W = -b⁻¹ * seqDet U :=
    seqDet_replace (by omega) (fun j hj => Function.update_of_ne hj _ _) (by simp [hW])
  have e2 : seqDet V' = b * seqDet W := by
    refine seqDet_replace (by omega) (fun j hj => Function.update_of_ne hj _ _) ?_
    rw [hV', Function.update_self, hW, Function.update_of_ne (Nat.succ_ne_self p)]
    refine Submodule.span_le.2 ?_ hv
    rintro _ ⟨l, hl, rfl⟩
    rcases eq_or_ne l p with rfl | hl'
    · have h2 := Submodule.smul_mem
        (Submodule.span ℂ (Function.update U l (-b⁻¹ • U l) '' Set.Iio (l + 1))) (-b)
        (Submodule.subset_span ⟨l, hl, rfl⟩)
      simpa [smul_smul, hb] using h2
    · exact Submodule.subset_span ⟨l, hl, Function.update_of_ne hl' _ _⟩
  have e3 : seqDet V' = -seqDet V := by
    rw [seqDet, seqDet, ← neg_one_mul (det _)]
    have hne : (⟨p, by omega⟩ : Fin n) ≠ ⟨p + 1, by omega⟩ := by simp
    have : (Matrix.of fun r (k : Fin n) => V' k r) =
        (Matrix.of fun r (k : Fin n) => V k r).submatrix
        id (Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, by omega⟩) := by
      ext r k
      simp only [submatrix_apply, of_apply, id_eq, Equiv.swap_apply_def, hV', hW]
      split_ifs with hk hk'
      · subst hk
        simp [h1]
      · subst hk'
        simp
      · have hk1 : (k : ℕ) ≠ p := fun e => hk (Fin.ext e)
        have hk2 : (k : ℕ) ≠ p + 1 := fun e => hk' (Fin.ext e)
        rw [Function.update_of_ne hk2, Function.update_of_ne hk1, h k hk1 hk2]
    rw [this, det_permute', Equiv.Perm.sign_swap hne]
    simp
  have : -seqDet V = -seqDet U := by
    rw [← e3, e2, e1, ← mul_assoc, mul_neg, mul_inv_cancel₀ hb, neg_one_mul]
  exact neg_injective this

lemma cosetDet_quad_eq (g : SpecialLinearGroup (Fin n) ℂ) (r : Fin 3 → Coset n)
    {t : Fin 4 → ℕ} (ht : ∑ i, t i = n) :
    cosetDet (quad (g : Coset n) r) t =
      blockDet ![colSeq g.1, cosetCols (quad (g : Coset n) r) 1,
        cosetCols (quad (g : Coset n) r) 2, cosetCols (quad (g : Coset n) r) 3] t := by
  rw [← cosetDet_eq (q := quad (g : Coset n) r) (A := ![g, (r 0).out, (r 1).out, (r 2).out])
    (fun i _ => by fin_cases i <;> simp) ht]
  exact congrArg (fun c => blockDet c t) (funext fun i => by fin_cases i <;> rfl)

/-! ### The effect of one move -/

/-- Logarithms of the minors of two cosets differing at the step `p + 1` with three more. -/
def moveLog (p : ℕ) (β : ℂ) (y y' : Coset n) (r : Fin 3 → Coset n) (s : Fin 5 → ℕ) : ℂ :=
  if s 1 = 0 then Complex.log (cosetDet (quad y r) ![p + s 0, s 2, s 3, s 4])
  else if s 0 = 0 then Complex.log (cosetDet (quad y' r) ![p + 1, s 2, s 3, s 4])
  else β + Complex.log (cosetDet (quad y r) ![p + 2, s 2, s 3, s 4])

/-- The correction of a move at two further cosets. -/
def moveTerm (p : ℕ) (β : ℂ) (y y' a b : Coset n) : ExtendedBloch.PreBlochGroup :=
  ∑ α ∈ Finset.Nat.antidiagonalTuple 2 (n - 2 - p),
    flatClass (pointFlattening
      (fun s : Fin 4 → ℕ => moveLog p β y y' ![a, b, b] ![s 0, s 1, s 2, s 3, 0])
      id ![0, 0, α 0, α 1])

lemma pairFlattening_congr {L L' : Fin 4 → Fin 4 → ℂ} (β : ℂ)
    (h : ∀ a b, a < b → L a b = L' a b + if a = 0 then β else 0) :
    pairFlattening L = pairFlattening L' := by
  simp only [pairFlattening, h 0 3 (by decide), h 1 2 (by decide), h 0 2 (by decide),
    h 1 3 (by decide), h 0 1 (by decide), h 2 3 (by decide)]
  simp only [show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, if_true, if_false]
  exact Prod.ext (by ring) (by ring)

lemma moveLog_smul {p : ℕ} {β : ℂ} {y y' : Coset n} {h : SpecialLinearGroup (Fin n) ℂ}
    (hy : h • y = y) (hy' : h • y' = y') (r : Fin 3 → Coset n) {s : Fin 5 → ℕ}
    (hs : ∑ i, s i + p = n) (h0 : s 0 ≤ 1) (hs1 : s 1 ≤ 1) :
    moveLog p β y y' (fun l => h • r l) s = moveLog p β y y' r s := by
  have key : ∀ z, h • z = z → quad z (fun l => h • r l) = fun l => h • quad z r l :=
    fun z hz => funext fun l => by fin_cases l <;> simp [hz]
  rw [Fin.sum_univ_five] at hs
  simp only [moveLog, key y hy, key y' hy']
  split_ifs with h1 h0'
  all_goals
    rw [cosetDet_smul]
    simp [Fin.sum_univ_four]
    omega

lemma pair_values {α : Fin 4 → ℕ} {a b : Fin 4} (hab : a < b) :
    (α + Pi.single a 1 + Pi.single b 1 : Fin 4 → ℕ) 0 = α 0 + (if a = 0 then 1 else 0) ∧
      (α + Pi.single a 1 + Pi.single b 1 : Fin 4 → ℕ) 1 ≤ α 1 + 1 ∧
      ∑ l, (α + Pi.single a 1 + Pi.single b 1 : Fin 4 → ℕ) l = ∑ l, α l + 2 := by
  refine ⟨?_, ?_, by simp [Finset.sum_add_distrib]⟩
  · fin_cases a <;> fin_cases b <;> simp at hab <;> simp
  · fin_cases a <;> fin_cases b <;> simp at hab <;> simp

lemma moveTerm_smul {p : ℕ} (hp : p + 2 ≤ n) {β : ℂ} {y y' : Coset n}
    {h : SpecialLinearGroup (Fin n) ℂ} (hy : h • y = y) (hy' : h • y' = y') (a b : Coset n) :
    moveTerm p β y y' (h • a) (h • b) = moveTerm p β y y' a b := by
  refine Finset.sum_congr rfl fun α hα => congrArg flatClass
    (pairFlattening_congr 0 fun i j hij => ?_)
  have hs : α 0 + α 1 = n - 2 - p := by
    simpa [Fin.sum_univ_two] using Finset.Nat.mem_antidiagonalTuple.1 hα
  obtain ⟨h0, h1, h2⟩ := pair_values (α := ![0, 0, α 0, α 1]) hij
  simp only [Fin.sum_univ_four] at h2
  simp only [Matrix.cons_val] at h0 h1 h2
  rw [show (![h • a, h • b, h • b] : Fin 3 → Coset n) = fun l => h • ![a, b, b] l from
    funext fun l => by fin_cases l <;> rfl, ite_self, add_zero]
  refine moveLog_smul hy hy' _ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, Matrix.cons_val, id_eq]
    omega
  · simp only [Matrix.cons_val, id_eq]
    split_ifs at h0 <;> omega
  · simp only [Matrix.cons_val, id_eq]
    omega

lemma isFlat_quad {q : Fin 4 → Coset n} (hq : QuadGeneric q) {α : Fin 4 → ℕ}
    (hα : ∑ l, α l + 2 = n) : IsFlat (pointFlattening (fun t => Complex.log (cosetDet q t)) id α) :=
  isFlat_of_blockDet (cosetCols q) hα fun a b _ => Complex.exp_log (hq _ (by
    simp only [id_eq, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, if_true]
    omega))

/-- A sum over the tuples supported at two values of the first entry. -/
lemma sum_antidiagonalTuple_two {A : Type*} [AddCommGroup A] {N p : ℕ} (hp : p ≤ N)
    (f : (Fin 4 → ℕ) → A) (hf : ∀ α, ∑ l, α l = N → α 0 ≠ p → α 0 ≠ p + 1 → f α = 0) :
    ∑ α ∈ Finset.Nat.antidiagonalTuple 4 N, f α =
      ∑ u ∈ Finset.Nat.antidiagonalTuple 3 (N - p), f ![p, u 0, u 1, u 2] +
        ∑ u ∈ predTuples 3 (N - p), f ![p + 1, u 0, u 1, u 2] := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun α => α 0 = p)]
  congr 1
  · refine Finset.sum_nbij' (fun α => ![α 1, α 2, α 3]) (fun u => ![p, u 0, u 1, u 2])
      (fun α hα => ?_) (fun u hu => ?_) (fun α hα => ?_) (fun u _ => ?_) (fun α hα => ?_)
    · simp [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_four, Fin.sum_univ_three] at hα ⊢
      omega
    · simp [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_four, Fin.sum_univ_three] at hu ⊢
      omega
    rotate_left
    · funext l; fin_cases l <;> rfl
    all_goals
      have hα' := (Finset.mem_filter.1 hα).2
      first
        | (refine congrArg f ?_; funext l; fin_cases l <;> simp [hα'])
        | (funext l; fin_cases l <;> simp [hα'])
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.filter _ _) (fun α => α 0 = p + 1),
      Finset.sum_eq_zero (s := Finset.filter (fun α : Fin 4 → ℕ => ¬α 0 = p + 1) _) (fun α hα => by
        simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hα
        exact hf α hα.1.1 hα.1.2 hα.2), add_zero]
    refine Finset.sum_nbij' (fun α => ![α 1, α 2, α 3]) (fun u => ![p + 1, u 0, u 1, u 2])
      (fun α hα => ?_) (fun u hu => ?_) (fun α hα => ?_) (fun u _ => ?_) (fun α hα => ?_)
    · simp [Finset.Nat.mem_antidiagonalTuple, mem_predTuples, Fin.sum_univ_four,
        Fin.sum_univ_three] at hα ⊢
      omega
    · simp [Finset.Nat.mem_antidiagonalTuple, mem_predTuples, Fin.sum_univ_four,
        Fin.sum_univ_three] at hu ⊢
      omega
    rotate_left
    · funext l; fin_cases l <;> rfl
    all_goals
      have hα' := (Finset.mem_filter.1 hα).2
      first
        | (refine congrArg f ?_; funext l; fin_cases l <;> simp [hα'])
        | (funext l; fin_cases l <;> simp [hα'])

lemma insertNth_zero_eq (c : ℕ) (v : Fin 4 → ℕ) :
    Fin.insertNth (α := fun _ => ℕ) (0 : Fin 5) c v = ![c, v 0, v 1, v 2, v 3] := by
  funext l
  fin_cases l <;> rfl

lemma insertNth_one_eq (c : ℕ) (v : Fin 4 → ℕ) :
    Fin.insertNth (α := fun _ => ℕ) (1 : Fin 5) c v = ![v 0, c, v 1, v 2, v 3] := by
  funext l
  fin_cases l <;> rfl

section Move

variable {g g' : SpecialLinearGroup (Fin n) ℂ} {p : ℕ} {b : ℂ}
  (hp : p + 2 ≤ n) (hb : b ≠ 0)
  (h : ∀ j, j ≠ p → j ≠ p + 1 → colSeq g'.1 j = colSeq g.1 j)
  (h1 : colSeq g'.1 (p + 1) = -b⁻¹ • colSeq g.1 p)
  (hv : colSeq g'.1 p - b • colSeq g.1 (p + 1) ∈
    Submodule.span ℂ (colSeq g.1 '' Set.Iio (p + 1)))
include hp hb h h1 hv

/-- A move keeps every coordinate off the step `p + 1`. -/
lemma cosetDet_move (r : Fin 3 → Coset n) {t : Fin 4 → ℕ} (ht : ∑ i, t i = n)
    (h0 : t 0 ≠ p + 1) :
    cosetDet (quad (g' : Coset n) r) t = cosetDet (quad (g : Coset n) r) t := by
  rw [cosetDet_quad_eq g' r ht, cosetDet_quad_eq g r ht]
  rw [Fin.sum_univ_four] at ht
  rcases Nat.lt_or_ge (t 0) (p + 1) with hlt | hge
  · refine blockDet_congr (by rwa [Fin.sum_univ_four]) fun i j hj => ?_
    fin_cases i <;> simp_all [quad, cosetCols]
    exact h j (by omega) (by omega)
  have e : ∀ j, p + 1 < j → blockCol ![colSeq g'.1, cosetCols (quad (g' : Coset n) r) 1,
      cosetCols (quad (g' : Coset n) r) 2, cosetCols (quad (g' : Coset n) r) 3] t j =
      blockCol ![colSeq g.1, cosetCols (quad (g : Coset n) r) 1,
      cosetCols (quad (g : Coset n) r) 2, cosetCols (quad (g : Coset n) r) 3] t j := by
    intro j hj
    simp only [blockCol, cosetCols, Matrix.cons_val]
    rw [h j (by omega) (by omega)]
  refine seqDet_move hp hb (fun j hj hj' => ?_) ?_ ?_
  · rcases Nat.lt_or_ge j (p + 1) with hj1 | hj1
    · simp [blockCol, show j < t 0 by omega, h j hj hj']
    · exact e j (by omega)
  · simp [blockCol, show p < t 0 by omega, show p + 1 < t 0 by omega, h1]
  · simp only [blockCol, show p < t 0 by omega, show p + 1 < t 0 by omega, if_true,
      Matrix.cons_val]
    refine Submodule.span_mono ?_ hv
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, hl, by simp [blockCol, show l < t 0 by have := Set.mem_Iio.1 hl; omega]⟩

variable {a : Fin 3 → Coset n}
  (hq : QuadGeneric (quad (g : Coset n) a)) (hq' : QuadGeneric (quad (g' : Coset n) a))
include hq hq'

omit h1 in
/-- The minors of the move as determinants of four sequences. -/
lemma exp_moveLog {s : Fin 5 → ℕ} (hs : ∑ i, s i + p = n) (h0 : s 0 ≤ 1) (hs1 : s 1 ≤ 1) :
    Complex.exp (moveLog p (Complex.log b) (g : Coset n) g' a s) =
      blockDet ![colSeq g.1, fun _ => colSeq g'.1 p, cosetCols (quad (g : Coset n) a) 1,
          concatSeq (s 3) (cosetCols (quad (g : Coset n) a) 2)
            (cosetCols (quad (g : Coset n) a) 3)]
        ![p + s 0, s 1, s 2, s 3 + s 4] := by
  rw [Fin.sum_univ_five] at hs
  unfold moveLog
  split_ifs with h1' h0'
  · have ht : ∑ i, (![p + s 0, s 2, s 3, s 4] : Fin 4 → ℕ) i = n := by
      simp [Fin.sum_univ_four]; omega
    rw [Complex.exp_log (hq _ ht), cosetDet_quad_eq g a ht]
    refine seqDet_congr fun k _ => ?_
    simp [blockCol, concatSeq, h1']
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · have ht : ∑ i, (![p + 1, s 2, s 3, s 4] : Fin 4 → ℕ) i = n := by
      simp [Fin.sum_univ_four]; omega
    rw [Complex.exp_log (hq' _ ht), cosetDet_quad_eq g' a ht]
    refine seqDet_congr fun k _ => ?_
    simp [blockCol, concatSeq, h0', cosetCols, show s 1 = 1 by omega]
    split_ifs <;> first | rfl | omega | (congr 1; omega) | exact h k (by omega) (by omega)
  · have ht : ∑ i, (![p + 2, s 2, s 3, s 4] : Fin 4 → ℕ) i = n := by
      simp [Fin.sum_univ_four]; omega
    rw [Complex.exp_add, Complex.exp_log hb, Complex.exp_log (hq _ ht), cosetDet_quad_eq g a ht]
    symm
    refine seqDet_replace (p := p + 1) (by omega) (fun j hj => ?_) ?_
    · simp [blockCol, concatSeq, show s 0 = 1 by omega, show s 1 = 1 by omega]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    · simp only [blockCol, Matrix.cons_val, show ¬p + 1 < p + s 0 by omega,
        show p + 1 < p + s 0 + s 1 by omega, show p + 1 < p + 2 by omega, if_true, if_false]
      refine Submodule.span_mono ?_ hv
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨l, hl, by simp [blockCol, show l < p + 2 by have := Set.mem_Iio.1 hl; omega]⟩

omit hq hq' in
/-- The flattenings of the two quadruples at the step `p`. -/
lemma pointFlattening_move_low {u : Fin 3 → ℕ} (hu : u 0 + u 1 + u 2 + p + 2 = n) :
    pointFlattening (moveLog p (Complex.log b) (g : Coset n) g' a) (0 : Fin 5).succAbove
        ![0, 0, u 0, u 1, u 2] =
      pointFlattening (fun t => Complex.log (cosetDet (quad (g' : Coset n) a) t)) id
        ![p, u 0, u 1, u 2] ∧
    pointFlattening (moveLog p (Complex.log b) (g : Coset n) g' a) (1 : Fin 5).succAbove
        ![0, 0, u 0, u 1, u 2] =
      pointFlattening (fun t => Complex.log (cosetDet (quad (g : Coset n) a) t)) id
        ![p, u 0, u 1, u 2] := by
  constructor <;> refine pairFlattening_congr 0 fun i j hij => ?_ <;>
    simp only [pairValue, id_eq, ite_self, add_zero]
  all_goals
    obtain ⟨h0, -, h2⟩ := pair_values (α := ![0, u 0, u 1, u 2]) hij
    set v : Fin 4 → ℕ := ![0, u 0, u 1, u 2] + Pi.single i 1 + Pi.single j 1 with hvd
    have hv4 : ![p, u 0, u 1, u 2] + Pi.single i 1 + Pi.single j 1 =
        ![p + v 0, v 1, v 2, v 3] := by
      rw [hvd]
      funext l; fin_cases l <;> simp [add_assoc, Matrix.vecHead, Matrix.vecTail]
    simp only [Fin.sum_univ_four, Matrix.cons_val] at h0 h2
    rw [hv4]
  · rw [show (![0, 0, u 0, u 1, u 2] : Fin 5 → ℕ) =
        Fin.insertNth (α := fun _ => ℕ) 0 0 ![0, u 0, u 1, u 2] by funext l; fin_cases l <;> rfl,
      ← insertNth_add_single, ← hvd, insertNth_zero_eq]
    by_cases hv0 : v 0 = 0
    · simp only [moveLog, Matrix.cons_val, hv0, if_true, add_zero]
      refine congrArg Complex.log (cosetDet_move hp hb h h1 hv a ?_ (by simp)).symm
      simp [Fin.sum_univ_four]
      omega
    · have : v 0 = 1 := by split_ifs at h0 <;> omega
      simp [moveLog, this]
  · rw [show (![0, 0, u 0, u 1, u 2] : Fin 5 → ℕ) =
        Fin.insertNth (α := fun _ => ℕ) 1 0 ![0, u 0, u 1, u 2] by funext l; fin_cases l <;> rfl,
      ← insertNth_add_single, ← hvd, insertNth_one_eq]
    simp [moveLog]

omit hq hq' in
/-- The flattenings of the two quadruples at the step `p + 1`. -/
lemma pointFlattening_move_high {u : Fin 3 → ℕ} (hu : u 0 + u 1 + u 2 + p + 3 = n) :
    pointFlattening (moveLog p (Complex.log b) (g : Coset n) g' a) (0 : Fin 5).succAbove
        (![0, 0, u 0, u 1, u 2] + Pi.single 0 1) =
      pointFlattening (fun t => Complex.log (cosetDet (quad (g : Coset n) a) t)) id
        ![p + 1, u 0, u 1, u 2] ∧
    pointFlattening (moveLog p (Complex.log b) (g : Coset n) g' a) (1 : Fin 5).succAbove
        (![0, 0, u 0, u 1, u 2] + Pi.single 1 1) =
      pointFlattening (fun t => Complex.log (cosetDet (quad (g' : Coset n) a) t)) id
        ![p + 1, u 0, u 1, u 2] := by
  constructor <;> refine pairFlattening_congr (Complex.log b) fun i j hij => ?_ <;>
    simp only [pairValue, id_eq]
  all_goals
    obtain ⟨h0, -, h2⟩ := pair_values (α := ![0, u 0, u 1, u 2]) hij
    set v : Fin 4 → ℕ := ![0, u 0, u 1, u 2] + Pi.single i 1 + Pi.single j 1 with hvd
    have hv4 : ![p + 1, u 0, u 1, u 2] + Pi.single i 1 + Pi.single j 1 =
        ![p + 1 + v 0, v 1, v 2, v 3] := by
      rw [hvd]
      funext l; fin_cases l <;> simp [add_assoc, Matrix.vecHead, Matrix.vecTail]
    simp only [Fin.sum_univ_four, Matrix.cons_val] at h0 h2
    rw [hv4]
  · rw [show (![0, 0, u 0, u 1, u 2] + Pi.single 0 1 : Fin 5 → ℕ) =
        Fin.insertNth (α := fun _ => ℕ) 0 1 ![0, u 0, u 1, u 2] by
          funext l; fin_cases l <;> simp,
      ← insertNth_add_single, ← hvd, insertNth_zero_eq]
    split_ifs at h0 ⊢ with hi
    · simp [moveLog, show v 0 = 1 by omega, add_comm (Complex.log b)]
    · simp [moveLog, show v 0 = 0 by omega]
  · rw [show (![0, 0, u 0, u 1, u 2] + Pi.single 1 1 : Fin 5 → ℕ) =
        Fin.insertNth (α := fun _ => ℕ) 1 1 ![0, u 0, u 1, u 2] by
          funext l; fin_cases l <;> simp <;> rfl,
      ← insertNth_add_single, ← hvd, insertNth_one_eq]
    split_ifs at h0 ⊢ with hi
    · simp only [moveLog, Matrix.cons_val, show v 0 = 1 by omega, one_ne_zero, if_false]
      rw [add_comm]
      congr 2
      refine (cosetDet_move hp hb h h1 hv a ?_ (by simp)).symm
      simp [Fin.sum_univ_four]
      omega
    · simp [moveLog, show v 0 = 0 by omega]

/-- All five configurations at the step `p` are flat. -/
lemma isFlat_move {u : Fin 3 → ℕ} (hu : u 0 + u 1 + u 2 + p + 2 = n) (i : Fin 5) :
    IsFlat (pointFlattening (moveLog p (Complex.log b) (g : Coset n) g' a) i.succAbove
      ![0, 0, u 0, u 1, u 2]) := by
  obtain ⟨e0, e1⟩ := pointFlattening_move_low hp hb h h1 hv hu
  set L := moveLog p (Complex.log b) (g : Coset n) g' a
  have H0 : IsFlat (pointFlattening L (0 : Fin 5).succAbove ![0, 0, u 0, u 1, u 2]) := by
    rw [e0]; exact isFlat_quad hq' (by simp [Fin.sum_univ_four]; omega)
  have H1 : IsFlat (pointFlattening L (1 : Fin 5).succAbove ![0, 0, u 0, u 1, u 2]) := by
    rw [e1]; exact isFlat_quad hq (by simp [Fin.sum_univ_four]; omega)
  have H3 : IsFlat (pointFlattening L (3 : Fin 5).succAbove ![0, 0, u 0, u 1, u 2]) := by
    refine isFlat_of_blockDet ![colSeq g.1, fun _ => colSeq g'.1 p,
        cosetCols (quad (g : Coset n) a) 1,
        concatSeq (u 1) (cosetCols (quad (g : Coset n) a) 2) (cosetCols (quad (g : Coset n) a) 3)]
      (α' := ![p, 0, u 0, u 1 + u 2]) (by simp [Fin.sum_univ_four]; omega) fun i j hij => ?_
    rw [exp_moveLog hp hb h hv hq hq']
    · refine congrArg₂ blockDet
        (by simp [Fin.ne_succAbove, Matrix.vecHead, Matrix.vecTail]) ?_
      funext l
      fin_cases l <;> fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [Fin.succAbove, Matrix.vecHead, Matrix.vecTail] <;> omega
    all_goals
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [Fin.sum_univ_five, Fin.succAbove, Matrix.vecHead, Matrix.vecTail] <;> omega
  exact isFlat_of_three (pairValue L ![0, 0, u 0, u 1, u 2]) H0 H1 H3 i

omit hq hq' in
/-- The sum of the two classes at the steps `p` and `p + 1`. -/
lemma cosetClass_sub_eq :
    cosetClass (quad (g' : Coset n) a) - cosetClass (quad (g : Coset n) a) =
      (∑ u ∈ Finset.Nat.antidiagonalTuple 3 (n - 2 - p), flatClass (pointFlattening
          (fun t => Complex.log (cosetDet (quad (g' : Coset n) a) t)) id ![p, u 0, u 1, u 2]) +
        ∑ u ∈ predTuples 3 (n - 2 - p), flatClass (pointFlattening
          (fun t => Complex.log (cosetDet (quad (g' : Coset n) a) t)) id
            ![p + 1, u 0, u 1, u 2])) -
      (∑ u ∈ Finset.Nat.antidiagonalTuple 3 (n - 2 - p), flatClass (pointFlattening
          (fun t => Complex.log (cosetDet (quad (g : Coset n) a) t)) id ![p, u 0, u 1, u 2]) +
        ∑ u ∈ predTuples 3 (n - 2 - p), flatClass (pointFlattening
          (fun t => Complex.log (cosetDet (quad (g : Coset n) a) t)) id
            ![p + 1, u 0, u 1, u 2])) := by
  rw [cosetClass, cosetClass, ← Finset.sum_sub_distrib,
    sum_antidiagonalTuple_two (p := p) (by omega), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  · abel
  intro α hα h0 h0'
  rw [sub_eq_zero]
  refine congrArg flatClass (pairFlattening_congr 0 fun i j hij => ?_)
  simp only [pairValue, id_eq, ite_self, add_zero]
  obtain ⟨e0, -, e2⟩ := pair_values (α := α) hij
  refine congrArg Complex.log (cosetDet_move hp hb h h1 hv a (by omega) ?_)
  split_ifs at e0 <;> omega

end Move

/-- A coordinate on a face, read on three of the four cosets. -/
lemma cosetDet_omit (z : Coset n) (a : Fin 3 → Coset n) {k w w' : ℕ} (hk : k + w + w' = n) :
    cosetDet (quad z a) ((0 : Fin 3).succ.insertNth (0 : ℕ) ![k, w, w']) =
        cosetDet (quad z ![a 1, a 2, a 2]) ![k, w, w', 0] ∧
      cosetDet (quad z a) ((1 : Fin 3).succ.insertNth (0 : ℕ) ![k, w, w']) =
        cosetDet (quad z ![a 0, a 2, a 2]) ![k, w, w', 0] ∧
      cosetDet (quad z a) ((2 : Fin 3).succ.insertNth (0 : ℕ) ![k, w, w']) =
        cosetDet (quad z ![a 0, a 1, a 1]) ![k, w, w', 0] := by
  have hs : ∑ i, (![k, w, w', 0] : Fin 4 → ℕ) i = n := by simp [Fin.sum_univ_four, hk]
  refine ⟨cosetDet_comp_perm (Equiv.swap 1 2 * Equiv.swap 2 3) (fun i => ?_)
      (fun i l hi hl hil => ?_) (fun i hi => ?_) hs,
    cosetDet_comp_perm (Equiv.swap 2 3) (fun i => ?_)
      (fun i l hi hl hil => ?_) (fun i hi => ?_) hs,
    cosetDet_comp_perm 1 (fun i => ?_)
      (fun i l hi hl hil => ?_) (fun i hi => ?_) hs⟩
  · fin_cases i <;> rfl
  · revert hi hl hil
    fin_cases i <;> fin_cases l <;> simp [Equiv.swap_apply_def]
  · revert hi
    fin_cases i <;> simp [Equiv.swap_apply_def]
  · fin_cases i <;> rfl
  · revert hi hl hil
    fin_cases i <;> fin_cases l <;> simp [Equiv.swap_apply_def]
  · revert hi
    fin_cases i <;> simp [Equiv.swap_apply_def]
  · fin_cases i <;> rfl
  · simpa using hil
  · revert hi
    fin_cases i <;> simp

/-- A face of the five configurations is the correction at two cosets. -/
lemma sum_face_eq {p : ℕ} (hp : p + 2 ≤ n) (β : ℂ) (y y' : Coset n) (a : Fin 3 → Coset n)
    (j : Fin 3) (r : Fin 2 → Coset n)
    (hr : ∀ z : Coset n, ∀ k w w' : ℕ, k + w + w' = n →
      cosetDet (quad z a) (j.succ.insertNth (0 : ℕ) ![k, w, w']) =
        cosetDet (quad z ![r 0, r 1, r 1]) ![k, w, w', 0]) :
    ∑ u ∈ Finset.Nat.antidiagonalTuple 3 (n - 2 - p), flatClass
        (pointFlattening (moveLog p β y y' a) j.succ.succ.succAbove ![0, 0, u 0, u 1, u 2]) -
      ∑ u ∈ predTuples 3 (n - 2 - p), flatClass (pointFlattening (moveLog p β y y' a)
        j.succ.succ.succAbove (![0, 0, u 0, u 1, u 2] + Pi.single j.succ.succ 1)) =
      moveTerm p β y y' (r 0) (r 1) := by
  have hface : ∀ u : Fin 3 → ℕ, ![0, 0, u 0, u 1, u 2] + Pi.single j.succ.succ 1 =
      ![0, 0, (u + Pi.single j 1 : Fin 3 → ℕ) 0, (u + Pi.single j 1 : Fin 3 → ℕ) 1,
        (u + Pi.single j 1 : Fin 3 → ℕ) 2] := by
    intro u
    funext l
    fin_cases l <;> fin_cases j <;> simp
  simp only [hface]
  rw [sum_antidiagonalTuple_sub j fun u => flatClass
    (pointFlattening (moveLog p β y y' a) j.succ.succ.succAbove ![0, 0, u 0, u 1, u 2])]
  refine Finset.sum_congr rfl fun α hα => congrArg flatClass ?_
  have hs : α 0 + α 1 = n - 2 - p := by
    simpa [Fin.sum_univ_two] using Finset.Nat.mem_antidiagonalTuple.1 hα
  refine pairFlattening_congr 0 fun i i' hii => ?_
  simp only [pairValue, id_eq, ite_self, add_zero]
  rw [show (![0, 0, (Fin.insertNth (α := fun _ => ℕ) j 0 α) 0,
      (Fin.insertNth (α := fun _ => ℕ) j 0 α) 1, (Fin.insertNth (α := fun _ => ℕ) j 0 α) 2] :
      Fin 5 → ℕ) = Fin.insertNth (α := fun _ => ℕ) j.succ.succ 0 ![0, 0, α 0, α 1] by
    funext l
    fin_cases l <;> fin_cases j <;> rfl, ← insertNth_add_single]
  obtain ⟨h0, h1, h2⟩ := pair_values (α := ![0, 0, α 0, α 1]) hii
  generalize ![0, 0, α 0, α 1] + Pi.single i 1 + Pi.single i' 1 = v at h0 h1 h2 ⊢
  simp only [Fin.sum_univ_four, Matrix.cons_val] at h0 h1 h2
  have hv0 : v 0 ≤ 1 := by split_ifs at h0 <;> omega
  have hr' : ∀ z k, k + v 2 + v 3 = n → cosetDet (quad z a)
      ![k, (Fin.insertNth (α := fun _ => ℕ) j 0 ![v 2, v 3]) 0,
        (Fin.insertNth (α := fun _ => ℕ) j 0 ![v 2, v 3]) 1,
        (Fin.insertNth (α := fun _ => ℕ) j 0 ![v 2, v 3]) 2] =
      cosetDet (quad z ![r 0, r 1, r 1]) ![k, v 2, v 3, 0] := fun z k hk => by
    rw [← hr z k _ _ hk]
    exact congrArg _ (funext fun l => by fin_cases l <;> fin_cases j <;> rfl)
  rw [show Fin.insertNth (α := fun _ => ℕ) j.succ.succ 0 v = ![v 0, v 1,
      (Fin.insertNth (α := fun _ => ℕ) j 0 ![v 2, v 3]) 0,
      (Fin.insertNth (α := fun _ => ℕ) j 0 ![v 2, v 3]) 1,
      (Fin.insertNth (α := fun _ => ℕ) j 0 ![v 2, v 3]) 2] by
    funext l
    fin_cases l <;> fin_cases j <;> rfl]
  generalize (Fin.insertNth (α := fun _ => ℕ) j 0 ![v 2, v 3]) = w at hr' ⊢
  simp only [moveLog, Matrix.cons_val]
  rcases Nat.eq_zero_or_pos (v 1) with hv1 | hv1
  · simp only [hv1, if_true]
    rw [hr' y (p + v 0) (by omega)]
  rcases Nat.eq_zero_or_pos (v 0) with hv0' | hv0'
  · simp only [hv1.ne', hv0', if_true, if_false]
    rw [hr' y' (p + 1) (by omega)]
  · simp only [hv1.ne', hv0'.ne', if_false]
    rw [hr' y (p + 2) (by omega)]

/-- The class of a quadruple changes under a move by a coboundary. -/
theorem cosetClass_move {g g' : SpecialLinearGroup (Fin n) ℂ} {p : ℕ} {b : ℂ}
    (hp : p + 2 ≤ n) (hb : b ≠ 0)
    (h : ∀ j, j ≠ p → j ≠ p + 1 → colSeq g'.1 j = colSeq g.1 j)
    (h1 : colSeq g'.1 (p + 1) = -b⁻¹ • colSeq g.1 p)
    (hv : colSeq g'.1 p - b • colSeq g.1 (p + 1) ∈
      Submodule.span ℂ (colSeq g.1 '' Set.Iio (p + 1)))
    {a : Fin 3 → Coset n}
    (hq : QuadGeneric (quad (g : Coset n) a)) (hq' : QuadGeneric (quad (g' : Coset n) a)) :
    cosetClass (quad (g' : Coset n) a) - cosetClass (quad (g : Coset n) a) +
        moveTerm p (Complex.log b) (g : Coset n) g' (a 1) (a 2) -
        moveTerm p (Complex.log b) (g : Coset n) g' (a 0) (a 2) +
        moveTerm p (Complex.log b) (g : Coset n) g' (a 0) (a 1) = 0 := by
  set y : Coset n := (g : Coset n) with hy
  set y' : Coset n := (g' : Coset n) with hy'
  set β := Complex.log b
  set L : (Fin 5 → ℕ) → ℂ := moveLog p β y y' a with hL
  have hsum : ∀ {u : Fin 3 → ℕ}, u ∈ Finset.Nat.antidiagonalTuple 3 (n - 2 - p) →
      u 0 + u 1 + u 2 + p + 2 = n := fun hu => by
    have := Finset.Nat.mem_antidiagonalTuple.1 hu
    rw [Fin.sum_univ_three] at this
    omega
  have hsum' : ∀ {u : Fin 3 → ℕ}, u ∈ predTuples 3 (n - 2 - p) →
      u 0 + u 1 + u 2 + p + 3 = n := fun hu => by
    have := mem_predTuples.1 hu
    rw [Fin.sum_univ_three] at this
    omega
  have hlow := fun u hu => pointFlattening_move_low hp hb h h1 hv
    (a := a) (u := u) (hsum hu)
  have hhigh := fun u hu => pointFlattening_move_high hp hb h h1 hv
    (a := a) (u := u) (hsum' hu)
  have key := sum_omit_eq_zero L (Finset.Nat.antidiagonalTuple 3 (n - 2 - p))
    (predTuples 3 (n - 2 - p)) (fun u => ![0, 0, u 0, u 1, u 2]) (fun u => ![0, 0, u 0, u 1, u 2])
    (fun u hu => isFlat_move hp hb h h1 hv hq hq' (hsum hu)) fun u hu i => by
      have hu' := hsum' hu
      have hshift : ∀ (j : Fin 3) (i : Fin 5), IsFlat (pointFlattening L i.succAbove
          (![0, 0, u 0, u 1, u 2] + Pi.single j.succ.succ 1)) := fun j i => by
        have := isFlat_move hp hb h h1 hv hq hq'
          (hsum (add_single_mem hu j)) i
        convert this using 2
        funext l
        fin_cases l <;> fin_cases j <;> simp
      fin_cases i
      · exact (hhigh u hu).1 ▸ isFlat_quad hq (by simp [Fin.sum_univ_four]; omega)
      · exact (hhigh u hu).2 ▸ isFlat_quad hq' (by simp [Fin.sum_univ_four]; omega)
      · exact hshift 0 2
      · exact hshift 1 3
      · exact hshift 2 4
  rw [Fin.sum_univ_five] at key
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul,
    neg_smul, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    show ((-1 : ℤ) ^ 3) = -1 by norm_num, show ((-1 : ℤ) ^ 4) = 1 by norm_num] at key
  rw [Finset.sum_congr rfl fun u hu => congrArg flatClass (hlow u hu).1,
    Finset.sum_congr rfl fun u hu => congrArg flatClass (hhigh u hu).1,
    Finset.sum_congr rfl fun u hu => congrArg flatClass (hlow u hu).2,
    Finset.sum_congr rfl fun u hu => congrArg flatClass (hhigh u hu).2,
    show (2 : Fin 5) = (0 : Fin 3).succ.succ from rfl,
    show (3 : Fin 5) = (1 : Fin 3).succ.succ from rfl,
    show (4 : Fin 5) = (2 : Fin 3).succ.succ from rfl,
    sum_face_eq hp β y y' a 0 ![a 1, a 2] (fun z k w w' hk => ?_),
    sum_face_eq hp β y y' a 1 ![a 0, a 2] (fun z k w w' hk => ?_),
    sum_face_eq hp β y y' a 2 ![a 0, a 1] (fun z k w w' hk => ?_)] at key
  · rw [cosetClass_sub_eq hp hb h h1 hv, ← key]
    simp only [Matrix.cons_val]
    abel
  · exact (cosetDet_omit z a hk).2.2
  · exact (cosetDet_omit z a hk).2.1
  · exact (cosetDet_omit z a hk).1

/-! ### Galleries -/

/-- The elements fixing two cosets. -/
def pairStabilizer (y₀ y₁ : Coset n) : Set (SpecialLinearGroup (Fin n) ℂ) :=
  {h | h • y₀ = y₀ ∧ h • y₁ = y₁}

/-- The classes of the quadruples through `y` and `y'` differ by a coboundary invariant under
`H`, as soon as finitely many quadruples are generic. -/
def Homologous (H : Set (SpecialLinearGroup (Fin n) ℂ)) (y y' : Coset n) : Prop :=
  ∃ (S : Finset (Coset n)) (ψ : Coset n → Coset n → ExtendedBloch.PreBlochGroup),
    (∀ h ∈ H, ∀ a b, ψ (h • a) (h • b) = ψ a b) ∧
    ∀ a : Fin 3 → Coset n, (∀ s ∈ S, QuadGeneric (quad s a)) →
      cosetClass (quad y' a) - cosetClass (quad y a) + ψ (a 1) (a 2) - ψ (a 0) (a 2) +
        ψ (a 0) (a 1) = 0

lemma Homologous.refl (H : Set (SpecialLinearGroup (Fin n) ℂ)) (y : Coset n) :
    Homologous H y y :=
  ⟨∅, 0, fun _ _ _ _ => rfl, fun _ _ => by simp⟩

lemma Homologous.trans {H : Set (SpecialLinearGroup (Fin n) ℂ)} {x y z : Coset n}
    (h : Homologous H x y) (h' : Homologous H y z) : Homologous H x z := by
  classical
  obtain ⟨S, ψ, hψ, e⟩ := h
  obtain ⟨S', ψ', hψ', e'⟩ := h'
  refine ⟨S ∪ S', fun a b => ψ a b + ψ' a b, fun k hk a b => by simp only [hψ k hk, hψ' k hk],
    fun a ha => ?_⟩
  have h₁ := e a fun s hs => ha s (Finset.mem_union_left _ hs)
  have h₂ := e' a fun s hs => ha s (Finset.mem_union_right _ hs)
  simp only
  calc _ = (cosetClass (quad y a) - cosetClass (quad x a) + ψ (a 1) (a 2) - ψ (a 0) (a 2) +
        ψ (a 0) (a 1)) + (cosetClass (quad z a) - cosetClass (quad y a) + ψ' (a 1) (a 2) -
        ψ' (a 0) (a 2) + ψ' (a 0) (a 1)) := by abel
    _ = 0 := by rw [h₁, h₂, add_zero]

/-- `y'` is `y` scaled by `d`: the coordinates through `y'` are those through `y` times the
products of the first numbers of `d`. -/
def IsScaled (y y' : Coset n) (d : ℕ → ℂ) : Prop :=
  ∀ (q : Fin 4 → Coset n) (i : Fin 4) (t : Fin 4 → ℕ), q i = y → ∑ l, t l = n →
    cosetDet (Function.update q i y') t = (∏ j ∈ Finset.range (t i), d j) * cosetDet q t

lemma seqDet_scale {U V : ℕ → Fin n → ℂ} {D : ℕ → ℂ}
    (h : ∀ k < n, V k - D k • U k ∈ Submodule.span ℂ (U '' Set.Iio k)) :
    seqDet V = (∏ k ∈ Finset.range n, D k) * seqDet U := by
  suffices ∀ j ≤ n, seqDet V =
      (∏ k ∈ Finset.range j, D k) * seqDet (fun k => if k < j then U k else V k) by
    rw [this n le_rfl, seqDet_congr (U := fun k => if k < n then U k else V k) (V := U)
      fun k hk => if_pos hk]
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [ih (by omega), Finset.prod_range_succ, mul_assoc]
    congr 1
    refine seqDet_replace (p := j) (by omega) (fun k hk => ?_) ?_
    · split_ifs <;> first | rfl | omega
    · simp only [lt_irrefl, if_false, show j < j + 1 by omega, if_true]
      refine Submodule.span_mono ?_ (h j (by omega))
      rintro _ ⟨l, hl, rfl⟩
      have hl' : l < j := hl
      exact ⟨l, hl, if_pos (by omega)⟩

lemma prod_blockCol (e : Fin 4 → ℕ → ℂ) (t : Fin 4 → ℕ) :
    ∏ k ∈ Finset.range (∑ l, t l), blockCol e t k = ∏ l, ∏ j ∈ Finset.range (t l), e l j := by
  obtain ⟨h0, h1, h2, h3⟩ := blockStart_values t
  have hb : ∀ l, ∀ j ∈ Finset.range (t l), blockCol e t (blockStart t l + j) = e l j :=
    fun l j hj => blockCol_start_add e (Finset.mem_range.1 hj)
  rw [Fin.sum_univ_four, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
    Fin.prod_univ_four]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
  · exact Finset.prod_congr rfl fun j hj => by rw [← hb 0 j hj, h0, zero_add]
  · exact Finset.prod_congr rfl fun j hj => by rw [← hb 1 j hj, h1]
  · exact Finset.prod_congr rfl fun j hj => by rw [← hb 2 j hj, h2]
  · exact Finset.prod_congr rfl fun j hj => by rw [← hb 3 j hj, h3]

lemma isScaled_of_triangular {g g' : SpecialLinearGroup (Fin n) ℂ} {d : ℕ → ℂ}
    (h : ∀ j < n, colSeq g'.1 j - d j • colSeq g.1 j ∈
      Submodule.span ℂ (colSeq g.1 '' Set.Iio j)) :
    IsScaled (g : Coset n) g' d := by
  classical
  intro q i t hq ht
  let A : Fin 4 → SpecialLinearGroup (Fin n) ℂ := Function.update (fun l => (q l).out) i g
  let A' : Fin 4 → SpecialLinearGroup (Fin n) ℂ := Function.update (fun l => (q l).out) i g'
  have hA : ∀ l, (A l : Coset n) = q l := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · simp [A, hq]
    · simp [A, Function.update_of_ne hl]
  have hA' : ∀ l, (A' l : Coset n) = Function.update q i (g' : Coset n) l := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · simp [A']
    · simp [A', Function.update_of_ne hl]
  rw [← cosetDet_eq (fun l _ => hA l) ht, ← cosetDet_eq (fun l _ => hA' l) ht]
  set e : Fin 4 → ℕ → ℂ := fun l => if l = i then d else 1 with he
  have hprod : ∏ j ∈ Finset.range (t i), d j = ∏ k ∈ Finset.range n, blockCol e t k := by
    conv_rhs => rw [← ht, prod_blockCol]
    rw [Finset.prod_eq_single i (fun l _ hl => by simp [he, hl]) (by simp)]
    simp [he]
  rw [hprod]
  refine seqDet_scale fun k hk => ?_
  obtain ⟨l, j, hj, rfl⟩ := exists_start_add (ht.symm ▸ hk)
  rw [blockCol_start_add _ hj, blockCol_start_add _ hj, blockCol_start_add _ hj]
  rcases eq_or_ne l i with rfl | hl
  · have hjn : j < n :=
      lt_of_lt_of_le hj (ht ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    simp only [A, A', he, Function.update_self, if_true]
    refine Submodule.span_mono ?_ (h j hjn)
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x < j := hx
    refine ⟨blockStart t l + x, show _ < blockStart t l + j by omega, ?_⟩
    show blockCol _ t _ = _
    rw [blockCol_start_add _ (hx'.trans hj)]
    simp
  · simp [A, A', he, hl]

lemma mem_span_image_succ {U : ℕ → Fin n → ℂ} {v : Fin n → ℂ} {j : ℕ}
    (h : v ∈ Submodule.span ℂ (U '' Set.Iio (j + 1))) :
    ∃ b : ℂ, v - b • U j ∈ Submodule.span ℂ (U '' Set.Iio j) := by
  rw [show Set.Iio (j + 1) = insert j (Set.Iio j) by ext x; simp, Set.image_insert_eq,
    Submodule.mem_span_insert] at h
  obtain ⟨b, w, hw, rfl⟩ := h
  exact ⟨b, by simpa using hw⟩

lemma smul_coset_eq {h g : SpecialLinearGroup (Fin n) ℂ} (hf : h • (g : Coset n) = g) :
    ∀ j < n, h.1.mulVec (colSeq g.1 j) - colSeq g.1 j ∈
      Submodule.span ℂ (colSeq g.1 '' Set.Iio j) := by
  intro j hj
  have := coset_eq_iff.1 (show (g : Coset n) = ((h * g : SpecialLinearGroup (Fin n) ℂ) : Coset n)
    from hf.symm) j hj
  rwa [SpecialLinearGroup.coe_mul, colSeq_mul] at this

/-- One step of the gallery: the column `i` of `g'` is brought one step down in `g`. -/
lemma exists_move (g g' : SpecialLinearGroup (Fin n) ℂ) {i p : ℕ} (hip : i ≤ p) (hp : p + 2 ≤ n)
    {b : ℂ} (hb : b ≠ 0)
    (hv : colSeq g'.1 i - b • colSeq g.1 (p + 1) ∈
      Submodule.span ℂ (colSeq g.1 '' Set.Iio (p + 1)))
    (hag : ∀ j < i, colSeq g'.1 j ∈ Submodule.span ℂ (colSeq g.1 '' Set.Iio (j + 1))) :
    ∃ g'' : SpecialLinearGroup (Fin n) ℂ,
      Homologous (pairStabilizer (g : Coset n) g') (g : Coset n) g'' ∧
      pairStabilizer (g : Coset n) g' ⊆ pairStabilizer (g'' : Coset n) g' ∧
      colSeq g''.1 p = colSeq g'.1 i ∧ ∀ j < p, colSeq g''.1 j = colSeq g.1 j := by
  classical
  set U := colSeq g.1 with hU
  set v := colSeq g'.1 i
  set V : ℕ → Fin n → ℂ := fun j => if j = p then v else if j = p + 1 then -b⁻¹ • U p else U j
    with hV
  have hdet : seqDet V = 1 := by
    rw [seqDet_move (U := U) hp hb (fun j h₁ h₂ => by simp [hV, h₁, h₂]) (by simp [hV])
      (by simpa [hV] using hv), seqDet_colSeq, SpecialLinearGroup.det_coe]
  let g'' : SpecialLinearGroup (Fin n) ℂ :=
    ⟨Matrix.of fun r (k : Fin n) => V k r, hdet⟩
  have hcol : ∀ j, colSeq g''.1 j = V j := by
    intro j
    by_cases hj : j < n
    · ext r
      rw [colSeq_apply _ hj]
      rfl
    · have h₁ : j ≠ p := by omega
      have h₂ : j ≠ p + 1 := by omega
      simp [colSeq, hj, hV, hU, h₁, h₂]
  have hfix : ∀ h ∈ pairStabilizer (g : Coset n) g', h • (g'' : Coset n) = g'' := by
    rintro h ⟨hy, hy'⟩
    refine (coset_eq_iff (g := g'') (g' := h * g'').2 fun j hj => ?_).symm
    rw [SpecialLinearGroup.coe_mul, colSeq_mul, show colSeq g''.1 = V from funext hcol]
    have hlow : ∀ k ≤ p, Submodule.span ℂ (U '' Set.Iio k) ≤
        Submodule.span ℂ (V '' Set.Iio k) := fun k hk => Submodule.span_mono (by
      rintro _ ⟨l, hl, rfl⟩
      have hl' : l < k := hl
      exact ⟨l, hl, by simp [hV, show l ≠ p by omega, show l ≠ p + 1 by omega]⟩)
    rcases eq_or_ne j p with rfl | hjp
    · rw [show V j = v by simp [hV]]
      have h1 := smul_coset_eq hy' i (by omega)
      refine Submodule.span_le.2 ?_ h1
      rintro _ ⟨l, hl, rfl⟩
      have hl' : l < i := hl
      exact hlow j le_rfl (Submodule.span_mono (Set.image_mono (fun x hx => by
        simp only [Set.mem_Iio] at hx ⊢; omega)) (hag l hl'))
    rcases eq_or_ne j (p + 1) with rfl | hjp1
    · rw [show V (p + 1) = -b⁻¹ • U p by simp [hV], Matrix.mulVec_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_mono fun x hx => ?_)
        (hlow p le_rfl (smul_coset_eq hy p (by omega))))
      simp only [Set.mem_Iio] at hx ⊢; omega
    rw [show V j = U j by simp [hV, hjp, hjp1]]
    rcases Nat.lt_or_ge j p with hjl | hjg
    · exact hlow j hjl.le (smul_coset_eq hy j hj)
    have hp2 : p + 1 < j := by omega
    have hUp : U p ∈ Submodule.span ℂ (V '' Set.Iio j) := by
      have := Submodule.smul_mem (Submodule.span ℂ (V '' Set.Iio j)) (-b)
        (Submodule.subset_span ⟨p + 1, hp2, rfl⟩)
      simpa [hV, smul_smul, hb] using this
    have hpast : Submodule.span ℂ (U '' Set.Iio (p + 1)) ≤
        Submodule.span ℂ (V '' Set.Iio j) := Submodule.span_le.2 <| by
      rintro _ ⟨l, hl, rfl⟩
      have hl' : l < p + 1 := hl
      rcases eq_or_ne l p with rfl | hlp
      · exact hUp
      · exact Submodule.subset_span
          ⟨l, show l < j by omega, by simp [hV, hlp, show l ≠ p + 1 by omega]⟩
    refine Submodule.span_le.2 ?_ (smul_coset_eq hy j hj)
    rintro _ ⟨l, hl, rfl⟩
    have hl' : l < j := hl
    rcases Nat.lt_or_ge l (p + 1) with hlp | hlp
    · exact hpast (Submodule.subset_span ⟨l, hlp, rfl⟩)
    rcases eq_or_ne l (p + 1) with rfl | hlp1
    · have hvV : v ∈ Submodule.span ℂ (V '' Set.Iio j) :=
        Submodule.subset_span ⟨p, show p < j by omega, by simp [hV]⟩
      have := Submodule.smul_mem _ b⁻¹ (sub_mem hvV (hpast hv))
      rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hb, one_smul] at this
    · exact Submodule.subset_span ⟨l, hl, by simp [hV, hU, show l ≠ p by omega, hlp1]⟩
  refine ⟨g'', ?_, fun h hh => ⟨hfix h hh, hh.2⟩, by simp [hcol, hV],
    fun j hj => by simp [hcol, hV, hj.ne, show j ≠ p + 1 by omega, hU]⟩
  refine ⟨{(g : Coset n), (g'' : Coset n)}, moveTerm p (Complex.log b) (g : Coset n) g'',
    fun h hh a c => moveTerm_smul hp hh.1 (hfix h hh) a c, fun a ha => ?_⟩
  refine cosetClass_move hp hb (fun j h₁ h₂ => by simp [hcol, hV, h₁, h₂, hU])
    (by simp [hcol, hV, hU]) ?_ (ha _ (by simp)) (ha _ (by simp))
  simpa [hcol, hV] using hv

/-- The gallery: any coset is reached from another up to a scaling, by moves whose corrections are
invariant under what fixes both. -/
theorem exists_homologous_scaled (y₀ y₁ : Coset n) :
    ∃ (y : Coset n) (d : ℕ → ℂ), IsScaled y y₁ d ∧ (∀ h ∈ pairStabilizer y₀ y₁, h • y = y) ∧
      Homologous (pairStabilizer y₀ y₁) y₀ y := by
  induction y₀ using QuotientGroup.induction_on with | _ g₀ => ?_
  induction y₁ using QuotientGroup.induction_on with | _ g' => ?_
  set H := pairStabilizer (g₀ : Coset n) g'
  suffices ∀ i ≤ n, ∃ g : SpecialLinearGroup (Fin n) ℂ,
      H ⊆ pairStabilizer (g : Coset n) g' ∧ Homologous H (g₀ : Coset n) g ∧
      ∀ j < i, colSeq g'.1 j ∈ Submodule.span ℂ (colSeq g.1 '' Set.Iio (j + 1)) by
    obtain ⟨g, hg, hh, htri⟩ := this n le_rfl
    have hd : ∀ j, ∃ b : ℂ, j < n → colSeq g'.1 j - b • colSeq g.1 j ∈
        Submodule.span ℂ (colSeq g.1 '' Set.Iio j) := fun j => by
      by_cases hj : j < n
      · obtain ⟨b, hb⟩ := mem_span_image_succ (htri j hj)
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose d hd using hd
    exact ⟨(g : Coset n), d, isScaled_of_triangular hd, fun h hh' => (hg hh').1, hh⟩
  intro i
  induction i with
  | zero => exact fun _ => ⟨g₀, subset_rfl, Homologous.refl H _, fun j hj => by omega⟩
  | succ i ih =>
    intro hi
    obtain ⟨g, hg, hh, hag⟩ := ih (by omega)
    suffices ∀ r (g : SpecialLinearGroup (Fin n) ℂ), H ⊆ pairStabilizer (g : Coset n) g' →
        Homologous H (g₀ : Coset n) g →
        (∀ j < i, colSeq g'.1 j ∈ Submodule.span ℂ (colSeq g.1 '' Set.Iio (j + 1))) →
        i + r < n → colSeq g'.1 i ∈ Submodule.span ℂ (colSeq g.1 '' Set.Iio (i + r + 1)) →
        ∃ g : SpecialLinearGroup (Fin n) ℂ,
          H ⊆ pairStabilizer (g : Coset n) g' ∧ Homologous H (g₀ : Coset n) g ∧
          ∀ j < i + 1, colSeq g'.1 j ∈ Submodule.span ℂ (colSeq g.1 '' Set.Iio (j + 1)) by
      refine this (n - 1 - i) g hg hh hag (by omega) ?_
      obtain ⟨x, hx⟩ := exists_sum_eq_of_isUnit_seqDet (U := colSeq g.1)
        (by rw [seqDet_colSeq, SpecialLinearGroup.det_coe]; exact isUnit_one) (colSeq g'.1 i)
      rw [← hx]
      exact sum_mem fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨k, show (k : ℕ) < _ by omega, rfl⟩)
    intro r
    induction r with
    | zero =>
      intro g hg hh hag _ hmem
      refine ⟨g, hg, hh, fun j hj => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · simpa using hmem
      · exact hag j (by omega)
    | succ r ihr =>
      intro g hg hh hag hlt hmem
      obtain ⟨b, hb⟩ := mem_span_image_succ hmem
      rcases eq_or_ne b 0 with rfl | hb0
      · exact ihr g hg hh hag (by omega) (by simpa [Nat.add_assoc] using hb)
      obtain ⟨g'', hh'', hg'', hcol, hlow⟩ := exists_move g g' (i := i) (p := i + r) (by omega)
        (by omega) hb0 (by simpa [Nat.add_assoc] using hb) hag
      refine ihr g'' (hg.trans hg'') (hh.trans ?_) (fun j hj => ?_) (by omega) ?_
      · obtain ⟨S, ψ, hψ, e⟩ := hh''
        exact ⟨S, ψ, fun h hh => hψ h (hg hh), e⟩
      · refine Submodule.span_mono ?_ (hag j hj)
        rintro _ ⟨l, hl, rfl⟩
        have hl' : l < j + 1 := hl
        exact ⟨l, hl, hlow l (by omega)⟩
      · rw [← hcol]
        exact Submodule.subset_span ⟨i + r, show i + r < i + r + 1 by omega, rfl⟩

end Ptolemy

end
