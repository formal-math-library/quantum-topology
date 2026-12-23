/-
The decorated triangle with given logarithms of Ptolemy coordinates.
-/
import Canon.Lemmas.Ptolemy.Hexagon.Smooth
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A model of the decorated triangle

For logarithms `l` of the Ptolemy coordinates of a triangle, six corner frames that depend
smoothly on `l`, with the frame at `0` towards `1` the identity. Three matrices with these
minors have as corner frames the translates of the six by their own frame at `0` towards `1`.

## Main definitions

* `Ptolemy.FaceIndex`, `Ptolemy.faceLog`: the coordinates of a triangle.
* `Ptolemy.HasLogMinors`: three matrices with given logarithms of minors.
* `Ptolemy.faceFrame`: the six frames.

## Main results

* `Ptolemy.contDiff_faceFrame`, `Ptolemy.faceFrame_swap`, `Ptolemy.hasLogMinors_faceFrame`.
* `Ptolemy.pairFrame_eq_mul_faceFrame`: uniqueness up to translation.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff

namespace Ptolemy

open Jet

/-- The non-vertex integral points of the triangle of size `n`. -/
structure FaceIndex (n : ℕ) where
  /-- The three entries. -/
  val : Fin 3 → ℕ
  /-- They sum to `n` and none is `n`. -/
  property : ∑ i, val i = n ∧ ∀ i, val i ≠ n

variable {n : ℕ}

instance : Fintype (FaceIndex n) :=
  Fintype.ofInjective
    (fun t i => (⟨t.val i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans t.property.1.le)⟩ :
        Fin (n + 1)))
    fun ⟨t, _⟩ ⟨s, _⟩ h => by
      obtain rfl : t = s := funext fun i => congrArg Fin.val (congrFun h i)
      rfl

/-- The logarithm at a point of the triangle, zero at the vertices. -/
def faceLog (l : FaceIndex n → ℂ) (t : Fin 3 → ℕ) : ℂ :=
  if h : ∑ i, t i = n ∧ ∀ i, t i ≠ n then l ⟨t, h⟩ else 0

lemma faceLog_single (l : FaceIndex n → ℂ) (i : Fin 3) : faceLog l (Pi.single i n) = 0 :=
  dif_neg fun h => h.2 i (by simp)

/-- The ratios of consecutive coordinates on the side from `i` to `j`, with signs. -/
def sideRatio (l : FaceIndex n → ℂ) (i j : Fin 3) (k : Fin n) : ℂ :=
  (-1) ^ (k : ℕ) * Complex.exp (faceLog l (Pi.single i (n - k - 1) + Pi.single j ((k : ℕ) + 1)) -
    faceLog l (Pi.single i (n - k) + Pi.single j (k : ℕ)))

lemma sideRatio_ne_zero (l : FaceIndex n → ℂ) (i j : Fin 3) (k : Fin n) :
    sideRatio l i j k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (Complex.exp_ne_zero _)

/-- Three matrices whose minors are the exponentials of `l`. -/
def HasLogMinors (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (l : FaceIndex n → ℂ) : Prop :=
  ∀ t : Fin 3 → ℕ, ∑ i, t i = n →
    tripleDet (colSeq (A 0)) (colSeq (A 1)) (colSeq (A 2)) (t 0) (t 1) (t 2) =
      Complex.exp (faceLog l t)

namespace HasLogMinors

variable {A : Fin 3 → Matrix (Fin n) (Fin n) ℂ} {l : FaceIndex n → ℂ} (h : HasLogMinors A l)

include h

lemma det_eq_one (i : Fin 3) : (A i).det = 1 := by
  have := h (Pi.single i n) (by simp)
  rw [faceLog_single, Complex.exp_zero] at this
  fin_cases i <;>
    simpa [tripleDet_all_left, tripleDet_all_middle, tripleDet_all_right, seqDet_colSeq] using this

lemma pairDet_eq {i j : Fin 3} (hij : i < j) {a b : ℕ} (hab : a + b = n) :
    pairDet (A i) (A j) a b = Complex.exp (faceLog l (Pi.single i a + Pi.single j b)) := by
  rw [← h _ (by simp [Finset.sum_add_distrib, hab])]
  fin_cases i <;> fin_cases j <;> simp_all
  · exact tripleDet_congr hab (fun _ _ => rfl) (fun _ _ => rfl) (by simp)
  · refine (blockDet_comp_perm (Equiv.swap 1 2) (fun l => ?_) (fun l l' hl hl' hll' => ?_)
      (fun l x hx => ?_) (by simpa [Fin.sum_univ_four] using hab)).symm
    · fin_cases l <;> simp [Equiv.swap_apply_def]
    · fin_cases l <;> fin_cases l' <;> simp_all [Equiv.swap_apply_def]
    · fin_cases l <;> simp_all [Equiv.swap_apply_def]
  · obtain ⟨φ, h0, h1, h2, h3⟩ :
        ∃ φ : Equiv.Perm (Fin 4), φ 0 = 1 ∧ φ 1 = 2 ∧ φ 2 = 0 ∧ φ 3 = 3 := by decide
    refine (blockDet_comp_perm φ (fun l => ?_) (fun l l' hl hl' hll' => ?_)
      (fun l x hx => ?_) (by simpa [Fin.sum_univ_four] using hab)).symm
    · fin_cases l <;> simp [h0, h1, h2, h3]
    · fin_cases l <;> fin_cases l' <;> simp_all
    · fin_cases l <;> simp_all

lemma pairDet_ne_zero {i j : Fin 3} (hij : i ≠ j) {a b : ℕ} (hab : a + b = n) :
    pairDet (A i) (A j) a b ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h' | h'
  · rw [h.pairDet_eq h' hab]
    exact Complex.exp_ne_zero _
  · exact pairDet_swap_ne_zero (fun a b hab => by
      rw [h.pairDet_eq h' hab]; exact Complex.exp_ne_zero _) a b hab

lemma pairFrame_swap_eq {i j : Fin 3} (hij : i < j) :
    pairFrame (A j) (A i) = pairFrame (A i) (A j) * antiDiag (sideRatio l i j) := by
  rw [pairFrame_swap fun a b hab => h.pairDet_ne_zero hij.ne hab]
  congr 2
  funext k
  have := k.2
  rw [sideRatio, Complex.exp_sub, h.pairDet_eq hij (by omega), h.pairDet_eq hij (by omega),
    mul_div_assoc]

end HasLogMinors

lemma pairFrame_one_antiDiag (v : Fin n → ℂ) (hv : ∀ k, v k ≠ 0)
    (hgen : ∀ a b, a + b = n → pairDet 1 (antiDiag v) a b ≠ 0) :
    pairFrame 1 (antiDiag v) = 1 := by
  refine (eq_pairFrame hgen 1 (fun r _ => by simp) fun r hr => ?_).symm
  let k : Fin n := Fin.rev ⟨r, hr⟩
  have : colSeq 1 r = (v k)⁻¹ • colSeq (antiDiag v) k := by
    rw [colSeq_antiDiag, smul_smul, inv_mul_cancel₀ (hv k), one_smul]
    simp [k]
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ?_, rfl⟩)
  show (k : ℕ) < n - r
  simp [k]; omega

lemma pairDet_one_antiDiag (v : Fin n → ℂ) (D : ℕ → ℕ → ℂ) (h0 : D n 0 = 1)
    (hv : ∀ k : Fin n, (-1) ^ (k : ℕ) * v k * D (n - k) k = D (n - k - 1) ((k : ℕ) + 1))
    {a b : ℕ} (hab : a + b = n) : pairDet 1 (antiDiag v) a b = D a b := by
  induction b generalizing a with
  | zero =>
    obtain rfl : a = n := by omega
    rw [pairDet, tripleDet_all_left, seqDet_colSeq, det_one, h0]
  | succ b ih =>
    have hn : 0 < n := by omega
    have hk : b < n := by omega
    have h1 := ih (a := a + 1) (by omega)
    rw [pairDet, tripleDet_succ_left _ _ _ hn (by omega)] at h1
    have e : colSeq (antiDiag v) b = v ⟨b, hk⟩ • colSeq (1 : Matrix (Fin n) (Fin n) ℂ) a := by
      rw [colSeq_antiDiag v ⟨b, hk⟩]
      congr 2
      simp; omega
    rw [pairDet, tripleDet_succ_middle _ _ _ hn (by omega), e, map_smul, smul_eq_mul,
      pow_add]
    have h2 := hv ⟨b, hk⟩
    dsimp only at h2
    rw [show n - b - 1 = a by omega, show n - b = a + 1 by omega] at h2
    rw [← h2, ← h1]
    ring

lemma contDiff_faceLog (t : Fin 3 → ℕ) :
    ContDiff ℝ ∞ fun l : FaceIndex n → ℂ => faceLog l t := by
  simp only [faceLog]
  split_ifs
  · exact contDiff_apply ℝ ℂ _
  · exact contDiff_const

lemma contDiff_sideRatio (i j : Fin 3) (k : Fin n) :
    ContDiff ℝ ∞ fun l : FaceIndex n → ℂ => sideRatio l i j k :=
  contDiff_const.mul ((contDiff_faceLog _).sub (contDiff_faceLog _)).cexp

lemma exists_contDiff_faceRep : ∃ A : (FaceIndex n → ℂ) → Fin 3 → Matrix (Fin n) (Fin n) ℂ,
    (∀ i r c, ContDiff ℝ ∞ fun l => A l i r c) ∧ (∀ l, HasLogMinors (A l) l) ∧
      ∀ l, pairFrame (A l 0) (A l 1) = 1 := by
  let Q : (FaceIndex n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun l => antiDiag (sideRatio l 0 1)
  let D : (FaceIndex n → ℂ) → ℕ → ℕ → ℂ := fun l a b =>
    Complex.exp (faceLog l (Pi.single 0 a + Pi.single 1 b))
  have hQs : ∀ r c, ContDiff ℝ ∞ fun l => Q l r c := fun r c => by
    simp only [Q, antiDiag, submatrix_apply, diagonal_apply]
    split_ifs
    · exact contDiff_sideRatio _ _ _
    · exact contDiff_const
  have hQ : ∀ l a b, a + b = n → pairDet 1 (Q l) a b = D l a b := fun l a b hab => by
    refine pairDet_one_antiDiag _ _ (by simp [D, faceLog_single]) (fun k => ?_) hab
    simp only [D, sideRatio, Complex.exp_sub]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  obtain ⟨C, hCs, hC⟩ := exists_contDiff_triple (A := fun _ => colSeq 1)
    (B := fun l => colSeq (Q l))
    (fun k i => contDiff_const) (contDiff_colSeq hQs)
    (fun l a b m => Complex.exp (faceLog l ![a, b, m]))
    (fun a b m => (contDiff_faceLog _).cexp) (fun l a b m _ => Complex.exp_ne_zero _)
    (fun l a b hab => (hQ l a b hab).trans (congrArg (fun t => Complex.exp (faceLog l t))
      (by funext i; fin_cases i <;> simp)))
  refine ⟨fun l => ![1, Q l, Matrix.of fun r (c : Fin n) => C l c r], fun i r c => ?_,
    fun l t ht => ?_, fun l => ?_⟩
  · fin_cases i
    · exact contDiff_const
    · exact hQs r c
    · exact hCs _ _
  · have ht' : t 0 + t 1 + t 2 = n := by rw [← ht, Fin.sum_univ_three]
    rw [show t = ![t 0, t 1, t 2] by funext i; fin_cases i <;> rfl]
    refine Eq.trans ?_ (hC l _ _ _ ht')
    refine tripleDet_congr ht' (fun _ _ => rfl) (fun _ _ => rfl) fun k hk => ?_
    funext r
    have hk' : k < n := by simp at hk; omega
    simp [colSeq_apply _ hk']
  · refine pairFrame_one_antiDiag _ (sideRatio_ne_zero l 0 1) fun a b hab => ?_
    rw [hQ l a b hab]
    exact Complex.exp_ne_zero _

/-- Representatives of the three cosets of the model. -/
def faceRep (l : FaceIndex n → ℂ) : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
  exists_contDiff_faceRep.choose l

lemma hasLogMinors_faceRep (l : FaceIndex n → ℂ) : HasLogMinors (faceRep l) l :=
  exists_contDiff_faceRep.choose_spec.2.1 l

/-- The frame of the model at `i` towards `j`. -/
def faceFrame (l : FaceIndex n → ℂ) (i j : Fin 3) : Matrix (Fin n) (Fin n) ℂ :=
  pairFrame (faceRep l i) (faceRep l j)

theorem faceFrame_zero_one (l : FaceIndex n → ℂ) : faceFrame l 0 1 = 1 :=
  exists_contDiff_faceRep.choose_spec.2.2 l

theorem contDiff_faceFrame {i j : Fin 3} (hij : i ≠ j) (r c : Fin n) :
    ContDiff ℝ ∞ fun l : FaceIndex n → ℂ => faceFrame l i j r c :=
  contDiff_pairFrame (exists_contDiff_faceRep.choose_spec.1 i)
    (exists_contDiff_faceRep.choose_spec.1 j)
    (fun l _ _ h => (hasLogMinors_faceRep l).pairDet_ne_zero hij h) r c

theorem det_faceFrame (l : FaceIndex n → ℂ) (i j : Fin 3) : (faceFrame l i j).det = 1 := by
  rw [faceFrame, det_pairFrame, (hasLogMinors_faceRep l).det_eq_one]

theorem sameCoset_faceFrame (l : FaceIndex n → ℂ) (i j k : Fin 3) :
    SameCoset (faceFrame l i j) (faceFrame l i k) :=
  (pairFrame_sameCoset _ _).symm.trans (pairFrame_sameCoset _ _)

theorem faceFrame_swap (l : FaceIndex n → ℂ) {i j : Fin 3} (hij : i < j) :
    faceFrame l j i = faceFrame l i j * antiDiag (sideRatio l i j) :=
  (hasLogMinors_faceRep l).pairFrame_swap_eq hij

/-- One frame at each vertex has the minors `exp l`. -/
theorem hasLogMinors_faceFrame (l : FaceIndex n → ℂ) (j : Fin 3 → Fin 3) :
    HasLogMinors (fun i => faceFrame l i (j i)) l := fun t ht =>
  (blockDet_colSeq_congr (pairFrame_sameCoset _ _) (pairFrame_sameCoset _ _)
    (pairFrame_sameCoset _ _) (by rw [← ht, Fin.sum_univ_three])).trans
      (hasLogMinors_faceRep l t ht)

/-- Two representatives with determinant one whose columns differ by combinations of the earlier
ones have the same coset. -/
lemma sameCoset_of_sub_mem_span {P R : Matrix (Fin n) (Fin n) ℂ} (hP : P.det = 1) (hR : R.det = 1)
    (h : ∀ j < n, colSeq R j - colSeq P j ∈ Submodule.span ℂ (colSeq P '' Set.Iio j)) :
    SameCoset P R := by
  let p : SpecialLinearGroup (Fin n) ℂ := ⟨P, hP⟩
  let r : SpecialLinearGroup (Fin n) ℂ := ⟨R, hR⟩
  have hq := (mem_unipotentSubgroup_iff _).1
    (QuotientGroup.eq.1 ((coset_eq_iff (g := p) (g' := r)).2 h))
  refine ⟨((p⁻¹ * r : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ),
    ⟨fun r c hrc => ?_, fun r => ?_⟩, ?_⟩
  · exact (hq c c.2 r (le_of_lt hrc)).trans (if_neg (Fin.val_ne_of_ne (ne_of_gt hrc)))
  · exact (hq r r.2 r le_rfl).trans (if_pos rfl)
  · show (r : Matrix (Fin n) (Fin n) ℂ) = (p : Matrix (Fin n) (Fin n) ℂ) * _
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel_left]

/-- Three matrices with the minors `exp l` have the cosets of the model, translated by their
frame at `0` towards `1`. -/
theorem sameCoset_mul_faceFrame {A : Fin 3 → Matrix (Fin n) (Fin n) ℂ} {l : FaceIndex n → ℂ}
    (h : HasLogMinors A l) (i j : Fin 3) :
    SameCoset (pairFrame (A 0) (A 1) * faceFrame l i j) (A i) := by
  set P := pairFrame (A 0) (A 1)
  have hdet : P.det = 1 := by rw [det_pairFrame, h.det_eq_one]
  have h0 : ∀ k, SameCoset (P * faceFrame l 0 k) (A 0) := by
    intro k
    obtain ⟨U, hU, e⟩ := sameCoset_faceFrame l 0 k 1
    refine SameCoset.trans ⟨U, hU, ?_⟩ (pairFrame_sameCoset (A 0) (A 1)).symm
    rw [Matrix.mul_assoc, ← e, faceFrame_zero_one, Matrix.mul_one]
  have h1 : ∀ k, SameCoset (P * faceFrame l 1 k) (A 1) := by
    intro k
    obtain ⟨U, hU, e⟩ := sameCoset_faceFrame l 1 k 0
    refine SameCoset.trans ⟨U, hU, ?_⟩ (pairFrame_sameCoset (A 1) (A 0)).symm
    rw [h.pairFrame_swap_eq (by decide : (0 : Fin 3) < 1), Matrix.mul_assoc, ← e,
      faceFrame_swap l (by decide : (0 : Fin 3) < 1), faceFrame_zero_one, Matrix.one_mul]
  fin_cases i
  · exact h0 j
  · exact h1 j
  refine sameCoset_of_sub_mem_span (by rw [det_mul, hdet, det_faceFrame, one_mul])
    (h.det_eq_one 2) (sub_mem_span_of_tripleDet_eq (colSeq (A 0)) (colSeq (A 1))
      (colSeq (P * faceFrame l 2 j)) ?_ ?_)
  all_goals
    intro a b m hm
    have e : tripleDet (colSeq (A 0)) (colSeq (A 1)) (colSeq (P * faceFrame l 2 j)) a b m =
        Complex.exp (faceLog l ![a, b, m]) := by
      refine (blockDet_colSeq_congr (h0 j) (h1 j) (sameCoset_refl _) hm).trans ?_
      rw [← hasLogMinors_faceFrame l (fun _ => j) ![a, b, m] (by simp [Fin.sum_univ_three, hm]),
        ← one_mul (tripleDet (colSeq (faceFrame l 0 j)) _ _ _ _ _), ← hdet]
      unfold tripleDet
      rw [← blockDet_map P _ (by simp [Fin.sum_univ_four]; omega)]
      refine blockDet_congr (by simp [Fin.sum_univ_four]; omega) fun i k hk => ?_
      fin_cases i <;> simp_all [colSeq_mul]
  · rw [e]
    exact Complex.exp_ne_zero _
  · rw [e]
    exact h ![a, b, m] (by simp [Fin.sum_univ_three, hm])

/-- The frames of three matrices with the minors `exp l` are the translates of the model. -/
theorem pairFrame_eq_mul_faceFrame {A : Fin 3 → Matrix (Fin n) (Fin n) ℂ} {l : FaceIndex n → ℂ}
    (h : HasLogMinors A l) {i j : Fin 3} (hij : i ≠ j) :
    pairFrame (A i) (A j) = pairFrame (A 0) (A 1) * faceFrame l i j := by
  set P := pairFrame (A 0) (A 1)
  have hP : P.det ≠ 0 := by rw [det_pairFrame, h.det_eq_one]; exact one_ne_zero
  have hmem : ∀ i k, SameCoset (P * faceRep l i) (A i) := fun i k => by
    obtain ⟨U, hU, e⟩ := pairFrame_sameCoset (faceRep l i) (faceRep l k)
    refine SameCoset.trans ⟨U, hU, ?_⟩ (sameCoset_mul_faceFrame h i k)
    rw [faceFrame, e, Matrix.mul_assoc]
  have hgen : ∀ a b, a + b = n → pairDet (P * faceRep l i) (P * faceRep l j) a b ≠ 0 :=
    fun a b hab => by
      rw [pairDet_mul P hab]
      exact mul_ne_zero hP ((hasLogMinors_faceRep l).pairDet_ne_zero hij hab)
  rw [pairFrame_congr hgen (hmem i j) (hmem j i),
    pairFrame_mul (fun a b hab => (hasLogMinors_faceRep l).pairDet_ne_zero hij hab) hP, faceFrame]

/-- Representatives of the same coset of the unitriangular matrices. -/
lemma coset_eq_of_sameCoset {p r : SpecialLinearGroup (Fin n) ℂ}
    (h : SameCoset (p : Matrix (Fin n) (Fin n) ℂ) r) :
    (p : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = r :=
  coset_eq_iff.2 fun _ hj => colSeq_sub_mem_span h hj

/-- The frame of the model in the special linear group. -/
def faceFrameSL (l : FaceIndex n → ℂ) (i j : Fin 3) : SpecialLinearGroup (Fin n) ℂ :=
  ⟨faceFrame l i j, det_faceFrame l i j⟩

end Ptolemy

end
