import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands

/-!
# Braids drawn with a fixed order of their strands in depth

Two words whose strands cross in one and the same order from front to back, and end in the same
places, draw isotopic braids: first the strands are moved into separate depths, then sideways,
then back. This gives the relations of Artin for the braids in space.
-/

noncomputable section

open scoped ContDiff
open Set Function
open Real (smoothTransition)

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ}

/-- At every crossing of the word the strand of larger rank is the one behind, the rank being
carried along by the strands from their upper ends. -/
def FrontOrdered : BraidWord n → (Fin n → ℤ) → Prop
  | [], _ => True
  | l :: w, r =>
    (if l.2 then r (right l.1) < r (left l.1) else r (left l.1) < r (right l.1)) ∧
      FrontOrdered w (r ∘ Equiv.swap (left l.1) (right l.1))

/-- Where two strands of an ordered word are above one another, the higher rank is behind. -/
lemma FrontOrdered.depth {w : BraidWord n} {r : Fin n → ℤ} (hw : FrontOrdered w r) {p q : Fin n}
    {u : ℝ} (hx : strandX w p u = strandX w q u) (hne : p ≠ q) :
    0 < (strandY w p u - strandY w q u) * ((r p : ℝ) - r q) := by
  induction w generalizing p q u r with
  | nil => exact absurd (by simpa [strandX, Fin.val_inj] using hx) hne
  | cons l w ih =>
    obtain ⟨hl, hw⟩ := hw
    set τ := Equiv.swap (left l.1) (right l.1) with hτ
    by_cases h₁ : 1 ≤ u
    · simp only [strandX, strandY, smoothTransition.one_of_one_le h₁, layerBump_outside (.inr h₁),
        sub_self, zero_div, mul_zero, add_zero] at hx ⊢
      simpa [hτ] using ih hw hx (τ.injective.ne hne)
    by_cases h₀ : u ≤ 0
    · rw [strandX_above _ _ h₀, strandX_above _ _ h₀] at hx
      exact absurd (by simpa [Fin.val_inj] using hx) hne
    simp only [not_le] at h₀ h₁
    have hS₀ := smoothTransition.pos_of_pos h₀
    have hS₁ := smoothTransition.lt_one_of_lt_one h₁
    have hB := layerBump_pos h₀ h₁
    simp only [strandX, strandY, strandX_above w _ (by linarith : u - 1 ≤ 0),
      strandY_above w _ (by linarith : u - 1 ≤ 0), zero_add, ← hτ] at hx ⊢
    set a := left l.1 with ha
    set b := right l.1 with hb
    have hab : (b : ℝ) = a + 1 := by simp [ha, hb, left, right]
    have hba : b ≠ a := fun h => by simp [h] at hab
    have far : ∀ c : Fin n, c ≠ a → c ≠ b → (c : ℝ) + 1 ≤ a ∨ (b : ℝ) + 1 ≤ c := fun c h h' => by
      have : (b : ℕ) = a + 1 := by simp [ha, hb, left, right]
      rcases Nat.lt_or_ge (c : ℕ) a with e | e
      · exact .inl (by exact_mod_cast e)
      · exact .inr (by exact_mod_cast (by omega : (b : ℕ) + 1 ≤ c))
    have side : ∀ c : Fin n, c = a ∨ c = b ∨ c ≠ a ∧ c ≠ b := fun c => by tauto
    have hσ : 0 < (if l.2 then (1 : ℝ) else -1) * ((r a : ℝ) - r b) := by
      split_ifs at hl ⊢ <;> have : ((_ : ℤ) : ℝ) < _ := Int.cast_lt.2 hl <;> linarith
    rcases side p with rfl | rfl | ⟨hpa, hpb⟩ <;> rcases side q with rfl | rfl | ⟨hqa, hqb⟩
    · exact absurd rfl hne
    · simp only [if_true, if_neg hba]
      split_ifs at hσ ⊢ <;> nlinarith
    · simp only [hτ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hqa hqb] at hx
      rcases far q hqa hqb with e | e <;> nlinarith
    · simp only [if_true, if_neg hba]
      split_ifs at hσ ⊢ <;> nlinarith
    · exact absurd rfl hne
    · simp only [hτ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hqa hqb] at hx
      rcases far q hqa hqb with e | e <;> nlinarith
    · simp only [hτ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpa hpb] at hx
      rcases far p hpa hpb with e | e <;> nlinarith
    · simp only [hτ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hpa hpb] at hx
      rcases far p hpa hpb with e | e <;> nlinarith
    · simp only [hτ, Equiv.swap_apply_of_ne_of_ne hpa hpb,
        Equiv.swap_apply_of_ne_of_ne hqa hqb] at hx
      exact absurd (Fin.ext (by exact_mod_cast (by linarith : (p : ℝ) = q))) hne

/-- One rank orders both words in depth and they end in the same places. -/
def HaveCommonOrder (v w : BraidWord n) : Prop :=
  ∃ r : Fin n → ℤ, Injective r ∧ FrontOrdered v r ∧ FrontOrdered w r ∧
    toPerm (ofWord v) = toPerm (ofWord w)

/-- Two words are drawn by isotopic braids: a smooth family of disjoint strands in the box, each
a graph over the height with fixed ends, leads from one drawing to the other. -/
def IsotopicDrawings (v w : BraidWord n) : Prop :=
  ∃ P : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
    (∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2) ∧
      (∀ s p z, P s p z 2 = z) ∧
      (∀ s p, P s p 1 = strand v p 1 ∧ P s p 0 = strand v p 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        Injective (fun p => P s p z) ∧ ∀ p, P s p z ∈ box n) ∧
      (⋃ p, P 0 p '' Icc 0 1) = geometricBraid v ∧ (⋃ p, P 1 p '' Icc 0 1) = geometricBraid w

/-- Strands ordered by one rank, with one permutation, are joined by a family of disjoint graphs
in the box that do not move above and below it. -/
theorem exists_boxFamily_of_frontOrdered {v w : BraidWord n} {r : Fin n → ℤ} (hr : Injective r)
    (hv : FrontOrdered v r) (hw : FrontOrdered w r)
    (hperm : toPerm (ofWord v) = toPerm (ofWord w)) :
    ∃ P : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2) ∧
      (∀ s p z, P s p z 2 = z) ∧
      (∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand v p z) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        Injective (fun p => P s p z) ∧ ∀ p, P s p z ∈ box n) ∧
      ∀ p z, P 0 p z = strand v p z ∧ P 1 p z = strand w p z := by
  set R : ℝ := 1 + ∑ p, |(r p : ℝ)| with hR
  have hR₀ : 0 < R := by positivity
  set h : Fin n → ℝ := fun p => r p / (2 * R)
  have hh : ∀ p, |h p| ≤ 1 / 2 := fun p => by
    have := Finset.single_le_sum (f := fun q => |(r q : ℝ)|) (fun q _ => abs_nonneg _)
      (Finset.mem_univ p)
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * R), div_le_iff₀ (by linarith)]
    linarith
  set A : ℝ → ℝ := fun s => smoothTransition (3 * s)
  set B : ℝ → ℝ := fun s => smoothTransition (3 * s - 1)
  set C : ℝ → ℝ := fun s => smoothTransition (3 * s - 2)
  set X : ℝ → Fin n → ℝ → ℝ := fun s p z => (1 - B s) * strand v p z 0 + B s * strand w p z 0
  set Y : ℝ → Fin n → ℝ → ℝ := fun s p z =>
    (1 - A s) * strand v p z 1 + A s * (1 - C s) * (h p * layerBump z) + C s * strand w p z 1
  refine ⟨fun s p z => !₂[X s p z, Y s p z, z], fun p => ?_, fun s p z => by simp,
    fun s p z hz => ?_, fun s hs z hz => ⟨fun p q e => ?_, fun p => ?_⟩, fun p z => ⟨?_, ?_⟩⟩
  · have hcoord : ∀ (u : BraidWord n) (j : Fin 3),
        ContDiff ℝ ∞ fun x : ℝ × ℝ => strand u p x.2 j := fun u j =>
      (contDiff_euclidean.1 (contDiff_strand u p) j).comp contDiff_snd
    have hbump : ContDiff ℝ ∞ layerBump :=
      (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp
        (by fun_prop))
    have hA : ContDiff ℝ ∞ fun x : ℝ × ℝ => A x.1 := smoothTransition.contDiff.comp (by fun_prop)
    have hB : ContDiff ℝ ∞ fun x : ℝ × ℝ => B x.1 := smoothTransition.contDiff.comp (by fun_prop)
    have hC : ContDiff ℝ ∞ fun x : ℝ × ℝ => C x.1 := smoothTransition.contDiff.comp (by fun_prop)
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [X, Y]
    · exact ((contDiff_const.sub hB).mul (hcoord v 0)).add (hB.mul (hcoord w 0))
    · exact (((contDiff_const.sub hA).mul (hcoord v 1)).add ((hA.mul (contDiff_const.sub hC)).mul
        (contDiff_const.mul (hbump.comp contDiff_snd)))).add (hC.mul (hcoord w 1))
    · exact contDiff_snd
  · simp only [mem_Ioo, not_and_or, not_lt] at hz
    have e : strand w p z = strand v p z ∧ strand v p z 1 = 0 := by
      rcases hz with h | h
      · have hu : ∀ u : BraidWord n, (u.length : ℝ) ≤ u.length * (1 - z) := fun u =>
          le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
        simp [strand, strandX_below _ p (hu w), strandY_below _ p (hu w), strandX_below _ p (hu v),
          strandY_below _ p (hu v), hperm]
      · have hu : ∀ u : BraidWord n, (u.length : ℝ) * (1 - z) ≤ 0 := fun u =>
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
        simp [strand, strandX_above _ p (hu w), strandY_above _ p (hu w), strandX_above _ p (hu v),
          strandY_above _ p (hu v)]
    ext j
    fin_cases j <;> simp [X, Y, e.1, layerBump_outside hz]
    · ring
    · simp [e.2]
    · simp [strand]
  · simp only at e
    have hX : X s p z = X s q z := by simpa using congrArg (fun x => x 0) e
    have hY : Y s p z = Y s q z := by simpa using congrArg (fun x => x 1) e
    by_contra hne
    rcases hz.1.eq_or_lt with rfl | hz₀
    · simp [X, (strand_ends v _).2, (strand_ends w _).2, hperm] at hX
      exact hne ((toPerm (ofWord w)).symm.injective (Fin.ext
        (Nat.cast_injective (R := ℝ) (by linarith))))
    rcases hz.2.eq_or_lt with rfl | hz₁
    · simp [X, (strand_ends v _).1, (strand_ends w _).1] at hX
      exact hne (Fin.ext (by exact_mod_cast (by linarith : (p : ℝ) = q)))
    have hL := layerBump_pos hz₀ hz₁
    have hd : h p - h q ≠ 0 := by
      simp only [h, ← sub_div, ne_eq, div_eq_zero_iff, sub_eq_zero, Int.cast_inj]
      exact fun e => e.elim (fun e => hne (hr e)) fun e => by linarith
    have key : ∀ {u : BraidWord n}, FrontOrdered u r → strand u p z 0 = strand u q z 0 →
        0 < (strand u p z 1 - strand u q z 1) * (h p - h q) := fun {u} hu hx => by
      have := hu.depth (by simpa [strand] using hx) hne
      simp only [strand, h, ← sub_div, ← mul_div_assoc]
      exact div_pos (by simpa using this) (by linarith)
    have hA : 0 ≤ A s ∧ A s ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have hC : 0 ≤ C s ∧ C s ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have hd' : 0 < layerBump z * (h p - h q) ^ 2 := mul_pos hL (by positivity)
    have hY' : (1 - A s) * ((strand v p z 1 - strand v q z 1) * (h p - h q)) +
        A s * (1 - C s) * (layerBump z * (h p - h q) ^ 2) +
        C s * ((strand w p z 1 - strand w q z 1) * (h p - h q)) = 0 := by
      linear_combination (h p - h q) * hY
    rcases le_or_gt s (1 / 3) with hs' | hs'
    · have hB0 : B s = 0 := smoothTransition.zero_of_nonpos (by linarith)
      have hC0 : C s = 0 := smoothTransition.zero_of_nonpos (by linarith)
      have := key hv (by simpa [X, hB0] using hX)
      rw [hC0] at hY'
      rcases hA.2.eq_or_lt with e | e
      · rw [e] at hY'; nlinarith
      · nlinarith [mul_pos (sub_pos.2 e) this, mul_nonneg hA.1 hd'.le]
    rcases le_or_gt (2 / 3) s with hs'' | hs''
    · have hB1 : B s = 1 := smoothTransition.one_of_one_le (by linarith)
      have hA1 : A s = 1 := smoothTransition.one_of_one_le (by linarith)
      have := key hw (by simpa [X, hB1] using hX)
      rw [hA1] at hY'
      rcases hC.1.eq_or_lt with e | e
      · rw [← e] at hY'; nlinarith
      · nlinarith [mul_pos e this, mul_nonneg (sub_nonneg.2 hC.2) hd'.le]
    · have hC0 : C s = 0 := smoothTransition.zero_of_nonpos (by linarith)
      have hA1 : A s = 1 := smoothTransition.one_of_one_le (by linarith)
      rw [hA1, hC0] at hY'
      linarith
  · obtain ⟨⟨a, b⟩, c⟩ := strand_mem_box v p (v.length * (1 - z))
    obtain ⟨⟨a', b'⟩, c'⟩ := strand_mem_box w p (w.length * (1 - z))
    have hA₀ := smoothTransition.nonneg (3 * s)
    have hA₁ := smoothTransition.le_one (3 * s)
    have hB₀ := smoothTransition.nonneg (3 * s - 1)
    have hB₁ := smoothTransition.le_one (3 * s - 1)
    have hC₀ := smoothTransition.nonneg (3 * s - 2)
    have hC₁ := smoothTransition.le_one (3 * s - 2)
    have hCA : C s ≤ A s := by
      rcases le_or_gt (1 / 3) s with h | h
      · simp [A, C, smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * s), hC₁]
      · simp [A, C, smoothTransition.zero_of_nonpos (by linarith : 3 * s - 2 ≤ 0), hA₀]
    have hm : |h p * layerBump z| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (layerBump_mem z).1]
      nlinarith [hh p, abs_nonneg (h p), (layerBump_mem z).2, (layerBump_mem z).1]
    rw [abs_le] at c c' hm
    simp only [box, mem_ofPred_eq, mem_Icc]
    simp [X, Y, strand]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩, hz.1, hz.2⟩
    · nlinarith [mul_nonneg hA₀ (sub_nonneg.2 hC₁), hCA]
    · nlinarith [mul_nonneg hA₀ (sub_nonneg.2 hC₁), hCA]
  all_goals
    ext j
    fin_cases j <;> norm_num [X, Y, A, B, C, strand, smoothTransition.zero_of_nonpos,
      smoothTransition.one_of_one_le]

/-- Words ordered by one rank and with one permutation draw isotopic braids. -/
theorem isotopicDrawings_of_frontOrdered {v w : BraidWord n} {r : Fin n → ℤ} (hr : Injective r)
    (hv : FrontOrdered v r) (hw : FrontOrdered w r)
    (hperm : toPerm (ofWord v) = toPerm (ofWord w)) : IsotopicDrawings v w := by
  obtain ⟨P, h₁, h₂, h₃, h₄, h₅⟩ := exists_boxFamily_of_frontOrdered hr hv hw hperm
  exact ⟨P, h₁, h₂, fun s p => ⟨h₃ s p 1 (by simp), h₃ s p 0 (by simp)⟩, h₄,
    iUnion_congr fun p => image_congr fun z _ => (h₅ p z).1,
    iUnion_congr fun p => image_congr fun z _ => (h₅ p z).2⟩

/-- Words with a common order draw isotopic braids. -/
theorem HaveCommonOrder.isotopicDrawings {v w : BraidWord n} (h : HaveCommonOrder v w) :
    IsotopicDrawings v w :=
  let ⟨_, hr, hv, hw, hp⟩ := h
  isotopicDrawings_of_frontOrdered hr hv hw hp

/-- A letter before its inverse keeps the order of the empty word. -/
theorem haveCommonOrder_cancel (i : Fin (n - 1)) (b : Bool) :
    HaveCommonOrder ([(i, b), (i, !b)] : BraidWord n) [] :=
  ⟨fun p => (if b then -1 else 1) * (p : ℤ),
    fun p q e => by cases b <;> simpa [Fin.val_inj] using e,
    by cases b <;> simp [FrontOrdered, left, right], trivial, by cases b <;> simp [ofWord]⟩

/-- Letters far apart keep one order in either succession. -/
theorem haveCommonOrder_far (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j) (b c : Bool) :
    HaveCommonOrder ([(i, b), (j, c)] : BraidWord n) [(j, c), (i, b)] := by
  have hne : left i ≠ left j ∧ left i ≠ right j ∧ right i ≠ left j ∧ right i ≠ right j := by
    simp [left, right, Fin.ext_iff]; omega
  refine ⟨fun p =>
    if (p : ℕ) ≤ i + 1 then (if b then -1 else 1) * (p : ℤ)
      else 3 * n + (if c then -1 else 1) * (p : ℤ), fun p q e => Fin.ext ?_, ?_, ?_, ?_⟩
  · have := p.isLt
    have := q.isLt
    cases b <;> cases c <;> simp at e <;> split_ifs at e <;> omega
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hne
    cases b <;> cases c <;>
      simp [FrontOrdered, Equiv.swap_apply_of_ne_of_ne, h₁.symm, h₂.symm, h₃.symm, h₄.symm] <;>
      simp [left, right] <;> split_ifs <;> omega
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hne
    cases b <;> cases c <;>
      simp [FrontOrdered, Equiv.swap_apply_of_ne_of_ne, h₁, h₂, h₃, h₄] <;>
      simp [left, right] <;> split_ifs <;> omega
  · rw [← inv_inj, toPerm_cons, toPerm_cons, toPerm_cons, toPerm_cons]
    simp only [ofWord, map_one, inv_one, one_mul, List.map_nil, List.prod_nil]
    exact (Equiv.Perm.Disjoint.commute fun x => by
      by_cases hx : x = left i ∨ x = right i
      · rcases hx with rfl | rfl <;> right <;>
          simp [Equiv.swap_apply_of_ne_of_ne, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
      · exact .inl (Equiv.swap_apply_of_ne_of_ne (by tauto) (by tauto))).symm.eq

/-- The two sides of the braid relation keep one order. -/
theorem haveCommonOrder_braid (i j : Fin (n - 1)) (h : (j : ℕ) = i + 1) (b : Bool) :
    HaveCommonOrder ([(i, b), (j, b), (i, b)] : BraidWord n) [(j, b), (i, b), (j, b)] := by
  have hj : left j = right i := Fin.ext (by simp [left, right, h])
  have h₁ : left i ≠ right i ∧ right i ≠ right j ∧ left i ≠ right j := by
    simp [left, right, Fin.ext_iff]; omega
  refine ⟨fun p => (if b then -1 else 1) * (p : ℤ),
    fun p q e => by cases b <;> simpa [Fin.val_inj] using e, ?_, ?_, ?_⟩
  · cases b <;> simp [FrontOrdered, hj, Equiv.swap_apply_of_ne_of_ne, h₁.1, h₁.2.2,
      h₁.2.1.symm, h₁.2.2.symm] <;> simp [left, right, h]
  · cases b <;> simp [FrontOrdered, hj, Equiv.swap_apply_of_ne_of_ne, h₁.1, h₁.2.2,
      h₁.2.1.symm, h₁.2.2.symm] <;> simp [left, right, h]
  · rw [← inv_inj]
    rw [toPerm_cons, toPerm_cons, toPerm_cons, toPerm_cons, toPerm_cons, toPerm_cons]
    simp only [hj, ofWord, map_one, inv_one, one_mul, List.map_nil, List.prod_nil]
    refine Equiv.ext fun x => ?_
    by_cases hi : x = left i
    · simp [hi, Equiv.swap_apply_of_ne_of_ne, h₁.1, h₁.2.2, h₁.2.1.symm,
        h₁.2.2.symm]
    by_cases hr : x = right i
    · simp [hr, Equiv.swap_apply_of_ne_of_ne, h₁.1, h₁.2.2, h₁.2.1.symm,
        h₁.2.2.symm]
    by_cases hk : x = right j
    · simp [hk, Equiv.swap_apply_of_ne_of_ne, h₁.1, h₁.2.2, h₁.2.1.symm,
        h₁.2.2.symm]
    simp [Equiv.swap_apply_of_ne_of_ne, hi, hr, hk]

/-- A letter and its inverse cancel. -/
theorem isotopicDrawings_cancel (i : Fin (n - 1)) (b : Bool) :
    IsotopicDrawings ([(i, b), (i, !b)] : BraidWord n) [] :=
  (haveCommonOrder_cancel i b).isotopicDrawings

/-- Letters far apart commute. -/
theorem isotopicDrawings_far (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j) (b c : Bool) :
    IsotopicDrawings ([(i, b), (j, c)] : BraidWord n) [(j, c), (i, b)] :=
  (haveCommonOrder_far i j h b c).isotopicDrawings

/-- The braid relation. -/
theorem isotopicDrawings_braid (i j : Fin (n - 1)) (h : (j : ℕ) = i + 1) (b : Bool) :
    IsotopicDrawings ([(i, b), (j, b), (i, b)] : BraidWord n) [(j, b), (i, b), (j, b)] :=
  (haveCommonOrder_braid i j h b).isotopicDrawings

end Canon.BraidWord

end
