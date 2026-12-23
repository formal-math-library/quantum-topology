import Canon.Topology.Knot.RibbonTangle.Core

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The height of the band on an end of direction `d` at parameter `t`: `t` up, `1 - t` down. -/
def dirHeight (d : Bool) (t : I) : ℝ := if d then (t : ℝ) else 1 - t

/-- The sign `±1` of a direction. -/
def dirSign (d : Bool) : ℝ := if d then 1 else -1

/-- The vertical map of the word `w`: band `k` is the vertical strip over slot `k`. -/
def wordMap (w : List (Lab × Bool)) :
    (Fin w.length × I × I) ⊕ (Fin 0 × Circle × I) → ℝ × ℝ × ℝ :=
  Sum.elim (fun x => ribbonEnd x.1 (w.get x.1).2 (dirHeight (w.get x.1).2 x.2.1) x.2.2)
    fun x => x.1.elim0

/-- The vertical map of a word is continuous. -/
theorem continuous_wordMap (w : List (Lab × Bool)) : Continuous (wordMap w) := by
  refine continuous_sumElim.2 ⟨continuous_prod_of_discrete_left.2 fun k => ?_,
    (IsEmbedding.of_subsingleton _).continuous⟩
  show Continuous fun p : I × I => ribbonEnd k (w.get k).2 (dirHeight (w.get k).2 p.1) p.2
  unfold ribbonEnd dirHeight; split_ifs <;> fun_prop

/-- The vertical map of a word is injective: distinct slots are a unit apart, and within a slot
the height and the side coordinate are read off. -/
theorem wordMap_injective (w : List (Lab × Bool)) : Function.Injective (wordMap w) := by
  rintro (⟨k, t, s⟩ | ⟨j, -⟩) (⟨k', t', s'⟩ | ⟨j', -⟩) h
  · simp only [wordMap, Sum.elim_inl, ribbonEnd, dirHeight, Prod.mk.injEq] at h
    obtain ⟨h1, -, h3⟩ := h
    have hs := s.2.1; have hs1 := s.2.2; have hs' := s'.2.1; have hs1' := s'.2.2
    have hk : k = k' := by
      have hlt : ((k : ℕ) : ℝ) < (k' : ℕ) + 1 := by
        split_ifs at h1 <;> linarith
      have hgt : ((k' : ℕ) : ℝ) < (k : ℕ) + 1 := by
        split_ifs at h1 <;> linarith
      have a : (k : ℕ) < (k' : ℕ) + 1 := by exact_mod_cast hlt
      have b : (k' : ℕ) < (k : ℕ) + 1 := by exact_mod_cast hgt
      exact Fin.ext (by omega)
    subst hk
    have ht : t = t' := Subtype.ext (by split_ifs at h3 <;> linarith)
    have hss : s = s' := Subtype.ext (by split_ifs at h1 <;> linarith)
    rw [ht, hss]
  all_goals first | exact j.elim0 | exact j'.elim0

/-- The linear part `(u, v) ↦ (±v/2, 0, ±u)` of a vertical band of direction `d`. -/
def bandLin (d : Bool) : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  ((dirSign d / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (dirSign d • ContinuousLinearMap.fst ℝ ℝ ℝ))

/-- The vertical band of direction `d` over slot `k` on all of `ℝ × ℝ`, an affine map. -/
def bandExt (k : ℕ) (d : Bool) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  bandLin d p + ((k : ℝ) - dirSign d / 4, 0, if d then 0 else 1)

/-- The sign of a direction is not zero. -/
theorem dirSign_ne_zero (d : Bool) : dirSign d ≠ 0 := by
  cases d <;> simp [dirSign]

/-- The linear part of a vertical band is injective. -/
theorem bandLin_injective (d : Bool) : Function.Injective (bandLin d) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  simp only [bandLin, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.zero_apply,
    smul_eq_mul, Prod.mk.injEq] at h
  obtain ⟨h1, -, h3⟩ := h
  have hd := dirSign_ne_zero d
  refine Prod.ext (mul_left_cancel₀ hd h3) ?_
  exact mul_left_cancel₀ (div_ne_zero hd two_ne_zero) h1

/-- A vertical band is smooth. -/
theorem contDiff_bandExt (k : ℕ) (d : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bandExt k d) :=
  (bandLin d).contDiff.add contDiff_const

/-- The differential of a vertical band is its linear part. -/
theorem fderiv_bandExt (k : ℕ) (d : Bool) (p : ℝ × ℝ) : fderiv ℝ (bandExt k d) p = bandLin d :=
  ((bandLin d).hasFDerivAt.add_const _).fderiv

/-- On the square the vertical band is the end segment over slot `k` at its height. -/
theorem bandExt_eq (k : ℕ) (d : Bool) (t s : I) :
    bandExt k d ((t : ℝ), (s : ℝ)) = ribbonEnd k d (dirHeight d t) s := by
  cases d <;>
  · simp only [bandExt, bandLin, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.zero_apply, smul_eq_mul, ribbonEnd, dirHeight, dirSign, Prod.mk_add_mk]
    simp only [Bool.false_eq_true, if_false, if_true]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- The slot of a band end of the vertical tangle: the end `e` of band `k` is at the top when it
is the end the band runs to (`e` equal to the direction), otherwise at the bottom. -/
def wordSlot (w : List (Lab × Bool)) : Fin w.length × Bool ≃ Fin w.length ⊕ Fin w.length where
  toFun p := if p.2 = (w.get p.1).2 then .inr p.1 else .inl p.1
  invFun k := Sum.elim (fun k => (k, !(w.get k).2)) (fun k => (k, (w.get k).2)) k
  left_inv p := by
    rcases p with ⟨k, e⟩
    by_cases h : e = (w.get k).2
    · simp only [h, if_true, Sum.elim_inr]
    · simp only [h, if_false, Sum.elim_inl]
      cases e <;> cases hd : (w.get k).2 <;> simp_all
  right_inv k := by
    rcases k with k | k
    · simp
    · simp

/-- The slot of the end `e` of band `k`: at the top if `e` is the direction, else at the
bottom. -/
theorem wordSlot_apply (w : List (Lab × Bool)) (k : Fin w.length) (e : Bool) :
    wordSlot w (k, e) = if e = (w.get k).2 then .inr k else .inl k := rfl

/-- The vertical tangle on the word `w`, from `w` to `w`: band `k` is the vertical strip over slot
`k`, directed as the letter `k`, labelled by its label; no annulus. -/
def verticalOn (w : List (Lab × Bool)) : RibbonTangle Lab where
  source := w
  target := w
  bands := w.length
  annuli := 0
  toFun := ⟨wordMap w, continuous_wordMap w⟩
  isEmbedding := ((continuous_wordMap w).isClosedEmbedding (wordMap_injective w)).isEmbedding
  smooth_band b := ⟨bandExt b (w.get b).2, contDiff_bandExt _ _, fun t s => bandExt_eq _ _ t s,
    fun t s => by rw [fderiv_bandExt]; exact bandLin_injective _⟩
  smooth_annulus j := j.elim0
  label := Sum.elim (fun b => (w.get b).1) fun j => j.elim0
  slot := wordSlot w
  slot_spec b e := by
    rw [wordSlot_apply]
    by_cases h : e = (w.get b).2
    · rw [if_pos h]
      refine ⟨?_, fun s => ?_⟩
      · show w[(b : ℕ)] = ((w.get b).1, e)
        rw [h]
        simp
      · show ribbonEnd b (w.get b).2 (dirHeight (w.get b).2 (if e then 1 else 0)) s =
          ribbonEnd b e 1 s
        rw [← h]
        cases e <;> simp [dirHeight]
    · rw [if_neg h]
      have hne : (w.get b).2 = !e := by
        cases e <;> cases hd : (w.get b).2 <;> simp_all
      refine ⟨?_, fun s => ?_⟩
      · show w[(b : ℕ)] = ((w.get b).1, !e)
        rw [← hne]
        simp
      · show ribbonEnd b (w.get b).2 (dirHeight (w.get b).2 (if e then 1 else 0)) s =
          ribbonEnd b (!e) 0 s
        rw [hne]
        cases e <;> simp [dirHeight]
  mem_Icc x := by
    rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
    · show dirHeight (w.get b).2 t ∈ Icc 0 1
      have := t.2.1; have := t.2.2
      unfold dirHeight; split_ifs <;> constructor <;> linarith
    · exact j.elim0
  mem_Ioo x := by
    rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
    · by_cases ht : (t : ℝ) ∈ Ioo 0 1
      · left
        show dirHeight (w.get b).2 t ∈ Ioo 0 1
        obtain ⟨h0, h1⟩ := ht
        unfold dirHeight; split_ifs <;> constructor <;> linarith
      · right
        have h0 := t.2.1; have h1 := t.2.2
        rcases (show (t : ℝ) = 0 ∨ (t : ℝ) = 1 by
            by_contra hc; push Not at hc
            exact ht ⟨lt_of_le_of_ne h0 (Ne.symm hc.1), lt_of_le_of_ne h1 hc.2⟩) with h | h
        · exact ⟨b, false, s, by rw [show t = 0 from Subtype.ext h]; rfl⟩
        · exact ⟨b, true, s, by rw [show t = 1 from Subtype.ext h]; rfl⟩
    · exact j.elim0
  straight := by
    refine ⟨1 / 2, by norm_num, fun b e t s _ => ?_, fun x hx => ?_⟩
    · have h0 := t.2.1
      have h1 := t.2.2
      have k0 : |(t : ℝ) - 0| = t := by rw [sub_zero, abs_of_nonneg h0]
      have k1 : |(t : ℝ) - 1| = 1 - t := by rw [abs_of_nonpos (by linarith)]; ring
      rw [wordSlot_apply]
      by_cases h : e = (w.get b).2
      · simp only [h, if_true]
        show ribbonEnd b (w.get b).2 (dirHeight (w.get b).2 t) s = _
        cases (w.get b).2 <;> simp only [dirHeight, Bool.false_eq_true, if_false,
          if_true, k0, k1] <;> ring_nf
      · simp only [h, if_false]
        show ribbonEnd b (w.get b).2 (dirHeight (w.get b).2 t) s = _
        cases e <;> cases hd : (w.get b).2
        · exact absurd hd.symm h
        · simp [dirHeight, abs_of_nonneg h0]
        · simp [dirHeight, k1]
        · exact absurd hd.symm h
    · rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
      · have h0 := t.2.1
        have h1 := t.2.2
        have hx' : dirHeight (w.get b).2 t < 1 / 2 ∨ 1 - 1 / 2 < dirHeight (w.get b).2 t := hx
        by_cases hlt : (t : ℝ) < 1 / 2
        · refine ⟨b, false, t, s, ?_, rfl⟩
          show |(t : ℝ) - 0| < 1 / 2
          rw [sub_zero, abs_of_nonneg h0]
          exact hlt
        · have hne : (t : ℝ) ≠ 1 / 2 := fun he => by
            unfold dirHeight at hx'; split_ifs at hx' <;> rcases hx' with hx' | hx' <;> linarith
          have hgt : 1 / 2 < (t : ℝ) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
          have hle : (t : ℝ) - 1 ≤ 0 := by linarith
          refine ⟨b, true, t, s, ?_, rfl⟩
          show |(t : ℝ) - 1| < 1 / 2
          rw [abs_of_nonpos hle]
          linarith
      · exact j.elim0

/-- The vertical tangle runs from `w` to `w`, with one band for each letter and no annulus. -/
theorem verticalOn_spec (w : List (Lab × Bool)) :
    (verticalOn w).source = w ∧ (verticalOn w).target = w ∧ (verticalOn w).bands = w.length ∧
      (verticalOn w).annuli = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- The vertical tangle is vertical: each band lies in the front plane `y = 0`, and the horizontal
position of a point of a band does not depend on the height. -/
theorem verticalOn_vertical (w : List (Lab × Bool)) (b : Fin (verticalOn w).bands) (t s : I) :
    ((verticalOn w).toFun (.inl (b, t, s))).2.1 = 0 ∧
      ((verticalOn w).toFun (.inl (b, t, s))).1 = ((verticalOn w).toFun (.inl (b, 0, s))).1 :=
  ⟨rfl, rfl⟩

end TangleStacking
