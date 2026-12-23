/-
A cut line whose word has vanishing exponent sums.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.CutLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.RowWinding
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Strip

/-!
# Vanishing exponent sums

If the word of a cut line has commutative quotient and both exponent sums vanish, the line closes
up in the plane and the curve encloses both or neither of the two classes of centres. For a line
that rises by no period is a closed curve on the cylinder; the crossings with the slits of a row
are its turns round the two points of the row, which lie on one side unless the count is not zero;
and when the curve goes round the cylinder the rows with the first point inside, and with the
second, are final segments, so the counts have one sign.

## Main results

* `Manifold3.SeifertIsotopy.CutLine.falseSum_word`, `trueSum_word`
* `Manifold3.SeifertIsotopy.CutLine.enclosed_iff_of_sums_eq_zero`
-/

open Complex Set Filter Topology Jordan ContinuousLog
open scoped Real commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The image of a period of a periodic line that is otherwise simple is a Jordan curve. -/
theorem isJordanCurve_image_period {γ : ℝ → ℂ} {a : ℝ} (hγ : ContinuousOn γ (Icc a (a + 1)))
    (hper : γ (a + 1) = γ a)
    (hinj : ∀ t ∈ Icc a (a + 1), ∀ u ∈ Icc a (a + 1), γ t = γ u → ∃ n : ℤ, t = u + n) :
    IsJordanCurve (γ '' Icc a (a + 1)) := by
  have h1 : Icc a (a + 1 / 2) ⊆ Icc a (a + 1) := Icc_subset_Icc le_rfl (by linarith)
  have h2 : Icc (a + 1 / 2) (a + 1) ⊆ Icc a (a + 1) := Icc_subset_Icc (by linarith) le_rfl
  have hsmall : ∀ t u : ℝ, |t - u| < 1 → (∃ n : ℤ, t = u + n) → t = u := by
    rintro t u h ⟨n, rfl⟩
    have : |n| < 1 := by exact_mod_cast (show |(n : ℝ)| < 1 by simpa using h)
    simp [Int.abs_lt_one_iff.1 this]
  have A₁ := IsArc.of_Icc (show a < a + 1 / 2 by linarith) (hγ.mono h1) fun t ht u hu e =>
    hsmall t u (abs_lt.2 ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩)
      (hinj t (h1 ht) u (h1 hu) e)
  have A₂ := IsArc.of_Icc (show a + 1 / 2 < a + 1 by linarith) (hγ.mono h2) fun t ht u hu e =>
    hsmall t u (abs_lt.2 ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩)
      (hinj t (h2 ht) u (h2 hu) e)
  rw [hper] at A₂
  have hJ := A₁.isJordanCurve_union A₂ (Subset.antisymm ?_ ?_)
  · rwa [← image_union, Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hJ
  · rintro z ⟨⟨t, ht, rfl⟩, u, hu, e⟩
    obtain ⟨n, hn⟩ := hinj t (h1 ht) u (h2 hu) e.symm
    have e1 : (-1 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 0 :=
      ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
    have e2 : -1 ≤ n ∧ n ≤ 0 := ⟨by exact_mod_cast e1.1, by exact_mod_cast e1.2⟩
    rcases (show n = -1 ∨ n = 0 by omega) with rfl | rfl
    · push_cast at hn
      exact Or.inl (congrArg γ (by linarith [ht.1, hu.2]))
    · push_cast at hn
      exact Or.inr (congrArg γ (by linarith [ht.2, hu.1]))
  · rintro z (rfl | rfl)
    · exact ⟨mem_image_of_mem γ ⟨le_rfl, by linarith⟩, ⟨a + 1, ⟨by linarith, le_rfl⟩, hper⟩⟩
    · exact ⟨mem_image_of_mem γ ⟨by linarith, le_rfl⟩, mem_image_of_mem γ ⟨le_rfl, by linarith⟩⟩

theorem rowPoint_succ (r : ℤ) (c : Bool) :
    (Real.exp π : ℝ) * rowPoint (r + 1) c = rowPoint r c := by
  rw [rowPoint, rowPoint, mul_left_comm, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  push_cast
  ring

theorem rowCentre_add_gridShift (r : ℤ) (c : Bool) (j : ℤ) (w : ℤ × ℤ) :
    rowCentre r c j + gridShift w = rowCentre (r + w.2) c (j + w.1) := by
  apply Complex.ext <;> simp [rowCentre] <;> ring

theorem rowFun_add_gridShift (r : ℤ) (z : ℂ) (w : ℤ × ℤ) :
    rowFun (r + w.2) (z + gridShift w) = rowFun r z := by
  refine Complex.ext ?_ ?_
  · exact cos_re_add_gridShift w z
  · simp only [rowFun, add_im, gridShift_im]
    push_cast
    ring_nf

theorem injOn_cylMap_cell {J : Set ℂ}
    (happ : ∀ z ∈ cell J, ∀ w : ℤ × ℤ, z + gridShift w ∈ cell J → w = 0) :
    InjOn cylMap (cell J) := by
  intro z hz z' hz' e
  obtain ⟨j, rfl⟩ := cylMap_eq_iff.1 e
  have := happ z' hz' (j, 0)
    (by rwa [show gridShift (j, 0) = 2 * (j : ℂ) by apply Complex.ext <;> simp])
  simp [show j = 0 from congrArg Prod.fst this]

/-- The points of a row inside the image of a curve whose cell the cylinder map keeps simple. -/
theorem rowPoint_mem_inside_image_iff {J : Set ℂ} (hJ : IsJordanCurve J)
    (hinj : InjOn cylMap (cell J)) (r : ℤ) (c : Bool) :
    rowPoint r c ∈ inside (cylMap '' J) ↔ ∃ j, rowCentre r c j ∈ inside J := by
  rw [(inside_image_of_injOn continuous_cylMap isOpenMap_cylMap hJ hinj).2]
  constructor
  · rintro ⟨z, hz, e⟩
    rw [← cylMap_rowCentre r c 0] at e
    obtain ⟨j, rfl⟩ := cylMap_eq_iff.1 e
    refine ⟨j, ?_⟩
    convert hz using 1
    apply Complex.ext <;> simp [rowCentre]; ring
  · rintro ⟨j, hj⟩
    exact ⟨_, hj, cylMap_rowCentre r c j⟩

namespace CutLine

variable {ℓ : ℝ → ℂ} {s : ℤ → ℝ} {row : ℤ → ℤ} {N : ℕ} {v : ℤ × ℤ}
variable (h : CutLine ℓ s row N v)
include h

theorem time_zero_add : s (N : ℤ) = s 0 + 1 := by simpa using h.time_add 0

theorem falseSum_word : (FreeGroup.falseSum h.word).toAdd = v.2 := by
  rw [word, falseSum_crossingWord]
  have : ∀ i : ℕ, signExp (rowRises row (i : ℤ)) =
      row ((i + 1 : ℕ) : ℤ) - row (i : ℤ) := fun i => by
    rw [Nat.cast_succ, h.row_succ_eq]; ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_range_sub fun i : ℕ => row (i : ℤ)]
  have := h.row_add 0
  rw [zero_add] at this
  simp [this]

theorem trueSum_word :
    (FreeGroup.trueSum h.word).toAdd = ∑ i ∈ Finset.range N, h.count i :=
  trueSum_crossingWord

/-- The count of a row in a period. -/
def rowSum (r : ℤ) : ℤ :=
  ∑ i ∈ (Finset.range N).filter (fun i : ℕ => row (i : ℤ) = r), h.count i

theorem rowFun_log (r : ℤ) : ∃ Φ : ℝ → ℂ, ContinuousOn Φ (Icc (s 0) (s N)) ∧
    (∀ t ∈ Icc (s 0) (s N), Complex.exp (Φ t) = rowFun r (ℓ t)) ∧
    (v.2 = 0 → Φ (s N) - Φ (s 0) = -(2 * π * I * (h.rowSum r : ℂ))) := by
  set T := (Finset.range N).filter (fun i : ℕ => row (i : ℤ) = r)
  let G : ℕ → ℝ → ℤ := fun i t =>
    h.crossings (min (max t (s i)) (s ((i : ℤ) + 1))) - h.crossings (s i)
  have hlow : ∀ (i : ℕ) t, t ≤ s i → G i t = 0 := fun i t ht => by
    simp only [G, max_eq_right ht, min_eq_left (h.time_lt i).le, sub_self]
  have hhigh : ∀ (i : ℕ) t, s ((i : ℤ) + 1) ≤ t → G i t = h.count i := fun i t ht => by
    simp only [G, max_eq_left ((h.time_lt i).le.trans ht), min_eq_right ht, count]
  refine ⟨fun t => Complex.log (rowFun r (ℓ t)) - 2 * π * I * ((∑ i ∈ T, G i t : ℤ) : ℂ), ?_,
    fun t _ => ?_, fun hv => ?_⟩
  · have hpiece : ∀ j : ℕ, j < N → ContinuousOn
        (fun t => Complex.log (rowFun r (ℓ t)) - 2 * π * I * ((∑ i ∈ T, G i t : ℤ) : ℂ))
        (Icc (s j) (s ((j : ℤ) + 1))) := by
      intro j hN
      set C := ∑ i ∈ T.erase j, G i (s j)
      have hC : ∀ t ∈ Icc (s (j : ℤ)) (s ((j : ℤ) + 1)), ∑ i ∈ T, G i t =
          C + if j ∈ T then h.crossings t - h.crossings (s j) else 0 := by
        intro t ht
        have hne : ∀ i : ℕ, i ≠ j → G i t = G i (s j) := fun i hij => by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle : s ((i : ℤ) + 1) ≤ s j := h.strictMono.monotone (by omega)
            rw [hhigh i t (hle.trans ht.1), hhigh i _ hle]
          · have hle : s ((j : ℤ) + 1) ≤ s i := h.strictMono.monotone (by omega)
            rw [hlow i t (ht.2.trans hle), hlow i _ ((h.time_lt j).le.trans hle)]
        split_ifs with hj
        · rw [← Finset.sum_erase_add _ _ hj,
            Finset.sum_congr rfl fun i hi => hne i (Finset.ne_of_mem_erase hi)]
          simp only [G, max_eq_left ht.1, min_eq_left ht.2, C]
        · rw [add_zero, Finset.sum_congr rfl fun i hi => hne i fun e => hj (e ▸ hi)]
          simp only [C, Finset.erase_eq_of_notMem hj]
      by_cases hj : j ∈ T
      · have hrow : row (j : ℤ) = r := (Finset.mem_filter.1 hj).2
        refine ((continuousOn_rowLog h.continuous h.crossings_spec (r := r)
          (fun t ht => hrow ▸ h.im_mem j ht) fun t _ => h.off t).sub
          (continuousOn_const (c := 2 * π * I * ((C - h.crossings (s j) : ℤ) : ℂ)))).congr
          fun t ht => ?_
        simp only [hC t ht, if_pos hj, Pi.sub_apply]
        push_cast
        ring
      · refine ContinuousOn.congr (f := fun t =>
          Complex.log (rowFun r (ℓ t)) - 2 * π * I * (C : ℂ)) ?_ fun t ht => by
            simp only [hC t ht, if_neg hj, add_zero]
        have hrow : row (j : ℤ) ≠ r := fun e =>
          hj (Finset.mem_filter.2 ⟨Finset.mem_range.2 hN, e⟩)
        refine ContinuousOn.sub (ContinuousOn.clog
          (((continuous_rowFun r).comp h.continuous).continuousOn) fun t ht =>
            rowFun_mem_slitPlane fun e => ?_) continuousOn_const
        obtain ⟨a, b⟩ := h.im_mem j ht
        rw [e] at a b
        have a' : (row (j : ℤ) : ℝ) < r + 1 := by linarith
        have b' : (r : ℝ) < row (j : ℤ) + 1 := by linarith
        have a'' : row (j : ℤ) < r + 1 := by exact_mod_cast a'
        have b'' : r < row (j : ℤ) + 1 := by exact_mod_cast b'
        omega
    have hall : ∀ M ≤ N, ContinuousOn
        (fun t => Complex.log (rowFun r (ℓ t)) - 2 * π * I * ((∑ i ∈ T, G i t : ℤ) : ℂ))
        (Icc (s 0) (s M)) := by
      intro M
      induction M with
      | zero => intro _; simp [continuousOn_singleton]
      | succ M ih =>
        intro hM
        rw [← Icc_union_Icc_eq_Icc (h.strictMono.monotone (show (0 : ℤ) ≤ M by positivity))
          (h.strictMono.monotone (show (M : ℤ) ≤ ((M + 1 : ℕ) : ℤ) by push_cast; omega))]
        refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
        rw [show ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 by push_cast; rfl]
        exact hpiece M (by omega)
    exact hall N le_rfl
  · rw [Complex.exp_sub, Complex.exp_log (rowFun_ne_zero (h.off t)),
      show (2 * π * I * ((∑ i ∈ T, G i t : ℤ) : ℂ)) = ((∑ i ∈ T, G i t : ℤ) : ℂ) * (2 * π * I) by
        ring, Complex.exp_int_mul_two_pi_mul_I, div_one]
  · have e0 : ∑ i ∈ T, G i (s 0) = 0 := Finset.sum_eq_zero fun i _ =>
      hlow i _ (h.strictMono.monotone (by positivity))
    have e1 : ∑ i ∈ T, G i (s N) = h.rowSum r := Finset.sum_congr rfl fun i hi =>
      hhigh i _ (h.strictMono.monotone (by
        have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1; omega))
    have e2 : rowFun r (ℓ (s N)) = rowFun r (ℓ (s 0)) := by
      rw [h.time_zero_add, h.apply_add_one, show gridShift v = 2 * (v.1 : ℂ) by
        apply Complex.ext <;> simp [hv], rowFun_add_two]
    simp only [e0, e1, e2, Int.cast_zero, mul_zero]
    ring

/-- The curve on the cylinder. -/
def cylCurve (_ : CutLine ℓ s row N v) : Set ℂ := (fun t => cylMap (ℓ t)) '' Icc (s 0) (s N)

theorem cylMap_period (hv : v.2 = 0) : cylMap (ℓ (s N)) = cylMap (ℓ (s 0)) :=
  cylMap_eq_iff.2 ⟨v.1, by
    rw [h.time_zero_add, h.apply_add_one]
    apply Complex.ext <;> simp [hv]⟩

theorem isJordanCurve_cylCurve (hv : v.2 = 0) : IsJordanCurve h.cylCurve := by
  rw [cylCurve, h.time_zero_add]
  refine isJordanCurve_image_period ((continuous_cylMap.comp h.continuous).continuousOn)
    (by rw [← h.time_zero_add]; exact h.cylMap_period hv) fun t _ u _ e => ?_
  obtain ⟨j, hj⟩ := cylMap_eq_iff.1 e
  exact h.eq_add_shift t u (j, 0) (by rw [hj]; congr 1; apply Complex.ext <;> simp)

theorem rowPoint_not_mem (r : ℤ) (c : Bool) : rowPoint r c ∉ h.cylCurve := by
  rintro ⟨t, -, ht⟩
  exact rowPoint_ne_cylMap (h.off t) ht

/-- A logarithm of the quotient along the line turns by the count. -/
theorem rowSum_eq (hv : v.2 = 0) {r : ℤ} {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Icc (s 0) (s N)))
    (hexp : ∀ t ∈ Icc (s 0) (s N), Complex.exp (ψ t) = rowRatio r (cylMap (ℓ t))) :
    ψ (s N) - ψ (s 0) = 2 * π * I * (h.rowSum r : ℂ) := by
  have hS : s 0 ≤ s N := h.strictMono.monotone (by positivity)
  obtain ⟨Φ, hΦ, hΦe, hΦd⟩ := h.rowFun_log r
  obtain ⟨μ, hμ, hμf, hμe⟩ := exists_log_rowFun (X := ℝ) h.continuous.continuousOn
    (S := Icc (s 0) (s N)) (r := r) fun t _ => h.off t
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc (hΦ.add hψ) hμ
    (fun t ht => by rw [Pi.add_apply, Complex.exp_add, hΦe t ht, hexp t ht, hμe t ht])
    (left_mem_Icc.2 hS)
  have a := hn _ (left_mem_Icc.2 hS)
  have b := hn _ (right_mem_Icc.2 hS)
  simp only [Pi.add_apply] at a b
  have c := hμf _ (right_mem_Icc.2 hS) _ (left_mem_Icc.2 hS) (h.cylMap_period hv)
  linear_combination b - a + c - hΦd hv

/-- The count of a row vanishes just when the two points are on one side. -/
theorem rowSum_eq_zero_iff (hv : v.2 = 0) (r : ℤ) : h.rowSum r = 0 ↔
    (rowPoint r false ∈ inside h.cylCurve ↔ rowPoint r true ∈ inside h.cylCurve) := by
  have hJ := h.isJordanCurve_cylCurve hv
  have hS : s 0 ≤ s N := h.strictMono.monotone (by positivity)
  have hc : Continuous fun t => cylMap (ℓ t) := continuous_cylMap.comp h.continuous
  constructor
  · intro h0
    obtain ⟨Φ, hΦ, hΦe, hΦd⟩ := h.rowFun_log r
    obtain ⟨μ, hμ, hμf, hμe⟩ := exists_log_rowFun (X := ℝ) h.continuous.continuousOn
      (S := Icc (s 0) (s N)) (r := r) fun t _ => h.off t
    refine mem_inside_iff_of_hasLogOn hJ.isCompact (h.rowPoint_not_mem r) ?_
    refine hasLogOn_image (L := fun t => μ t - Φ t) isCompact_Icc hc.continuousOn (hμ.sub hΦ)
      (fun t ht => by
        rw [Complex.exp_sub, ← hμe t ht, hΦe t ht,
          mul_div_cancel_left₀ _ (rowFun_ne_zero (h.off t))]) fun t ht u hu e => ?_
    obtain ⟨j, hj⟩ := cylMap_eq_iff.1 e
    obtain ⟨m, hm⟩ := h.eq_add_shift t u (j, 0)
      (by rw [hj]; congr 1; apply Complex.ext <;> simp)
    have e0 : Φ (s N) = Φ (s 0) := by simpa [h0, sub_eq_zero] using hΦd hv
    have e1 := hμf _ (right_mem_Icc.2 hS) _ (left_mem_Icc.2 hS) (h.cylMap_period hv)
    have hN := h.time_zero_add
    have b1 : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 :=
      ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
    have b2 : -1 ≤ m ∧ m ≤ 1 := ⟨by exact_mod_cast b1.1, by exact_mod_cast b1.2⟩
    rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl <;> push_cast at hm
    · rw [show t = s 0 by linarith [ht.1, hu.2], show u = s N by linarith [ht.1, hu.2]]
      simp only [e0, e1]
    · rw [show t = u by linarith]
    · rw [show t = s N by linarith [ht.2, hu.1], show u = s 0 by linarith [ht.2, hu.1]]
      simp only [e0, e1]
  · intro hiff
    obtain ⟨φ, hφ, hφe⟩ := hasLogOn_rowRatio hJ (h.rowPoint_not_mem r) hiff
    have := h.rowSum_eq hv (r := r) (ψ := fun t => φ (cylMap (ℓ t)))
      (hφ.comp hc.continuousOn fun t ht => mem_image_of_mem _ ht)
      (fun t ht => (hφe _ (mem_image_of_mem _ ht)).symm)
    rw [h.cylMap_period hv, sub_self] at this
    simpa [Real.pi_ne_zero] using this.symm

/-- With the point `c` inside and the other outside, the count is the turns of the line. -/
theorem rowSum_eq_turns (hv : v.2 = 0) (h0 : (0 : ℂ) ∈ inside h.cylCurve) {r : ℤ} {c : Bool}
    (hin : rowPoint r c ∈ inside h.cylCurve) (hout : rowPoint r (!c) ∉ inside h.cylCurve) :
    h.rowSum r = (if c then -1 else 1) * v.1 := by
  have hJ := h.isJordanCurve_cylCurve hv
  have hc : Continuous fun t => cylMap (ℓ t) := continuous_cylMap.comp h.continuous
  obtain ⟨φ, hφ, hφe⟩ := (hasLogOn_div_of_mem_connectedComponentIn hJ.isCompact.isClosed
    (hJ.isConnected_inside.isPreconnected.subset_connectedComponentIn hin inside_subset_compl
      h0)).mul (hasLogOn_sub_of_mem_outside hJ.isCompact
        ((mem_inside_or_mem_outside (h.rowPoint_not_mem r _)).resolve_left hout)).inv
  set ε : ℂ := if c then -1 else 1
  have hexp : ∀ t ∈ Icc (s 0) (s N),
      Complex.exp (ε * (π * I * ℓ t + φ (cylMap (ℓ t)))) = rowRatio r (cylMap (ℓ t)) := by
    intro t ht
    have hw := (hφe _ (mem_image_of_mem _ ht)).symm
    have hne := cylMap_ne_zero (ℓ t)
    have e : Complex.exp (π * I * ℓ t + φ (cylMap (ℓ t))) =
        (cylMap (ℓ t) - rowPoint r c) / (cylMap (ℓ t) - rowPoint r (!c)) := by
      simp only [Complex.exp_add, show Complex.exp (π * I * ℓ t) = cylMap (ℓ t) from rfl, hw, sub_zero]
      field_simp
    cases c
    · simp only [ε, Bool.false_eq_true, if_false, one_mul, e]
      rfl
    · simp only [ε, if_true, neg_mul, one_mul, Complex.exp_neg, e, inv_div]
      rfl
  have := h.rowSum_eq hv (r := r) (ψ := fun t => ε * (π * I * ℓ t + φ (cylMap (ℓ t))))
    (continuousOn_const.mul (((continuous_const.mul h.continuous).continuousOn).add
      (hφ.comp hc.continuousOn fun t ht => mem_image_of_mem _ ht))) hexp
  rw [h.cylMap_period hv, h.time_zero_add, h.apply_add_one,
    show gridShift v = 2 * (v.1 : ℂ) by apply Complex.ext <;> simp [hv]] at this
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h3 : ((h.rowSum r : ℤ) : ℂ) = (((if c then -1 else 1) * v.1 : ℤ) : ℂ) := by
    refine mul_left_cancel₀ h2 ?_
    rw [← this]
    cases c <;> simp [ε] <;> ring
  exact_mod_cast h3

theorem zero_mem_inside (hv : v.2 = 0) (hk : v.1 ≠ 0) : (0 : ℂ) ∈ inside h.cylCurve := by
  have hJ := h.isJordanCurve_cylCurve hv
  have hnot : (0 : ℂ) ∉ h.cylCurve := fun ⟨t, _, ht⟩ => cylMap_ne_zero _ ht
  refine (mem_inside_or_mem_outside hnot).resolve_right fun ho => hk ?_
  obtain ⟨φ, hφ, hφe⟩ := hasLogOn_id_of_zero_mem_outside hJ.isCompact ho
  have hS : s 0 ≤ s N := h.strictMono.monotone (by positivity)
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc
    (φ := fun t => (π : ℂ) * I * ℓ t) (ψ := fun t => φ (cylMap (ℓ t)))
    ((continuous_const.mul h.continuous).continuousOn)
    (hφ.comp (continuous_cylMap.comp h.continuous).continuousOn fun t ht => mem_image_of_mem _ ht)
    (fun t ht => (hφe _ (mem_image_of_mem _ ht))) (left_mem_Icc.2 hS)
  have a := hn _ (left_mem_Icc.2 hS)
  have b := hn _ (right_mem_Icc.2 hS)
  rw [h.cylMap_period hv, h.time_zero_add, h.apply_add_one,
    show gridShift v = 2 * (v.1 : ℂ) by apply Complex.ext <;> simp [hv]] at b
  have : ((π : ℂ) * I * 2) * (v.1 : ℂ) = 0 := by linear_combination b - a
  simpa [Real.pi_ne_zero] using this

/-- Going round the cylinder, the points of a class inside lie in a final segment of rows. -/
theorem rowPoint_succ_mem (hv : v.2 = 0) (h0 : (0 : ℂ) ∈ inside h.cylCurve) {r : ℤ} {c : Bool}
    (hin : rowPoint r c ∈ inside h.cylCurve) : rowPoint (r + 1) c ∈ inside h.cylCurve := by
  have hdisj : Disjoint h.cylCurve ((fun z : ℂ => ((Real.exp π : ℝ) : ℂ) * z) '' h.cylCurve) := by
    rw [disjoint_left]
    rintro _ ⟨t, -, rfl⟩ ⟨_, ⟨u, -, rfl⟩, e⟩
    have : cylMap (ℓ t) = cylMap (ℓ u + gridShift (0, -1)) := by
      simp only at e
      rw [← e, cylMap, cylMap, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp
      ring
    obtain ⟨j, hj⟩ := cylMap_eq_iff.1 this
    have hj' : ℓ t = ℓ u + gridShift (j, -1) := by
      rw [hj]; apply Complex.ext <;> simp
    obtain ⟨m, rfl⟩ := h.eq_add_shift t u _ hj'
    have key : ∀ m : ℤ, (ℓ (u + m)).im = (ℓ u).im := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        push_cast at ih ⊢
        rw [← add_assoc, h.apply_add_one, add_im, ih, gridShift_im, hv]
        simp
      | pred m ih =>
        push_cast at ih ⊢
        have := congrArg Complex.im (h.apply_add_one (u + (-m - 1)))
        rw [show u + (-(m : ℝ) - 1) + 1 = u + -(m : ℝ) by ring, add_im, gridShift_im, hv, ih]
          at this
        simpa using this.symm
    have := congrArg Complex.im hj'
    rw [key, add_im, gridShift_im] at this
    simp at this
  have hsub := subset_inside_dilation (h.isJordanCurve_cylCurve hv) h0
    (Real.one_lt_exp_iff.2 Real.pi_pos) hdisj (Or.inl hin)
  rw [show (fun z : ℂ => ((Real.exp π : ℝ) : ℂ) * z) = Homeomorph.mulLeft₀ ((Real.exp π : ℝ) : ℂ)
    (by simp) from rfl, inside_image] at hsub
  obtain ⟨x, hx, hxe⟩ := hsub
  rw [← rowPoint_succ] at hxe
  exact mul_left_cancel₀ (by simp) hxe ▸ hx

theorem sum_rowSum : ∑ i ∈ Finset.range N, h.count i =
    ∑ r ∈ (Finset.range N).image (fun i : ℕ => row (i : ℤ)), h.rowSum r :=
  (Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem _ hi) _).symm

theorem rowSum_of_not_mem {r : ℤ} (hr : r ∉ (Finset.range N).image (fun i : ℕ => row (i : ℤ))) :
    h.rowSum r = 0 := by
  rw [rowSum, Finset.filter_false_of_mem fun i hi e => hr (Finset.mem_image.2 ⟨i, hi, e⟩),
    Finset.sum_empty]

/-- **Vanishing exponent sums.** If the quotient is commutative and both sums vanish, the line is
closed and encloses both or neither of the classes of centres. -/
theorem enclosed_iff_of_sums_eq_zero
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈
      Subgroup.normalClosure ({h.word} : Set (FreeGroup Bool)))
    (hv : v.2 = 0) (hsum : ∑ i ∈ Finset.range N, h.count i = 0) :
    v = 0 ∧ IsJordanCurve (range ℓ) ∧
      ((∃ r j, rowCentre r false j ∈ inside (range ℓ)) ↔
        ∃ r j, rowCentre r true j ∈ inside (range ℓ)) := by
  have hsum' := h.sum_rowSum.symm.trans hsum
  -- some row has its points on both sides
  obtain ⟨r₁, hr₁⟩ := exists_rowSum_ne_zero (fun i : ℕ => row (i : ℤ))
    (fun i _ => by push_cast; exact h.row_succ_eq _)
    (by have := h.row_add 0; rw [zero_add, hv, add_zero] at this; simpa using this) hcomm
  change h.rowSum r₁ ≠ 0 at hr₁
  by_cases hk : v.1 = 0
  · have hv0 : v = 0 := Prod.ext hk hv
    have hper : ∀ t, ℓ (t + 1) = ℓ t := fun t => by rw [h.apply_add_one, hv0]; simp
    have hperiodic : Function.Periodic ℓ 1 := hper
    have hrange : range ℓ = ℓ '' Icc (s 0) (s N) := by
      rw [h.time_zero_add, hperiodic.image_Icc one_pos]
    have hJ : IsJordanCurve (range ℓ) := by
      rw [hrange, h.time_zero_add]
      exact isJordanCurve_image_period h.continuous.continuousOn (hper _)
        fun t _ u _ e => h.eq_add_shift t u 0 (by simpa using e)
    refine ⟨hv0, hJ, ?_⟩
    -- translates of the cell are apart
    have hcell : ∀ w : ℤ × ℤ, w ≠ 0 → ∀ z ∈ cell (range ℓ), z + gridShift w ∉ cell (range ℓ) := by
      intro w hw z hz hz'
      have hne : gridShift w ≠ 0 := fun e => hw (Prod.ext
        (by have := congrArg Complex.re e; simpa using this)
        (by have := congrArg Complex.im e; simpa using this))
      refine (hJ.disjoint_cell_translate hne ?_).le_bot ⟨hz', z, hz, rfl⟩
      rw [disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨_, ⟨u, rfl⟩, e⟩
      obtain ⟨m, rfl⟩ := h.eq_add_shift t u w e.symm
      change ℓ u + gridShift w = _ at e
      have hm : ℓ (u + (m : ℝ)) = ℓ u := by simpa using hperiodic.int_mul m u
      rw [hm] at e
      exact hne (add_eq_left.1 e)
    have happ : ∀ z ∈ cell (range ℓ), ∀ w : ℤ × ℤ, z + gridShift w ∈ cell (range ℓ) → w = 0 :=
      fun z hz w hz' => by_contra fun hw => hcell w hw z hz hz'
    have hmem : ∀ r c, rowPoint r c ∈ inside h.cylCurve ↔
        ∃ j, rowCentre r c j ∈ inside (range ℓ) := fun r c => by
      rw [cylCurve, ← image_image cylMap ℓ, ← hrange]
      exact rowPoint_mem_inside_image_iff hJ (injOn_cylMap_cell happ) r c
    have huniq : ∀ c r r', rowPoint r c ∈ inside h.cylCurve → rowPoint r' c ∈ inside h.cylCurve →
        r = r' := by
      intro c r r' h1 h2
      obtain ⟨j, hj⟩ := (hmem r c).1 h1
      obtain ⟨j', hj'⟩ := (hmem r' c).1 h2
      by_contra hne
      refine hcell (j' - j, r' - r) (by simp [sub_eq_zero]; tauto) _ (inside_subset_cell _ hj) ?_
      rw [rowCentre_add_gridShift, add_sub_cancel, add_sub_cancel]
      exact inside_subset_cell _ hj'
    -- one class alone would give a count that is not zero
    have hone : ∀ c, (∃ r, rowPoint r c ∈ inside h.cylCurve) →
        ∃ r, rowPoint r (!c) ∈ inside h.cylCurve := by
      rintro c ⟨r₀, hr₀⟩
      by_contra hnone
      push Not at hnone
      have hr0 : h.rowSum r₀ ≠ 0 := fun e => by
        have := (h.rowSum_eq_zero_iff hv r₀).1 e
        cases c
        · exact hnone r₀ (this.1 hr₀)
        · exact hnone r₀ (this.2 hr₀)
      refine hr0 ?_
      rw [← hsum', Finset.sum_eq_single r₀ (fun r _ hr => (h.rowSum_eq_zero_iff hv r).2 ?_)
        h.rowSum_of_not_mem]
      cases c
      · exact iff_of_false (fun h1 => hr (huniq false _ _ h1 hr₀)) (hnone r)
      · exact iff_of_false (hnone r) fun h1 => hr (huniq true _ _ h1 hr₀)
    have := hone false
    have := hone true
    simp only [hmem, Bool.not_false, Bool.not_true] at *
    constructor <;> assumption
  · exfalso
    have h0 := h.zero_mem_inside hv hk
    have hup : ∀ c (r r' : ℤ), r ≤ r' → rowPoint r c ∈ inside h.cylCurve →
        rowPoint r' c ∈ inside h.cylCurve := fun c r r' hle hin => by
      induction r', hle using Int.leInduction with
      | base => exact hin
      | succ n _ ih => exact h.rowPoint_succ_mem hv h0 ih
    have hval : ∀ r, h.rowSum r = 0 ∨ ∃ c, h.rowSum r = (if c then -1 else 1) * v.1 ∧
        rowPoint r c ∈ inside h.cylCurve ∧ rowPoint r (!c) ∉ inside h.cylCurve := by
      intro r
      by_cases h1 : rowPoint r false ∈ inside h.cylCurve <;>
        by_cases h2 : rowPoint r true ∈ inside h.cylCurve
      · exact Or.inl ((h.rowSum_eq_zero_iff hv r).2 (iff_of_true h1 h2))
      · exact Or.inr ⟨false, h.rowSum_eq_turns hv h0 h1 h2, h1, h2⟩
      · exact Or.inr ⟨true, h.rowSum_eq_turns hv h0 h2 h1, h2, h1⟩
      · exact Or.inl ((h.rowSum_eq_zero_iff hv r).2 (iff_of_false h1 h2))
    obtain ⟨c, hc, hc1, hc2⟩ := (hval r₁).resolve_left hr₁
    have hsame : ∀ r, h.rowSum r = 0 ∨ h.rowSum r = h.rowSum r₁ := by
      intro r
      rcases hval r with e | ⟨d, hd, hd1, hd2⟩
      · exact Or.inl e
      rcases eq_or_ne d c with rfl | hne
      · exact Or.inr (hd.trans hc.symm)
      · obtain rfl : d = !c := by cases c <;> cases d <;> simp_all
        rw [Bool.not_not] at hd2
        rcases le_total r r₁ with hle | hle
        · exact absurd (hup _ _ _ hle hd1) hc2
        · exact absurd (hup _ _ _ hle hc1) hd2
    have hprod : ∀ r, 0 ≤ h.rowSum r₁ * h.rowSum r := fun r => by
      rcases hsame r with e | e <;> rw [e]
      · simp
      · exact mul_self_nonneg _
    have hmem : r₁ ∈ (Finset.range N).image (fun i : ℕ => row (i : ℤ)) :=
      not_not.1 fun hn => hr₁ (h.rowSum_of_not_mem hn)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hprod r).1
      (by rw [← Finset.mul_sum, hsum', mul_zero]) r₁ hmem
    exact hr₁ (mul_self_eq_zero.1 hz)

end CutLine

end Manifold3.SeifertIsotopy

end
