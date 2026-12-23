import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.BirthHandle.BentSlice

/-!
# The standard handle carried onto the model birth

First the height is changed along lines of constant `(v, w)`, carrying the knots of the slice of
the handle to those of the slice of the birth, less and less for large `|v|`; then `v` along lines
of constant `(u, w)`, carrying the root of the one function to that of the other. The composite is
the identity outside a box and carries the lower side with the handle onto that of the birth.

## Main results

* `exists_straighten`.
-/

noncomputable section

open Set Real

namespace Canon.CassonHeegaard

open BirthModel (Space)

/-- The clamping to `[-50, 50]`. -/
def boxClamp (x : ℝ) : ℝ := max (-50) (min x 50)

theorem boxClamp_sq_le (x : ℝ) : boxClamp x ^ 2 ≤ 2500 := by
  have h1 : -50 ≤ boxClamp x := le_max_left _ _
  have h2 : boxClamp x ≤ 50 := max_le (by norm_num) (min_le_right _ _)
  nlinarith

theorem boxClamp_of_abs_le {x : ℝ} (h : |x| ≤ 50) : boxClamp x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [boxClamp, min_eq_left h2, max_eq_right h1]

theorem abs_boxClamp_of_lt {x : ℝ} (h : 50 < |x|) : |boxClamp x| = 50 := by
  rcases lt_abs.1 h with h | h
  · rw [boxClamp, min_eq_right h.le, max_eq_right (by norm_num)]
    norm_num
  · rw [boxClamp, min_eq_left (by linarith), max_eq_left (by linarith)]
    norm_num

/-- The knots `-4`, three middle ones and `50`. -/
def lineKnots (k : Fin 3 → ℝ) : ℕ → ℝ
  | 0 => -4
  | 1 => k 0
  | 2 => k 1
  | 3 => k 2
  | _ => 50

/-- The knots `-50`, `-σ`, `σ` and `50`. -/
def sideKnots (σ : ℝ) : ℕ → ℝ
  | 0 => -50
  | 1 => -σ
  | 2 => σ
  | _ => 50

/-- Space as the plane of two coordinates times the line of the remaining one. -/
def splitCoord (i : Fin 3) : Space ≃ₜ (ℝ × ℝ) × ℝ where
  toFun x := ((x (i.succAbove 0), x (i.succAbove 1)), x i)
  invFun q := WithLp.toLp 2 (Fin.insertNth i q.2 ![q.1.1, q.1.2])
  left_inv x := by
    ext j
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · simp
    · fin_cases k <;> simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The knots of a line make a pair for any weight `τ` between those of the two slices. -/
theorem isKnotPair_line {kA kB : Fin 3 → ℝ → ℝ} {gA gB : ℝ × ℝ → ℝ} (hA : SliceKnots gA kA)
    (hB : SliceKnots gB kB) {α : Type*} [TopologicalSpace α] {w τ : α → ℝ} (hw : Continuous w)
    (hw2 : ∀ y, w y ^ 2 ≤ 2500) (hτc : Continuous τ) (hτ : ∀ y, τ y ∈ Icc (0 : ℝ) 1) :
    IsKnotPair 4 (fun j y => (lineKnots (fun i => kA i (w y)) j - -4) / (50 - -4))
      fun j y => ((1 - τ y) * lineKnots (fun i => kA i (w y)) j +
        τ y * lineKnots (fun i => kB i (w y)) j - -4) / (50 - -4) := by
  have := hA.continuous
  have := hB.continuous
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun y => ?_, fun y => ?_, fun j hj y => ?_⟩
  · interval_cases j <;> simp only [lineKnots] <;> fun_prop
  · interval_cases j <;> simp only [lineKnots] <;> fun_prop
  · constructor <;> simp only [lineKnots] <;> ring
  · constructor <;> simp only [lineKnots] <;> ring
  have hlt : ∀ {a b a' b' : ℝ}, a < b → a' < b' →
      (1 - τ y) * a + τ y * a' < (1 - τ y) * b + τ y * b' := fun {a b a' b'} h h' => by
    rcases (hτ y).2.lt_or_eq with h1 | h1
    · nlinarith [(hτ y).1]
    · rw [h1]; linarith
  set a := lineKnots fun i => kA i (w y)
  set b := lineKnots fun i => kB i (w y)
  refine Or.imp (fun h => ⟨div_lt_div_of_pos_right (by linarith [h.1]) (by norm_num),
      div_lt_div_of_pos_right (by linarith [hlt h.1 h.2]) (by norm_num)⟩)
    (fun h => ⟨by rw [h.1], by rw [h.1, h.2]⟩)
    (show (a j < a (j + 1) ∧ b j < b (j + 1)) ∨ (a j = a (j + 1) ∧ b j = b (j + 1)) from ?_)
  interval_cases j
  · exact .inl ⟨hA.gt_neg_four _, hB.gt_neg_four _⟩
  · rcases le_or_gt (2 / 3) (w y ^ 2) with h | h
    · exact .inr ⟨(hA.eq_iff _).2 h, (hB.eq_iff _).2 h⟩
    · exact .inl ⟨(hA.le _).lt_of_ne fun e => h.not_ge ((hA.eq_iff _).1 e),
        (hB.le _).lt_of_ne fun e => h.not_ge ((hB.eq_iff _).1 e)⟩
  · exact .inl ⟨hA.lt _, hB.lt _⟩
  · exact .inl ⟨hA.lt_fifty _ (hw2 y), hB.lt_fifty _ (hw2 y)⟩

/-- An increasing map carrying the knots of the one slice to those of the other keeps the
signs. -/
theorem slice_signs {kA kB : Fin 3 → ℝ → ℝ} {gA gB : ℝ × ℝ → ℝ} (hA : SliceKnots gA kA)
    (hB : SliceKnots gB kB) {φ : ℝ → ℝ} (hφ : StrictMono φ) {w : ℝ}
    (hk : ∀ i, φ (kA i w) = kB i w) (u : ℝ) :
    (0 < gA (u, w) ↔ 0 < gB (φ u, w)) ∧ (gA (u, w) < 0 ↔ gB (φ u, w) < 0) := by
  have hp : 0 < gA (u, w) ↔ 0 < gB (φ u, w) := by
    simp only [hA.pos_iff, hB.pos_iff, ← hk, hφ.lt_iff_lt]
  have hz : gA (u, w) = 0 ↔ gB (φ u, w) = 0 := by
    simp only [hA.zero_iff, hB.zero_iff, ← hk, hφ.injective.eq_iff]
  have key : ∀ g : ℝ, g < 0 ↔ ¬0 < g ∧ ¬g = 0 := fun g =>
    ⟨fun h => ⟨h.not_gt, h.ne⟩, fun h => (not_lt.1 h.1).lt_of_ne h.2⟩
  exact ⟨hp, by rw [key, key, hp, hz]⟩

/-- The root, cut to `[0, 2200]`, as a distance. -/
def sideRoot (r : ℝ) : ℝ := √(min (max r 0) 2200)

theorem sideRoot_lt (r : ℝ) : sideRoot r < 50 := by
  refine (sqrt_lt' (by norm_num)).2 ?_
  linarith [min_le_right (max r 0) 2200]

theorem sideRoot_eq_zero_iff (r : ℝ) : sideRoot r = 0 ↔ r ≤ 0 := by
  rw [sideRoot, sqrt_eq_zero (le_min (le_max_right _ _) (by norm_num))]
  constructor
  · intro h
    by_contra! hr
    rw [max_eq_left hr.le] at h
    rcases min_choice r 2200 with e | e <;> linarith
  · intro h
    rw [max_eq_right h, min_eq_left (by norm_num)]

/-- Knots for the roots of two functions with the same vanishing make a pair. -/
theorem isKnotPair_side {α : Type*} [TopologicalSpace α] {a b : α → ℝ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ y, a y ≤ 0 ↔ b y ≤ 0) :
    IsKnotPair 3 (fun j y => (sideKnots (sideRoot (a y)) j - -50) / (50 - -50))
      fun j y => (sideKnots (sideRoot (b y)) j - -50) / (50 - -50) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun y => ?_, fun y => ?_, fun j hj y => ?_⟩
  · interval_cases j <;> simp only [sideKnots, sideRoot] <;> fun_prop
  · interval_cases j <;> simp only [sideKnots, sideRoot] <;> fun_prop
  · constructor <;> simp only [sideKnots] <;> ring
  · constructor <;> simp only [sideKnots] <;> ring
  have h0 : ∀ r, 0 ≤ sideRoot r := fun r => sqrt_nonneg _
  set c := sideKnots (sideRoot (a y))
  set d := sideKnots (sideRoot (b y))
  refine Or.imp (fun h => ⟨div_lt_div_of_pos_right (by linarith [h.1]) (by norm_num),
      div_lt_div_of_pos_right (by linarith [h.2]) (by norm_num)⟩)
    (fun h => ⟨by rw [h.1], by rw [h.2]⟩)
    (show (c j < c (j + 1) ∧ d j < d (j + 1)) ∨ (c j = c (j + 1) ∧ d j = d (j + 1)) from ?_)
  interval_cases j
  · exact .inl ⟨by simp only [c, sideKnots]; linarith [sideRoot_lt (a y)],
      by simp only [d, sideKnots]; linarith [sideRoot_lt (b y)]⟩
  · rcases le_or_gt (a y) 0 with ha' | ha'
    · exact .inr ⟨by simp [c, sideKnots, (sideRoot_eq_zero_iff _).2 ha'],
        by simp [d, sideKnots, (sideRoot_eq_zero_iff _).2 ((h y).1 ha')]⟩
    · have hb' : 0 < sideRoot (b y) := (h0 _).lt_of_ne fun e =>
        ha'.not_ge ((h y).2 ((sideRoot_eq_zero_iff _).1 e.symm))
      have ha'' : 0 < sideRoot (a y) := (h0 _).lt_of_ne fun e =>
        ha'.not_ge ((sideRoot_eq_zero_iff _).1 e.symm)
      exact .inl ⟨by simp only [c, sideKnots]; linarith, by simp only [d, sideKnots]; linarith⟩
  · exact .inl ⟨sideRoot_lt _, sideRoot_lt _⟩

/-- A homeomorphism fixed outside a box carries the lower side with the handle onto that of the
birth. -/
theorem exists_straighten : ∃ H : Space ≃ₜ Space,
    (∀ x : Space, 50 < |x 0| ∨ 54 < |x 1| ∨ 50 < |x 2| → H x = x) ∧
    ∀ x : Space, handleHeight (x 0, x 2) (x 1 ^ 2) ≤ 0 ↔
      bentHeight (H x 0, H x 2) (H x 1 ^ 2) ≤ 0 := by
  obtain ⟨kA, hkA, hfA⟩ := exists_handleSlice
  obtain ⟨kB, hkB, hfB⟩ := exists_bentSlice
  obtain ⟨rA, hrAc, hrA⟩ := exists_handleRoot
  obtain ⟨rB, hrBc, hrB⟩ := exists_bentRoot
  have hclamp : Continuous boxClamp := by unfold boxClamp; fun_prop
  -- along the lines of the first coordinate
  set τ : ℝ × ℝ → ℝ := fun y => max 0 (min 1 ((54 - |y.1|) / 2))
  set K : ℝ × ℝ → ℕ → ℝ := fun y => lineKnots fun i => kA i (boxClamp y.2)
  set K' : ℝ × ℝ → ℕ → ℝ := fun y => lineKnots fun i => kB i (boxClamp y.2)
  obtain ⟨L, hL1, hLm, hLk, hLout, hLeq, hLsame⟩ := IsKnotPair.exists_fibreShift
    (s := fun j y => K y j) (t := fun j y => (1 - τ y) * K y j + τ y * K' y j)
    (show (-4 : ℝ) < 50 by norm_num) (isKnotPair_line hkA hkB (w := fun y : ℝ × ℝ => boxClamp y.2)
      (hclamp.comp continuous_snd) (fun y => boxClamp_sq_le y.2) (τ := τ) (by fun_prop)
      fun y => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  set θ : ℝ → ℝ → ℝ := fun w u => (L ((0, w), u)).2
  have hpair : ∀ y u, L (y, u) = (y, (L (y, u)).2) := fun y u => Prod.ext (hL1 (y, u)) rfl
  have hτ1 : ∀ y : ℝ × ℝ, |y.1| ≤ 52 → τ y = 1 := fun y h => by
    simp only [τ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hknot : ∀ w i, θ w (kA i (boxClamp w)) = kB i (boxClamp w) := fun w i => by
    have hj : (i : ℕ) + 1 ≤ 4 := by omega
    have := hLk (0, w) ((i : ℕ) + 1) hj
    rw [hτ1 (0, w) (by norm_num)] at this
    fin_cases i <;> simpa [K, K', lineKnots] using this
  have hsame : ∀ v w u, |v| ≤ 52 → (L ((v, w), u)).2 = θ w u := fun v w u h =>
    hLsame (v, w) (0, w) (fun j _ => ⟨rfl, by rw [hτ1 (v, w) h, hτ1 (0, w) (by norm_num)]⟩) u
  have hfar : ∀ v w, 46 ≤ |w| → ∀ u, L ((v, w), u) = ((v, w), u) := fun v w hw u => by
    refine hLeq (v, w) (fun j hj => ?_) u
    have h2 : 2116 ≤ boxClamp w ^ 2 := by
      rcases le_or_gt |w| 50 with h | h
      · rw [boxClamp_of_abs_le h, ← sq_abs]; nlinarith
      · rw [← sq_abs, abs_boxClamp_of_lt h]; norm_num
    obtain ⟨a0, a1, a2⟩ := hfA _ h2
    obtain ⟨b0, b1, b2⟩ := hfB _ h2
    interval_cases j <;> simp [K, K', lineKnots, a0, a1, a2, b0, b1, b2] <;> ring
  have hmove : ∀ v w u, (L ((v, w), u)).2 ≠ u →
      -4 < u ∧ u < 50 ∧ -4 < (L ((v, w), u)).2 ∧ (L ((v, w), u)).2 < 50 ∧ |w| < 46 :=
    fun v w u h => by
    have h1 : -4 < u := by by_contra! h'; exact h (by rw [hLout _ (.inl h')])
    have h2 : u < 50 := by by_contra! h'; exact h (by rw [hLout _ (.inr h')])
    refine ⟨h1, h2, ?_, ?_, by by_contra! h'; exact h (by rw [hfar v w h' u])⟩
    · have := hLm (v, w) h1
      simpa [hLout ((v, w), (-4 : ℝ)) (.inl le_rfl)] using this
    · have := hLm (v, w) h2
      simpa [hLout ((v, w), (50 : ℝ)) (.inr le_rfl)] using this
  -- along the lines of the second coordinate
  set qc : ℝ × ℝ → ℝ × ℝ := fun q => (boxClamp q.1, boxClamp q.2)
  set back : ℝ × ℝ → ℝ × ℝ := fun q => ((L.symm ((0, (qc q).2), (qc q).1)).2, (qc q).2)
  have hback : Continuous back := by fun_prop
  have hθback : ∀ q, θ (qc q).2 (back q).1 = (qc q).1 := fun q => by
    have h1 := L.apply_symm_apply (((0 : ℝ), (qc q).2), (qc q).1)
    have h2 : (L.symm ((0, (qc q).2), (qc q).1)).1 = (0, (qc q).2) := by
      have := hL1 (L.symm ((0, (qc q).2), (qc q).1))
      rw [h1] at this
      exact this.symm
    calc θ (qc q).2 (back q).1
        = (L ((L.symm ((0, (qc q).2), (qc q).1)).1, (L.symm ((0, (qc q).2), (qc q).1)).2)).2 := by
          rw [h2]
      _ = (qc q).1 := by rw [Prod.mk.eta, h1]
  have hcl : ∀ q : ℝ × ℝ, boxClamp (qc q).2 = (qc q).2 := fun q => boxClamp_of_abs_le (by
    rcases le_or_gt |q.2| 50 with h | h
    · simpa [qc, boxClamp_of_abs_le h] using h
    · simp [qc, abs_boxClamp_of_lt h])
  have hsigns : ∀ q, (rA (back q) < 0 ↔ rB (qc q) < 0) ∧ (rA (back q) ≤ 0 ↔ rB (qc q) ≤ 0) :=
    fun q => by
    have hs := slice_signs hkA hkB (φ := θ (qc q).2) (hLm _) (w := (qc q).2)
      (fun i => by simpa only [hcl] using hknot (qc q).2 i) (back q).1
    rw [hθback] at hs
    refine ⟨?_, ?_⟩
    · rw [← (hrA _ 0).2.2, ← (hrB _ 0).2.2]
      exact hs.1
    · rw [← not_lt, ← not_lt, not_iff_not, ← (hrA _ 0).1, ← (hrB _ 0).1]
      exact hs.2
  obtain ⟨L', hL'1, hL'm, hL'k, hL'out, hL'eq, -⟩ := IsKnotPair.exists_fibreShift
    (s := fun j q => sideKnots (sideRoot (rA (back q))) j)
    (t := fun j q => sideKnots (sideRoot (rB (qc q))) j)
    (show (-50 : ℝ) < 50 by norm_num)
    (isKnotPair_side (hrAc.comp hback) (hrBc.comp (by fun_prop)) fun q => (hsigns q).2)
  have hboth : ∀ p : ℝ × ℝ, (∀ t, (handleHeight p t = 0 ↔ t = rA p) ∧
      (0 < handleHeight p t ↔ rA p < t)) ∧ ∀ t, (bentHeight p t = 0 ↔ t = rB p) ∧
      (0 < bentHeight p t ↔ rB p < t) := fun p => ⟨fun t => (hrA p t).2, fun t => (hrB p t).2⟩
  -- where nothing moves
  have hedge : ∀ q : ℝ × ℝ, 50 < |q.1| ∨ 50 < |q.2| → ∀ v, L' (q, v) = (q, v) := fun q hq v => by
    refine hL'eq q (fun j _ => ?_) v
    have hbk : back q = qc q := by
      refine Prod.ext ?_ rfl
      show (L.symm ((0, (qc q).2), (qc q).1)).2 = (qc q).1
      have : L ((0, (qc q).2), (qc q).1) = ((0, (qc q).2), (qc q).1) := by
        rcases hq with h | h
        · refine hLout _ ?_
          rcases lt_abs.1 h with h' | h'
          · exact .inr (by simp [qc, boxClamp, h'.le])
          · refine .inl (show boxClamp q.1 ≤ -4 from ?_)
            rw [boxClamp, min_eq_left (by linarith), max_eq_left (by linarith)]
            norm_num
        · exact hfar 0 _ (by simp [qc, abs_boxClamp_of_lt h]; norm_num) _
      rw [← this, L.symm_apply_apply]
    have hm : max (rA (qc q)) 0 = max (rB (qc q)) 0 := by
      refine max_root_eq_of_far (hboth _).1 (hboth _).2 (.inl ?_)
      have h0 : 0 ≤ max (rA (qc q)) 0 := le_max_right _ _
      rcases hq with h | h
      · have : (qc q).1 ^ 2 = 2500 := by
          rw [← sq_abs, show |(qc q).1| = 50 from abs_boxClamp_of_lt h]; norm_num
        nlinarith [sq_nonneg (qc q).2]
      · have : (qc q).2 ^ 2 = 2500 := by
          rw [← sq_abs, show |(qc q).2| = 50 from abs_boxClamp_of_lt h]; norm_num
        nlinarith [sq_nonneg (qc q).1]
    simp [sideRoot, hbk, hm]
  let H : Space ≃ₜ Space := (((splitCoord 0).trans L).trans (splitCoord 0).symm).trans
    (((splitCoord 1).trans L').trans (splitCoord 1).symm)
  have hH : ∀ x : Space, H x 0 = (L ((x 1, x 2), x 0)).2 ∧ H x 2 = x 2 ∧
      H x 1 = (L' (((L ((x 1, x 2), x 0)).2, x 2), x 1)).2 := fun x => by
    have s0 : ∀ z : Space, splitCoord 0 z = ((z 1, z 2), z 0) := fun z => rfl
    have s1 : ∀ z : Space, splitCoord 1 z = ((z 0, z 2), z 1) := fun z => rfl
    set y := (splitCoord 0).symm (L (splitCoord 0 x))
    have hy : splitCoord 0 y = L (splitCoord 0 x) := (splitCoord 0).apply_symm_apply _
    rw [s0, s0, hpair] at hy
    simp only [Prod.mk.injEq] at hy
    obtain ⟨⟨hy1, hy2⟩, hy0⟩ := hy
    have hz : splitCoord 1 (H x) = L' (splitCoord 1 y) := (splitCoord 1).apply_symm_apply _
    rw [s1, s1, hy1, hy2, hy0, show L' (((L ((x 1, x 2), x 0)).2, x 2), x 1) =
      (((L ((x 1, x 2), x 0)).2, x 2), (L' (((L ((x 1, x 2), x 0)).2, x 2), x 1)).2) from
      Prod.ext (hL'1 _) rfl] at hz
    simp only [Prod.mk.injEq] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hout : ∀ x : Space, 50 < |x 0| ∨ 54 < |x 1| ∨ 50 < |x 2| → H x = x := fun x hx => by
    obtain ⟨e0, e2, e1⟩ := hH x
    have hL : (L ((x 1, x 2), x 0)).2 = x 0 := by
      rcases hx with h | h | h
      · rw [hLout]
        rcases lt_abs.1 h with h' | h'
        · exact .inr h'.le
        · exact .inl (by linarith)
      · have hτ0 : τ (x 1, x 2) = 0 := by
          simp only [τ]
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hLeq _ (fun j _ => by rw [hτ0]; ring)]
      · rw [hfar _ _ (by linarith)]
    have h1 : (L' ((x 0, x 2), x 1)).2 = x 1 := by
      rcases hx with h | h | h
      · rw [hedge _ (.inl h)]
      · rw [hL'out]
        rcases lt_abs.1 h with h' | h'
        · exact .inr (by linarith)
        · exact .inl (by linarith)
      · rw [hedge _ (.inr h)]
    ext i
    fin_cases i
    · exact e0.trans hL
    · exact e1.trans (by rw [hL, h1]; rfl)
    · exact e2
  refine ⟨H, hout, fun x => ?_⟩
  obtain ⟨e0, e2, e1⟩ := hH x
  rw [e0, e2, e1]
  set u := x 0
  set v := x 1
  set w := x 2
  set u' := (L ((v, w), u)).2
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hfarpt : ∀ a : ℝ, 2048 ≤ a ^ 2 + v ^ 2 + w ^ 2 →
      (handleHeight (a, w) (v ^ 2) ≤ 0 ↔ bentHeight (a, w) (v ^ 2) ≤ 0) := fun a h => by
    rw [bentHeight_eq_flat (by simpa [hv2] using h),
      handleHeight_nonpos_iff hv2 (by simp; linarith)]
  rcases lt_or_ge 52 |v| with hv | hv
  · have hv' : (L' ((u', w), v)).2 = v := by
      rw [hL'out]
      rcases lt_abs.1 hv with h | h
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    rw [hv']
    have h52 : 2704 ≤ v ^ 2 := by rw [← sq_abs]; nlinarith
    by_cases hu : u' = u
    · rw [hu]
      exact hfarpt u (by nlinarith [sq_nonneg u, sq_nonneg w])
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hmove v w u hu
      have hw : w ^ 2 ≤ 2116 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      have hcube : ∀ a : ℝ, -4 < a → -26 < a ^ 3 / 3 + a := fun a ha => by
        have := BirthModel.strictMono_cubic ha
        norm_num at this
        linarith
      have hF : ∀ a : ℝ, -4 < a → 0 < flatHeight (a, w) (v ^ 2) := fun a ha => by
        simp only [flatHeight]
        linarith [hcube a ha]
      refine iff_of_false (not_le.2 (lt_min (hF u h1) (torusHeight_pos hv2 (hF u h1).le ?_))) ?_
      · simp only
        nlinarith
      · rw [bentHeight_eq_flat (by simp [hv2]; nlinarith)]
        exact not_le.2 (hF u' h3)
  have hu' : u' = θ w u := hsame v w u hv
  by_cases hbox : |u'| ≤ 50 ∧ |w| ≤ 50
  swap
  · have hb : 50 < |u'| ∨ 50 < |w| := by
      rcases not_and_or.1 hbox with h | h
      exacts [.inl (not_le.1 h), .inr (not_le.1 h)]
    have hu : u' = u := by
      by_contra hne
      obtain ⟨-, -, h3, h4, h5⟩ := hmove v w u hne
      rcases hb with hb | hb
      · exact hb.not_ge (abs_le.2 ⟨by linarith, h4.le⟩)
      · linarith
    rw [hedge (u', w) hb, hu]
    rw [hu] at hb
    refine hfarpt u ?_
    rcases hb with h | h <;> nlinarith [sq_abs u, sq_abs w, sq_nonneg u, sq_nonneg w]
  have hqc : qc (u', w) = (u', w) := by
    simp [qc, boxClamp_of_abs_le hbox.1, boxClamp_of_abs_le hbox.2]
  have hbk : back (u', w) = (u, w) := by
    show ((L.symm ((0, (qc (u', w)).2), (qc (u', w)).1)).2, (qc (u', w)).2) = (u, w)
    rw [hqc]
    show ((L.symm ((0, w), u')).2, w) = (u, w)
    rw [hu', show (((0 : ℝ), w), θ w u) = L ((0, w), u) from (hpair _ _).symm, L.symm_apply_apply]
  have hA := hrA (u, w) (v ^ 2)
  set v' := (L' ((u', w), v)).2
  have hB := hrB (u', w) (v' ^ 2)
  have hsg := (hsigns (u', w)).1
  rw [hqc, hbk] at hsg
  have k1 : handleHeight (u, w) (v ^ 2) ≤ 0 ↔ v ^ 2 ≤ rA (u, w) := by
    rw [← not_lt, hA.2.2, not_lt]
  have k2 : bentHeight (u', w) (v' ^ 2) ≤ 0 ↔ v' ^ 2 ≤ rB (u', w) := by
    rw [← not_lt, hB.2.2, not_lt]
  rw [k1, k2]
  rcases lt_or_ge (rA (u, w)) 0 with hneg | hnn
  · exact iff_of_false (by linarith) (by linarith [hsg.1 hneg, sq_nonneg v'])
  have hnnB : 0 ≤ rB (u', w) := not_lt.1 fun h => hnn.not_gt (hsg.2 h)
  have hk := fun j hj => hL'k (u', w) j hj
  simp only [hqc, hbk] at hk
  rcases lt_or_ge (max (rA (u, w)) (rB (u', w))) 2200 with hsmall | hbig
  · obtain ⟨hsA, hsB⟩ := max_lt_iff.1 hsmall
    have sA : sideRoot (rA (u, w)) = √(rA (u, w)) := by
      rw [sideRoot, max_eq_left hnn, min_eq_left hsA.le]
    have sB : sideRoot (rB (u', w)) = √(rB (u', w)) := by
      rw [sideRoot, max_eq_left hnnB, min_eq_left hsB.le]
    have m1 : v' = (L' ((u', w), v)).2 := rfl
    have hlo := hk 1 (by norm_num)
    have hhi := hk 2 (by norm_num)
    simp only [sideKnots, sA, sB] at hlo hhi
    rw [Real.sq_le hnn, Real.sq_le hnnB, ← hlo, ← hhi]
    exact and_congr (hL'm (u', w)).le_iff_le.symm (hL'm (u', w)).le_iff_le.symm
  · -- a root so far out that nothing moves
    have hu : u' = u := by
      by_contra hne
      obtain ⟨h1, -, h3, -, h5⟩ := hmove v w u hne
      have hw : w ^ 2 < 2116 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      have hcube : ∀ a : ℝ, -4 < a → -26 < a ^ 3 / 3 + a := fun a ha => by
        have := BirthModel.strictMono_cubic ha
        norm_num at this
        linarith
      rcases le_max_iff.1 hbig with h | h
      · have hz : handleHeight (u, w) (rA (u, w)) = 0 := (hrA _ _).2.1.2 rfl
        have hF : flatHeight (u, w) (rA (u, w)) > 0 := by
          simp only [flatHeight]; linarith [hcube u h1]
        exact (lt_min hF (torusHeight_pos hnn hF.le (by simp; nlinarith))).ne' hz
      · have hz : bentHeight (u', w) (rB (u', w)) = 0 := (hrB _ _).2.1.2 rfl
        rw [bentHeight_eq_flat (by simp [hnnB]; nlinarith)] at hz
        simp only [flatHeight] at hz
        linarith [hcube u' h3]
    have hm : max (rA (u, w)) 0 = max (rB (u, w)) 0 := by
      refine max_root_eq_of_far (hboth _).1 (hboth _).2 ?_
      rw [hu] at hbig hnnB
      rcases le_max_iff.1 hbig with h | h
      · exact .inl (by rw [max_eq_left hnn]; simp; nlinarith)
      · exact .inr (by rw [max_eq_left hnnB]; simp; nlinarith)
    have he : rA (u, w) = rB (u', w) := by
      rw [hu] at hnnB ⊢
      rwa [max_eq_left hnn, max_eq_left hnnB] at hm
    have hv' : v' = v := by
      refine congrArg Prod.snd (hL'eq (u', w) (fun j _ => ?_) v)
      rw [hqc, hbk, he]
    rw [hv', he]

end Canon.CassonHeegaard
