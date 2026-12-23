import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerModel
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The pieces of the plane around the finger

The plane less the lines `y = 0`, `y = 1` and the segment between them over `x = 0` is
homeomorphic, by a map that moves only a bounded set, to the plane less the line `y = 1`, the
graph of the finger and its tip; the tip is an open disc.

## Main results

* `Canon.Floer.Heegaard.exists_fingerColumn`: the homeomorphism, with the image of each piece;
* `Canon.Floer.Heegaard.nonempty_homeomorph_fingerTip`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)

/-- The plane less `y = 0`, `y = 1` and the segment between them over `x = 0`. -/
def fingerDomain : Set E2 := {v | v 1 ≠ 0 ∧ v 1 ≠ 1 ∧ ¬ (v 0 = 0 ∧ v 1 ∈ Ioo 0 1)}

/-- The tip of the finger, above `y = 1` and below the graph. -/
def fingerTip : Set E2 := {v | 1 < v 1 ∧ v 1 < fingerProfile (v 0)}

/-- The plane less `y = 1`, the graph of the finger and its tip. -/
def fingerImage : Set E2 := {v | v 1 ≠ 1 ∧ v 1 ≠ fingerProfile (v 0)} \ fingerTip

theorem continuous_fingerProfile : Continuous fingerProfile := contDiff_fingerProfile.continuous

/-- The tip of the finger is an open disc. -/
theorem nonempty_homeomorph_fingerTip : Nonempty (fingerTip ≃ₜ ball (0 : E2) 1) := by
  have he : fingerTip = {v : E2 | 1 < v 1 ∧ v 1 + v 0 ^ 2 < 2} := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      have := one_lt_fingerProfile_iff.1 (h1.trans h2)
      rw [fingerProfile_eq (by linarith)] at h2
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [fingerProfile_eq (by nlinarith)]
      linarith
  have ho : IsOpen fingerTip := (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 1)
      (continuous_fingerProfile.comp (PiLp.continuous_apply 2 _ 0)))
  have hc : Convex ℝ fingerTip := by
    rw [he]
    rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hq : (a * v 0 + (1 - a) * w 0) ^ 2 ≤ a * v 0 ^ 2 + (1 - a) * w 0 ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v 0 - w 0))]
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add, sub_zero, one_mul]
      exact ⟨hw, hw'⟩
    · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hw.le hb]
  have hne : (interior fingerTip).Nonempty := by
    rw [ho.interior_eq, he]
    exact ⟨!₂[0, 3 / 2], by norm_num, by norm_num⟩
  have hb : Bornology.IsBounded fingerTip :=
    (isBounded_closedBall (x := (0 : E2)) (r := 3)).subset fun v hv => by
      rw [he] at hv
      obtain ⟨h1, h2⟩ := hv
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg (v 0)]
  obtain ⟨h, hi, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [ho.interior_eq] at hi
  exact ⟨(h.image fingerTip).trans (Homeomorph.setCongr hi)⟩

private theorem exists_below : ∃ e : OpenPartialHomeomorph E2 E2,
    e.source = {v | v 1 < 0} ∧ e.target = {v | v 1 < 1 ∧ v 1 < fingerProfile (v 0)} ∧
    ∀ v, v 1 ≤ -4 ∨ 4 ≤ |v 0| → e v = v := by
  set a : E2 → ℝ := fun v => min 1 (fingerProfile (v 0)) with ha
  have hac : Continuous a :=
    continuous_const.min (continuous_fingerProfile.comp (PiLp.continuous_apply 2 _ 0))
  have ha0 : ∀ v, 0 ≤ a v := fun v => le_min zero_le_one (fingerProfile_mem_Icc _).1
  let h : E2 ≃ₜ E2 :=
    { toFun := fun v => !₂[v 0, max (v 1) (v 1 * (1 + a v / 4) + a v)]
      invFun := fun v => !₂[v 0, min (v 1) ((v 1 - a v) / (1 + a v / 4))]
      left_inv := fun v => by
        have hk : (0 : ℝ) < 1 + a v / 4 := by linarith [ha0 v]
        have e : ∀ y, a !₂[v 0, y] = a v := fun y => by simp [ha]
        ext i; fin_cases i
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.cons_val_fin_one, e]
          rcases max_cases (v 1) (v 1 * (1 + a v / 4) + a v) with ⟨hm, hle⟩ | ⟨hm, hle⟩ <;>
            rw [hm]
          · rw [min_eq_left]
            rw [le_div_iff₀ hk]
            linarith
          · rw [min_eq_right]
            · rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hk.ne']
            · rw [div_le_iff₀ hk]; nlinarith [ha0 v]
      right_inv := fun v => by
        have hk : (0 : ℝ) < 1 + a v / 4 := by linarith [ha0 v]
        have e : ∀ y, a !₂[v 0, y] = a v := fun y => by simp [ha]
        ext i; fin_cases i
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.cons_val_fin_one, e]
          rcases min_cases (v 1) ((v 1 - a v) / (1 + a v / 4)) with ⟨hm, hle⟩ | ⟨hm, hle⟩ <;>
            rw [hm]
          · rw [max_eq_left]
            rw [le_div_iff₀ hk] at hle
            linarith
          · rw [div_mul_cancel₀ _ hk.ne', max_eq_right]
            · ring
            · linarith
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact PiLp.continuous_apply 2 _ 0
        · exact (PiLp.continuous_apply 2 _ 1).min ((((PiLp.continuous_apply 2 _ 1)).sub hac).div
            (continuous_const.add (hac.div_const 4)) fun v => by linarith [ha0 v]) }
  have him : h '' {v | v 1 < 0} = {v | v 1 < 1 ∧ v 1 < fingerProfile (v 0)} := by
    rw [h.image_eq_preimage_symm]
    ext v
    have hk : (0 : ℝ) < 1 + a v / 4 := by linarith [ha0 v]
    show min (v 1) ((v 1 - a v) / (1 + a v / 4)) < 0 ↔ v 1 < 1 ∧ v 1 < fingerProfile (v 0)
    rw [min_lt_iff, div_neg_iff, ← lt_min_iff]
    show v 1 < 0 ∨ _ ↔ v 1 < a v
    constructor
    · rintro (h' | ⟨h', h''⟩ | ⟨h', h''⟩) <;> linarith [ha0 v]
    · intro h'; exact Or.inr (Or.inr ⟨by linarith, hk⟩)
  have hfix : ∀ v, v 1 ≤ -4 ∨ 4 ≤ |v 0| → h v = v := fun v hv => by
    have : max (v 1) (v 1 * (1 + a v / 4) + a v) = v 1 := by
      rcases hv with hv | hv
      · exact max_eq_left (by nlinarith [ha0 v])
      · have : fingerProfile (v 0) = 0 := fingerProfile_eq_zero (by rw [← sq_abs]; nlinarith)
        simp [ha, this]
    ext i; fin_cases i
    · simp [h]
    · simpa [h] using this
  exact ⟨h.toOpenPartialHomeomorphOfImageEq {v | v 1 < 0}
    (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const) _ him, rfl, rfl, hfix⟩

private theorem exists_above : ∃ e : OpenPartialHomeomorph E2 E2,
    e.source = {v | 1 < v 1} ∧ e.target = {v | 1 < v 1 ∧ fingerProfile (v 0) < v 1} ∧
    ∀ v, 6 ≤ v 1 ∨ 4 ≤ |v 0| → e v = v := by
  set a : E2 → ℝ := fun v => max 0 (fingerProfile (v 0) - 1) with ha
  have hac : Continuous a := continuous_const.max
    ((continuous_fingerProfile.comp (PiLp.continuous_apply 2 _ 0)).sub continuous_const)
  have ha0 : ∀ v, 0 ≤ a v := fun v => le_max_left _ _
  have ha1 : ∀ v, a v ≤ 1 := fun v =>
    max_le zero_le_one (by linarith [fingerProfile_le_two (v 0)])
  let h : E2 ≃ₜ E2 :=
    { toFun := fun v => !₂[v 0, max (v 1) (v 1 * (1 - a v / 4) + 5 * a v / 4)]
      invFun := fun v => !₂[v 0, min (v 1) ((v 1 - 5 * a v / 4) / (1 - a v / 4))]
      left_inv := fun v => by
        have hk : (0 : ℝ) < 1 - a v / 4 := by linarith [ha1 v]
        have e : ∀ y, a !₂[v 0, y] = a v := fun y => by simp [ha]
        ext i; fin_cases i
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.cons_val_fin_one, e]
          rcases max_cases (v 1) (v 1 * (1 - a v / 4) + 5 * a v / 4) with
            ⟨hm, hle⟩ | ⟨hm, hle⟩ <;> rw [hm]
          · rw [min_eq_left]
            rw [le_div_iff₀ hk]
            linarith
          · rw [min_eq_right]
            · rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hk.ne']
            · rw [div_le_iff₀ hk]; nlinarith [ha0 v]
      right_inv := fun v => by
        have hk : (0 : ℝ) < 1 - a v / 4 := by linarith [ha1 v]
        have e : ∀ y, a !₂[v 0, y] = a v := fun y => by simp [ha]
        ext i; fin_cases i
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.cons_val_fin_one, e]
          rcases min_cases (v 1) ((v 1 - 5 * a v / 4) / (1 - a v / 4)) with
            ⟨hm, hle⟩ | ⟨hm, hle⟩ <;> rw [hm]
          · rw [max_eq_left]
            rw [le_div_iff₀ hk] at hle
            linarith
          · rw [div_mul_cancel₀ _ hk.ne', max_eq_right]
            · ring
            · linarith
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact PiLp.continuous_apply 2 _ 0
        · exact (PiLp.continuous_apply 2 _ 1).min (((PiLp.continuous_apply 2 _ 1).sub
            ((continuous_const.mul hac).div_const 4)).div
              (continuous_const.sub (hac.div_const 4)) fun v => by linarith [ha1 v]) }
  have him : h '' {v | 1 < v 1} = {v | 1 < v 1 ∧ fingerProfile (v 0) < v 1} := by
    rw [h.image_eq_preimage_symm]
    ext v
    have hk : (0 : ℝ) < 1 - a v / 4 := by linarith [ha1 v]
    show 1 < min (v 1) ((v 1 - 5 * a v / 4) / (1 - a v / 4)) ↔ _
    rw [lt_min_iff, lt_div_iff₀ hk]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith [le_max_right 0 (fingerProfile (v 0) - 1)]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases max_cases 0 (fingerProfile (v 0) - 1) with ⟨hm, -⟩ | ⟨hm, -⟩ <;>
        · simp only [ha, hm]; linarith
  have hfix : ∀ v, 6 ≤ v 1 ∨ 4 ≤ |v 0| → h v = v := fun v hv => by
    have : max (v 1) (v 1 * (1 - a v / 4) + 5 * a v / 4) = v 1 := by
      rcases hv with hv | hv
      · exact max_eq_left (by nlinarith [ha0 v])
      · have : fingerProfile (v 0) = 0 := fingerProfile_eq_zero (by rw [← sq_abs]; nlinarith)
        simp [ha, this]
    ext i; fin_cases i
    · simp [h]
    · simpa [h] using this
  exact ⟨h.toOpenPartialHomeomorphOfImageEq {v | 1 < v 1}
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)) _ him, rfl, rfl, hfix⟩

private theorem exists_middle {s : ℝ} (hs : s ^ 2 = 1) : ∃ e : OpenPartialHomeomorph E2 E2,
    e.source = {v | 0 < s * v 0 ∧ 0 < v 1 ∧ v 1 < 1} ∧
    e.target = {v | 1 < s * v 0 ∧ fingerProfile (v 0) < v 1 ∧ v 1 < 1} ∧
    ∀ v, 4 ≤ s * v 0 → e v = v := by
  have hss : ∀ r : ℝ, s * (s * r) = r := fun r => by rw [← mul_assoc, ← sq, hs, one_mul]
  have hsq : ∀ r : ℝ, (s * r) ^ 2 = r ^ 2 := fun r => by rw [mul_pow, hs, one_mul]
  set p : E2 → ℝ := fun v => s * max (s * v 0) (1 + 2 * (s * v 0) / 3)
  set q : E2 → ℝ := fun v => s * min (s * v 0) (3 * (s * v 0 - 1) / 2)
  have hp : Continuous p := by fun_prop
  have hq : Continuous q := by fun_prop
  have hlt : ∀ v : E2, 1 < s * v 0 → fingerProfile (v 0) < 1 := fun v hv => by
    rw [fingerProfile_lt_one_iff, ← hsq]; nlinarith
  have hmax : ∀ v : E2, 0 < s * v 0 → 1 < max (s * v 0) (1 + 2 * (s * v 0) / 3) := fun v hv =>
    lt_max_of_lt_right (by linarith)
  let e : OpenPartialHomeomorph E2 E2 :=
    { toFun := fun v => !₂[p v, fingerProfile (p v) + v 1 * (1 - fingerProfile (p v))]
      invFun := fun v => !₂[q v, (v 1 - fingerProfile (v 0)) / (1 - fingerProfile (v 0))]
      source := {v | 0 < s * v 0 ∧ 0 < v 1 ∧ v 1 < 1}
      target := {v | 1 < s * v 0 ∧ fingerProfile (v 0) < v 1 ∧ v 1 < 1}
      map_source' := fun v ⟨h0, h1, h2⟩ => by
        have hp1 : 1 < s * p v := by simp only [p, hss]; exact hmax v h0
        have hg := hlt !₂[p v, 0] (by simpa using hp1)
        simp at hg
        simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        refine ⟨hp1, ?_, ?_⟩ <;> nlinarith
      map_target' := fun v ⟨h0, h1, h2⟩ => by
        have hg := hlt v h0
        simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, q, hss]
        refine ⟨lt_min (by linarith) (by linarith), div_pos (by linarith) (by linarith), ?_⟩
        rw [div_lt_one (by linarith)]
        linarith
      left_inv' := fun v ⟨h0, h1, h2⟩ => by
        have hp1 : 1 < s * p v := by simp only [p, hss]; exact hmax v h0
        have hg := hlt !₂[p v, 0] (by simpa using hp1)
        simp at hg
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, q, p, hss]
          rcases max_cases (s * v 0) (1 + 2 * (s * v 0) / 3) with ⟨hm, hle⟩ | ⟨hm, hle⟩ <;>
            rw [hm]
          · rw [min_eq_left (by linarith), hss]
          · rw [min_eq_right (by linarith),
              show 3 * (1 + 2 * (s * v 0) / 3 - 1) / 2 = s * v 0 by ring, hss]
        · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (by linarith)]
      right_inv' := fun v ⟨h0, h1, h2⟩ => by
        have hq1 : p !₂[q v, (v 1 - fingerProfile (v 0)) / (1 - fingerProfile (v 0))] = v 0 := by
          simp only [p, q, Matrix.cons_val_zero, hss]
          rcases min_cases (s * v 0) (3 * (s * v 0 - 1) / 2) with ⟨hm, hle⟩ | ⟨hm, hle⟩ <;>
            rw [hm]
          · rw [max_eq_left (by linarith), hss]
          · rw [max_eq_right (by linarith),
              show 1 + 2 * (3 * (s * v 0 - 1) / 2) / 3 = s * v 0 by ring, hss]
        have hg := hlt v h0
        ext i; fin_cases i
        · simpa using hq1
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hq1]
          rw [div_mul_cancel₀ _ (by linarith)]
          ring
      open_source := (isOpen_lt continuous_const
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).inter
          ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
            (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const))
      open_target := (isOpen_lt continuous_const
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).inter
          ((isOpen_lt (continuous_fingerProfile.comp (PiLp.continuous_apply 2 _ 0))
            (PiLp.continuous_apply 2 _ 1)).inter
            (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const))
      continuousOn_toFun := by
        have := continuous_fingerProfile.comp hp
        exact Continuous.continuousOn (by fun_prop)
      continuousOn_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
        have hg := continuous_fingerProfile.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
        fin_cases i
        · exact hq.continuousOn
        · exact ((PiLp.continuous_apply 2 _ 1).sub hg).continuousOn.div
            (continuous_const.sub hg).continuousOn fun v hv => by
              have := hlt v hv.1
              exact (sub_pos.2 this).ne' }
  have hg0 : ∀ v : E2, 4 ≤ s * v 0 → fingerProfile (v 0) = 0 := fun v hv =>
    fingerProfile_eq_zero (by rw [← hsq]; nlinarith)
  refine ⟨e, rfl, rfl, fun v hv => ?_⟩
  have hpv : p v = v 0 := by simp only [p]; rw [max_eq_left (by linarith), hss]
  show !₂[p v, fingerProfile (p v) + v 1 * (1 - fingerProfile (p v))] = v
  rw [hpv, hg0 v hv]
  ext i; fin_cases i <;> simp

/-- The homeomorphism between the pieces before and after the finger. It maps the part below the
strip to the part below both curves, the part above to the part above both, and each half of the
strip to the part between them on its side. -/
theorem exists_fingerColumn : ∃ e : OpenPartialHomeomorph E2 E2,
    e.source = fingerDomain ∧ e.target = fingerImage ∧
    (∀ v ∈ fingerDomain, v 1 < 0 → e v 1 < 1 ∧ e v 1 < fingerProfile (e v 0)) ∧
    (∀ v ∈ fingerDomain, 1 < v 1 → 1 < e v 1 ∧ fingerProfile (e v 0) < e v 1) ∧
    (∀ v ∈ fingerDomain, v 1 ∈ Ioo 0 1 → fingerProfile (e v 0) < e v 1 ∧ e v 1 < 1 ∧
      0 < v 0 * e v 0) ∧
    ∃ C, IsCompact C ∧
      ∀ v ∉ C, (v ∈ fingerDomain ↔ v ∈ fingerImage) ∧ (v ∈ fingerDomain → e v = v) := by
  classical
  obtain ⟨e₁, hs₁, ht₁, hf₁⟩ := exists_below
  obtain ⟨e₂, hs₂, ht₂, hf₂⟩ := exists_above
  obtain ⟨e₃, hs₃, ht₃, hf₃⟩ := exists_middle (s := 1) (one_pow 2)
  obtain ⟨e₄, hs₄, ht₄, hf₄⟩ := exists_middle (s := -1) (by norm_num)
  set e₃₄ := e₃.disjointUnion e₄ (by
      rw [hs₃, hs₄, Set.disjoint_left]
      rintro v ⟨h, -⟩ ⟨h', -⟩
      linarith)
    (by
      rw [ht₃, ht₄, Set.disjoint_left]
      rintro v ⟨h, -⟩ ⟨h', -⟩
      linarith) with he₃₄
  set e₂₄ := e₂.disjointUnion e₃₄ (by
      show Disjoint e₂.source (e₃.source ∪ e₄.source)
      rw [hs₂, hs₃, hs₄, Set.disjoint_left]
      rintro v (h : 1 < v 1) (⟨-, -, h'⟩ | ⟨-, -, h'⟩) <;> linarith)
    (by
      show Disjoint e₂.target (e₃.target ∪ e₄.target)
      rw [ht₂, ht₃, ht₄, Set.disjoint_left]
      rintro v ⟨h, -⟩ (⟨-, -, h'⟩ | ⟨-, -, h'⟩) <;> linarith) with he₂₄
  set e := e₁.disjointUnion e₂₄ (by
      show Disjoint e₁.source (e₂.source ∪ (e₃.source ∪ e₄.source))
      rw [hs₁, hs₂, hs₃, hs₄, Set.disjoint_left]
      rintro v (h : v 1 < 0) ((h' : 1 < v 1) | ⟨-, h', -⟩ | ⟨-, h', -⟩) <;> linarith)
    (by
      show Disjoint e₁.target (e₂.target ∪ (e₃.target ∪ e₄.target))
      rw [ht₁, ht₂, ht₃, ht₄, Set.disjoint_left]
      rintro v ⟨h, h''⟩ (⟨h', -⟩ | ⟨-, h', -⟩ | ⟨-, h', -⟩) <;> linarith) with he
  have hb : ∀ v : E2, v 1 < 0 → e v = e₁ v := fun v hv => by
    show e₁.source.piecewise e₁ e₂₄ v = _
    exact piecewise_eq_of_mem _ _ _ (by rw [hs₁]; exact hv)
  have ha : ∀ v : E2, 1 < v 1 → e v = e₂ v := fun v hv => by
    show e₁.source.piecewise e₁ (e₂.source.piecewise e₂ e₃₄) v = _
    refine (piecewise_eq_of_notMem _ _ _ ?_).trans
      (piecewise_eq_of_mem _ _ _ (by rw [hs₂]; exact hv))
    rw [hs₁]; exact fun h : v 1 < 0 => by linarith
  have hm : ∀ v : E2, v 1 ∈ Ioo 0 1 → e v = e₃₄ v := fun v hv => by
    show e₁.source.piecewise e₁ (e₂.source.piecewise e₂ e₃₄) v = _
    refine (piecewise_eq_of_notMem _ _ _ ?_).trans (piecewise_eq_of_notMem _ _ _ ?_)
    · rw [hs₁]; exact fun h : v 1 < 0 => by linarith [hv.1]
    · rw [hs₂]; exact fun h : 1 < v 1 => by linarith [hv.2]
  have hr : ∀ v : E2, v 1 ∈ Ioo 0 1 → 0 < v 0 → e v = e₃ v := fun v hv h0 => by
    refine (hm v hv).trans ?_
    show e₃.source.piecewise e₃ e₄ v = _
    exact piecewise_eq_of_mem _ _ _ (by rw [hs₃]; exact ⟨by linarith, hv⟩)
  have hl : ∀ v : E2, v 1 ∈ Ioo 0 1 → v 0 < 0 → e v = e₄ v := fun v hv h0 => by
    refine (hm v hv).trans ?_
    show e₃.source.piecewise e₃ e₄ v = _
    exact piecewise_eq_of_notMem _ _ _ (by rw [hs₃]; exact fun h => by linarith [h.1])
  have hside : ∀ v : E2, v ∈ fingerDomain → v 1 ∈ Ioo 0 1 → 0 < v 0 ∨ v 0 < 0 := fun v hv h =>
    (lt_trichotomy (v 0) 0).elim Or.inr
      fun h' => h'.elim (fun h' => (hv.2.2 ⟨h', h⟩).elim) Or.inl
  refine ⟨e, ?_, ?_, fun v _ h => ?_, fun v _ h => ?_, fun v hv h => ?_,
    closedBall 0 10, isCompact_closedBall _ _, fun v hv => ?_⟩
  · show e₁.source ∪ (e₂.source ∪ (e₃.source ∪ e₄.source)) = _
    rw [hs₁, hs₂, hs₃, hs₄]
    ext v
    constructor
    · rintro ((h : v 1 < 0) | (h : 1 < v 1) | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) <;>
        refine ⟨by linarith, by linarith, fun ⟨h', h''⟩ => ?_⟩
      · linarith [h''.1]
      · linarith [h''.2]
      · linarith
      · linarith
    · intro hv
      rcases lt_trichotomy (v 1) 0 with h | h | h
      · exact Or.inl h
      · exact absurd h hv.1
      · rcases lt_trichotomy (v 1) 1 with h' | h' | h'
        · rcases hside v hv ⟨h, h'⟩ with h0 | h0
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h, h'⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h, h'⟩))
        · exact absurd h' hv.2.1
        · exact Or.inr (Or.inl h')
  · show e₁.target ∪ (e₂.target ∪ (e₃.target ∪ e₄.target)) = _
    rw [ht₁, ht₂, ht₃, ht₄]
    ext v
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ => by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_or_gt_of_ne h1 with h | h <;> rcases lt_or_gt_of_ne h2 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · have := fingerProfile_lt_one_iff.1 (h'.trans h)
        rcases lt_trichotomy (v 0) 0 with h0 | h0 | h0
        · exact Or.inr (Or.inr (Or.inr ⟨by nlinarith, h', h⟩))
        · simp [h0] at this
          linarith
        · exact Or.inr (Or.inr (Or.inl ⟨by nlinarith, h', h⟩))
      · exact absurd ⟨h, h'⟩ h3
      · exact Or.inr (Or.inl ⟨h, h'⟩)
  · rw [hb v h]
    have : e₁ v ∈ e₁.target := e₁.map_source (hs₁ ▸ h)
    rwa [ht₁] at this
  · rw [ha v h]
    have : e₂ v ∈ e₂.target := e₂.map_source (hs₂ ▸ h)
    rwa [ht₂] at this
  · rcases hside v hv h with h0 | h0
    · rw [hr v h h0]
      have : e₃ v ∈ e₃.target := e₃.map_source (hs₃ ▸ ⟨by linarith, h⟩)
      rw [ht₃] at this
      exact ⟨this.2.1, this.2.2, mul_pos h0 (by linarith [this.1])⟩
    · rw [hl v h h0]
      have : e₄ v ∈ e₄.target := e₄.map_source (hs₄ ▸ ⟨by linarith, h⟩)
      rw [ht₄] at this
      exact ⟨this.2.1, this.2.2, mul_pos_of_neg_of_neg h0 (by linarith [this.1])⟩
  · have hbig : 4 ≤ |v 0| ∨ v 1 ≤ -4 ∨ 6 ≤ v 1 := by
      by_contra! hc
      refine hv ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [abs_lt.1 hc.1]
    refine ⟨?_, fun hvd => ?_⟩
    · have hnt : v ∉ fingerTip := fun ⟨h1, h2⟩ => by
        have := one_lt_fingerProfile_iff.1 (h1.trans h2)
        have := fingerProfile_le_two (v 0)
        rcases hbig with h | h | h
        · nlinarith [sq_abs (v 0)]
        · linarith
        · linarith
      simp only [fingerImage, fingerDomain, Set.mem_sdiff, mem_ofPred_eq, hnt, not_false_iff,
        and_true]
      rcases hbig with h | h | h
      · rw [fingerProfile_eq_zero (by rw [← sq_abs]; nlinarith)]
        have : v 0 ≠ 0 := fun h0 => by simp [h0] at h; linarith
        simp [this, and_comm]
      · have := (fingerProfile_mem_Icc (v 0)).1
        exact ⟨fun _ => ⟨by linarith, by linarith⟩,
          fun _ => ⟨by linarith, by linarith, fun h' => by linarith [h'.2.1]⟩⟩
      · have := fingerProfile_le_two (v 0)
        exact ⟨fun _ => ⟨by linarith, by linarith⟩,
          fun _ => ⟨by linarith, by linarith, fun h' => by linarith [h'.2.2]⟩⟩
    · rcases lt_trichotomy (v 1) 0 with h | h | h
      · rw [hb v h]
        refine hf₁ v ?_
        rcases hbig with h' | h' | h'
        · exact Or.inr h'
        · exact Or.inl h'
        · linarith
      · exact absurd h hvd.1
      · rcases lt_trichotomy (v 1) 1 with h' | h' | h'
        · have hb' : 4 ≤ |v 0| := by
            rcases hbig with h'' | h'' | h'' <;> linarith
          rcases hside v hvd ⟨h, h'⟩ with h0 | h0
          · rw [hr v ⟨h, h'⟩ h0]
            exact hf₃ v (by rw [abs_of_pos h0] at hb'; linarith)
          · rw [hl v ⟨h, h'⟩ h0]
            exact hf₄ v (by rw [abs_of_neg h0] at hb'; linarith)
        · exact absurd h' hvd.2.1
        · rw [ha v h']
          refine hf₂ v ?_
          rcases hbig with h'' | h'' | h''
          · exact Or.inr h''
          · linarith
          · exact Or.inl h''

end Canon.Floer.Heegaard

end
