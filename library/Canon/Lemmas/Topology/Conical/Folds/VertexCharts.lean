import Canon.Lemmas.Topology.Conical.Folds.FlatRays
import Canon.Lemmas.Topology.Conical.Folds.Sheets

/-!
# The charts of an open mapping cylinder at the rays in the target

The target `X₀` of a fold is a part of its open mapping cylinder.  Near a wall the points of `X₀`
that are not on the wall lie on two rays at most, one for every side of the wall.  Near such a ray
the cylinder is a union of sheets with a common boundary: one for each chart of the source and each
side of it that the fold maps to this side of the wall.  Its coordinates are the point `u` of the
wall, the time `ρ` on the rays and the distance `c` from `X₀`, and for every `(u, ρ)` there is a
cone on the set of the sheets.

## Main definitions

* `Topology.Fold.sheet`: the points of a sheet.
* `Topology.Fold.unsheet`: their coordinates.
* `Topology.Fold.sheetSides`: the sheets over a side of the wall.

## Main results

* `Topology.Fold.ray_eq_sheet`: the sheets consist of the rays with large labels.
* `Topology.Fold.IsPolarCover.exists_isSheetChart`: the charts.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology.Fold

variable {E V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

section Coordinates

variable {E : Type} {ε : ℤˣ} {x : (E × ℝ) × ℝ}

/-- The quotient of the coordinate `t` of a point of a sheet by its distance `c` from `X₀`; the
coordinates of the point are `((u, ρ), c)`. -/
def sheetWidth (x : (E × ℝ) × ℝ) : ℝ := x.1.2 / √(1 + 2 * x.2 ^ 2)

/-- The coordinates `(u, G, t)` of a point of the sheet over the side `ε`. -/
def sheetCoord (ε : ℤˣ) (x : (E × ℝ) × ℝ) : E × ℝ × ℝ :=
  (x.1.1, (ε : ℤ) * (√(1 + x.2 ^ 2) * sheetWidth x), x.2 * sheetWidth x)

theorem sheetWidth_pos (h : 0 < x.1.2) : 0 < sheetWidth x := by
  unfold sheetWidth
  positivity

theorem sheetWidth_sq : sheetWidth x ^ 2 + 2 * (x.2 * sheetWidth x) ^ 2 = x.1.2 ^ 2 := by
  have h : √(1 + 2 * x.2 ^ 2) ^ 2 = 1 + 2 * x.2 ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : (1 + 2 * x.2 ^ 2) ≠ 0 := by positivity
  rw [sheetWidth, mul_pow, div_pow, h]
  field_simp

theorem sheetCoord_sq : (sheetCoord ε x).2.1 ^ 2 = sheetWidth x ^ 2 + (x.2 * sheetWidth x) ^ 2 := by
  have h : √(1 + x.2 ^ 2) ^ 2 = 1 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hε : (((ε : ℤ) : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [sheetCoord, mul_pow, hε, mul_pow, h]
  ring

theorem sheetCoord_pos (h : 0 < x.1.2) : 0 < (ε : ℤ) * (sheetCoord ε x).2.1 := by
  have h' : 0 < √(1 + x.2 ^ 2) * sheetWidth x := mul_pos (by positivity) (sheetWidth_pos h)
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa [sheetCoord] using h'

/-- Numbers on the same side agree if their squares do. -/
theorem eq_of_pos_of_sq_eq {a b : ℝ} (ha : 0 < (ε : ℤ) * a) (hb : 0 < (ε : ℤ) * b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · rw [h, mul_neg] at ha
    linarith

/-- The polar heights of the points of a sheet are inverted. -/
theorem sheetCoord_mem_region [NormedAddCommGroup E] {s Q : Set ℤˣ} {η δ : ℝ} (hQ : Q ⊆ s)
    (hε : ε ∈ Q) (hu : ‖x.1.1‖ < η) (hρ : 0 < x.1.2) (hρη : x.1.2 < η) (hc : 0 ≤ x.2) :
    sheetCoord ε x ∈ region E s Q η δ := by
  have hb := sheetWidth_pos hρ
  have hG := sheetCoord_pos (ε := ε) hρ
  have h₁ := sheetWidth_sq (x := x)
  have h₂ := sheetCoord_sq (ε := ε) (x := x)
  refine ⟨hu, mul_nonneg hc hb.le, ?_, fun h => absurd hG (by simp [h]), fun ε' hε' => ?_⟩
  · exact (abs_lt_of_sq_lt_sq' (by simp only [sheetCoord]; nlinarith) hρ.le).2.trans hρη
  · obtain rfl := eq_of_pos hε' hG
    exact ⟨hQ hε, fun _ => (abs_le_of_sq_le_sq (by nlinarith) hρ.le).trans_lt hρη,
      fun h => absurd hε h⟩

end Coordinates

theorem contDiff_sheetWidth : ContDiff ℝ ∞ (sheetWidth (E := E)) :=
  contDiff_fst.snd.div (ContDiff.sqrt (by fun_prop) fun x => by positivity) fun x => by positivity

theorem contDiff_sheetCoord (ε : ℤˣ) : ContDiff ℝ ∞ (sheetCoord (E := E) ε) :=
  contDiff_fst.fst.prodMk ((contDiff_const.mul ((ContDiff.sqrt (by fun_prop) fun x => by
    positivity).mul contDiff_sheetWidth)).prodMk (contDiff_snd.mul contDiff_sheetWidth))

/-- The coordinates `((u, ρ), c)` of the sheets of size `η`. -/
def sheetDomain (E : Type) [NormedAddCommGroup E] (η : ℝ) : Set ((E × ℝ) × ℝ) :=
  {x | ‖x.1.1‖ < η ∧ 0 < x.1.2 ∧ x.1.2 < η ∧ 0 ≤ x.2}

/-- The points of the sheet over the side `ε` of the chart `C`. -/
def sheet (C : Chart E V) (S : E × ℝ × ℝ → ℝ) (ε : ℤˣ) (x : (E × ℝ) × ℝ) : V × ℝ :=
  (C.param (x.1.1, S (sheetCoord ε x)), x.2 * sheetWidth x)

/-- The coordinates of the points of the sheets of the chart `C`. -/
def unsheet (C : Chart E V) (y : V × ℝ) : (E × ℝ) × ℝ :=
  let m := C.height (C.inv y.1) ^ 2 + (C.inv y.1).2 ^ 2 * y.2 ^ 2
  (((C.inv y.1).1, √(m + y.2 ^ 2)), y.2 / √(m - y.2 ^ 2))

section Sheet

variable {U A : Set V} {p : V → V'} {s₀ Q : Set ℤˣ} {δ₀ δ η : ℝ} {c₀ : E × ℝ → V'} {C : Chart E V}
  {S : E × ℝ × ℝ → ℝ} {ε : ℤˣ} {x : (E × ℝ) × ℝ}

/-- The points of a sheet lie in the chart, on one side; the equation is that of the squares of
their polar heights. -/
theorem IsPolar.sheet_mem (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    (hε : ε ∈ Q) (hx : x ∈ sheetDomain E η) :
    (x.1.1, S (sheetCoord ε x)) ∈ sideBox E C.sides δ ∧ 0 < (ε : ℤ) * S (sheetCoord ε x) ∧
      C.height (x.1.1, S (sheetCoord ε x)) ^ 2 +
        S (sheetCoord ε x) ^ 2 * (x.2 * sheetWidth x) ^ 2 =
          sheetWidth x ^ 2 + (x.2 * sheetWidth x) ^ 2 := by
  obtain ⟨hu, hρ, hρη, hc⟩ := hx
  obtain ⟨h₁, h₂⟩ := hS.mem _ (sheetCoord_mem_region hS.subset hε hu hρ hρη hc)
  have h₃ := sheetCoord_pos (ε := ε) hρ
  refine ⟨h₁, ?_, ?_⟩
  · rw [← h₂, polarHeight, ← mul_assoc] at h₃
    exact pos_of_mul_pos_left h₃ (Real.sqrt_nonneg _)
  · rw [← sheetCoord_sq (ε := ε), ← h₂]
    exact (polarHeight_sq (x := ((x.1.1, S (sheetCoord ε x)), x.2 * sheetWidth x))
      (hC.height_zero _ (hu.trans hS.lt))).symm

/-- The coordinates of the points of a sheet. -/
theorem IsPolar.unsheet_sheet (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    (hε : ε ∈ Q) (hx : x ∈ sheetDomain E η) : unsheet C (sheet C S ε x) = x := by
  obtain ⟨h₁, -, h₃⟩ := hS.sheet_mem hC hε hx
  have hb := sheetWidth_pos hx.2.1
  have h₄ := sheetWidth_sq (x := x)
  simp only [unsheet, sheet, hC.isBoxChart.left_inv _ h₁, h₃, add_sub_cancel_right,
    Real.sqrt_sq hb.le]
  refine Prod.ext (Prod.ext rfl ?_) (mul_div_cancel_right₀ _ hb.ne')
  rw [show sheetWidth x ^ 2 + (x.2 * sheetWidth x) ^ 2 + (x.2 * sheetWidth x) ^ 2 = x.1.2 ^ 2 by
    linarith, Real.sqrt_sq hx.2.1.le]

/-- The points of a chart near `X₀` and near the wall lie on a sheet. -/
theorem IsPolar.sheet_unsheet (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    (hε : ε ∈ Q) {w : E × ℝ} (hw : w ∈ sideBox E C.sides δ) (hwε : 0 < (ε : ℤ) * w.2)
    (hu : ‖w.1‖ < η) {t : ℝ} (ht : 0 ≤ t) (h₁ : t ^ 2 < C.height w ^ 2 + w.2 ^ 2 * t ^ 2)
    (h₂ : C.height w ^ 2 + w.2 ^ 2 * t ^ 2 + t ^ 2 < η ^ 2) :
    unsheet C (C.param w, t) ∈ sheetDomain E η ∧
      sheet C S ε (unsheet C (C.param w, t)) = (C.param w, t) := by
  obtain ⟨m, hm⟩ : ∃ m, m = C.height w ^ 2 + w.2 ^ 2 * t ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(m - t ^ 2) := ⟨_, rfl⟩
  rw [← hm] at h₁ h₂
  have hb0 : 0 < b := hb ▸ Real.sqrt_pos.2 (sub_pos.2 h₁)
  have hb2 : b ^ 2 = m - t ^ 2 := hb ▸ Real.sq_sqrt (sub_nonneg.2 h₁.le)
  have hρ2 : √(m + t ^ 2) ^ 2 = m + t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hx : unsheet C (C.param w, t) = ((w.1, √(m + t ^ 2)), t / b) := by
    simp only [unsheet, hC.isBoxChart.left_inv _ hw, ← hm, hb]
  have hη : 0 < η := (norm_nonneg _).trans_lt hu
  have hxD : unsheet C (C.param w, t) ∈ sheetDomain E η := by
    rw [hx]
    exact ⟨hu, Real.sqrt_pos.2 (by nlinarith), (Real.sqrt_lt' hη).2 h₂, div_nonneg ht hb0.le⟩
  refine ⟨hxD, ?_⟩
  rw [hx] at hxD ⊢
  obtain ⟨x, hx'⟩ : ∃ x, x = ((w.1, √(m + t ^ 2)), t / b) := ⟨_, rfl⟩
  have hx₂ : x.2 * b = t := by rw [hx', div_mul_cancel₀ _ hb0.ne']
  have hx₁ : x.1 = (w.1, √(m + t ^ 2)) := by rw [hx']
  rw [← hx'] at hxD ⊢
  have hxb : sheetWidth x = b := by
    have h := sheetWidth_sq (x := x)
    rw [hx₁, hρ2] at h
    refine (sq_eq_sq₀ (sheetWidth_pos hxD.2.1).le hb0.le).1
      (mul_right_cancel₀ (b := m + t ^ 2) (by nlinarith) ?_)
    linear_combination b ^ 2 * h - sheetWidth x ^ 2 * hb2 -
      2 * sheetWidth x ^ 2 * (x.2 * b + t) * hx₂
  have hP2 : polarHeight C.height (w, t) ^ 2 = m :=
    (polarHeight_sq (x := (w, t)) (hC.height_zero _ (hu.trans hS.lt))).trans hm.symm
  have hP : 0 < (ε : ℤ) * polarHeight C.height (w, t) := by
    have h0 : polarHeight C.height (w, t) ≠ 0 := fun h => by
      rw [h] at hP2
      nlinarith
    rw [polarHeight, ← mul_assoc]
    exact mul_pos hwε ((Real.sqrt_nonneg _).lt_of_ne' (right_ne_zero_of_mul h0))
  have hG : sheetCoord ε x = (w.1, polarHeight C.height (w, t), t) := by
    refine Prod.ext (show x.1.1 = w.1 by rw [hx₁])
      (Prod.ext ?_ ((congrArg (x.2 * ·) hxb).trans hx₂))
    refine eq_of_pos_of_sq_eq (sheetCoord_pos hxD.2.1) hP (sheetCoord_sq.trans ?_)
    rw [hxb, hx₂, hP2, hb2, sub_add_cancel]
  have hr := sheetCoord_mem_region (δ := δ) hS.subset hε hxD.1 hxD.2.1 hxD.2.2.1 hxD.2.2.2
  rw [hG] at hr
  rw [sheet, hxb, hx₂, hG, hS.eq w.1 w.2 t hw hr, hx₁]

theorem IsPolar.contDiffOn_sheet (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    (hε : ε ∈ Q) : ContDiffOn ℝ ∞ (sheet C S ε) (sheetDomain E η) := by
  refine ContDiffOn.prodMk (hC.isBoxChart.contDiffOn.comp (contDiff_fst.fst.contDiffOn.prodMk
    (hS.contDiffOn.comp (contDiff_sheetCoord ε).contDiffOn fun x hx => ?_)) fun x hx => ?_)
      (contDiff_snd.mul contDiff_sheetWidth).contDiffOn
  · exact sheetCoord_mem_region hS.subset hε hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  · exact (hS.sheet_mem hC hε hx).1.1

theorem IsPolar.contDiffOn_unsheet (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    (hε : ε ∈ Q) : ContDiffOn ℝ ∞ (unsheet C) (sheet C S ε '' sheetDomain E η) := by
  have hinv : ContDiffOn ℝ ∞ (fun y : V × ℝ => C.inv y.1) (sheet C S ε '' sheetDomain E η) :=
    hC.isBoxChart.contDiffOn_inv.comp contDiffOn_fst
      (forall_mem_image.2 fun x hx => ⟨_, (hS.sheet_mem hC hε hx).1, rfl⟩)
  have hm : ContDiffOn ℝ ∞ (fun y : V × ℝ => C.height (C.inv y.1) ^ 2 + (C.inv y.1).2 ^ 2 * y.2 ^ 2)
      (sheet C S ε '' sheetDomain E η) := by
    refine ((hC.contDiffOn.comp hinv (forall_mem_image.2 fun x hx => ?_)).pow 2).add
      ((hinv.snd.pow 2).mul (contDiffOn_snd.pow 2))
    have h := (hS.sheet_mem hC hε hx).1
    exact (congrArg (· ∈ box E δ) (hC.isBoxChart.left_inv _ h)).mpr h.1
  have hm' (x) (hx : x ∈ sheetDomain E η) :
      C.height (C.inv (sheet C S ε x).1) ^ 2 + (C.inv (sheet C S ε x).1).2 ^ 2 *
        (sheet C S ε x).2 ^ 2 = sheetWidth x ^ 2 + (x.2 * sheetWidth x) ^ 2 := by
    obtain ⟨h₁, -, h₃⟩ := hS.sheet_mem hC hε hx
    simp only [sheet, hC.isBoxChart.left_inv _ h₁, h₃]
  refine (hinv.fst.prodMk ((hm.add (contDiffOn_snd.pow 2)).sqrt
    (forall_mem_image.2 fun x hx => ?_))).prodMk (contDiffOn_snd.div
      ((hm.sub (contDiffOn_snd.pow 2)).sqrt (forall_mem_image.2 fun x hx => ?_))
        (forall_mem_image.2 fun x hx => ?_))
  · have := sheetWidth_pos hx.2.1
    rw [hm' x hx]
    positivity
  · have := sheetWidth_pos hx.2.1
    rw [hm' x hx, sheet, add_sub_cancel_right]
    positivity
  · have := sheetWidth_pos hx.2.1
    rw [hm' x hx, sheet, add_sub_cancel_right]
    positivity

/-- A sheet without its boundary is open in `X₁ × (0, 1)`. -/
theorem IsPolar.exists_isOpen_sheet (hS : IsPolar C Q S η δ)
    (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C) (hε : ε ∈ Q) (hη : η ≤ 1) {X₁ : Set V}
    (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U) : ∃ O, IsOpen O ∧
      (X₁ ×ˢ Ioo (0 : ℝ) 1) ∩ O = sheet C S ε '' (sheetDomain E η ∩ {x | 0 < x.2}) := by
  obtain ⟨O₁, hO₁, hU⟩ := hU
  obtain ⟨O₂, hO₂, hUO⟩ := hC.isBoxChart.exists_isOpen
  let P : Set ((E × ℝ) × ℝ) := {z | z.1 ∈ box E δ ∧ ‖z.1.1‖ < η ∧ 0 < (ε : ℤ) * z.1.2 ∧ 0 < z.2 ∧
    z.2 ^ 2 < C.height z.1 ^ 2 + z.1.2 ^ 2 * z.2 ^ 2 ∧
      C.height z.1 ^ 2 + z.1.2 ^ 2 * z.2 ^ 2 + z.2 ^ 2 < η ^ 2}
  have hP : IsOpen P := by
    have hc : ContinuousOn (fun z : (E × ℝ) × ℝ => (z, C.height z.1)) {z | z.1 ∈ box E δ} :=
      continuousOn_id.prodMk (hC.contDiffOn.continuousOn.comp continuousOn_fst fun z hz => hz)
    have hB : IsOpen {q : ((E × ℝ) × ℝ) × ℝ | ‖q.1.1.1‖ < η ∧ 0 < (ε : ℤ) * q.1.1.2 ∧ 0 < q.1.2 ∧
        q.1.2 ^ 2 < q.2 ^ 2 + q.1.1.2 ^ 2 * q.1.2 ^ 2 ∧
          q.2 ^ 2 + q.1.1.2 ^ 2 * q.1.2 ^ 2 + q.1.2 ^ 2 < η ^ 2} := by
      simp only [ofPred_and]
      exact .inter (isOpen_lt (by fun_prop) (by fun_prop)) <| .inter (isOpen_lt (by fun_prop)
        (by fun_prop)) <| .inter (isOpen_lt (by fun_prop) (by fun_prop)) <| .inter
          (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
    exact hc.isOpen_inter_preimage
      (box_eq_ball (E := E) ▸ Metric.isOpen_ball.preimage continuous_fst) hB
  obtain ⟨u, hu, hP⟩ : ∃ u, IsOpen u ∧ ∀ w ∈ sideBox E C.sides δ, ∀ t,
      (C.param w, t) ∈ u ↔ (w, t) ∈ P := by
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.1
      ((hC.isBoxChart.contDiffOn_inv.continuousOn.comp continuousOn_fst fun y hy => hy).prodMk
        continuousOn_snd : ContinuousOn (fun y : V × ℝ => (C.inv y.1, y.2))
          {y | y.1 ∈ C.param '' sideBox E C.sides δ}) P hP
    refine ⟨u, hu, fun w hw t => ?_⟩
    have hf : (C.inv (C.param w), t) = (w, t) := by rw [hC.isBoxChart.left_inv w hw]
    have hs : (C.param w, t) ∈ {y : V × ℝ | y.1 ∈ C.param '' sideBox E C.sides δ} := ⟨w, hw, rfl⟩
    exact ⟨fun h => mem_of_eq_of_mem hf.symm (hu'.superset ⟨h, hs⟩).1,
      fun h => (hu'.subset ⟨show (C.inv (C.param w), t) ∈ P from mem_of_eq_of_mem hf h, hs⟩).1⟩
  refine ⟨u ∩ (O₁ ∩ O₂) ×ˢ univ, hu.inter ((hO₁.inter hO₂).prod isOpen_univ),
    Subset.antisymm ?_ ?_⟩
  · rintro ⟨y, t⟩ ⟨⟨hyX, ht⟩, hyu, ⟨hy₁, hy₂⟩, -⟩
    obtain ⟨w, hw, rfl⟩ := hUO.subset ⟨hU.subset ⟨hyX, hy₁⟩, hy₂⟩
    obtain ⟨-, h₁, h₂, -, h₃, h₄⟩ := (hP w hw t).1 hyu
    obtain ⟨h₅, h₆⟩ := hS.sheet_unsheet hC hε hw h₂ h₁ ht.1.le h₃ h₄
    refine ⟨_, ⟨h₅, (pos_iff_pos_of_mul_pos ?_).2 (sheetWidth_pos h₅.2.1)⟩, h₆⟩
    exact ht.1.trans_eq (congrArg Prod.snd h₆).symm
  · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hS.sheet_mem hC hε hx
    have hb := sheetWidth_pos hx.2.1
    have ht : 0 < x.2 * sheetWidth x := mul_pos hx0 hb
    have hρ := sheetWidth_sq (x := x)
    have hρη : x.1.2 ^ 2 < η ^ 2 := pow_lt_pow_left₀ hx.2.2.1 hx.2.1.le two_ne_zero
    have hy := hUO.superset ⟨_, h₁, rfl⟩
    have hyX := hU.superset hy.1
    refine ⟨⟨hyX.1, ht, (lt_of_pow_lt_pow_left₀ 2 hS.pos.le ?_).trans_le hη⟩,
      (hP _ h₁ _).2 ⟨h₁.1, hx.1, h₂, ht, ?_, ?_⟩, ⟨hyX.2, hy.2⟩, trivial⟩
    · show (x.2 * sheetWidth x) ^ 2 < η ^ 2
      nlinarith
    · simp only [h₃]
      nlinarith
    · simp only [h₃]
      nlinarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The points of the sheet lie on the rays with large labels. -/
theorem ray_eq_sheet (hε : ε ∈ Q) {c : ℝ} (hc : 0 < c) (x : E × ℝ) :
    ray C Q S (x, (ε : ℤ) * (√(1 + c ^ 2) / c)) = sheet C S ε (x, c) := by
  have h₁ : √(1 + c ^ 2) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hε2 : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hs : speed Q ((ε : ℤ) * (√(1 + c ^ 2) / c)) = c / √(1 + 2 * c ^ 2) := by
    rw [speed_eq hε]
    · have h : 1 + ((ε : ℤ) * (√(1 + c ^ 2) / c)) ^ 2 = (1 + 2 * c ^ 2) / c ^ 2 := by
        rw [mul_pow, sq ((ε : ℤ) : ℝ), hε2, div_pow, h₁]
        field_simp
        ring
      rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le, inv_div]
    · rw [← mul_assoc, hε2, one_mul, one_le_div hc]
      exact Real.le_sqrt_of_sq_le (by linarith)
  have ht : x.2 * speed Q ((ε : ℤ) * (√(1 + c ^ 2) / c)) = c * sheetWidth (x, c) := by
    rw [hs, sheetWidth]
    ring
  have hG : (ε : ℤ) * (√(1 + c ^ 2) / c) * (c * sheetWidth (x, c)) =
      (ε : ℤ) * (√(1 + c ^ 2) * sheetWidth (x, c)) := by
    field_simp
  simp only [ray, sheet, sheetCoord, ht, hG]

/-- A map of a cone is given by its value at the cone point and by its values elsewhere. -/
theorem exists_map_openCone {M T X : Type*} (f₀ : M → T) (f₁ : X → M × Ioi (0 : ℝ≥0) → T) :
    ∃ ψ : M × OpenCone X → T, (∀ q, ψ (q, OpenCone.apex) = f₀ q) ∧
      ∀ x q (c : Ioi (0 : ℝ≥0)), ψ (q, OpenCone.mk c x) = f₁ x (q, c) := by
  classical
  let F (q : M) : PUnit ⊕ ℝ≥0 × X → T := Sum.elim (fun _ => f₀ q) fun p =>
    if h : p.1 = 0 then f₀ q else f₁ p.2 (q, ⟨p.1, pos_iff_ne_zero.2 h⟩)
  have hF (q : M) (a b) (h : openConeSetoid X a b) : F q a = F q b := by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · rcases a with _ | a <;> rcases b with _ | b <;> simp_all [F]
  exact ⟨fun z => Quotient.lift (F z.1) (hF z.1) z.2, fun q => rfl,
    fun x q c => dif_neg (show (0 : ℝ≥0) < c from c.2).ne'⟩

/-- On a side that is not flat the height keeps its sign. -/
theorem IsPolar.height_pos (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    (hε : ε ∈ Q) {σ : ℤˣ} {z z' : E × ℝ} (hz : z ∈ sideBox E C.sides δ) (hzε : 0 < (ε : ℤ) * z.2)
    (h : 0 < (σ : ℤ) * C.height z) (hz' : z' ∈ sideBox E C.sides δ) (hzε' : 0 < (ε : ℤ) * z'.2) :
    0 < (σ : ℤ) * C.height z' := by
  let s : Set (E × ℝ) := {z | z ∈ box E δ ∧ 0 < (ε : ℤ) * z.2}
  have hs : Convex ℝ s := by
    refine Convex.inter (box_eq_ball (E := E) ▸ convex_ball 0 δ) (convex_halfSpace_gt
      (f := fun z : E × ℝ => ((ε : ℤ) : ℝ) * z.2) ⟨fun z z' => mul_add _ _ _, fun c z => ?_⟩ 0)
    exact mul_left_comm _ _ _
  by_contra! h'
  obtain ⟨w, hw, hw'⟩ := hs.isPreconnected.intermediate_value (f := fun z => (σ : ℤ) * C.height z)
    (show z' ∈ s from ⟨hz'.1, hzε'⟩) (show z ∈ s from ⟨hz.1, hzε⟩)
    (continuousOn_const.mul (hC.contDiffOn.continuousOn.mono fun z hz => hz.1)) ⟨h', h.le⟩
  refine hS.height_ne ε hε w ⟨hw.1, mem_range_height_of_nonneg (hS.subset hε) hw.2.le⟩ hw.2 ?_
  exact (mul_eq_zero.1 hw').resolve_left (by simp)

end Sheet

variable [NormedAddCommGroup V'] [NormedSpace ℝ V'] {U A : Set V} {p : V → V'} {X₀ A₀ : Set V'}
  {s₀ : Set ℤˣ} {δ₀ δ η : ℝ} {c₀ : E × ℝ → V'} {φ₀ : V' → E × ℝ} {J : Type} {C : J → Chart E V}
  {Q : J → Set ℤˣ} {S : J → E × ℝ × ℝ → ℝ} {σ : ℤˣ} {i i' : J × ℤˣ} {x x' : (E × ℝ) × ℝ}

/-- The sheets over the side `σ` of the wall: a chart and one of its sides, where the height is not
zero and has the sign `σ`. -/
def sheetSides (C : J → Chart E V) (Q : J → Set ℤˣ) (δ : ℝ) (σ : ℤˣ) : Set (J × ℤˣ) :=
  {i | i.2 ∈ Q i.1 ∧ ∀ z ∈ sideBox E (C i.1).sides δ, 0 < (i.2 : ℤ) * z.2 →
    0 < (σ : ℤ) * (C i.1).height z}

/-- The image of the sheet. -/
theorem IsPolarCover.sheet_mem (h : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η)
    (hi : i ∈ sheetSides C Q δ σ) (hx : x ∈ sheetDomain E η) :
    (sheet (C i.1) (S i.1) i.2 x).1 ∈ U ∩ p ⁻¹' (X₀ \ A₀) ∧ (sheet (C i.1) (S i.1) i.2 x).1 ∉ A ∧
      (x.2 = 0 → p (sheet (C i.1) (S i.1) i.2 x).1 = c₀ (x.1.1, (σ : ℤ) * x.1.2)) := by
  have hC := h.isCover.isFoldChart i.1
  obtain ⟨h₁, h₂, h₃⟩ := (h.isPolar i.1).sheet_mem hC hi.1 hx
  have hh := hi.2 _ h₁ h₂
  obtain ⟨h₄, h₅⟩ := hC.map_eq _ h₁
  obtain ⟨O, -, hO⟩ := hC.isBoxChart.exists_isOpen
  obtain ⟨O₀, -, hO₀⟩ := h.isCover.isBoxChart.exists_isOpen
  refine ⟨⟨(hO.superset ⟨_, h₁, rfl⟩).1, ?_⟩, fun hA => ?_, fun h0 => ?_⟩
  · refine (congrArg (· ∈ X₀ \ A₀) h₅).mpr ⟨(hO₀.superset ⟨_, h₄, rfl⟩).1, fun hA => ?_⟩
    exact hh.ne' (mul_eq_zero_of_right _ ((h.isCover.mem_wall _ h₄).1 hA))
  · rcases hC.isBoxChart.mem_wall with hw | hw
    · exact h₂.ne' (mul_eq_zero_of_right _ ((hw _ h₁).1 hA))
    · exact hw.2 _ h₁ hA
  · refine h₅.trans (congrArg (fun r => c₀ (x.1.1, r)) (eq_of_pos_of_sq_eq hh ?_ ?_))
    · have := hx.2.1
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa
    · have hρ := sheetWidth_sq (x := x)
      have hσ : ((σ : ℤ) : ℝ) ^ 2 = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      rw [mul_pow, hσ]
      simp only [h0, zero_mul] at h₃ hρ
      linarith

/-- Different sheets are disjoint. -/
theorem IsPolarCover.eq_of_sheet_eq (h : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η)
    (hi : i ∈ sheetSides C Q δ σ) (hi' : i' ∈ sheetSides C Q δ σ) (hx : x ∈ sheetDomain E η)
    (hx' : x' ∈ sheetDomain E η)
    (he : (sheet (C i.1) (S i.1) i.2 x).1 = (sheet (C i'.1) (S i'.1) i'.2 x').1) : i = i' := by
  obtain ⟨j, ε⟩ := i
  obtain ⟨j', ε'⟩ := i'
  have hC := h.isCover.isFoldChart j
  obtain ⟨h₁, h₂, -⟩ := (h.isPolar j).sheet_mem hC hi.1 hx
  obtain ⟨h₁', h₂', -⟩ := (h.isPolar j').sheet_mem (h.isCover.isFoldChart j') hi'.1 hx'
  by_cases hj : j = j'
  · subst hj
    have hw := (hC.isBoxChart.left_inv _ h₁).symm.trans
      ((congrArg (C j).inv he).trans (hC.isBoxChart.left_inv _ h₁'))
    have hr : S j (sheetCoord ε x) = S j (sheetCoord ε' x') := congrArg Prod.snd hw
    rw [← hr] at h₂'
    exact Prod.ext rfl (eq_of_pos h₂ h₂')
  · exact absurd (h.isCover.height_eq j j' hj _ h₁ _ h₁' he) fun h0 =>
      (hi.2 _ h₁ h₂).ne' (mul_eq_zero_of_right _ h0)

/-- The points of `X₀` near the wall, on the side `σ`. -/
theorem IsPolarCover.vertex_mem (h : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η) (hσ : σ ∈ s₀)
    {v : E × ℝ} (hu : ‖v.1‖ < η) (h0 : 0 < v.2) (hη : v.2 < η) :
    (v.1, (σ : ℤ) * v.2) ∈ sideBox E s₀ δ₀ ∧ c₀ (v.1, (σ : ℤ) * v.2) ∈ X₀ \ A₀ := by
  have hηδ : η < δ₀ := h.lt.trans_le h.isCover.le
  have hσv : 0 < (σ : ℤ) * ((σ : ℤ) * v.2) ∧ |(σ : ℤ) * v.2| < δ₀ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_pos h0, h0, hη.trans hηδ]
  have hv : (v.1, (σ : ℤ) * v.2) ∈ sideBox E s₀ δ₀ :=
    ⟨⟨hu.trans hηδ, hσv.2⟩, mem_range_height_of_nonneg hσ hσv.1.le⟩
  obtain ⟨O, -, hO⟩ := h.isCover.isBoxChart.exists_isOpen
  exact ⟨hv, (hO.superset ⟨_, hv, rfl⟩).1, fun hA =>
    hσv.1.ne' (mul_eq_zero_of_right _ ((h.isCover.mem_wall _ hv).1 hA))⟩

/-- The sheets contain all points near the wall and near `X₀`. -/
theorem IsPolarCover.exists_sheet_eq (h : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η)
    (hσ : σ ∈ s₀) {v : E × ℝ} (hv : (v, 0) ∈ sheetDomain E η) {N : Set ((E × ℝ) × ℝ)}
    (hN : N ∈ 𝓝 (v, 0)) : ∃ O ∈ 𝓝 (c₀ (v.1, (σ : ℤ) * v.2)), ∃ τ > 0, ∀ y ∈ U ∩ p ⁻¹' (X₀ \ A₀),
      ∀ t, p y ∈ O → 0 < t → t < τ → ∃ i ∈ sheetSides C Q δ σ, ∃ x ∈ N ∩ sheetDomain E η,
        0 < x.2 ∧ sheet (C i.1) (S i.1) i.2 x = (y, t) := by
  let Z (q : (E × ℝ) × ℝ × ℝ) : (E × ℝ) × ℝ :=
    ((q.1.1, √(q.1.2 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)), q.2.2 / √(q.1.2 ^ 2 + q.2.1 ^ 2 - q.2.2 ^ 2))
  have hσ2 : ((σ : ℤ) : ℝ) ^ 2 = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  let G : Set ((E × ℝ) × ℝ × ℝ) := {q | ‖q.1.1‖ < η ∧ 0 < (σ : ℤ) * q.1.2 ∧
    q.2.2 ^ 2 < q.1.2 ^ 2 + q.2.1 ^ 2 ∧ q.1.2 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < η ^ 2}
  have hG : IsOpen G := by
    simp only [G, ofPred_and]
    exact .inter (isOpen_lt (by fun_prop) (by fun_prop)) <| .inter (isOpen_lt (by fun_prop)
      (by fun_prop)) <| .inter (isOpen_lt (by fun_prop) (by fun_prop))
        (isOpen_lt (by fun_prop) (by fun_prop))
  have hv2 : ((σ : ℤ) * v.2) ^ 2 = v.2 ^ 2 := by rw [mul_pow, hσ2, one_mul]
  have hv0 : 0 < v.2 := hv.2.1
  have hvG : ((v.1, (σ : ℤ) * v.2), (0 : ℝ), (0 : ℝ)) ∈ G := by
    refine ⟨hv.1, ?_, ?_, ?_⟩
    · show 0 < ((σ : ℤ) : ℝ) * ((σ : ℤ) * v.2)
      rwa [← mul_assoc, ← sq, hσ2, one_mul]
    · simp only [hv2]
      nlinarith
    · simp only [hv2]
      have := pow_lt_pow_left₀ hv.2.2.1 hv0.le two_ne_zero
      nlinarith
  have hZ : Z ((v.1, (σ : ℤ) * v.2), 0, 0) = (v, 0) := by
    simp [Z, hσ2, mul_pow, Real.sqrt_sq hv0.le]
  have hZc : ContinuousAt Z ((v.1, (σ : ℤ) * v.2), 0, 0) := by
    have h0 : √(((σ : ℤ) * v.2) ^ 2 + 0 ^ 2 - 0 ^ 2) ≠ 0 := by
      simp [hσ2, mul_pow, Real.sqrt_sq hv0.le, hv0.ne']
    exact ContinuousAt.prodMk (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) h0)
  obtain ⟨P, hP, K, hK, hPK⟩ := mem_nhds_prod_iff.1
    (inter_mem (hG.mem_nhds hvG) (hZc (hZ.symm ▸ hN)))
  obtain ⟨κ, hκ, hκK⟩ := Metric.mem_nhds_iff.1 hK
  obtain ⟨O, hO, hO'⟩ := h.isCover.isBoxChart.exists_isOpen_image (isOpen_interior (s := P))
  have hδ := h.isCover.pos
  have hvs := (h.vertex_mem hσ hv.1 hv0 hv.2.2.1).1
  refine ⟨O, hO.mem_nhds (hO'.superset ⟨_, ⟨hvs, mem_interior_iff_mem_nhds.2 hP⟩, rfl⟩).2,
    κ / (1 + δ), by positivity, fun y hy t hyO ht htκ => ?_⟩
  obtain ⟨w, ⟨hw, hwP⟩, hwy⟩ := hO'.subset ⟨hy.2.1, hyO⟩
  obtain ⟨hw₁, -, -, hw₂⟩ : (w, (0 : ℝ), (0 : ℝ)) ∈ G :=
    (hPK ⟨interior_subset hwP, mem_of_mem_nhds hK⟩).1
  obtain ⟨j, z, hz, rfl⟩ := h.covers y hy.1
    ⟨w, ⟨⟨hw₁, abs_lt_of_sq_lt_sq (by simpa using hw₂) h.pos.le⟩, hw.2⟩, hwy⟩
  have hC := h.isCover.isFoldChart j
  have hz' : z ∈ sideBox E (C j).sides δ :=
    ⟨⟨hz.1.1.trans (half_lt_self hδ), hz.1.2.trans (half_lt_self hδ)⟩, hz.2⟩
  obtain ⟨h₁, h₂⟩ := hC.map_eq z hz'
  obtain rfl : (z.1, (C j).height z) = w := by
    have hφ := h.isCover.isBoxChart.left_inv
    rw [← hφ _ h₁, ← h₂, ← hwy, hφ _ hw]
  have hzG : ((z.1, (C j).height z), (z.2 * t, t)) ∈ G ∩ Z ⁻¹' N := by
    refine hPK ⟨interior_subset hwP, hκK ?_⟩
    have htκ := (lt_div_iff₀ (by positivity)).1 htκ
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_mul,
      abs_of_pos ht]
    constructor <;> nlinarith [hz'.1.2]
  have hh := hzG.1.2.1
  obtain ⟨ε, hε, hεz⟩ := exists_pos_of_mem_sideBox hz' fun h0 => hh.ne' <|
    mul_eq_zero_of_right _ ((congrArg (fun r => (C j).height (z.1, r)) h0).trans
      (hC.height_zero z.1 hz'.1.1))
  have hQ : ε ∈ Q j := by_contra fun hQ => hh.ne' <|
    mul_eq_zero_of_right _ ((h.isPolar j).height_eq ε ⟨hε, hQ⟩ z hz' hεz)
  obtain ⟨h₃, h₄⟩ := (h.isPolar j).sheet_unsheet hC hQ hz' hεz hw₁ ht.le
    (by simpa only [mul_pow] using hzG.1.2.2.1) (by simpa only [mul_pow] using hzG.1.2.2.2)
  have hxZ : unsheet (C j) ((C j).param z, t) = Z ((z.1, (C j).height z), (z.2 * t, t)) := by
    simp only [unsheet, Z, hC.isBoxChart.left_inv _ hz', mul_pow]
  exact ⟨(j, ε), ⟨hQ, fun z' hz'' => (h.isPolar j).height_pos hC hQ hz' hεz hh hz''⟩, _,
    ⟨hxZ ▸ hzG.2, h₃⟩, (pos_iff_pos_of_mul_pos (ht.trans_eq (congrArg Prod.snd h₄).symm)).2
      (sheetWidth_pos h₃.2.1), h₄⟩

/-- Near the points of `X₀` on the side `σ` of a wall an open mapping cylinder has a chart that
consists of sheets.  Its vertex is the ray in `X₀` on this side, and its other points lie on the
rays of the charts `C` with large labels. -/
theorem IsPolarCover.exists_isSheetChart {n : ℕ} {X₀ A₀ : Set V'} {X₁ U A : Set V} {p : V → V'}
    {s₀ : Set ℤˣ} {δ₀ δ η : ℝ} {c₀ : EuclideanSpace ℝ (Fin n) × ℝ → V'}
    {φ₀ : V' → EuclideanSpace ℝ (Fin n) × ℝ} {J : Type} {C : J → Chart (EuclideanSpace ℝ (Fin n)) V}
    {Q : J → Set ℤˣ} {S : J → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ}
    (h : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η) (hp : ContinuousOn p U)
    (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U) {T : Type} [TopologicalSpace T]
    {i₀ : (X₀ \ A₀ : Set V') → T} {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T}
    (hT : IsOpenCylinder (X₀ \ A₀) X₁ (U ∩ p ⁻¹' (X₀ \ A₀)) p i₀ i₁) {σ : ℤˣ} (hσ : σ ∈ s₀)
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) :
    ∃ (k : ℕ) (f : Fin k → J × ℤˣ) (ψ : EuclideanSpace ℝ (Fin (n + 1)) × OpenCone (Fin k) → T),
      Function.Injective f ∧
      range f = {x | x.2 ∈ Q x.1 ∧ ∀ z ∈ sideBox (EuclideanSpace ℝ (Fin n)) (C x.1).sides δ,
        0 < (x.2 : ℤ) * z.2 → 0 < (σ : ℤ) * (C x.1).height z} ∧
      IsSheetChart (U ∩ p ⁻¹' (X₀ \ A₀)) A i₀ i₁ ψ ∧
      (∀ w, ∃ h, ψ (w, OpenCone.apex) =
        i₀ ⟨c₀ ((stretch η (e w)).1, (σ : ℤ) * (stretch η (e w)).2), h⟩) ∧
      ∀ w (c : ℝ≥0) i, 0 < c → ∃ h, ψ (w, OpenCone.mk c i) =
        i₁ ⟨ray (C (f i).1) (Q (f i).1) (S (f i).1)
          (stretch η (e w), ((f i).2 : ℤ) * (√(1 + c ^ 2) / c)), h⟩ := by
  have : Finite J := h.isCover.finite
  let I := sheetSides C Q δ σ
  let f (i : Fin (Nat.card I)) : J × ℤˣ := ((Finite.equivFin I).symm i).1
  have hf (i) : f i ∈ I := ((Finite.equivFin I).symm i).2
  have hfi : Function.Injective f := Subtype.val_injective.comp (Finite.equivFin I).symm.injective
  have hfr : range f = I := by
    rw [show f = Subtype.val ∘ (Finite.equivFin I).symm from rfl, range_comp,
      (Finite.equivFin I).symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hg (q) : ‖(stretch η (e q)).1‖ < η ∧ 0 < (stretch η (e q)).2 ∧ (stretch η (e q)).2 < η :=
    stretch_mem h.pos (e q)
  have hD (z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) (hz : 0 ≤ z.2) :
      (stretch η (e z.1), z.2) ∈ sheetDomain (EuclideanSpace ℝ (Fin n)) η :=
    ⟨(hg z.1).1, (hg z.1).2.1, (hg z.1).2.2, hz⟩
  have hC (i) := h.isCover.isFoldChart (f i).1
  let β (i) (z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) : V × ℝ :=
    sheet (C (f i).1) (S (f i).1) (f i).2 (stretch η (e z.1), z.2)
  have hβ (i) : β i '' {z | 0 < z.2} = sheet (C (f i).1) (S (f i).1) (f i).2 ''
      (sheetDomain (EuclideanSpace ℝ (Fin n)) η ∩ {x | 0 < x.2}) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, ⟨hD z (le_of_lt hz), hz⟩, rfl⟩
    · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
      refine ⟨(e.symm (unstretch η x.1), x.2), hx0, ?_⟩
      simp only [β, e.apply_symm_apply, stretch_unstretch hx.1 hx.2.1 hx.2.2.1]
  have hO (i) : ∃ O, IsOpen O ∧ (X₁ ×ˢ Ioo 0 1) ∩ O = β i '' {z | 0 < z.2} :=
    hβ i ▸ (h.isPolar (f i).1).exists_isOpen_sheet (hC i) (hf i).1 h.le_one hU
  have hX₁ (i z) (hz : 0 < z.2) : β i z ∈ X₁ ×ˢ Ioo (0 : ℝ) 1 := by
    obtain ⟨O, -, hO⟩ := hO i
    exact (hO.superset ⟨z, hz, rfl⟩).1
  let a₀ (q) : V' := c₀ ((stretch η (e q)).1, (σ : ℤ) * (stretch η (e q)).2)
  have hX₀ (q) : a₀ q ∈ X₀ \ A₀ := (h.vertex_mem hσ (hg q).1 (hg q).2.1 (hg q).2.2).2
  obtain ⟨ψ, hψ₀, hψ₁⟩ := exists_map_openCone (fun q => i₀ ⟨a₀ q, hX₀ q⟩)
    fun i (z : EuclideanSpace ℝ (Fin (n + 1)) × Ioi (0 : ℝ≥0)) =>
      i₁ ⟨β i (z.1, (z.2 : ℝ≥0)), hX₁ i (z.1, (z.2 : ℝ≥0)) z.2.2⟩
  refine ⟨_, f, ψ, hfi, hfr, ?_, fun q => ⟨hX₀ q, hψ₀ q⟩, fun q c i hc => ?_⟩
  · have hv (q) := h.vertex_mem hσ (hg q).1 (hg q).2.1 (hg q).2.2
    have hs : ContDiff ℝ ∞ fun q => stretch η (e q) := (contDiff_stretch η).comp e.contDiff
    have hs' : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ =>
        (stretch η (e z.1), z.2) := (hs.comp contDiff_fst).prodMk contDiff_snd
    have hφ₀ : ContDiffOn ℝ ∞ φ₀ (range a₀) := h.isCover.isBoxChart.contDiffOn_inv.mono
      (range_subset_iff.2 fun q => ⟨_, (hv q).1, rfl⟩)
    have hσ2 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have hφ (q) : ((φ₀ (a₀ q)).1, (σ : ℤ) * (φ₀ (a₀ q)).2) = stretch η (e q) := by
      rw [h.isCover.isBoxChart.left_inv _ (hv q).1, ← mul_assoc, hσ2, one_mul]
    have huβ (i) (z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) (hz : 0 ≤ z.2) :
        unsheet (C (f i).1) (β i z) = (stretch η (e z.1), z.2) :=
      (h.isPolar _).unsheet_sheet (hC i) (hf i).1 (hD z hz)
    have hun (i) : ContDiffOn ℝ ∞ (unsheet (C (f i).1)) (β i '' {z | 0 < z.2}) :=
      ((h.isPolar _).contDiffOn_unsheet (hC i) (hf i).1).mono
        ((hβ i).trans_subset (image_mono inter_subset_left))
    refine hT.isSheetChart (hp.mono inter_subset_left) (a₀ := a₀)
      (v₀ := fun y => e.symm (unstretch η ((φ₀ y).1, (σ : ℤ) * (φ₀ y).2)))
      (a := fun i z => (β i z).1) (b := fun _ z => sheetWidth (stretch η (e z.1), z.2))
      (v := fun i y => (e.symm (unstretch η (unsheet (C (f i).1) y).1), (unsheet (C (f i).1) y).2))
      ?_ ?_ ?_ (fun q => ⟨?_, hX₀ q, hψ₀ q⟩) (fun i => ⟨?_, ?_⟩) (fun i => ?_) hO
      (fun i z hz => ⟨?_, ((h.sheet_mem (hf i) (hD z hz.le)).2.1), ?_⟩)
      (fun i z hz => (h.sheet_mem (hf i) (hD z hz)).1)
      (fun i q => ⟨(h.sheet_mem (hf i) (hD (q, 0) le_rfl)).2.2 rfl, sheetWidth_pos (hg q).2.1⟩)
      (fun i j z z' hz hz' he => hfi (h.eq_of_sheet_eq (hf i) (hf j) (hD z hz) (hD z' hz') he))
      (fun q N hN => ?_)
    · exact h.isCover.isBoxChart.contDiffOn.comp_contDiff
        (hs.fst.prodMk (contDiff_const.mul hs.snd)) fun q => (hv q).1.1
    · refine e.symm.contDiff.comp_contDiffOn (contDiffOn_unstretch.comp
        (hφ₀.fst.prodMk (contDiffOn_const.mul hφ₀.snd)) (forall_mem_range.2 fun q => ?_))
      exact mem_of_eq_of_mem (hφ q) (hg q)
    · obtain ⟨O, hO, hO'⟩ := h.isCover.isBoxChart.exists_isOpen_image
        (O := {z | ‖z.1‖ < η ∧ 0 < (σ : ℤ) * z.2 ∧ (σ : ℤ) * z.2 < η}) <| by
          simp only [ofPred_and]
          exact .inter (isOpen_lt (by fun_prop) (by fun_prop)) <| .inter (isOpen_lt (by fun_prop)
            (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
      refine ⟨O, hO, Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 fun q => ⟨hX₀ q,
        (hO'.superset ⟨_, ⟨(hv q).1, (hg q).1, ?_⟩, rfl⟩).2⟩)⟩
      · obtain ⟨w, ⟨hw, h₁, h₂, h₃⟩, rfl⟩ := hO'.subset ⟨hy.1.1, hy.2⟩
        refine ⟨e.symm (unstretch η (w.1, (σ : ℤ) * w.2)), ?_⟩
        simp only [a₀, e.apply_symm_apply, stretch_unstretch (x := (w.1, (σ : ℤ) * w.2)) h₁ h₂ h₃]
        rw [← mul_assoc, hσ2, one_mul]
      · rw [← mul_assoc, hσ2, one_mul]
        exact (hg q).2
    · rw [hφ, unstretch_stretch h.pos, e.symm_apply_apply]
    · exact ((h.isPolar _).contDiffOn_sheet (hC i) (hf i).1).fst.comp hs'.contDiffOn hD
    · exact (contDiff_sheetWidth.comp hs').contDiffOn
    · refine .prodMk (e.symm.contDiff.comp_contDiffOn (contDiffOn_unstretch.comp (hun i).fst
        (forall_mem_image.2 fun z hz => ?_))) (hun i).snd
      exact mem_of_eq_of_mem (congrArg Prod.fst (huβ i z (le_of_lt hz))) (hg z.1)
    · exact (congrArg (fun x => (e.symm (unstretch η x.1), x.2)) (huβ i z hz.le)).trans (by
        rw [unstretch_stretch h.pos, e.symm_apply_apply])
    · refine ⟨hX₁ i z hz, (hψ₁ i z.1 ⟨z.2.toNNReal, Real.toNNReal_pos.2 hz⟩).trans
        (congrArg i₁ (Subtype.ext ?_))⟩
      simp only [Real.coe_toNNReal _ hz.le]
      rfl
    · let Φ (x : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) : EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
        (e.symm (unstretch η x.1), x.2)
      have hB : IsOpen {x : EuclideanSpace ℝ (Fin n) × ℝ | ‖x.1‖ < η ∧ 0 < x.2 ∧ x.2 < η} := by
        simp only [ofPred_and]
        exact .inter (isOpen_lt (by fun_prop) (by fun_prop)) <| .inter (isOpen_lt (by fun_prop)
          (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
      have hu : ContinuousAt (unstretch η) (stretch η (e q)) :=
        contDiffOn_unstretch.continuousOn.continuousAt (hB.mem_nhds (hg q))
      have hΦ : ContinuousAt Φ (stretch η (e q), 0) :=
        (e.symm.continuous.continuousAt.comp (ContinuousAt.comp (x := (stretch η (e q), (0 : ℝ)))
          (f := Prod.fst) hu continuousAt_fst)).prodMk continuousAt_snd
      have hΦq : Φ (stretch η (e q), 0) = (q, 0) := by
        simp only [Φ, unstretch_stretch h.pos, e.symm_apply_apply]
      obtain ⟨O, hO, τ, hτ, h'⟩ := h.exists_sheet_eq hσ (hD (q, 0) le_rfl) (hΦ (hΦq.symm ▸ hN))
      refine ⟨O, hO, τ, hτ, fun y hy t hyO ht htτ => ?_⟩
      obtain ⟨i, hi, x, ⟨hxN, hx⟩, hx0, hxy⟩ := h' y hy t hyO ht htτ
      obtain ⟨j, rfl⟩ := hfr.superset hi
      refine ⟨j, Φ x, hxN, hx0, Eq.trans ?_ hxy⟩
      show sheet (C (f j).1) (S (f j).1) (f j).2 (stretch η (e (e.symm (unstretch η x.1))), x.2) = _
      rw [e.apply_symm_apply, stretch_unstretch hx.1 hx.2.1 hx.2.2.1]
  · rw [ray_eq_sheet (hf i).1 (NNReal.coe_pos.2 hc)]
    exact ⟨hX₁ i (q, c) hc, hψ₁ i q ⟨c, hc⟩⟩

end Topology.Fold

end
