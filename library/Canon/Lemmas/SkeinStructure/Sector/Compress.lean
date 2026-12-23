/-
Sectors between two sheets round an axis, parametrised by their two faces.
-/
import Canon.Lemmas.SkeinStructure.Sector.SheetLift
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt

/-!
# The sector between two sheets

For a `SheetLift` the sector between the sheet `θ = 0` and the sheet that the lift sends to
`φ = 0` is the image of an injective continuous map of `(v, t, y)`, `t ∈ [0, 1]`, which is the
given parametrisation on both faces. The angle `t` is stretched to `θ = t / (1 - t)`, the points
are drawn towards the axis by `√θ`, mapped, moved back by `√φ`, and the angles `φ > -ε` are
squeezed into `(-ε, 0)`. As the lift hardly moves anything near the axis, the value at `t = 1` is
the identity.

## Main results

* `SkeinStructure.SheetLift.symm`: the pair of lifts with the roles of the two sheets exchanged.
* `SkeinStructure.SheetLift.exists_sector`: the parametrised sector.
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace SkeinStructure

/-- Turning a point keeps it in the strip. -/
theorem turn_mem_sheetStrip {a η t : ℝ} {x : ℝ × ℝ × ℝ} :
    x + (0, t, 0) ∈ sheetStrip a η ↔ x ∈ sheetStrip a η := by
  simp [sheetStrip]

namespace SheetLift

variable (L : SheetLift)

/-- The same lifts read from the other sheet: the inverse, one turn back. -/
def symm : SheetLift where
  map x := L.inv x - (0, 2 * π, 0)
  inv x := L.map (x + (0, 2 * π, 0))
  level := L.level
  width := L.width
  width_pos := L.width_pos
  continuousOn_map := L.continuousOn_inv.sub continuousOn_const
  continuousOn_inv := L.continuousOn_map.comp (by fun_prop)
    fun _ hx => turn_mem_sheetStrip.2 hx
  inv_map x hx h := by
    have h' : L.inv x ∈ sheetStrip L.level L.width := by
      simpa [sheetStrip] using h
    simpa using L.map_inv x hx h'
  map_inv x hx h := by
    rw [L.inv_map _ (turn_mem_sheetStrip.2 hx) h, add_sub_cancel_right]
  map_turn x hx := by rw [L.inv_turn x hx]; abel
  inv_turn x hx := by rw [L.map_turn _ (turn_mem_sheetStrip.2 hx)]
  map_zero x hx h := by
    have := L.inv_zero x hx h
    simp only [Prod.snd_sub, Prod.fst_sub, Set.mem_Ioo] at this ⊢
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  inv_zero x hx h := by
    have := L.map_zero x hx h
    simp only [L.map_turn x hx, Prod.snd_add, Prod.fst_add, Set.mem_Ioo] at this ⊢
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  map_near ε hε := by
    obtain ⟨M, hM⟩ := L.inv_near ε hε
    exact ⟨M, fun x hx hv => by simpa using hM x hx hv⟩
  inv_near ε hε := by
    obtain ⟨M, hM⟩ := L.map_near ε hε
    refine ⟨M, fun x hx hv => ?_⟩
    simpa [L.map_turn x hx] using hM x hx hv

/-- Near the axis both lifts stay inside the strip. -/
theorem exists_level :
    ∃ a ≤ L.level, ∀ x ∈ sheetStrip a (L.width / 2),
      (|(L.map x).1 - x.1| < 1 ∧ L.map x ∈ sheetStrip L.level L.width) ∧
        (|(L.inv x).1 - x.1| < 1 ∧ L.inv x ∈ sheetStrip L.level L.width) := by
  have hw := L.width_pos
  obtain ⟨M, hM⟩ := L.map_near (min 1 (L.width / 2)) (by positivity)
  obtain ⟨N, hN⟩ := L.inv_near (min 1 (L.width / 2)) (by positivity)
  refine ⟨min (L.level - 1) (min M N), (min_le_left _ _).trans (by linarith), ?_⟩
  intro x ⟨hv, hy⟩
  have hv1 : x.1 < L.level - 1 := hv.trans_le (min_le_left _ _)
  have hx : x ∈ sheetStrip L.level L.width := ⟨by linarith, by linarith⟩
  have h1 := hM x hx (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h2 := hN x hx (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  constructor
  · obtain ⟨e, e'⟩ := h1
    rw [lt_min_iff] at e e'
    refine ⟨e.1, ⟨?_, ?_⟩⟩
    · linarith [(abs_lt.1 e.1).2]
    · linarith [abs_sub_abs_le_abs_sub (L.map x).2.2 x.2.2, e'.2]
  · obtain ⟨e, e'⟩ := h2
    rw [lt_min_iff] at e e'
    refine ⟨e.1, ⟨?_, ?_⟩⟩
    · linarith [(abs_lt.1 e.1).2]
    · linarith [abs_sub_abs_le_abs_sub (L.inv x).2.2 x.2.2, e'.2]

variable {a η : ℝ}
  (ha : ∀ x ∈ sheetStrip a η,
    x ∈ sheetStrip L.level L.width ∧ L.map x ∈ sheetStrip L.level L.width)

include ha in
/-- Where `θ ≤ 0` the lift does not take the value `φ = 0`. -/
theorem ne_zero_of_angle_nonpos {x : ℝ × ℝ × ℝ} (hx : x ∈ sheetStrip a η) (h : x.2.1 ≤ 0) :
    (L.map x).2.1 ≠ 0 := by
  intro he
  have hi := L.inv_zero _ (ha x hx).2 he
  rw [L.inv_map x (ha x hx).1 (ha x hx).2] at hi
  linarith [hi.1]

include ha in
/-- The lift sends `θ ≤ 0` into `φ < 0`. -/
theorem map_angle_neg {x : ℝ × ℝ × ℝ} (hx : x ∈ sheetStrip a η) (h : x.2.1 ≤ 0) :
    (L.map x).2.1 < 0 := by
  by_contra hn
  rw [not_lt] at hn
  let f : ℝ → ℝ := fun t => (L.map (x.1, t, x.2.2)).2.1
  have hmem : ∀ t, (x.1, t, x.2.2) ∈ sheetStrip a η := fun t => hx
  have hf : Continuous f := by
    refine continuous_fst.comp (continuous_snd.comp ?_)
    exact L.continuousOn_map.comp_continuous (by fun_prop) fun t => (ha _ (hmem t)).1
  have h0 : f 0 < 0 := (L.map_zero _ (ha _ (hmem 0)).1 rfl).2
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' h hf.continuousOn ⟨h0.le, hn⟩
  exact L.ne_zero_of_angle_nonpos ha (hmem t) ht.2 he

include ha in
/-- The lift sends `θ ≥ 0` into `φ > -2π`. -/
theorem map_angle_gt {x : ℝ × ℝ × ℝ} (hx : x ∈ sheetStrip a η) (h : 0 ≤ x.2.1) :
    -(2 * π) < (L.map x).2.1 := by
  by_contra hn
  rw [not_lt] at hn
  let f : ℝ → ℝ := fun t => (L.map (x.1, t, x.2.2)).2.1
  have hmem : ∀ t, (x.1, t, x.2.2) ∈ sheetStrip a η := fun t => hx
  have hf : Continuous f := by
    refine continuous_fst.comp (continuous_snd.comp ?_)
    exact L.continuousOn_map.comp_continuous (by fun_prop) fun t => (ha _ (hmem t)).1
  have h0 : -(2 * π) < f 0 := (L.map_zero _ (ha _ (hmem 0)).1 rfl).1
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' h hf.continuousOn ⟨hn, h0.le⟩
  obtain ⟨h1, h2⟩ := ha _ (hmem t)
  have hi := L.inv_zero _ (turn_mem_sheetStrip (t := 2 * π).2 h2) (by
    show f t + 2 * π = 0
    linarith [he])
  rw [L.inv_turn _ h2, L.inv_map _ h1 h2] at hi
  have : t + 2 * π < 2 * π := hi.2
  linarith [ht.1]

include ha in
/-- A whole number of turns commutes with the lift. -/
theorem map_turns {x : ℝ × ℝ × ℝ} (hx : x ∈ sheetStrip a η) (k : ℤ) :
    L.map (x + (0, (k : ℝ) * (2 * π), 0)) = L.map x + (0, (k : ℝ) * (2 * π), 0) := by
  induction k using Int.induction_on with
  | zero => simp [Prod.mk_zero_zero]
  | succ i ih =>
    have e : ∀ z : ℝ × ℝ × ℝ, z + (0, ((i : ℤ) + 1 : ℤ) * (2 * π), 0) =
        z + (0, ((i : ℤ) : ℝ) * (2 * π), 0) + (0, 2 * π, 0) := fun z => by
      ext <;> simp [add_assoc]; ring
    rw [e, L.map_turn _ (ha _ (turn_mem_sheetStrip.2 hx)).1, ih, ← e]
  | pred i ih =>
    have e : ∀ z : ℝ × ℝ × ℝ, z + (0, ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π), 0) + (0, 2 * π, 0) =
        z + (0, ((-(i : ℤ) : ℤ) : ℝ) * (2 * π), 0) := fun z => by
      ext <;> simp [add_assoc]; ring
    have := L.map_turn _
      (ha _ (turn_mem_sheetStrip (t := ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π)).2 hx)).1
    rw [e, ih, ← e (L.map x)] at this
    exact (add_right_cancel this).symm

include ha in
/-- The lift moves the angle by less than two turns. -/
theorem abs_angle_sub_lt {x : ℝ × ℝ × ℝ} (hx : x ∈ sheetStrip a η) :
    |(L.map x).2.1 - x.2.1| < 4 * π := by
  have hπ := Real.pi_pos
  let k := ⌊x.2.1 / (2 * π)⌋
  have h1 : (k : ℝ) * (2 * π) ≤ x.2.1 :=
    (le_div_iff₀ (by positivity)).1 (Int.floor_le _)
  have h2 : x.2.1 < ((k : ℝ) + 1) * (2 * π) :=
    (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one _)
  have hk := L.map_turns ha hx (-k)
  have hk' := L.map_turns ha hx (-k - 1)
  have e1 := L.map_angle_gt ha
    (turn_mem_sheetStrip (t := ((-k : ℤ) : ℝ) * (2 * π)).2 hx) (by push_cast; simp; linarith)
  have e2 := L.map_angle_neg ha
    (turn_mem_sheetStrip (t := ((-k - 1 : ℤ) : ℝ) * (2 * π)).2 hx) (by push_cast; simp; linarith)
  rw [hk] at e1
  rw [hk'] at e2
  simp only [Prod.snd_add, Prod.fst_add, Int.cast_neg, Int.cast_sub, Int.cast_one] at e1 e2
  rw [abs_lt]
  constructor <;> linarith

/-- Angles above `-e` squeezed into `(-e, 0)`, the others fixed. -/
private def squeeze (e φ : ℝ) : ℝ := min φ (-e) + e - e / (1 + max (φ + e) 0)

/-- Angles up to `-e` are fixed. -/
private theorem squeeze_of_le {e φ : ℝ} (h : φ ≤ -e) : squeeze e φ = φ := by
  simp [squeeze, min_eq_left h, max_eq_right (show φ + e ≤ 0 by linarith)]

/-- The squeezed value of an angle above `-e`. -/
private theorem squeeze_of_gt {e φ : ℝ} (h : -e < φ) : squeeze e φ = -(e / (1 + (φ + e))) := by
  simp [squeeze, min_eq_right h.le, max_eq_left (show 0 ≤ φ + e by linarith)]

/-- An angle above `-e` is squeezed into `(-e, 0)`. -/
private theorem squeeze_mem {e φ : ℝ} (he : 0 < e) (h : -e < φ) :
    squeeze e φ ∈ Ioo (-e) 0 := by
  have h1 : 1 < 1 + (φ + e) := by linarith
  have h2 : e / (1 + (φ + e)) < e := div_lt_self he h1
  have h3 : 0 < e / (1 + (φ + e)) := by positivity
  rw [squeeze_of_gt h]
  exact ⟨by linarith, by linarith⟩

/-- Squeezed angles are negative. -/
private theorem squeeze_neg {e φ : ℝ} (he : 0 < e) : squeeze e φ < 0 := by
  rcases le_or_gt φ (-e) with h | h
  · rw [squeeze_of_le h]; linarith
  · exact (squeeze_mem he h).2

/-- The squeeze is injective. -/
private theorem squeeze_injective {e : ℝ} (he : 0 < e) : Function.Injective (squeeze e) := by
  intro φ ψ h
  rcases le_or_gt φ (-e) with hφ | hφ <;> rcases le_or_gt ψ (-e) with hψ | hψ
  · rwa [squeeze_of_le hφ, squeeze_of_le hψ] at h
  · rw [squeeze_of_le hφ] at h
    linarith [(squeeze_mem he hψ).1]
  · rw [squeeze_of_le hψ] at h
    linarith [(squeeze_mem he hφ).1]
  · rw [squeeze_of_gt hφ, squeeze_of_gt hψ, neg_inj,
      div_eq_div_iff (by linarith) (by linarith)] at h
    nlinarith

/-- Beyond some level the square roots of two numbers at bounded distance are close. -/
private theorem abs_sqrt_sub_sqrt_le {p q C : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (h : |q - p| ≤ C) :
    |√q - √p| ≤ C / √p := by
  have h1 := Real.sqrt_pos.2 hp
  have h2 := Real.sqrt_nonneg q
  have h3 : (√q - √p) * (√q + √p) = q - p := by
    nlinarith [Real.mul_self_sqrt hq, Real.mul_self_sqrt hp.le]
  rw [le_div_iff₀ h1]
  calc |√q - √p| * √p ≤ |√q - √p| * (√q + √p) := by gcongr; linarith
    _ = |(√q - √p) * (√q + √p)| := by rw [abs_mul, abs_of_pos (show 0 < √q + √p by linarith)]
    _ ≤ C := by rwa [h3]

/-- **The sector between two sheets.** There is an injective continuous map of the points
`(v, t, y)`, `t ∈ [0, 1]`, near the axis which is the lift of the sheet `θ = 0` at `t = 0`, the
sheet `φ = 0` at `t = 1`, and is between them for the other values of `t`; it moves the points
of the axis arbitrarily little. -/
theorem exists_sector :
    ∃ (b w : ℝ) (F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), 0 < w ∧ b ≤ L.level ∧ w ≤ L.width ∧
      ContinuousOn F {x | x ∈ sheetStrip b w ∧ x.2.1 ∈ Icc 0 1} ∧
      InjOn F {x | x ∈ sheetStrip b w ∧ x.2.1 ∈ Icc 0 1} ∧
      (∀ x ∈ sheetStrip b w, x.2.1 ∈ Icc 0 1 →
        F x ∈ sheetStrip L.level L.width ∧ L.inv (F x) ∈ sheetStrip L.level L.width) ∧
      (∀ x ∈ sheetStrip b w, x.2.1 = 0 → F x = L.map x) ∧
      (∀ x ∈ sheetStrip b w, x.2.1 = 1 → F x = (x.1, 0, x.2.2)) ∧
      (∀ x ∈ sheetStrip b w, x.2.1 ∈ Ioo 0 1 →
        (F x).2.1 ∈ Ioo (-(2 * π)) 0 ∧ (L.inv (F x)).2.1 ∈ Ioo 0 (2 * π)) ∧
      ∀ ε > 0, ∃ M, ∀ x ∈ sheetStrip b w, x.2.1 ∈ Icc 0 1 → x.1 < M →
        ((F x).1 < x.1 + 8 ∧ |(F x).2.2 - x.2.2| < ε) ∧
          (L.inv (F x)).1 < x.1 + 8 ∧ |(L.inv (F x)).2.2 - x.2.2| < ε := by
  classical
  have hπ := Real.pi_pos
  obtain ⟨a, haL, hlev⟩ := L.exists_level
  set η := L.width / 2 with hη
  have hw := L.width_pos
  have hsub : sheetStrip a η ⊆ sheetStrip L.level L.width := fun x hx =>
    ⟨hx.1.trans_le haL, hx.2.trans (by linarith)⟩
  have ha : ∀ x ∈ sheetStrip a η,
      x ∈ sheetStrip L.level L.width ∧ L.map x ∈ sheetStrip L.level L.width :=
    fun x hx => ⟨hsub hx, (hlev x hx).1.2⟩
  obtain ⟨M₀, hM₀⟩ := L.map_near (η / 2) (by positivity)
  set b := min (a - 8) M₀ with hb
  set w := η / 2 with hwd
  have hbw : sheetStrip b w ⊆ sheetStrip a η := fun x hx =>
    ⟨hx.1.trans_le ((min_le_left _ _).trans (by linarith)), hx.2.trans (by linarith)⟩
  -- the band below the sheet `φ = 0`
  let good : Set (ℝ × ℝ × ℝ) := sheetStrip a η ∩ L.inv ⁻¹' {z | 0 < z.2.1}
  have hgood : IsOpen good := (L.continuousOn_inv.mono hsub).isOpen_inter_preimage
    (isOpen_sheetStrip a η) (isOpen_lt continuous_const (by fun_prop))
  have hgood' : goodᶜ.Nonempty := ⟨(a, 0, 0), fun h => lt_irrefl _ h.1.1⟩
  let e : ℝ → ℝ → ℝ := fun v y => min 1 (Metric.infDist ((v, 0, y) : ℝ × ℝ × ℝ) goodᶜ / 2)
  have he : ∀ v y, v < a → |y| < η → 0 < e v y := fun v y hv hy => by
    have hin : ((v, 0, y) : ℝ × ℝ × ℝ) ∈ good :=
      ⟨⟨hv, hy⟩, (L.inv_zero _ (hsub ⟨hv, hy⟩) rfl).1⟩
    have := (hgood.isClosed_compl.notMem_iff_infDist_pos hgood').1
      (notMem_compl_iff.2 hin)
    positivity
  have hband : ∀ v y φ, v < a → |y| < η → -e v y ≤ φ → φ ≤ 0 →
      ((v, φ, y) : ℝ × ℝ × ℝ) ∈ good := by
    intro v y φ hv hy h1 h2
    by_contra hn
    have hd := Metric.infDist_le_dist_of_mem (x := ((v, 0, y) : ℝ × ℝ × ℝ)) (s := goodᶜ)
      (mem_compl hn)
    have hdist : dist ((v, 0, y) : ℝ × ℝ × ℝ) (v, φ, y) = |φ| := by
      simp [Prod.dist_eq, Real.dist_eq]
    have := he v y hv hy
    have : e v y ≤ Metric.infDist ((v, 0, y) : ℝ × ℝ × ℝ) goodᶜ / 2 := min_le_right _ _
    rw [hdist, abs_of_nonpos h2] at hd
    linarith
  -- the map
  let θ : ℝ × ℝ × ℝ → ℝ := fun x => x.2.1 / (1 - x.2.1)
  let pre : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1 - √(θ x), θ x, x.2.2)
  let z : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => L.map (pre x)
  let v : ℝ × ℝ × ℝ → ℝ := fun x => (z x).1 + √(max (z x).2.1 0)
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => if x.2.1 < 1 then
    (v x, squeeze (e (v x) (z x).2.2) (z x).2.1, (z x).2.2) else (x.1, 0, x.2.2)
  have hθ : ∀ x : ℝ × ℝ × ℝ, 0 ≤ x.2.1 → x.2.1 < 1 → 0 ≤ θ x :=
    fun x h h' => div_nonneg h (by linarith)
  have hpre : ∀ x ∈ sheetStrip b w, 0 ≤ x.2.1 → x.2.1 < 1 → pre x ∈ sheetStrip b w :=
    fun x hx _ _ => ⟨by linarith [hx.1, Real.sqrt_nonneg (θ x)], hx.2⟩
  have hz : ∀ x ∈ sheetStrip b w, 0 ≤ x.2.1 → x.2.1 < 1 →
      |(z x).1 - (pre x).1| < 1 ∧ |(z x).2.1 - θ x| < 4 * π ∧
        |(z x).2.2| < η ∧ v x < x.1 + 6 ∧ v x < a := by
    intro x hx h0 h1
    have hp := hbw (hpre x hx h0 h1)
    obtain ⟨⟨k1, -⟩, -⟩ := hlev _ hp
    have k2 := L.abs_angle_sub_lt ha hp
    have k3 := (hM₀ _ (hsub hp) ((hpre x hx h0 h1).1.trans_le (min_le_right _ _))).2
    refine ⟨k1, k2, ?_, ?_⟩
    · have : |x.2.2| < η / 2 := hx.2
      have : |(z x).2.2 - x.2.2| < η / 2 := k3
      linarith [abs_sub_abs_le_abs_sub (z x).2.2 x.2.2]
    have hr : √(max (z x).2.1 0) ≤ √(θ x) + 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt (hθ x h0 h1)
      have := Real.sqrt_nonneg (θ x)
      have := (abs_lt.1 k2).2
      have := Real.pi_lt_four
      refine max_le ?_ (sq_nonneg _)
      nlinarith
    have : (z x).1 < x.1 - √(θ x) + 1 := by linarith [(abs_lt.1 k1).2]
    refine ⟨by simp only [v]; linarith, ?_⟩
    linarith [hx.1, min_le_left (a - 8) M₀, show v x < x.1 + 6 by simp only [v]; linarith]
  have hF : ∀ x ∈ sheetStrip b w, x.2.1 ∈ Icc 0 1 →
      F x ∈ sheetStrip a η ∧ (F x).1 < x.1 + 6 := by
    intro x hx ht
    simp only [F]
    split_ifs with h
    · obtain ⟨-, -, k3, k4, k5⟩ := hz x hx ht.1 h
      exact ⟨⟨k5, k3⟩, k4⟩
    · exact ⟨hbw hx, by linarith⟩
  -- near the far face
  have hclose : ∀ ε > 0, ∃ T, ∀ x ∈ sheetStrip b w, 0 ≤ x.2.1 → x.2.1 < 1 → T < θ x →
      |(F x).1 - x.1| < ε ∧ |(F x).2.1| < ε ∧ |(F x).2.2 - x.2.2| < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := L.map_near (ε / 2) (by positivity)
    refine ⟨max (max ((max 0 (b - M)) ^ 2) (4 * π + 1 / ε)) ((8 * π / ε) ^ 2),
      fun x hx h0 h1 hT => ?_⟩
    simp only [max_lt_iff] at hT
    obtain ⟨⟨hT1, hT2⟩, hT3⟩ := hT
    obtain ⟨-, k2, k3, -, k5⟩ := hz x hx h0 h1
    have hθp : 0 < θ x := by linarith [show 0 < 1 / ε by positivity]
    have hs : max 0 (b - M) < √(θ x) := (Real.lt_sqrt (le_max_left _ _)).2 hT1
    obtain ⟨m1, m2⟩ := hM _ (hsub (hbw (hpre x hx h0 h1)))
      (by show x.1 - √(θ x) < M; linarith [hx.1, le_max_right 0 (b - M)])
    change |(z x).1 - (x.1 - √(θ x))| < ε / 2 at m1
    change |(z x).2.2 - x.2.2| < ε / 2 at m2
    have hφ : 1 / ε < (z x).2.1 := by linarith [(abs_lt.1 k2).1]
    have hφ0 : 0 < (z x).2.1 := lt_trans (by positivity) hφ
    have hsq : |√(max (z x).2.1 0) - √(θ x)| < ε / 2 := by
      rw [max_eq_left hφ0.le]
      refine (abs_sqrt_sub_sqrt_le hθp hφ0.le k2.le).trans_lt ?_
      have : 8 * π / ε < √(θ x) := (Real.lt_sqrt (by positivity)).2 hT3
      rw [div_lt_iff₀ hε] at this
      rw [div_lt_iff₀ (Real.sqrt_pos.2 hθp)]
      linarith
    simp only [F, if_pos h1]
    refine ⟨?_, ?_, by linarith⟩
    · rw [abs_lt] at m1 hsq ⊢
      simp only [v]
      constructor <;> linarith [m1.1, m1.2, hsq.1, hsq.2]
    · have he0 := he (v x) (z x).2.2 k5 k3
      have he1 : e (v x) (z x).2.2 ≤ 1 := min_le_left _ _
      set c := e (v x) (z x).2.2
      rw [squeeze_of_gt (by linarith), abs_neg, abs_of_pos (by positivity),
        div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hφ
      nlinarith
  refine ⟨b, w, F, by positivity, by linarith [min_le_left (a - 8) M₀], by linarith, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- continuity
    intro x hxD
    obtain ⟨hx, ht⟩ := hxD
    rcases lt_or_eq_of_le ht.2 with h1 | h1
    · have hopen : {y : ℝ × ℝ × ℝ | y.2.1 < 1} ∈ 𝓝 x :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds h1
      refine (ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ (inter_mem_nhdsWithin _ hopen))
      have hc : ContinuousOn
          (fun x => ((v x, squeeze (e (v x) (z x).2.2) (z x).2.1, (z x).2.2) : ℝ × ℝ × ℝ))
          ({x | x ∈ sheetStrip b w ∧ x.2.1 ∈ Icc 0 1} ∩ {y | y.2.1 < 1}) := by
        have hθc : ContinuousOn θ {y : ℝ × ℝ × ℝ | y.2.1 < 1} :=
          ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => by
            rw [sub_ne_zero]; exact (ne_of_lt hy).symm
        have hzc : ContinuousOn z
            ({x | x ∈ sheetStrip b w ∧ x.2.1 ∈ Icc 0 1} ∩ {y | y.2.1 < 1}) := by
          refine L.continuousOn_map.comp (f := pre) ?_
            fun y hy => hsub (hbw (hpre y hy.1.1 hy.1.2.1 hy.2))
          exact ((continuousOn_fst.sub (hθc.mono inter_subset_right).sqrt).prodMk
            ((hθc.mono inter_subset_right).prodMk (by fun_prop)))
        have hvc : ContinuousOn v
            ({x | x ∈ sheetStrip b w ∧ x.2.1 ∈ Icc 0 1} ∩ {y | y.2.1 < 1}) :=
          hzc.fst.add (ContinuousOn.sqrt
            ((continuous_id.max continuous_const).comp_continuousOn hzc.snd.fst))
        have hec : Continuous fun p : ℝ × ℝ => e p.1 p.2 :=
          continuous_const.min ((Metric.continuous_infDist_pt _ |>.comp (by fun_prop)).div_const _)
        refine hvc.prodMk (ContinuousOn.prodMk ?_ hzc.snd.snd)
        have hsq : ContinuousOn (fun p : ℝ × ℝ => squeeze p.1 p.2) univ := by
          unfold squeeze
          refine (Continuous.sub (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
            fun p : ℝ × ℝ => (by positivity : (0 : ℝ) < 1 + max (p.2 + p.1) 0).ne')).continuousOn
        exact hsq.comp ((hec.comp_continuousOn (hvc.prodMk hzc.snd.snd)).prodMk hzc.snd.fst)
          (mapsTo_univ _ _)
      refine (hc x ⟨⟨hx, ht⟩, h1⟩).congr (fun y hy => if_pos hy.2) (if_pos h1)
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨T, hT⟩ := hclose (ε / 2) (by positivity)
      refine ⟨min (ε / 2) (1 / (|T| + 2)), by positivity, fun y hy hd => ?_⟩
      simp only [lt_min_iff, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
      obtain ⟨⟨d1, -, d3⟩, -, d2, -⟩ := hd
      have hx1 : F x = (x.1, 0, x.2.2) := if_neg (by linarith)
      rw [hx1, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero]
      rcases lt_or_ge y.2.1 1 with hy1 | hy1
      · have hTy : T < θ y := by
          rw [h1] at d2
          have h2 : 1 - y.2.1 < 1 / (|T| + 2) := by linarith [(abs_lt.1 d2).1]
          rw [lt_div_iff₀ (by positivity)] at h2
          simp only [θ]
          rw [lt_div_iff₀ (by linarith)]
          nlinarith [le_abs_self T, abs_nonneg T]
        obtain ⟨e1, e2, e3⟩ := hT y hy.1 hy.2.1 hy1 hTy
        rw [abs_lt] at d1 d3 e1 e3
        refine ⟨abs_lt.2 ⟨?_, ?_⟩, by linarith, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith
      · simp only [F, if_neg (not_lt.2 hy1)]
        simp only [abs_zero]
        exact ⟨by linarith, hε, by linarith⟩
  · -- injectivity
    intro x hxD y hyD h
    obtain ⟨hx, htx⟩ := hxD
    obtain ⟨hy, hty⟩ := hyD
    have hneg : ∀ x ∈ sheetStrip b w, 0 ≤ x.2.1 → x.2.1 < 1 →
        squeeze (e (v x) (z x).2.2) (z x).2.1 < 0 := fun x hx h0 h1 => by
      obtain ⟨-, -, k3, -, k5⟩ := hz x hx h0 h1
      exact squeeze_neg (he _ _ k5 k3)
    simp only [F] at h
    split_ifs at h with hx1 hy1 hy1
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨-, -, k3, -, k5⟩ := hz x hx htx.1 hx1
      rw [← h1, ← h3] at h2
      have h2' := squeeze_injective (he _ _ k5 k3) h2
      have hz1 : (z x).1 = (z y).1 := by
        simp only [v, h2'] at h1
        linarith
      have hzz : z x = z y := Prod.ext hz1 (Prod.ext h2' h3)
      have hp : pre x = pre y := by
        have hpx := hbw (hpre x hx htx.1 hx1)
        have hpy := hbw (hpre y hy hty.1 hy1)
        rw [← L.inv_map _ (hsub hpx) (ha _ hpx).2, ← L.inv_map _ (hsub hpy) (ha _ hpy).2]
        exact congrArg L.inv hzz
      simp only [pre, Prod.mk.injEq] at hp
      obtain ⟨p1, p2, p3⟩ := hp
      have h4 : x.2.1 = y.2.1 := by
        simp only [θ] at p2
        rw [div_eq_div_iff (by linarith) (by linarith)] at p2
        linarith
      exact Prod.ext (by rw [p2] at p1; linarith) (Prod.ext h4 p3)
    · simp only [Prod.mk.injEq] at h
      exact absurd h.2.1 (hneg x hx htx.1 hx1).ne
    · simp only [Prod.mk.injEq] at h
      exact absurd h.2.1.symm (hneg y hy hty.1 hy1).ne
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (by linarith [htx.2, hty.2]) h.2.2)
  · intro x hx ht
    exact ⟨hsub (hF x hx ht).1, (hlev _ (hF x hx ht).1).2.2⟩
  · intro x hx h0
    have hpx : pre x = x := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [pre, θ, h0]
    have hzero := (L.map_zero x (hsub (hbw hx)) h0)
    obtain ⟨-, -, k3, -, k5⟩ := hz x hx h0.ge (h0 ▸ one_pos)
    have hv : v x = (z x).1 := by
      simp [v, z, hpx, max_eq_right hzero.2.le]
    simp only [F, h0, zero_lt_one, if_true, hv]
    have hle : (z x).2.1 ≤ -e (z x).1 (z x).2.2 := by
      by_contra hn
      rw [not_le] at hn
      have hb' := hband _ _ _ (hv ▸ k5) k3 hn.le (by simpa [z, hpx] using hzero.2.le)
      have hgt : 0 < (L.inv (z x)).2.1 := hb'.2
      rw [show z x = L.map x by simp [z, hpx],
        L.inv_map x (hsub (hbw hx)) (ha x (hbw hx)).2, h0] at hgt
      exact lt_irrefl _ hgt
    rw [squeeze_of_le hle]
    simp [z, hpx]
  · intro x _ h1
    exact if_neg (by linarith)
  · -- between the sheets
    intro x hx ht
    obtain ⟨-, -, k3, -, k5⟩ := hz x hx ht.1.le ht.2
    have hp := hbw (hpre x hx ht.1.le ht.2)
    have he0 := he _ _ k5 k3
    have hθp : 0 < θ x := div_pos ht.1 (by linarith [ht.2])
    have hgt := L.map_angle_gt ha hp hθp.le
    have hFs := (hF x hx (Ioo_subset_Icc_self ht)).1
    have hlow : -(2 * π) < (F x).2.1 ∧ 0 < (L.inv (F x)).2.1 := by
      simp only [F, if_pos ht.2]
      rcases le_or_gt (z x).2.1 (-e (v x) (z x).2.2) with h | h
      · rw [squeeze_of_le h]
        have hv : v x = (z x).1 := by simp [v, max_eq_right (show (z x).2.1 ≤ 0 by linarith)]
        refine ⟨hgt, ?_⟩
        rw [hv]
        show 0 < (L.inv (z x)).2.1
        rw [L.inv_map _ (hsub hp) (ha _ hp).2]
        exact hθp
      · obtain ⟨q1, q2⟩ := squeeze_mem he0 h
        refine ⟨?_, (hband _ _ _ k5 k3 q1.le q2.le).2⟩
        linarith [show e (v x) (z x).2.2 ≤ 1 from min_le_left _ _, Real.pi_gt_three]
    have hneg : (F x).2.1 < 0 := by
      simp only [F, if_pos ht.2]
      exact squeeze_neg he0
    refine ⟨⟨hlow.1, hneg⟩, hlow.2, ?_⟩
    -- one turn back the lifted inverse is still above the sheet
    have hS : ∀ y ∈ sheetStrip a η,
        y ∈ sheetStrip L.level L.width ∧ L.symm.map y ∈ sheetStrip L.level L.width := fun y hy =>
      ⟨hsub hy, by simpa [symm, sheetStrip] using (hlev y hy).2.2⟩
    have := L.symm.map_angle_neg (a := a) (η := η) hS hFs hneg.le
    simp only [symm, Prod.snd_sub, Prod.fst_sub] at this
    linarith
  · intro ε hε
    obtain ⟨M₁, hM₁⟩ := L.map_near (ε / 2) (by positivity)
    obtain ⟨M₂, hM₂⟩ := L.inv_near (ε / 2) (by positivity)
    refine ⟨min M₁ (M₂ - 8), fun x hx ht hv => ?_⟩
    rw [lt_min_iff] at hv
    obtain ⟨hFs, hF6⟩ := hF x hx ht
    have hy : |(F x).2.2 - x.2.2| < ε / 2 := by
      simp only [F]
      split_ifs with h
      · exact (hM₁ _ (hsub (hbw (hpre x hx ht.1 h)))
          (by show x.1 - √(θ x) < M₁; linarith [Real.sqrt_nonneg (θ x)])).2
      · simpa using by positivity
    have h2 := (hM₂ _ (hsub hFs) (by linarith)).2
    have h3 := (abs_lt.1 (hlev _ hFs).2.1).2
    refine ⟨⟨by linarith, by linarith⟩, by linarith, ?_⟩
    rw [abs_lt] at hy h2 ⊢
    constructor <;> linarith

end SheetLift

end SkeinStructure
