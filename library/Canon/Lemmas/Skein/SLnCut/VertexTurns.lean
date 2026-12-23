/-
A vertex whose edges turn back at a wall is a sum of products of trivial arcs.
-/
import Canon.Lemmas.Skein.SLnCut.NestedTurns
import Canon.Lemmas.Skein.SLnCut.VertexWeight

/-!
# A vertex whose edges turn back at a wall

The edges of a vertex next to the wall leave it along nested turns and end on the wall further up.
The vertex relation in a small sub-box makes them nested arcs, so the web is a scalar multiple of
the web without them.

## Main definitions

* `Skein.WallTangle.turnBox`: the sub-box at the vertex.
* `Skein.WallTangle.vertexCurve`: the edges from a vertex at the time `t₀` along the turns.

## Main results

* `Skein.WallTangle.isFan_vertexCurve`: they form a fan.
* `Skein.WallTangle.IsBase.mk_plug_vertexCurve`: the value.
-/

open scoped Manifold ContDiff Topology
open Set Real Filter

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

/-- The sub-box at the vertex. -/
def turnBox : SubBox where
  lam := 1 / 8
  mu := 1 / 8
  nu := 1 / 8
  y₀ := -1
  h₀ := -1
  lam_pos := by norm_num
  mu_pos := by norm_num
  nu_pos := by norm_num
  lam_lt := by norm_num
  mu_le := by norm_num
  nu_le := by norm_num

variable {n m : ℕ}

/-- The size of the turn of the edge `a` far from the vertex. -/
def edgeSize (n : ℕ) (a : Fin n) : ℝ :=
  1 - strandPos n a / 8

/-- The size of the turn of the edge `a` from a vertex at the time `t₀`. -/
def fanSize (n : ℕ) (t₀ : ℝ) (a : Fin n) (t : ℝ) : ℝ :=
  1 - strandPos n a / 8 * fan (8 * (t - t₀))

/-- The profile of the heights at the further end of a turn. -/
def endProfile (t : ℝ) : ℝ :=
  smoothTransition (5 / 2 - 8 * (3 / 2 - t))

/-- The height on an arc of the size `w`. -/
def edgeHeight (w t : ℝ) : ℝ :=
  -1 + (1 - w) * smoothTransition (5 / 2 - 8 * (t + 3 / 2)) + (1 + w) * endProfile t

/-- The height on the edge `a` from a vertex at the time `t₀`. -/
def fanHeight (n : ℕ) (t₀ : ℝ) (a : Fin n) (t : ℝ) : ℝ :=
  -1 + (1 + fanSize n t₀ a t) * endProfile t

/-- The edge `a` from a vertex at the time `t₀` along the turns. -/
def vertexCurve (n : ℕ) (t₀ : ℝ) (a : Fin n) (t : ℝ) : ModelVec :=
  uMap 0 (fanSize n t₀ a t) t (fanHeight n t₀ a t)

/-- The sizes of the edges lie strictly between `7/8` and `9/8`. -/
theorem edgeSize_mem (a : Fin n) : edgeSize n a ∈ Ioo (7 / 8 : ℝ) (9 / 8) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_strandPos_lt_one a)
  rw [mem_Ioo, edgeSize]
  constructor <;> linarith

/-- The sizes decrease along the edges. -/
theorem edgeSize_lt {a b : Fin n} (h : a < b) : edgeSize n b < edgeSize n a := by
  have := strandPos_lt h
  rw [edgeSize, edgeSize]
  linarith

/-- From the vertex on the sizes stay between `7/8` and `9/8`. -/
theorem fanSize_mem {t₀ t : ℝ} (h : t₀ ≤ t) (a : Fin n) :
    fanSize n t₀ a t ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
  obtain ⟨h0, h1⟩ := fan_mem (show 0 ≤ 8 * (t - t₀) by linarith)
  obtain ⟨p0, p1⟩ := abs_lt.1 (abs_strandPos_lt_one a)
  rw [mem_Icc, fanSize]
  constructor <;> nlinarith

/-- The profile of the heights at the further end is smooth. -/
theorem contDiff_endProfile : ContDiff ℝ ∞ endProfile :=
  smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- The profile at the further end has values in the unit interval. -/
theorem endProfile_mem (t : ℝ) : endProfile t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The profile vanishes up to `19/16`. -/
theorem endProfile_of_le {t : ℝ} (h : t ≤ 19 / 16) : endProfile t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The profile is one at the end. -/
theorem endProfile_end : endProfile (3 / 2) = 1 :=
  smoothTransition.one_of_one_le (by norm_num)

/-- The height on an arc is smooth. -/
theorem contDiff_edgeHeight (w : ℝ) : ContDiff ℝ ∞ (edgeHeight w) :=
  (contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.add contDiff_const)))))).add
    (contDiff_const.mul contDiff_endProfile)

/-- An arc starts at minus its size as height. -/
theorem edgeHeight_start (w : ℝ) : edgeHeight w (-3 / 2) = -w := by
  rw [edgeHeight, endProfile_of_le (by norm_num), smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- An arc ends at its size as height. -/
theorem edgeHeight_end (w : ℝ) : edgeHeight w (3 / 2) = w := by
  rw [edgeHeight, endProfile_end, smoothTransition.zero_of_nonpos (by norm_num)]
  ring

/-- For the sizes of the edges the height stays within `3`. -/
theorem abs_edgeHeight_le {w : ℝ} (hw : w ∈ Icc (7 / 8 : ℝ) (9 / 8)) (t : ℝ) :
    |edgeHeight w t| ≤ 3 := by
  obtain ⟨e0, e1⟩ := endProfile_mem t
  have s0 := smoothTransition.nonneg (5 / 2 - 8 * (t + 3 / 2))
  have s1 := smoothTransition.le_one (5 / 2 - 8 * (t + 3 / 2))
  rw [abs_le, edgeHeight]
  constructor <;> nlinarith [hw.1, hw.2]

/-- The edges depend smoothly on the start time and the time. -/
theorem contDiff_vertexCurve {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T₀ T : P → ℝ}
    (h₀ : ContDiff ℝ ∞ T₀) (hT : ContDiff ℝ ∞ T) (a : Fin n) :
    ContDiff ℝ ∞ fun p => vertexCurve n (T₀ p) a (T p) := by
  have hW : ContDiff ℝ ∞ fun p => fanSize n (T₀ p) a (T p) :=
    contDiff_const.sub (contDiff_const.mul
      (contDiff_fan.comp (contDiff_const.mul (hT.sub h₀))))
  exact contDiff_uMap contDiff_const hW hT
    (contDiff_const.add ((contDiff_const.add hW).mul (contDiff_endProfile.comp hT)))

/-- From `1/8` after the vertex on the fan has the sizes of the edges. -/
theorem fanSize_eq {t₀ t : ℝ} (h : t₀ + 1 / 8 ≤ t) (a : Fin n) :
    fanSize n t₀ a t = edgeSize n a := by
  rw [fanSize, edgeSize, fan_of_one_le (by linarith), mul_one]

/-- All edges start at the vertex. -/
theorem vertexCurve_start {t₀ : ℝ} (h : t₀ ≤ 1) (a : Fin n) :
    vertexCurve n t₀ a t₀ = uMap 0 1 t₀ (-1) := by
  rw [vertexCurve, fanHeight, fanSize, sub_self, mul_zero, fan_zero,
    endProfile_of_le (by linarith)]
  norm_num

/-- An edge ends on the wall at the position and height of its size. -/
theorem vertexCurve_end {t₀ : ℝ} (h : t₀ ≤ 1) (a : Fin n) :
    vertexCurve n t₀ a (3 / 2) = (!₂[0, edgeSize n a], edgeSize n a) := by
  rw [vertexCurve, fanHeight, fanSize_eq (by linarith) a, endProfile_end]
  refine Prod.ext ?_ (by simp [uMap])
  ext l
  fin_cases l
  · exact uMap_fst_zero_of_eq (h := (0 : ℝ)) (.inr rfl)
  · simp [uMap, uY_of_ge (show (1 : ℝ) ≤ 3 / 2 by norm_num)]

/-- **The edges of a vertex along the turns form a fan.** -/
theorem isFan_vertexCurve {t₀ : ℝ} (h₀ : t₀ ∈ Icc (-11 / 8 : ℝ) 1) :
    IsFan (fun a u => vertexCurve n t₀ a (uTime t₀ u))
      (fun a => deriv fun u => vertexCurve n t₀ a (uTime t₀ u)) := by
  have h0' : t₀ ∈ Icc (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have hs : ∀ a : Fin n, ContDiff ℝ ∞ fun u => vertexCurve n t₀ a (uTime t₀ u) := fun a =>
    contDiff_vertexCurve contDiff_const (contDiff_uTime t₀) a
  have hd : ∀ (a : Fin n) u, HasDerivAt (fun u => vertexCurve n t₀ a (uTime t₀ u))
      (deriv (fun u => vertexCurve n t₀ a (uTime t₀ u)) u) u := fun a u =>
    ((hs a).differentiable (by simp) u).hasDerivAt
  have e0 : uTime t₀ 0 = t₀ := by simp [uTime]
  have e1 : uTime t₀ 1 = 3 / 2 := by simp [uTime]
  have hW : ∀ (a : Fin n) u, u ∈ Icc (0 : ℝ) 1 →
      fanSize n t₀ a (uTime t₀ u) ∈ Icc (7 / 8 : ℝ) (9 / 8) :=
    fun a u hu => fanSize_mem (uTime_mem h0' hu).1 a
  have hWd : ∀ (a : Fin n) u, HasDerivAt (fun u => fanSize n t₀ a (uTime t₀ u))
      (-(strandPos n a / 8 * (deriv fan (8 * (uTime t₀ u - t₀)) * (8 * (3 / 2 - t₀))))) u := by
    intro a u
    exact (((((contDiff_fan.differentiable (by simp)) _).hasDerivAt.comp u
      (((hasDerivAt_uTime t₀ u).sub_const t₀).const_mul 8)).const_mul _).const_sub 1)
  have hg : ∀ (a : Fin n) u, ∃ W' H' : ℝ,
      (u = 0 → W' = -(strandPos n a / 8 * (8 * (3 / 2 - t₀)))) ∧
      deriv (fun u => vertexCurve n t₀ a (uTime t₀ u)) u =
        uMapVelocity 0 (fanSize n t₀ a (uTime t₀ u)) (uTime t₀ u) W' (3 / 2 - t₀) H' := by
    intro a u
    refine ⟨_, _, ?_, (hasDerivAt_uMap (hWd a u) (hasDerivAt_uTime t₀ u)
      (((hWd a u).const_add 1).mul ((contDiff_endProfile.differentiable (by simp) _).hasDerivAt.comp
        u (hasDerivAt_uTime t₀ u)) |>.const_add (-1))).deriv⟩
    rintro rfl
    rw [e0, sub_self, mul_zero, hasDerivAt_fan_zero.deriv, one_mul]
  refine ⟨hd, hs, fun a a' => ?_, fun a u hu => ?_, fun a => ?_, fun a u hu => ?_,
    fun a u hu => ?_, fun a a' u hu u' hu' he => ?_, fun a a' hne c hc hv => ?_, ?_⟩
  · simp only [e0, vertexCurve_start h₀.2]
  · refine uX_pos ⟨le_rfl, zero_le_one⟩ ?_ ⟨?_, ?_⟩
    · linarith [(hW a u (Ico_subset_Icc_self hu)).1]
    · linarith [(uTime_mem h0' (Ico_subset_Icc_self hu)).1, h₀.1]
    · rw [uTime]
      nlinarith [hu.2, h₀.2]
  · exact uMap_fst_zero_of_eq (.inr e1)
  · obtain ⟨w0, w1⟩ := hW a u hu
    refine uMap_mem_box ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith⟩ (uTime_mem_Icc h0' hu) ?_
    obtain ⟨p0, p1⟩ := endProfile_mem (uTime t₀ u)
    rw [abs_le, fanHeight]
    constructor <;> nlinarith
  · obtain ⟨W', H', -, hv⟩ := hg a u
    simp only [hv]
    exact velocity_uMap_ne ⟨le_rfl, zero_le_one⟩ (by linarith [(hW a u hu).1])
      (uTime_mem_Icc h0' hu) (by linarith [h₀.2])
  · obtain ⟨ew, et⟩ := eq_of_uX_eq_of_uY_eq ⟨le_rfl, zero_le_one⟩ (by linarith [(hW a u hu).1])
      (by linarith [(hW a' u' hu').1]) (uTime_mem_Icc h0' hu) (uTime_mem_Icc h0' hu')
      (congrArg (fun z => z.1 0) he) (congrArg (fun z => z.1 1) he)
    obtain rfl : u = u' := by
      have : (3 / 2 - t₀) * (u - u') = 0 := by rw [uTime, uTime] at et; linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith [h₀.2]
    rcases hu.1.lt_or_eq with hpos | hz
    · refine .inl ⟨strandPos_injective n ?_, rfl⟩
      have hf : fan (8 * (uTime t₀ u - t₀)) ≠ 0 :=
        (fan_pos (by rw [uTime]; nlinarith [h₀.2])).ne'
      rw [fanSize, fanSize] at ew
      have := mul_right_cancel₀ hf (sub_right_injective ew)
      linarith
    · exact .inr ⟨hz.symm, hz.symm⟩
  · obtain ⟨W, H, hW0, hg0⟩ := hg a 0
    obtain ⟨W', H', hW0', hg0'⟩ := hg a' 0
    have hwa : ∀ i : Fin n, fanSize n t₀ i (uTime t₀ 0) = 1 := fun i => by
      simp [fanSize, e0, fan_zero]
    rw [hg0, hg0', hwa, hwa, e0] at hv
    have h1 : uXt 0 1 t₀ * (3 / 2 - t₀) + uXw 0 t₀ * W' =
        c * (uXt 0 1 t₀ * (3 / 2 - t₀) + uXw 0 t₀ * W) := congrArg (fun z => z 0) hv
    have h2 : W' * uY t₀ + 1 * (deriv uY t₀ * (3 / 2 - t₀)) =
        c * (W * uY t₀ + 1 * (deriv uY t₀ * (3 / 2 - t₀))) := congrArg (fun z => z 1) hv
    have h3 : (1 - c) * (3 / 2 - t₀) *
        (uXt 0 1 t₀ * uY t₀ - uXw 0 t₀ * (1 * deriv uY t₀)) = 0 := by
      linear_combination uY t₀ * h1 - uXw 0 t₀ * h2
    have hD := uDet_neg ⟨le_rfl, zero_le_one⟩ zero_lt_one h0'
    obtain rfl : c = 1 := by
      rcases mul_eq_zero.1 h3 with h | h
      · rcases mul_eq_zero.1 h with h | h <;> linarith [h₀.2]
      · exact absurd h hD.ne
    have h4 : (W' - W) * uY t₀ = 0 := by linear_combination h2
    have h5 : (W' - W) * uXw 0 t₀ = 0 := by linear_combination h1
    have h6 : W' = W := by
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · rcases mul_eq_zero.1 h5 with h' | h'
        · linarith
        · rw [h, h'] at hD
          simp at hD
    rw [hW0 rfl, hW0' rfl] at h6
    have h7 := mul_right_cancel₀ (show (8 * (3 / 2 - t₀) : ℝ) ≠ 0 by
      exact mul_ne_zero (by norm_num) (by linarith [h₀.2])) (neg_injective h6)
    exact hne (strandPos_injective n (by linarith))
  · intro a a' h
    simp only [e1, vertexCurve_end h₀.2] at h
    exact strandPos_injective n (by simp only [edgeSize] at h; linarith)

/-- The oriented framed points of a band, by the time along the turns. -/
theorem frames_band_uTime {b : Bool} {t₀ : ℝ} (h₀ : t₀ < 3 / 2) {γ : Fin m → ℝ → ModelVec}
    {sA sB : Fin m → Fin n} (hs : ∀ a, ContDiff ℝ ∞ (γ a))
    (hx : ∀ a, ∀ t ∈ Icc t₀ (3 / 2), 0 ≤ (γ a t).1 0) :
    frames (bandTangle b (fun a u => γ a (uTime t₀ u)) sA sB) =
      ⋃ a, ⋃ t ∈ Icc t₀ (3 / 2), upPairs (γ a t) (bandSign b • deriv (γ a) t) := by
  have hp : 0 < 3 / 2 - t₀ := sub_pos.2 h₀
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, uTime t₀ u ∈ Icc t₀ (3 / 2) := fun u hu => by
    rw [mem_Icc, uTime]
    constructor <;> nlinarith [hu.1, hu.2]
  rw [frames_band (g := fun a u => γ a (uTime t₀ u))
    (g' := fun a u => (3 / 2 - t₀) • deriv (γ a) (uTime t₀ u))
    (fun a u => (((hs a).differentiable (by simp) _).hasDerivAt).scomp u (hasDerivAt_uTime t₀ u))
    fun a u hu => hx a _ (hT u hu)]
  refine iUnion_congr fun a => subset_antisymm (iUnion₂_subset fun u hu p hp' => ?_)
    (iUnion₂_subset fun t ht p hp' => ?_)
  · rw [smul_comm, upPairs_smul _ _ hp] at hp'
    exact mem_iUnion₂.2 ⟨_, hT u hu, hp'⟩
  · refine mem_iUnion₂.2 ⟨(t - t₀) / (3 / 2 - t₀), ⟨div_nonneg (by linarith [ht.1]) hp.le,
      (div_le_one hp).2 (by linarith [ht.2])⟩, ?_⟩
    rw [show uTime t₀ ((t - t₀) / (3 / 2 - t₀)) = t by rw [uTime, mul_div_cancel₀ _ hp.ne']; ring,
      smul_comm, upPairs_smul _ _ hp]
    exact hp'

/-- The point at the time `t` on an arc left by the vertex relation. -/
def edgeCurve (n : ℕ) (a : Fin n) (t : ℝ) : ModelVec :=
  uMap 0 (edgeSize n a) t (edgeHeight (edgeSize n a) t)

/-- The arcs left by the vertex relation are smooth. -/
theorem contDiff_edgeCurve (a : Fin n) : ContDiff ℝ ∞ (edgeCurve n a) :=
  contDiff_uMap contDiff_const contDiff_const contDiff_id (contDiff_edgeHeight _)

/-- The arc left by the relation starts at the strand position on the wall of the sub-box. -/
theorem edgeCurve_start (a : Fin n) : modelPoint (edgeCurve n a (-3 / 2)) =
    turnBox.map (wallPoint (strandPos n a)) := by
  rw [show wallPoint (strandPos n a) = modelPoint (!₂[0, strandPos n a], strandPos n a) from rfl,
    turnBox.map_modelPoint le_rfl]
  congr 1
  rw [edgeCurve, edgeHeight_start]
  refine Prod.ext ?_ ?_
  · ext l
    fin_cases l
    · exact (uMap_fst_zero_of_eq (h := (0 : ℝ)) (.inl rfl)).trans (mul_zero _).symm
    · show edgeSize n a * uY (-3 / 2) = -1 + 1 / 8 * strandPos n a
      rw [uY_of_le (by norm_num), edgeSize]
      ring
  · show -edgeSize n a = -1 + 1 / 8 * strandPos n a
    rw [edgeSize]
    ring

/-- The arc left by the relation ends on the wall at the position and height of its size. -/
theorem edgeCurve_end (a : Fin n) :
    edgeCurve n a (3 / 2) = (!₂[0, edgeSize n a], edgeSize n a) := by
  rw [edgeCurve, edgeHeight_end]
  refine Prod.ext ?_ rfl
  ext l
  fin_cases l
  · exact uMap_fst_zero_of_eq (h := (0 : ℝ)) (.inr rfl)
  · show edgeSize n a * uY (3 / 2) = edgeSize n a
    rw [uY_of_ge (by norm_num), mul_one]

/-- Next to the vertex both families of curves are graphs in the sub-box. -/
theorem curves_near (a : Fin n) {t : ℝ} (ht : t < -1) :
    vertexCurve n (-11 / 8) a t = turnBox.toModel (vertexPoint n a (8 * (t + 3 / 2))) ∧
    edgeCurve n a t = turnBox.toModel (wallStrandPoint (strandPos n a) (strandPos n a)
      (strandPos n a) (8 * (t + 3 / 2))) := by
  have hx : ∀ w : ℝ, uX 0 w t = 1 / 8 * (8 * (t + 3 / 2)) := fun w => by
    rw [uX_of_abs_ge (by rw [abs_of_neg (by linarith)]; linarith), turnX_eq_of_le ht.le]
    ring
  constructor <;> refine Prod.ext ?_ ?_
  · ext l
    fin_cases l
    · exact hx _
    · show fanSize n (-11 / 8) a t * uY t =
        -1 + 1 / 8 * (strandPos n a * fan (8 * (t + 3 / 2) - 1))
      rw [uY_of_le ht.le, fanSize, show 8 * (t - -11 / 8) = 8 * (t + 3 / 2) - 1 by ring]
      ring
  · show fanHeight n (-11 / 8) a t = -1 + 1 / 8 * 0
    rw [fanHeight, endProfile_of_le (by linarith)]
    ring
  · ext l
    fin_cases l
    · exact hx _
    · show edgeSize n a * uY t = -1 + 1 / 8 *
        (strandPos n a + (strandPos n a - strandPos n a) * smoothTransition _)
      rw [uY_of_le ht.le, edgeSize]
      ring
  · show edgeHeight (edgeSize n a) t =
      -1 + 1 / 8 * (strandPos n a * smoothTransition (5 / 2 - 8 * (t + 3 / 2)))
    rw [edgeHeight, endProfile_of_le (by linarith), edgeSize]
    ring

/-- A curve that runs in the sub-box has the scaled derivative. -/
theorem deriv_turnBox {F Q : ℝ → ModelVec} (hQ : ContDiff ℝ ∞ Q)
    (hF : ∀ t, t < -1 → F t = turnBox.toModel (Q (8 * (t + 3 / 2)))) {t : ℝ} (ht : t < -1) :
    deriv F t = (8 : ℝ) • turnBox.linear (deriv Q (8 * (t + 3 / 2))) := by
  have he : F =ᶠ[𝓝 t] fun t => turnBox.toModel (Q (8 * (t + 3 / 2))) := by
    filter_upwards [Iio_mem_nhds ht] with x hx using hF x hx
  rw [he.deriv_eq]
  exact ((turnBox.hasDerivAt_toModel (hQ.differentiable (by simp) _).hasDerivAt).scomp t
    ((((hasDerivAt_id t).add_const (3 / 2 : ℝ)).const_mul 8).congr_deriv (mul_one 8))).deriv

/-- Curves along the turns meet the sub-box only next to the vertex. -/
theorem near_of_mem_turnBox {w t h : ℝ} (hw : w ∈ Icc (7 / 8 : ℝ) (9 / 8))
    (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2))
    (hK : modelPoint (uMap 0 w t h) ∈ turnBox.map '' standardHalfBall) :
    t < -1 ∧ 8 * (t + 3 / 2) ≤ 3 := by
  have hw0 : 0 < w := by linarith [hw.1]
  obtain ⟨q, hq, he⟩ := (turnBox.modelPoint_mem_iff
    (uX_nonneg ⟨le_rfl, zero_le_one⟩ hw0 ht)).1 hK
  have ex : 1 / 8 * q.1 0 = uX 0 w t := congrArg (fun z => z.1 0) he
  have ey : -1 + 1 / 8 * q.1 1 = w * uY t := congrArg (fun z => z.1 1) he
  obtain ⟨q0, q0'⟩ := abs_le.1 (hq.2.1 0)
  obtain ⟨q1, q1'⟩ := abs_le.1 (hq.2.1 1)
  have h1 : t < -1 := by
    by_contra hc
    rcases le_total t 1 with h1 | h1
    · have h2 := half_le_turnX (abs_le.2 ⟨not_lt.1 hc, h1⟩)
      have h3 : 0 ≤ w * (1 - uY t ^ 2) := mul_nonneg hw0.le (one_sub_sq_nonneg t)
      rw [uX] at ex
      linarith
    · rw [uY_of_ge h1] at ey
      linarith [hw.1]
  refine ⟨h1, ?_⟩
  rw [uX_of_abs_ge (by rw [abs_of_neg (by linarith)]; linarith), turnX_eq_of_le h1.le] at ex
  linarith

/-- The straight wall strand stays in the box. -/
theorem wallStrand_mem_box (a : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    wallStrandPoint (strandPos n a) (strandPos n a) (strandPos n a) t ∈ box :=
  SubBox.wallStrandPoint_mem_box ((abs_strandPos_lt_one a).le.trans (by norm_num))
    ((abs_strandPos_lt_one a).le.trans (by norm_num))
    ((abs_strandPos_lt_one a).le.trans (by norm_num)) ht

/-- The edges of the vertex show the vertex picture in the sub-box. -/
theorem vertexCurve_inter (n : ℕ) (b : Bool) :
    (⋃ a, ⋃ t ∈ Icc (-11 / 8 : ℝ) (3 / 2), upPairs (vertexCurve n (-11 / 8) a t)
        (bandSign b • deriv (vertexCurve n (-11 / 8) a) t)) ∩
        pairsOver (turnBox.map '' standardHalfBall) =
      tangentPairMap turnBox.map '' (vertexNearWall n (!b) ∩ pairsOver standardHalfBall) := by
  have hbs : (bif !b then (1 : ℝ) else -1) = bandSign b := by cases b <;> rfl
  rw [turnBox.image_vertexNearWall]
  refine inter_pairsOver_eq (fun i t ht => turnBox.modelPoint_toModel_mem
    (vertexPoint_mem_box i ht)) (fun i t ht hK => ?_) (fun i r hr => ?_)
  · obtain ⟨h1, h2⟩ := near_of_mem_turnBox (fanSize_mem ht.1 i) ⟨by linarith [ht.1], ht.2⟩ hK
    refine ⟨8 * (t + 3 / 2), ⟨by linarith [ht.1], h2⟩, (curves_near i h1).1, 8, by norm_num, ?_⟩
    rw [hbs, deriv_turnBox (contDiff_vertexPoint n i) (fun x hx => (curves_near i hx).1) h1,
      smul_comm]
  · have h1 : r / 8 - 3 / 2 < -1 := by linarith [hr.2]
    have e : 8 * (r / 8 - 3 / 2 + 3 / 2) = r := by ring
    refine ⟨r / 8 - 3 / 2, ⟨by linarith [hr.1], by linarith⟩,
      (curves_near i h1).1.trans (by rw [e]), 8, by norm_num, ?_⟩
    rw [hbs, deriv_turnBox (contDiff_vertexPoint n i) (fun x hx => (curves_near i hx).1) h1, e,
      smul_comm]

/-- The arcs show the picture of strands ending on the wall in the sub-box. -/
theorem edgeCurve_inter (n : ℕ) (b : Bool) :
    (⋃ a, ⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), upPairs (edgeCurve n a t)
        (bandSign b • deriv (edgeCurve n a) t)) ∩
        pairsOver (turnBox.map '' standardHalfBall) =
      tangentPairMap turnBox.map '' (wallStrands n (!b) ∩ pairsOver standardHalfBall) := by
  have hbs : (bif !b then (1 : ℝ) else -1) = bandSign b := by cases b <;> rfl
  rw [turnBox.image_wallStrands]
  refine inter_pairsOver_eq (fun i t ht => turnBox.modelPoint_toModel_mem (wallStrand_mem_box i ht))
    (fun i t ht hK => ?_) (fun i r hr => ?_)
  · obtain ⟨h1, h2⟩ := near_of_mem_turnBox (Ioo_subset_Icc_self (edgeSize_mem i)) ht hK
    refine ⟨8 * (t + 3 / 2), ⟨by linarith [ht.1], h2⟩, (curves_near i h1).2, 8, by norm_num, ?_⟩
    rw [hbs, deriv_turnBox (contDiff_wallStrandPoint _ _ _) (fun x hx => (curves_near i hx).2) h1,
      smul_comm]
  · have h1 : r / 8 - 3 / 2 < -1 := by linarith [hr.2]
    have e : 8 * (r / 8 - 3 / 2 + 3 / 2) = r := by ring
    refine ⟨r / 8 - 3 / 2, ⟨by linarith [hr.1], by linarith⟩,
      (curves_near i h1).2.trans (by rw [e]), 8, by norm_num, ?_⟩
    rw [hbs, deriv_turnBox (contDiff_wallStrandPoint _ _ _) (fun x hx => (curves_near i hx).2) h1,
      e,
      smul_comm]

/-- Outside the sub-box the two families agree. -/
theorem curves_sdiff (n : ℕ) (b : Bool) :
    (⋃ a, ⋃ t ∈ Icc (-11 / 8 : ℝ) (3 / 2), upPairs (vertexCurve n (-11 / 8) a t)
        (bandSign b • deriv (vertexCurve n (-11 / 8) a) t)) \
        pairsOver (turnBox.map '' standardHalfBall) =
      (⋃ a, ⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), upPairs (edgeCurve n a t)
        (bandSign b • deriv (edgeCurve n a) t)) \
        pairsOver (turnBox.map '' standardHalfBall) := by
  have heq : ∀ (a : Fin n) t, -9 / 8 < t → vertexCurve n (-11 / 8) a t = edgeCurve n a t ∧
      deriv (vertexCurve n (-11 / 8) a) t = deriv (edgeCurve n a) t := by
    intro a t ht
    have he : vertexCurve n (-11 / 8) a =ᶠ[𝓝 t] edgeCurve n a := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      rw [mem_Ioi] at hx
      simp only [vertexCurve, edgeCurve, fanHeight, edgeHeight, fanSize_eq
        (show -11 / 8 + 1 / 8 ≤ x by linarith), smoothTransition.zero_of_nonpos
        (show 5 / 2 - 8 * (x + 3 / 2) ≤ 0 by linarith), mul_zero, add_zero]
    exact ⟨he.self_of_nhds, he.deriv_eq⟩
  refine sdiff_pairsOver_congr (fun a t ht hK => ?_) (fun a t ht hK => ?_)
  · have h : -9 / 8 < t := by
      by_contra hc
      rw [not_lt] at hc
      exact hK ((curves_near a (show t < -1 by linarith)).1 ▸ turnBox.modelPoint_toModel_mem
        (vertexPoint_mem_box a ⟨by linarith [ht.1], by linarith⟩))
    exact ⟨⟨by linarith, ht.2⟩, (heq a t h).1, by rw [(heq a t h).2]⟩
  · have h : -9 / 8 < t := by
      by_contra hc
      rw [not_lt] at hc
      exact hK ((curves_near a (show t < -1 by linarith)).2 ▸ turnBox.modelPoint_toModel_mem
        (wallStrand_mem_box a ⟨by linarith [ht.1], by linarith⟩))
    exact ⟨⟨by linarith, ht.2⟩, (heq a t h).1.symm, by rw [(heq a t h).2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin 0 → Fin nE × Bool} {δ : Fin 0 → ℝ} {line : Fin 0 → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- The nested arcs left by the vertex relation have the value of nested trivial arcs. -/
theorem IsBase.mk_plug_edgeArcs (hB : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) (b : Bool) (sA sB : Fin n → Fin n) {T₀ : Data n 0 0}
    (hT : IsTangle (fun i => (loc i).2) line
      (bandTangle b (fun a => uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a))) sA sB))
    (h₀ : IsTangle (fun i => (loc i).2) line T₀) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      (∏ a, capWeight v (sA a) (sB a)) • StatedSLnSkein.mk o R v (hB.plug s h₀) := by
  let P : ℕ → ℝ := fun a => (1 / 8) ^ a
  let G : ℝ → Fin n → ℝ → ModelVec := fun r a => uArc r ((1 - r) * edgeSize n a + r * P a) fun t =>
    (1 - r) * edgeHeight (edgeSize n a) t + r * (P a * turnH (-1) 1 t)
  have hG : ∀ r ∈ Icc (0 : ℝ) 1,
      IsTangle (fun i => (loc i).2) line (bandTangle b (G r) sA sB) := by
    intro r hr
    have hP : ∀ a : ℕ, P a ∈ Ioc (0 : ℝ) 1 := fun a =>
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hw : ∀ a : Fin n, (1 - r) * edgeSize n a + r * P a ∈ Ioc (0 : ℝ) (5 / 4) := fun a => by
      refine ⟨?_, ?_⟩
      · rcases hr.2.lt_or_eq with h | rfl
        · nlinarith [(edgeSize_mem a).1, hr.1, (hP a).1]
        · simpa using (hP a).1
      · nlinarith [(edgeSize_mem a).2, hr.1, hr.2, (hP a).2]
    have hinj : Function.Injective fun a : Fin n => (1 - r) * edgeSize n a + r * P a := by
      refine StrictAnti.injective fun a b hab => ?_
      have h1 := edgeSize_lt hab
      have h2 : P b < P a := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
      rcases hr.2.lt_or_eq with h | rfl
      · nlinarith [hr.1]
      · simpa using h2
    refine (isArcs_uMap hr hw hinj (fun a => (contDiff_const.mul (contDiff_edgeHeight _)).add
      (contDiff_const.mul (contDiff_const.mul (contDiff_turnH _ _)))) (fun a t _ => ?_) ?_).isTangle
    · refine abs_interp_le (abs_edgeHeight_le (Ioo_subset_Icc_self (edgeSize_mem a)) t) ?_ hr
      rw [abs_mul, abs_of_pos (hP a).1]
      exact (mul_le_mul (hP a).2 (abs_turnH_le (c := 1) (by norm_num) (by norm_num))
        (abs_nonneg _) zero_le_one).trans (by norm_num)
    · simp only [edgeHeight_start, edgeHeight_end, turnH_ends, mul_neg, mul_one, ← neg_add]
      exact (neg_injective.comp hinj).sumElim hinj fun a b =>
        ((neg_lt_zero.2 (hw a).1).trans (hw b).1).ne
  have hGs : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 a p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    intro a
    refine ContDiff.contDiffOn ?_
    have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => uTime (-3 / 2) p.2 :=
      (contDiff_uTime _).comp contDiff_snd
    exact contDiff_uMap contDiff_fst
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add (contDiff_fst.mul contDiff_const))
      hT (((contDiff_const.sub contDiff_fst).mul ((contDiff_edgeHeight _).comp hT)).add
        (contDiff_fst.mul (contDiff_const.mul ((contDiff_turnH _ _).comp hT))))
  rw [hB.mk_plug_band_congr s hG hGs (g₁ := fun a : Fin n => nestArc a) (by simp [G])
    (by simp [G, P, nestArc]) hT (isArcs_nest n).isTangle,
    hB.mk_plug_nest s b sA sB (isArcs_nest n).isTangle h₀]

/-- **A vertex whose edges turn back at the wall.** -/
theorem IsBase.mk_plug_vertexCurve (hB : IsBase o ψ f n c e loc δ line) (hn : 0 < n)
    (s : Fin nE → Bool → Fin n) (b : Bool) (sA sB : Fin n → Fin n) {T₀ : Data n 0 0}
    (hT : IsTangle (fun i => (loc i).2) line
      (bandTangle b (fun a u => vertexCurve n (-11 / 8) a (uTime (-11 / 8) u)) sA sB))
    (h₀ : IsTangle (fun i => (loc i).2) line T₀) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      (∑ σ : Equiv.Perm (Fin n), vertexWeight v σ * ∏ a, capWeight v (σ (Fin.rev a)) (sB a)) •
        StatedSLnSkein.mk o R v (hB.plug s h₀) := by
  have : NeZero n := ⟨hn.ne'⟩
  set sd : Fin 0 → Bool := fun i => (loc i).2
  set K := turnBox.map '' standardHalfBall
  have hfan := isFan_vertexCurve (n := n) (t₀ := -11 / 8) ⟨le_rfl, by norm_num⟩
  have harcs : IsArcs (fun a => uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)))
      (fun a => deriv (uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)))) := by
    have hinj : Function.Injective (edgeSize n) :=
      StrictAnti.injective fun _ _ h => edgeSize_lt h
    refine isArcs_uMap ⟨le_rfl, zero_le_one⟩
      (fun a => ⟨by linarith [(edgeSize_mem a).1], by linarith [(edgeSize_mem a).2]⟩) hinj
      (fun a => contDiff_edgeHeight _)
      (fun a t _ => abs_edgeHeight_le (Ioo_subset_Icc_self (edgeSize_mem a)) t) ?_
    simp only [edgeHeight_start, edgeHeight_end]
    exact (neg_injective.comp hinj).sumElim hinj fun a c => by
      show -edgeSize n a ≠ edgeSize n c
      linarith [(edgeSize_mem a).1, (edgeSize_mem c).1]
  let T : Option (Equiv.Perm (Fin n)) → Data n 0 n := fun w => w.elim
    (bandTangle b (fun a u => vertexCurve n (-11 / 8) a (uTime (-11 / 8) u)) sA sB) fun σ =>
    bandTangle b (fun a => uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)))
      (fun a => σ (Fin.rev a)) sB
  have hTw : ∀ w, IsTangle sd line (T w) := fun w => by
    cases w
    exacts [hT, harcs.isTangle]
  have hfE : frames (T none) = ⋃ a, ⋃ t ∈ Icc (-11 / 8 : ℝ) (3 / 2),
      upPairs (vertexCurve n (-11 / 8) a t)
        (bandSign b • deriv (vertexCurve n (-11 / 8) a) t) :=
    frames_band_uTime (γ := vertexCurve n (-11 / 8)) (t₀ := -11 / 8) (sA := sA) (sB := sB)
      (by norm_num) (fun a => contDiff_vertexCurve contDiff_const contDiff_id a)
      fun a t ht => uX_nonneg ⟨le_rfl, zero_le_one⟩
      (by linarith [(fanSize_mem ht.1 a).1]) ⟨by linarith [ht.1], ht.2⟩
  have hfA : ∀ σ, frames (T (some σ)) = ⋃ a, ⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2),
      upPairs (edgeCurve n a t) (bandSign b • deriv (edgeCurve n a) t) := fun σ =>
    frames_band_uTime (γ := edgeCurve n) (t₀ := -3 / 2) (sA := fun a => σ (Fin.rev a)) (sB := sB)
      (by norm_num) contDiff_edgeCurve fun a t ht =>
      uX_nonneg ⟨le_rfl, zero_le_one⟩ (by linarith [(edgeSize_mem a).1]) ht
  have hA : ∀ w, frames (T w) ∩ pairsOver K = tangentPairMap turnBox.map ''
      (w.elim (vertexNearWall n !b) (fun _ => wallStrands n !b) ∩ pairsOver standardHalfBall) := by
    rintro (_ | σ)
    · rw [hfE]
      exact vertexCurve_inter n b
    · rw [hfA]
      exact edgeCurve_inter n b
  have hout : ∀ σ, frames (T none) \ pairsOver K = frames (T (some σ)) \ pairsOver K := fun σ => by
    rw [hfE, hfA]
    exact curves_sdiff n b
  have e1 : uTime (-11 / 8) 1 = 3 / 2 := by norm_num [uTime]
  have e0 : uTime (-3 / 2) 0 = -3 / 2 ∧ uTime (-3 / 2) 1 = 3 / 2 := by norm_num [uTime]
  have hlo : ∀ a : Fin n, modelPoint (uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)) 0) =
      turnBox.map (wallPoint (strandPos n a)) := fun a => by
    rw [uArc, e0.1]
    exact edgeCurve_start a
  have hhi : ∀ a : Fin n, uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)) 1 =
      vertexCurve n (-11 / 8) a (3 / 2) := fun a => by
    rw [uArc, e0.2, vertexCurve_end (by norm_num)]
    exact edgeCurve_end a
  have hsK : ∀ a : Fin n, turnBox.map (wallPoint (strandPos n a)) ∈ K := fun a =>
    mem_image_of_mem _ (wallPoint_strandPos_mem a)
  have hhiK : ∀ a : Fin n, modelPoint (vertexCurve n (-11 / 8) a (3 / 2)) ∉ K := fun a hK => by
    have h := (near_of_mem_turnBox (h := fanHeight n (-11 / 8) a (3 / 2))
      (fanSize_mem (by norm_num) a)
      ⟨by norm_num, le_rfl⟩ hK).1
    norm_num at h
  have hv : modelPoint (vertexPoint n 0 1) = (halfPoint 1 0, (0 : ℝ)) := by
    show ((𝓡∂ 2).symm !₂[(1 : ℝ), strandPos n 0 * fan (1 - 1)], (0 : ℝ)) = _
    rw [sub_self, fan_zero, mul_zero]
    rfl
  have hV0 : vertices sd (T none) = {turnBox.map (halfPoint 1 0, 0)} := by
    show vertices sd (bandTangle b (fun a u => vertexCurve n (-11 / 8) a (uTime (-11 / 8) u))
      sA sB) = _
    rw [hfan.vertices_band, singleton_eq_singleton_iff]
    have e : vertexCurve n (-11 / 8) 0 (uTime (-11 / 8) 0) =
        turnBox.toModel (vertexPoint n 0 1) := by
      rw [show uTime (-11 / 8) 0 = -11 / 8 by simp [uTime],
        (curves_near 0 (show (-11 / 8 : ℝ) < -1 by norm_num)).1]
      norm_num
    simp only [e]
    rw [← hv, turnBox.map_modelPoint (vertexPoint_mem_box 0 ⟨le_rfl, by norm_num⟩).1]
  have hvK : ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall := by
    obtain ⟨h0, h1, h2⟩ := vertexPoint_mem_box (0 : Fin n) (t := 1) ⟨le_rfl, by norm_num⟩
    rw [← hv]
    refine ⟨fun l => ?_, abs_le.1 h2⟩
    rw [show (modelPoint (vertexPoint n 0 1)).1.1 = (vertexPoint n 0 1).1 from
      congrArg Prod.fst (coe_modelPoint h0)]
    exact h1 l
  have hS0 : ∀ l, states sd (T none) l =
      {p | ∃ a, sB a = l ∧ p = modelPoint (vertexCurve n (-11 / 8) a (3 / 2))} := fun l => by
    show states sd (bandTangle b (fun a u => vertexCurve n (-11 / 8) a (uTime (-11 / 8) u))
      sA sB) l = _
    rw [hfan.states_band]
    simp only [e1]
  have hS1 : ∀ σ l, states sd (T (some σ)) l = {p | ∃ a : Fin n, (σ (Fin.rev a) = l ∧
      p = turnBox.map (wallPoint (strandPos n a))) ∨
      (sB a = l ∧ p = modelPoint (vertexCurve n (-11 / 8) a (3 / 2)))} := fun σ l => by
    show states sd (bandTangle b (fun a => uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)))
      (fun a => σ (Fin.rev a)) sB) l = _
    rw [harcs.states_band]
    simp only [hlo, hhi]
  have hmove := hB.isWallMove_plug s hTw turnBox
    (A := fun w => w.elim (vertexNearWall n !b) fun _ => wallStrands n !b)
    (V := fun w => w.elim {(halfPoint 1 0, 0)} fun _ => ∅)
    (P := fun w => w.elim (fun _ => ∅) fun σ => wallStates fun k => σ (Fin.rev k))
    hA ?_ ?_ ?_ ?_ ?_ ?_
  · have hrel := StatedSLnSkein.mk_vertexNearWall (o := o) (R := R) (v := v) (b := !b)
      (W₀ := hB.plug s (hTw none)) (W := fun σ => hB.plug s (hTw (some σ)))
      (by convert hmove using 1; funext w; cases w <;> rfl)
    refine hrel.trans ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    show vertexWeight v σ • _ = _
    exact (congrArg (vertexWeight v σ • ·)
      (hB.mk_plug_edgeArcs s b (fun a => σ (Fin.rev a)) sB (hTw (some σ)) h₀)).trans
        (mul_smul _ _ _).symm
  · rintro (_ | σ)
    · rw [hV0, Option.elim_none, inter_eq_left.2 (singleton_subset_iff.2 (mem_image_of_mem _ hvK)),
        inter_eq_left.2 (singleton_subset_iff.2 hvK), image_singleton]
    · show vertices sd (bandTangle b (fun a => uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)))
        (fun a => σ (Fin.rev a)) sB) ∩ _ = _
      rw [harcs.vertices_band]
      simp
  · rintro (_ | σ) l
    · rw [hS0, Option.elim_none, empty_inter, image_empty, eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨a, -, rfl⟩, hK⟩
      exact hhiK a hK
    · rw [hS1, Option.elim_some]
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨a, ⟨h, rfl⟩ | ⟨-, rfl⟩⟩, hK⟩
        exacts [⟨_, ⟨⟨a, h, rfl⟩, (wallPoint_strandPos_mem a)⟩, rfl⟩, absurd hK (hhiK a)]
      · rintro _ ⟨_, ⟨⟨a, h, rfl⟩, -⟩, rfl⟩
        exact ⟨⟨a, .inl ⟨h, rfl⟩⟩, hsK a⟩
  · rintro (_ | σ) (_ | τ)
    exacts [rfl, hout τ, (hout σ).symm, (hout σ).symm.trans (hout τ)]
  · have h : ∀ w, vertices sd (T w) \ K = ∅ := by
      rintro (_ | σ)
      · rw [hV0, sdiff_eq_empty]
        exact singleton_subset_iff.2 (mem_image_of_mem _ hvK)
      · show vertices sd (bandTangle b (fun a => uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)))
          (fun a => σ (Fin.rev a)) sB) \ K = ∅
        rw [harcs.vertices_band, empty_sdiff]
    exact fun w w' => (h w).trans (h w').symm
  · have h : ∀ w l, states sd (T w) l \ K =
        {p | ∃ a, sB a = l ∧ p = modelPoint (vertexCurve n (-11 / 8) a (3 / 2))} := by
      rintro (_ | σ) l
      · rw [hS0]
        refine sdiff_eq_left.2 (Set.disjoint_left.2 ?_)
        rintro _ ⟨a, -, rfl⟩
        exact hhiK a
      · rw [hS1]
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨⟨a, ⟨-, rfl⟩ | ⟨h, rfl⟩⟩, hK⟩
          exacts [absurd (hsK a) hK, ⟨a, h, rfl⟩]
        · rintro _ ⟨a, h, rfl⟩
          exact ⟨⟨a, .inr ⟨h, rfl⟩⟩, hhiK a⟩
    exact fun w w' l => (h w l).trans (h w' l).symm
  · rintro w ⟨i | a, x⟩ - h0
    · exact i.elim0
    cases w with
    | none =>
      obtain rfl := hfan.eq_of_wall (sA := sA) (sB := sB) h0
      right
      show ((bandTangle b (fun a u => vertexCurve n (-11 / 8) a (uTime (-11 / 8) u))
        sA sB).endPos (.inr a, !b)).2 ∉ _
      rw [endPos_band, Bool.not_beq_self, cond_false, e1, vertexCurve_end (by norm_num)]
      simp only [SubBox.toHeight, turnBox, mem_Icc, not_and, not_le]
      intro
      linarith [(edgeSize_mem a).1]
    | some σ =>
      show modelPoint ((bandTangle b (fun a => uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)))
          (fun a => σ (Fin.rev a)) sB).endPos (.inr a, x)) ∈ _ ∨
        ((bandTangle b (fun a => uArc 0 (edgeSize n a) (edgeHeight (edgeSize n a)))
          (fun a => σ (Fin.rev a)) sB).endPos (.inr a, x)).2 ∉ _
      rw [endPos_band]
      cases x == b
      · right
        rw [cond_false, hhi, vertexCurve_end (by norm_num)]
        simp only [SubBox.toHeight, turnBox, mem_Icc, not_and, not_le]
        intro
        linarith [(edgeSize_mem a).1]
      · left
        rw [cond_true, hlo]
        exact hsK a

end WallTangle

end Skein
