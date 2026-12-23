/-
Changing periodic families of maps in two windows of the parameter.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.BandGerm
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Families changed in two windows

A family `b i (u, s)` of period `1` in `u` is changed in the two windows
`u = pos w + speed w θ` modulo `1`, `|θ| < a`, to given maps `G w (θ, s)`.  If the windows are
apart and the maps agree with the family near the ends of the windows, the result is smooth.

## Main definitions

* `SkeinsOnBranes.Hyperbolic.Windows`: two windows, with `Windows.coord` and `Windows.Mem`.
* `SkeinsOnBranes.Hyperbolic.Windows.glue`: the changed family.

## Main results

* `SkeinsOnBranes.Hyperbolic.Windows.glue_apply`: its values in a window.
* `SkeinsOnBranes.Hyperbolic.Windows.contMDiff_glue`: its smoothness.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Hyperbolic

/-- Two windows in the parameters of `n` periodic lines, of half-width `half` in their
coordinates. -/
structure Windows (n : ℕ) where
  /-- The line of a window. -/
  idx : Fin 2 → Fin n
  /-- The centre of a window. -/
  pos : Fin 2 → ℝ
  /-- The speed of the coordinate of a window. -/
  speed : Fin 2 → ℝ
  /-- The half-width of the windows. -/
  half : ℝ
  half_pos : 0 < half
  speed_pos : ∀ w, 0 < speed w
  /-- A window is shorter than a period. -/
  short : ∀ w, speed w * half < 1 / 2
  /-- The two windows are apart. -/
  apart : idx 0 = idx 1 → ∀ (θ θ' : ℝ) (m : ℤ), |θ| ≤ half → |θ'| ≤ half →
    pos 0 + speed 0 * θ ≠ pos 1 + speed 1 * θ' + m

namespace Windows

variable {n : ℕ} (Wn : Windows n)

/-- The coordinate of the parameter `u` in the window `w`. -/
def coord (w : Fin 2) (u : ℝ) : ℝ :=
  (u - Wn.pos w - round (u - Wn.pos w)) / Wn.speed w

/-- The parameter `u` of the line `i` is in the window `w`, cut down to half-width `a`. -/
def Mem (a : ℝ) (w : Fin 2) (i : Fin n) (u : ℝ) : Prop :=
  Wn.idx w = i ∧ |Wn.coord w u| < a

/-- The parameter of a coordinate has this coordinate. -/
theorem coord_apply (w : Fin 2) (m : ℤ) {θ : ℝ} (hθ : |θ| ≤ Wn.half) :
    Wn.coord w (Wn.pos w + Wn.speed w * θ + m) = θ := by
  have h : |Wn.speed w * θ + m - m| < 1 / 2 := by
    rw [add_sub_cancel_right, abs_mul, abs_of_pos (Wn.speed_pos w)]
    exact (mul_le_mul_of_nonneg_left hθ (Wn.speed_pos w).le).trans_lt (Wn.short w)
  rw [coord, add_assoc, add_sub_cancel_left, Skein.round_eq_of_abs_sub_lt h, add_sub_cancel_right,
    mul_div_cancel_left₀ θ (Wn.speed_pos w).ne']

/-- A parameter is the parameter of its coordinate, up to periods. -/
theorem exists_eq_coord (w : Fin 2) (u : ℝ) :
    ∃ m : ℤ, u = Wn.pos w + Wn.speed w * Wn.coord w u + m := by
  refine ⟨round (u - Wn.pos w), ?_⟩
  rw [coord, mul_div_cancel₀ _ (Wn.speed_pos w).ne']
  ring

/-- The coordinate has period `1`. -/
theorem coord_add_one (w : Fin 2) (u : ℝ) : Wn.coord w (u + 1) = Wn.coord w u := by
  rw [coord, coord, show u + 1 - Wn.pos w = u - Wn.pos w + 1 by ring, round_add_one]
  push_cast
  ring

/-- A parameter is in at most one window. -/
theorem eq_of_abs_coord_le {i : Fin n} {u : ℝ} {w w' : Fin 2} (hw : Wn.idx w = i)
    (hw' : Wn.idx w' = i) (h : |Wn.coord w u| ≤ Wn.half) (h' : |Wn.coord w' u| ≤ Wn.half) :
    w = w' := by
  by_contra hne
  obtain ⟨m, hm⟩ := Wn.exists_eq_coord w u
  obtain ⟨m', hm'⟩ := Wn.exists_eq_coord w' u
  fin_cases w <;> fin_cases w' <;> simp at hne hm hm' hw hw' h h'
  · exact Wn.apart (hw.trans hw'.symm) _ _ (m' - m) h h' (by push_cast; linarith)
  · exact Wn.apart (hw'.trans hw.symm) _ _ (m - m') h' h (by push_cast; linarith)

/-- The distance of the parameter from the window centres is continuous. -/
theorem continuous_abs_coord (w : Fin 2) : Continuous fun u => |Wn.coord w u| := by
  have h : (fun u => |Wn.coord w u|) =
      fun u => ‖((u - Wn.pos w : ℝ) : UnitAddCircle)‖ / Wn.speed w := by
    funext u
    rw [coord, abs_div, abs_of_pos (Wn.speed_pos w), UnitAddCircle.norm_eq]
  rw [h]
  exact (continuous_norm.comp
    ((AddCircle.continuous_mk' 1).comp (continuous_id.sub continuous_const))).div_const _

/-- Inside a window the coordinate is locally affine. -/
theorem coord_eventually_eq {w : Fin 2} {u : ℝ} (h : |Wn.coord w u| ≤ Wn.half) :
    ∃ m : ℤ, ∀ᶠ u' in 𝓝 u, Wn.coord w u' = (u' - Wn.pos w - m) / Wn.speed w := by
  refine ⟨round (u - Wn.pos w), ?_⟩
  have hlt : |u - Wn.pos w - round (u - Wn.pos w)| < 1 / 2 := by
    rw [coord, abs_div, abs_of_pos (Wn.speed_pos w), div_le_iff₀ (Wn.speed_pos w)] at h
    linarith [Wn.short w, mul_comm Wn.half (Wn.speed w)]
  have hc : Continuous fun u' : ℝ => |u' - Wn.pos w - (round (u - Wn.pos w) : ℤ)| := by fun_prop
  filter_upwards [(hc.continuousAt (x := u)).eventually_lt continuousAt_const hlt] with u' hu'
  rw [coord, Skein.round_eq_of_abs_sub_lt hu']

variable {M : Type*}

open Classical in
/-- The family `b` changed to `G w` in the windows. -/
def glue (b : Fin n → ℝ × ℝ → M) (G : Fin 2 → ℝ × ℝ → M) (i : Fin n) (p : ℝ × ℝ) : M :=
  if Wn.Mem Wn.half 0 i p.1 then G 0 (Wn.coord 0 p.1, p.2)
  else if Wn.Mem Wn.half 1 i p.1 then G 1 (Wn.coord 1 p.1, p.2) else b i p

variable {b : Fin n → ℝ × ℝ → M} {G : Fin 2 → ℝ × ℝ → M}

/-- The values in a window. -/
theorem glue_of_mem {w : Fin 2} {i : Fin n} {u : ℝ} (h : Wn.Mem Wn.half w i u) (s : ℝ) :
    Wn.glue b G i (u, s) = G w (Wn.coord w u, s) := by
  rcases Fin.exists_fin_two.1 ⟨w, rfl⟩ with rfl | rfl
  · simp only [glue]
    rw [if_pos h]
  · have h0 : ¬ Wn.Mem Wn.half 0 i u := fun h0 =>
      absurd (Wn.eq_of_abs_coord_le h0.1 h.1 h0.2.le h.2.le) (by simp)
    simp only [glue]
    rw [if_neg h0, if_pos h]

/-- The values outside the windows. -/
theorem glue_of_notMem {i : Fin n} {u : ℝ} (h : ∀ w, ¬ Wn.Mem Wn.half w i u) (s : ℝ) :
    Wn.glue b G i (u, s) = b i (u, s) := by
  simp only [glue]
  rw [if_neg (h 0), if_neg (h 1)]

/-- The values at a coordinate of a window. -/
theorem glue_apply (w : Fin 2) (m : ℤ) {θ : ℝ} (hθ : |θ| < Wn.half) (s : ℝ) :
    Wn.glue b G (Wn.idx w) (Wn.pos w + Wn.speed w * θ + m, s) = G w (θ, s) := by
  have hc := Wn.coord_apply w m hθ.le
  rw [Wn.glue_of_mem (w := w) ⟨rfl, by rw [hc]; exact hθ⟩, hc]

/-- The changed family has period `1`. -/
theorem glue_add_one (hb : ∀ i s t, b i (s + 1, t) = b i (s, t)) (i : Fin n) (s t : ℝ) :
    Wn.glue b G i (s + 1, t) = Wn.glue b G i (s, t) := by
  simp only [glue, Mem, coord_add_one, hb]
  congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

omit [TopologicalSpace M] in
/-- Near a parameter the changed family is one of the maps in a window, or the family where it
agrees with them. -/
theorem glue_eventually {a : ℝ} (ha : a < Wn.half)
    (hG : ∀ w θ s, a ≤ |θ| → |θ| ≤ Wn.half →
      G w (θ, s) = b (Wn.idx w) (Wn.pos w + Wn.speed w * θ, s))
    (hb : ∀ i s t, b i (s + 1, t) = b i (s, t)) (i : Fin n) (u : ℝ) :
    (∃ w, Wn.Mem Wn.half w i u ∧ ∀ᶠ u' in 𝓝 u, ∀ s,
      Wn.glue b G i (u', s) = G w (Wn.coord w u', s)) ∨
      ∀ᶠ u' in 𝓝 u, ∀ s, Wn.glue b G i (u', s) = b i (u', s) := by
  by_cases h : ∃ w, Wn.Mem Wn.half w i u
  · obtain ⟨w, hw⟩ := h
    refine Or.inl ⟨w, hw, ?_⟩
    filter_upwards [(Wn.continuous_abs_coord w).continuousAt.eventually_lt continuousAt_const
      hw.2] with u' hlt s
    rw [Wn.glue_of_mem ⟨hw.1, hlt⟩]
  · refine Or.inr ?_
    push Not at h
    have hout : ∀ᶠ u' in 𝓝 u, ∀ w, Wn.idx w = i → a < |Wn.coord w u'| := by
      refine eventually_all.2 fun w => ?_
      by_cases hw : Wn.idx w = i
      · have hle : Wn.half ≤ |Wn.coord w u| := not_lt.1 fun hlt => h w ⟨hw, hlt⟩
        exact (continuousAt_const.eventually_lt (Wn.continuous_abs_coord w).continuousAt
          (ha.trans_le hle)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hw
    filter_upwards [hout] with u' hu' s
    by_cases h' : ∃ w, Wn.Mem Wn.half w i u'
    · obtain ⟨w, hw⟩ := h'
      obtain ⟨m, hm⟩ := Wn.exists_eq_coord w u'
      rw [Wn.glue_of_mem hw, hG w _ s (hu' w hw.1).le hw.2.le, hw.1]
      conv_rhs => rw [hm]
      exact (Skein.apply_add_int_of_periodic (hb i) m _ s).symm
    · push Not at h'
      exact Wn.glue_of_notMem h' s

/-- **The changed family is smooth** if the maps agree with the family near the ends of the
windows. -/
theorem contMDiff_glue {a : ℝ} (ha : a < Wn.half)
    (hG : ∀ w θ s, a ≤ |θ| → |θ| ≤ Wn.half →
      G w (θ, s) = b (Wn.idx w) (Wn.pos w + Wn.speed w * θ, s))
    (hb : ∀ i s t, b i (s + 1, t) = b i (s, t)) (hbs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hGs : ∀ w p, |p.1| < Wn.half → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (G w) p) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Wn.glue b G i) := by
  rintro ⟨u, s⟩
  have htend : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (u, s)) (𝓝 u) := continuous_fst.tendsto _
  rcases Wn.glue_eventually ha hG hb i u with ⟨w, hw, hev⟩ | hev
  · have hA : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (Wn.coord w p.1, p.2)) (u, s) := by
      obtain ⟨m, hm⟩ := Wn.coord_eventually_eq hw.2.le
      refine ((((contDiff_fst.sub contDiff_const).sub contDiff_const).div_const _).prodMk
        contDiff_snd).contDiffAt.congr_of_eventuallyEq
          (f := fun p : ℝ × ℝ => ((p.1 - Wn.pos w - (m : ℝ)) / Wn.speed w, p.2)) ?_
      filter_upwards [htend.eventually hm] with p hp
      rw [hp]
    exact ((hGs w _ hw.2).comp (u, s) hA.contMDiffAt).congr_of_eventuallyEq
      ((htend.eventually hev).mono fun p hp => hp p.2)
  · exact ((hbs i) _).congr_of_eventuallyEq ((htend.eventually hev).mono fun p hp => hp p.2)

end Windows

end SkeinsOnBranes.Hyperbolic
