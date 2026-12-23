/-
The bands of a flat event pushed apart are germs of bands.
-/
import Canon.Lemmas.Skein.Transparency.FlatBands

/-!
# Germs of the pushed apart bands of a flat event

For small parameters with `c + a ≠ b` the family `Skein.eventBands` of a flat event is a germ of
bands, depending smoothly on the parameters, and away from the event it is the family of the
time `c`.

## Main results

* `Skein.IsFlatEvent.contMDiff_eventBands`: smooth dependence on the parameters.
* `Skein.IsFlatEvent.eventBands_eq_of_isEventApart`: away from the event the bands are unchanged.
* `Skein.IsFlatEvent.isBandGerm_eventBands`: the germs.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

open StripSurgery (gap)
open KauffmanSphere (windowHill contDiff_windowHill)

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {B : ℝ → Fin n → ℝ × ℝ → M} {χ : E3 → M} {i₁ i₂ : Fin n} {s₁ s₂ δ r ρ : ℝ}

/-- The radius `ρ` is a box of the event: at times `|u| ≤ ρ` the points at distance `|t| ≤ ρ`
from the cores lie in the coordinate box of radius `ρ` only on the flat pieces. -/
structure IsEventBox (B : ℝ → Fin n → ℝ × ℝ → M) (χ : E3 → M) (i₁ i₂ : Fin n)
    (s₁ s₂ r ρ : ℝ) : Prop where
  /-- The box is not degenerate. -/
  pos : 0 < ρ
  /-- The box is well inside the flat pieces. -/
  le : ρ ≤ r / 4
  /-- The bands off the flat pieces miss the box. -/
  miss : ∀ i s, IsEventApart i₁ i₂ s₁ s₂ r i s → ∀ u t : ℝ, ∀ q : E3,
    |u| ≤ ρ → |t| ≤ ρ → (∀ k, |q k| ≤ ρ) → B u i (s, t) ≠ χ q

/-- A bound on the three coordinates of a point given by its coordinates. -/
theorem forall_abs_vec3_le {x y z ρ : ℝ} (hx : |x| ≤ ρ) (hy : |y| ≤ ρ) (hz : |z| ≤ ρ) :
    ∀ k, |(!₂[x, y, z] : E3) k| ≤ ρ := by
  intro k
  fin_cases k <;> simpa

/-- Two points of `E3` given by their coordinates are equal when the coordinates are. -/
theorem vec3_eq_vec3_iff {x y z x' y' z' : ℝ} :
    (!₂[x, y, z] : E3) = !₂[x', y', z'] ↔ x = x' ∧ y = y' ∧ z = z' := by
  refine ⟨fun h => ?_, fun ⟨hx, hy, hz⟩ => by rw [hx, hy, hz]⟩
  exact ⟨by simpa using congrArg (fun v : E3 => v 0) h,
    by simpa using congrArg (fun v : E3 => v 1) h, by simpa using congrArg (fun v : E3 => v 2) h⟩

/-- A map given by three smooth coordinate functions is smooth. -/
theorem contDiffAt_vec3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : F → ℝ}
    {p : F} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (hh : ContDiffAt ℝ ∞ h p) :
    ContDiffAt ℝ ∞ (fun q => (!₂[f q, g q, h q] : E3)) p := by
  rw [contDiffAt_euclidean]
  intro k
  fin_cases k <;> simpa

namespace IsFlatEvent

/-- The radius of a box is less than `1/6`. -/
theorem box_lt (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hbox : IsEventBox B χ i₁ i₂ s₁ s₂ r ρ) {ε : ℝ} (hε : ε ≤ ρ) : ε < 1 / 6 := by
  linarith [hbox.le, h.radius_lt]

variable {ε a c b : ℝ}

/-- The pushed moving band on the flat piece. -/
theorem eventBands_moving_eq (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) (hac : |c| + |a| ≤ r)
    {s t : ℝ} (hs : gap (s - s₂) ≤ r) (ht : |t| ≤ r) :
    eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i₂ (s, t) =
      χ !₂[eventOffset s₂ s, t, c + a * windowHill s₂ ε s] := by
  rw [eventBands_moving]
  exact h.moving_eq ((abs_add_mul_windowHill_le ..).trans hac) hs ht

/-- The pushed fixed band on the flat piece. -/
theorem eventBands_fixed_eq (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) {s t : ℝ}
    (hs : gap (s - s₁) < r) (ht : |t| ≤ 3 * r / 4) :
    eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i₁ (s, t) =
      χ !₂[t, eventOffset s₁ s, b * windowHill s₁ ε s] := by
  rw [eventBands_fixed _ _ _ _ _ _ _ _ _ h.ne]
  simp only
  rw [if_pos hs, eventSquash_of_abs_le h.radius_pos ht]

/-- Away from the event the pushed bands are the bands of the time `c`. -/
theorem eventBands_eq_of_isEventApart (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) (hε : 0 < ε) {i : Fin n}
    {s t : ℝ} (hap : IsEventApart i₁ i₂ s₁ s₂ ε i s) (ht : |t| ≤ 3 * r / 4) :
    eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i (s, t) = B c i (s, t) := by
  by_cases hi₂ : i = i₂
  · subst hi₂
    rw [eventBands_moving]
    simp only
    rw [windowHill_eq_zero_of_le hε (hap.2 rfl), mul_zero, add_zero]
  by_cases hi₁ : i = i₁
  · subst hi₁
    rw [eventBands_fixed _ _ _ _ _ _ _ _ _ h.ne, h.fixed_apply c]
    simp only
    rw [windowHill_eq_zero_of_le hε (hap.1 rfl), mul_zero, eventSquash_of_abs_le h.radius_pos ht]
    split_ifs with hs
    · exact (h.fixed_eq hs.le (by linarith [h.radius_pos])).symm
    · rfl
  rw [eventBands_of_ne B χ s₁ s₂ r ε a c b hi₁ hi₂, h.fixed c i hi₂]

/-- The pushed bands have period `1`. -/
theorem eventBands_periodic (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) (i : Fin n) (s t : ℝ) :
    eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i (s + 1, t) =
      eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i (s, t) := by
  by_cases hi₂ : i = i₂
  · subst hi₂
    simp only [eventBands_moving]
    rw [KauffmanSphere.windowHill_add_one, h.periodic]
  by_cases hi₁ : i = i₁
  · subst hi₁
    simp only [eventBands_fixed _ _ _ _ _ _ _ _ _ h.ne]
    rw [KauffmanSphere.windowHill_add_one, eventOffset_add_one, h.periodic,
      show s + 1 - s₁ = s - s₁ + 1 by ring, StripSurgery.gap_add_one]
  rw [eventBands_of_ne B χ s₁ s₂ r ε a c b hi₁ hi₂, h.periodic]

/-- **Smooth dependence.**  The pushed bands depend smoothly on a variable time on which the
parameters depend smoothly. -/
theorem contMDiff_eventBands [IsManifold I ∞ M] (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hbox : IsEventBox B χ i₁ i₂ s₁ s₂ r ρ) (hε : 0 < ε) (hερ : ε ≤ ρ) {fa fc fb : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ fa) (hc : ContDiff ℝ ∞ fc) (hb : ContDiff ℝ ∞ fb) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ =>
      eventBands B χ i₁ i₂ s₁ s₂ r ε (fa p.1) (fc p.1) (fb p.1) i p.2 := by
  have hw : ∀ t₀, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => windowHill t₀ ε p.2.1 := fun t₀ =>
    (contDiff_windowHill hε.ne' (by rw [abs_of_pos hε]; exact h.box_lt hbox hερ)).comp
      (contDiff_fst.comp contDiff_snd)
  by_cases hi₂ : i = i₂
  · subst hi₂
    simp only [eventBands_moving]
    exact (h.smooth _).comp (contMDiff_iff_contDiff.2
      (((hc.comp contDiff_fst).add ((ha.comp contDiff_fst).mul (hw s₂))).prodMk contDiff_snd))
  by_cases hi₁ : i = i₁
  · subst hi₁
    simp only [eventBands_fixed _ _ _ _ _ _ _ _ _ h.ne]
    intro p
    have hgc : Continuous fun q : ℝ × ℝ × ℝ => gap (q.2.1 - s₁) :=
      (continuous_gap_sub s₁).comp (continuous_fst.comp continuous_snd)
    by_cases hp : gap (p.2.1 - s₁) < r
    · have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, gap (q.2.1 - s₁) < r :=
        hgc.continuousAt.eventually (gt_mem_nhds hp)
      have hoff : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => eventOffset s₁ q.2.1) p :=
        (contDiffAt_eventOffset (hp.trans h.radius_lt)).comp p
          (contDiffAt_fst.comp p contDiffAt_snd)
      refine ((h.chart_smooth _).comp p ((contDiffAt_vec3
        ((contDiff_eventSquash r).contDiffAt.comp p (contDiffAt_snd.comp p contDiffAt_snd)) hoff
        ((hb.comp contDiff_fst).mul (hw s₁)).contDiffAt).contMDiffAt)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with q hq
      simp [if_pos hq]
    · have hεr : ε < r := by linarith [hbox.le, h.radius_pos]
      have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ε < gap (q.2.1 - s₁) :=
        hgc.continuousAt.eventually (lt_mem_nhds (hεr.trans_le (not_lt.1 hp)))
      have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ =>
          B 0 i (q.2.1, eventSquash r q.2.2) :=
        (h.smooth i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk
          ((contDiff_fst.comp contDiff_snd).prodMk
            ((contDiff_eventSquash r).comp (contDiff_snd.comp contDiff_snd)))))
      refine (hsm p).congr_of_eventuallyEq ?_
      filter_upwards [hev] with q hq
      rw [windowHill_eq_zero_of_le hε hq.le, mul_zero]
      split_ifs with hs
      · exact (h.fixed_eq hs.le (abs_eventSquash_le h.radius_pos _)).symm
      · rfl
  simp only [eventBands_of_ne B χ s₁ s₂ r ε _ _ _ hi₁ hi₂]
  exact (h.smooth i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_snd))

/-- The pushed bands are smooth. -/
theorem contMDiff_eventBands_slice [IsManifold I ∞ M] (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hbox : IsEventBox B χ i₁ i₂ s₁ s₂ r ρ) (hε : 0 < ε) (hερ : ε ≤ ρ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i) :=
  (h.contMDiff_eventBands hbox hε hερ (contDiff_const (c := a)) (contDiff_const (c := c))
    (contDiff_const (c := b)) i).comp
    (contMDiff_iff_contDiff.2 ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id))

/-- Immersion of the pushed moving band on the flat piece. -/
theorem injective_mfderiv_eventBands_moving (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hε : 0 < ε) (hε' : ε < 1 / 6) (hac : |c| + |a| ≤ r) {s t : ℝ} (hs : gap (s - s₂) < r)
    (ht : |t| < r) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i₂) (s, t)) := by
  have hoff : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), eventOffset s₂ q.1 = q.1 - s₂ - round (s - s₂) :=
    continuousAt_fst.eventually (eventually_eventOffset_eq (hs.trans h.radius_lt))
  have hg : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => (!₂[eventOffset s₂ q.1, q.2, c + a * windowHill s₂ ε q.1] : E3)) (s, t) :=
    (contDiffAt_vec3 ((contDiffAt_eventOffset (hs.trans h.radius_lt)).comp (s, t) contDiffAt_fst)
      contDiffAt_snd (contDiff_const.add (contDiff_const.mul
        ((contDiff_windowHill hε.ne' (by rwa [abs_of_pos hε])).comp contDiff_fst))).contDiffAt
      ).differentiableAt (by simp)
  refine h.injective_mfderiv_chart_comp hg (injective_fderiv_of_leftInverse_add hg
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))
    (-s₂ - round (s - s₂), 0) ?_) ?_
  · filter_upwards [hoff] with q hq
    ext <;> simp [hq]
    ring
  · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), gap (q.1 - s₂) < r ∧ |q.2| < r :=
      (((continuous_gap_sub s₂).comp continuous_fst).continuousAt.eventually (gt_mem_nhds hs)).and
        ((continuous_abs.comp continuous_snd).continuousAt.eventually (gt_mem_nhds ht))
    filter_upwards [h1] with q hq
    exact h.eventBands_moving_eq hac hq.1.le hq.2.le

/-- Immersion of the pushed fixed band on the flat piece. -/
theorem injective_mfderiv_eventBands_fixed (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hε : 0 < ε) (hε' : ε < 1 / 6) {s t : ℝ} (hs : gap (s - s₁) < r)
    (ht : |t| < 3 * r / 4) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i₁) (s, t)) := by
  have hoff : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), eventOffset s₁ q.1 = q.1 - s₁ - round (s - s₁) :=
    continuousAt_fst.eventually (eventually_eventOffset_eq (hs.trans h.radius_lt))
  have hg : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => (!₂[q.2, eventOffset s₁ q.1, b * windowHill s₁ ε q.1] : E3)) (s, t) :=
    (contDiffAt_vec3 contDiffAt_snd
      ((contDiffAt_eventOffset (hs.trans h.radius_lt)).comp (s, t) contDiffAt_fst)
      (contDiff_const.mul ((contDiff_windowHill hε.ne' (by rwa [abs_of_pos hε])).comp
        contDiff_fst)).contDiffAt).differentiableAt (by simp)
  refine h.injective_mfderiv_chart_comp hg (injective_fderiv_of_leftInverse_add hg
    ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (0 : Fin 3)))
    (-s₁ - round (s - s₁), 0) ?_) ?_
  · filter_upwards [hoff] with q hq
    ext <;> simp [hq]
    ring
  · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), gap (q.1 - s₁) < r ∧ |q.2| < 3 * r / 4 :=
      (((continuous_gap_sub s₁).comp continuous_fst).continuousAt.eventually (gt_mem_nhds hs)).and
        ((continuous_abs.comp continuous_snd).continuousAt.eventually (gt_mem_nhds ht))
    filter_upwards [h1] with q hq
    exact h.eventBands_fixed_eq hq.1 hq.2.le

/-- Strictly away from the event the pushed band agrees with the band of the time `c` near the
parameter. -/
theorem eventBands_eventuallyEq (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) (hε : 0 < ε) {i : Fin n}
    {s t : ℝ} (h₁ : i = i₁ → ε < gap (s - s₁)) (h₂ : i = i₂ → ε < gap (s - s₂))
    (ht : |t| < 3 * r / 4) :
    eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i =ᶠ[𝓝 (s, t)] B c i := by
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), IsEventApart i₁ i₂ s₁ s₂ ε i q.1 ∧ |q.2| < 3 * r / 4 := by
    refine (Filter.Eventually.and ?_ ?_).and
      ((continuous_abs.comp continuous_snd).continuousAt.eventually (gt_mem_nhds ht))
    · by_cases hi : i = i₁
      · filter_upwards [((continuous_gap_sub s₁).comp continuous_fst).continuousAt.eventually
          (lt_mem_nhds (b := gap (s - s₁)) (h₁ hi))] with q hq _ using hq.le
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hi
    · by_cases hi : i = i₂
      · filter_upwards [((continuous_gap_sub s₂).comp continuous_fst).continuousAt.eventually
          (lt_mem_nhds (b := gap (s - s₂)) (h₂ hi))] with q hq _ using hq.le
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hi
  filter_upwards [hev] with q hq
  exact h.eventBands_eq_of_isEventApart hε hq.1 hq.2.le

/-- The pushed moving and fixed bands are apart at the centres when `c + a ≠ b`: on the flat
pieces their cores do not meet. -/
theorem eventBands_core_ne (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) (hac : |c| + |a| ≤ r)
    (hne : c + a ≠ b) {s s' : ℝ} (hs : gap (s - s₂) ≤ r) (hs' : gap (s' - s₁) < r) :
    eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i₂ (s, 0) ≠
      eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i₁ (s', 0) := by
  have h3 : |(0 : ℝ)| ≤ 3 * r / 4 := by simp; linarith [h.radius_pos]
  rw [h.eventBands_moving_eq hac hs (by simpa using h.radius_pos.le),
    h.eventBands_fixed_eq hs' h3]
  intro heq
  obtain ⟨h0, h1, h2⟩ := vec3_eq_vec3_iff.1 (h.chart_injective heq)
  rw [windowHill_eq, windowHill_eq, h0, ← h1, zero_div, hill_zero, mul_one, mul_one] at h2
  exact hne h2

/-- The core of a pushed band near the event lies in the box. -/
theorem eventBands_mem_box (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hbox : IsEventBox B χ i₁ i₂ s₁ s₂ r ρ) (hac : |c| + |a| ≤ ρ) (hb : |b| ≤ ρ) {i : Fin n}
    {s : ℝ} (hi : ¬ IsEventApart i₁ i₂ s₁ s₂ ρ i s) :
    ∃ q : E3, (∀ k, |q k| ≤ ρ) ∧
      eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i (s, 0) = χ q := by
  have hρr : ρ < r := by linarith [hbox.le, h.radius_pos]
  have h0 : |(0 : ℝ)| ≤ ρ := by simpa using hbox.pos.le
  have h3 : |(0 : ℝ)| ≤ 3 * r / 4 := by simp; linarith [h.radius_pos]
  simp only [IsEventApart, not_and_or, Classical.not_imp, not_le] at hi
  rcases hi with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · refine ⟨_, forall_abs_vec3_le h0 ?_ ?_, h.eventBands_fixed_eq (hs.trans hρr) h3⟩
    · rw [abs_eventOffset]; exact hs.le
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_windowHill_le ..)).trans hb
  · refine ⟨_, forall_abs_vec3_le ?_ h0 ((abs_add_mul_windowHill_le ..).trans hac),
      h.eventBands_moving_eq (hac.trans hρr.le) (hs.trans hρr).le
        (by simpa using h.radius_pos.le)⟩
    rw [abs_eventOffset]; exact hs.le

/-- The core of a pushed band off the flat pieces is a core of the family at a small time. -/
theorem eventBands_apart_radius (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hbox : IsEventBox B χ i₁ i₂ s₁ s₂ r ρ) (hε : 0 < ε) (hερ : ε ≤ ρ) (hac : |c| + |a| ≤ ρ)
    {i : Fin n} {s : ℝ} (hi : IsEventApart i₁ i₂ s₁ s₂ r i s) :
    ∃ u, |u| ≤ ρ ∧ eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i (s, 0) = B u i (s, 0) := by
  have hεr : ε ≤ r := by linarith [hbox.le, h.radius_pos]
  refine ⟨c, le_trans (le_add_of_nonneg_right (abs_nonneg a)) hac,
    h.eventBands_eq_of_isEventApart hε ⟨fun e => hεr.trans (hi.1 e), fun e => hεr.trans (hi.2 e)⟩ ?_⟩
  simp; linarith [h.radius_pos]

/-- **The pushed bands are germs of bands.** -/
theorem isBandGerm_eventBands [IsManifold I ∞ M] (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hbox : IsEventBox B χ i₁ i₂ s₁ s₂ r ρ) (hε : 0 < ε) (hερ : ε ≤ ρ) (hac : |c| + |a| ≤ ρ)
    (hb : |b| ≤ ρ) (hne : c + a ≠ b) :
    IsBandGerm I (eventBands B χ i₁ i₂ s₁ s₂ r ε a c b) := by
  have hρr : ρ < r := by linarith [hbox.le, h.radius_pos]
  have hεr : ε < r := hερ.trans_lt hρr
  have hε' := h.box_lt hbox hερ
  have h3 : |(0 : ℝ)| < 3 * r / 4 := by simp; linarith [h.radius_pos]
  have hcδ : c ∈ Icc (-δ) δ := h.mem_Icc_of_le
    ((le_add_of_nonneg_right (abs_nonneg a)).trans (hac.trans hρr.le))
  refine ⟨fun i => h.contMDiff_eventBands_slice hbox hε hερ i, h.eventBands_periodic,
    fun i s => ?_, fun i j s s' heq => ?_, fun i s => ?_⟩
  · by_cases hi₁ : i = i₁ ∧ gap (s - s₁) < r
    · obtain ⟨rfl, hs⟩ := hi₁
      exact h.injective_mfderiv_eventBands_fixed hε hε' hs h3
    by_cases hi₂ : i = i₂ ∧ gap (s - s₂) < r
    · obtain ⟨rfl, hs⟩ := hi₂
      exact h.injective_mfderiv_eventBands_moving hε hε' (hac.trans hρr.le) hs
        (by simpa using h.radius_pos)
    simp only [not_and, not_lt] at hi₁ hi₂
    rw [(h.eventBands_eventuallyEq hε (fun e => hεr.trans_le (hi₁ e))
      (fun e => hεr.trans_le (hi₂ e)) h3).mfderiv_eq]
    exact h.immersed c hcδ i s
  · -- the cores
    have hmiss : ∀ {i j : Fin n} {s s' : ℝ}, ¬ IsEventApart i₁ i₂ s₁ s₂ ρ i s →
        eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i (s, 0) =
          eventBands B χ i₁ i₂ s₁ s₂ r ε a c b j (s', 0) →
        i = j ∧ ∃ k : ℤ, s' = s + k := by
      intro i j s s' hi heq
      obtain ⟨q, hq, hiq⟩ := h.eventBands_mem_box hbox hac hb (ε := ε) hi
      by_cases hj : IsEventApart i₁ i₂ s₁ s₂ r j s'
      · obtain ⟨u, hu, hju⟩ := h.eventBands_apart_radius hbox hε hερ hac (b := b) hj
        exact absurd (hju.symm.trans (heq.symm.trans hiq))
          (hbox.miss j s' hj u 0 q hu (by simpa using hbox.pos.le) hq)
      simp only [IsEventApart, not_and_or, Classical.not_imp, not_le] at hi hj
      have hac' : |c| + |a| ≤ r := hac.trans hρr.le
      rcases hi with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> rcases hj with ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩
      · rw [h.eventBands_fixed_eq (hs.trans hρr) h3.le, h.eventBands_fixed_eq hs' h3.le] at heq
        exact ⟨rfl, exists_int_of_eventOffset_eq (vec3_eq_vec3_iff.1 (h.chart_injective heq)).2.1⟩
      · exact absurd heq.symm (h.eventBands_core_ne hac' hne hs'.le (hs.trans hρr))
      · exact absurd heq (h.eventBands_core_ne hac' hne (hs.trans hρr).le hs')
      · rw [h.eventBands_moving_eq hac' (hs.trans hρr).le (by simpa using h.radius_pos.le),
          h.eventBands_moving_eq hac' hs'.le (by simpa using h.radius_pos.le)] at heq
        exact ⟨rfl, exists_int_of_eventOffset_eq (vec3_eq_vec3_iff.1 (h.chart_injective heq)).1⟩
    by_cases hi : IsEventApart i₁ i₂ s₁ s₂ ρ i s
    · by_cases hj : IsEventApart i₁ i₂ s₁ s₂ ρ j s'
      · rw [h.eventBands_eq_of_isEventApart hε ⟨fun e => hερ.trans (hi.1 e),
            fun e => hερ.trans (hi.2 e)⟩ h3.le,
          h.eventBands_eq_of_isEventApart hε ⟨fun e => hερ.trans (hj.1 e),
            fun e => hερ.trans (hj.2 e)⟩ h3.le] at heq
        have hgap : ∀ {t₀ x : ℝ}, ρ ≤ gap (x - t₀) → ¬ ∃ k : ℤ, x = t₀ + k := by
          rintro t₀ x hx ⟨k, rfl⟩
          rw [gap_sub_eq_zero] at hx
          exact absurd hx (not_le.2 hbox.pos)
        by_cases hij : i = j
        · subst hij
          exact ⟨rfl, h.embedded c hcδ i s s' heq⟩
        by_cases hi₂ : i = i₂
        · subst hi₂
          exact absurd (h.unique c hcδ j (Ne.symm hij) s s' heq).2.2.1 (hgap (hi.2 rfl))
        by_cases hj₂ : j = i₂
        · subst hj₂
          exact absurd (h.unique c hcδ i hij s' s heq.symm).2.2.1 (hgap (hj.2 rfl))
        · rw [h.fixed c i hi₂, h.fixed c j hj₂] at heq
          exact absurd heq (h.disjoint i j hi₂ hj₂ hij s s')
      · obtain ⟨rfl, k, hk⟩ := hmiss hj heq.symm
        exact ⟨rfl, -k, by push_cast; linarith⟩
    · exact hmiss hi heq
  · by_cases hi₁ : i = i₁ ∧ gap (s - s₁) < r
    · obtain ⟨rfl, hs⟩ := hi₁
      rw [h.eventBands_fixed_eq hs h3.le]
      exact h.isInteriorPoint_chart _
    by_cases hi₂ : i = i₂ ∧ gap (s - s₂) < r
    · obtain ⟨rfl, hs⟩ := hi₂
      rw [h.eventBands_moving_eq (hac.trans hρr.le) hs.le (by simpa using h.radius_pos.le)]
      exact h.isInteriorPoint_chart _
    simp only [not_and, not_lt] at hi₁ hi₂
    rw [h.eventBands_eq_of_isEventApart hε ⟨fun e => hεr.le.trans (hi₁ e),
      fun e => hεr.le.trans (hi₂ e)⟩ h3.le]
    exact h.interior c hcδ i s

end IsFlatEvent

end Skein
