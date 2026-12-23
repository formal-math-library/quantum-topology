/-
Periodic extension of functions supported inside the unit cube.
-/
import Canon.Lemmas.Parabolic.Torus.Basic

/-!
# Periodic extension

A function with support inside the open unit cube has a periodic extension, which is smooth if
the function is, agrees with it on the cube and commutes with partial derivatives.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace Parabolic

variable {d : ℕ}

/-- The periodic extension of the restriction of a function to the half-open unit cube. -/
def periodize (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun z => g fun i => Int.fract (z i)

/-- The open unit cube. -/
def openCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi univ fun _ => Ioo 0 1

/-- The open cube is open. -/
theorem isOpen_openCube : IsOpen (openCube d) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- The open cube lies in the cube. -/
theorem openCube_subset_cube : openCube d ⊆ cube d :=
  fun _ hx => ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩

/-- The periodic extension is periodic. -/
theorem isPeriodic_periodize (g : (Fin d → ℝ) → ℝ) : IsPeriodic (periodize g) := by
  intro x i
  unfold periodize
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- Where the coordinates lie in `[0, 1)` the periodic extension is the function. -/
theorem periodize_of_forall_mem_Ico {g : (Fin d → ℝ) → ℝ} {z : Fin d → ℝ}
    (hz : ∀ i, z i ∈ Ico 0 1) : periodize g z = g z := by
  simp [periodize, fun i => Int.fract_eq_self.2 ⟨(hz i).1, (hz i).2⟩]

/-- On the open cube the periodic extension is the function. -/
theorem periodize_of_mem_openCube {g : (Fin d → ℝ) → ℝ} {z : Fin d → ℝ} (hz : z ∈ openCube d) :
    periodize g z = g z :=
  periodize_of_forall_mem_Ico fun i => Ioo_subset_Ico_self (hz i (mem_univ i))

/-- A function with support in the open cube vanishes near and outside the boundary. -/
theorem exists_margin {g : (Fin d → ℝ) → ℝ} (hg : tsupport g ⊆ openCube d) :
    ∃ δ > (0 : ℝ), ∀ z, (∃ i, z i < δ ∨ 1 - δ < z i) → g z = 0 := by
  have hK : IsCompact (tsupport g) :=
    isCompact_cube.of_isClosed_subset (isClosed_tsupport g) (hg.trans openCube_subset_cube)
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∀ z ∈ tsupport g, δ < z i ∧ z i < 1 - δ := by
    refine eventually_all.2 fun i => ?_
    have hc : ContinuousOn (fun z : Fin d → ℝ => min (z i) (1 - z i)) (tsupport g) :=
      ((continuous_apply i).min (continuous_const.sub (continuous_apply i))).continuousOn
    obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ z ∈ tsupport g, m ≤ min (z i) (1 - z i) :=
      hK.exists_forall_le' hc fun z hz =>
        lt_min (hg hz i (mem_univ i)).1 (sub_pos.2 (hg hz i (mem_univ i)).2)
    filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ z hz
    have := le_min_iff.1 (hmin z hz)
    exact ⟨by linarith [hδ.2], by linarith [hδ.2]⟩
  obtain ⟨δ, hδ, hpos⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨δ, hpos, fun z ⟨i, hi⟩ => image_eq_zero_of_notMem_tsupport fun hz => ?_⟩
  have := hδ i z hz
  rcases hi with hi | hi <;> linarith

/-- A function with support in the open cube agrees with its periodic extension on the cube. -/
theorem periodize_eq_on_cube {g : (Fin d → ℝ) → ℝ} (hg : tsupport g ⊆ openCube d)
    {z : Fin d → ℝ} (hz : z ∈ cube d) : periodize g z = g z := by
  obtain ⟨δ, hδ, h⟩ := exists_margin hg
  by_cases h1 : ∀ i, z i < 1
  · exact periodize_of_forall_mem_Ico fun i => ⟨hz.1 i, h1 i⟩
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    have hzi : z i = 1 := le_antisymm (hz.2 i) hi
    rw [h z ⟨i, Or.inr (by linarith)⟩]
    exact h _ ⟨i, Or.inl (by simp [hzi, hδ])⟩

/-- Within the margin of a point the periodic extension is a translate of the function. -/
theorem periodize_eq_translate {g : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (h : ∀ z, (∃ i, z i < δ ∨ 1 - δ < z i) → g z = 0) {z z₀ : Fin d → ℝ} (hz : dist z z₀ < δ) :
    periodize g z = g (z - fun i => (⌊z₀ i⌋ : ℝ)) := by
  by_cases hfl : ∀ i, ⌊z i⌋ = ⌊z₀ i⌋
  · unfold periodize
    congr 1
    funext i
    simp [Int.fract, hfl i]
  · push Not at hfl
    obtain ⟨i, hi⟩ := hfl
    have hd : |z i - z₀ i| < δ := by
      have h1 := dist_le_pi_dist z z₀ i
      rw [Real.dist_eq] at h1
      exact h1.trans_lt hz
    obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
    have f0 := Int.floor_le (z₀ i)
    have f0' := Int.lt_floor_add_one (z₀ i)
    have f1 := Int.floor_le (z i)
    have f1' := Int.lt_floor_add_one (z i)
    have hfr : Int.fract (z i) = z i - ⌊z i⌋ := rfl
    unfold periodize
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · have e : (⌊z i⌋ : ℝ) + 1 ≤ ⌊z₀ i⌋ := by exact_mod_cast hlt
      rw [h _ ⟨i, Or.inr (show 1 - δ < Int.fract (z i) by linarith)⟩,
        h _ ⟨i, Or.inl (show z i - (⌊z₀ i⌋ : ℝ) < δ by linarith)⟩]
    · have e : (⌊z₀ i⌋ : ℝ) + 1 ≤ ⌊z i⌋ := by exact_mod_cast hlt
      rw [h _ ⟨i, Or.inl (show Int.fract (z i) < δ by linarith)⟩,
        h _ ⟨i, Or.inr (show 1 - δ < z i - (⌊z₀ i⌋ : ℝ) by linarith)⟩]

/-- Near every point the periodic extension is a translate of the function. -/
theorem periodize_eventuallyEq {g : (Fin d → ℝ) → ℝ} (hg : tsupport g ⊆ openCube d)
    (z₀ : Fin d → ℝ) :
    periodize g =ᶠ[𝓝 z₀] fun z => g (z - fun i => (⌊z₀ i⌋ : ℝ)) := by
  obtain ⟨δ, hδ, h⟩ := exists_margin hg
  filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
  exact periodize_eq_translate h hz

/-- The periodic extension of a smooth function is smooth. -/
theorem contDiff_periodize {g : (Fin d → ℝ) → ℝ} (hg : tsupport g ⊆ openCube d)
    (hs : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (periodize g) :=
  contDiff_iff_contDiffAt.2 fun z₀ =>
    ((hs.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (periodize_eventuallyEq hg z₀)

/-- The support of a partial derivative lies in the support. -/
theorem tsupport_pd_subset (g : (Fin d → ℝ) → ℝ) (i : Fin d) :
    tsupport (pd i g) ⊆ tsupport g :=
  tsupport_fderiv_apply_subset ℝ (Pi.single i 1)

/-- The support of an iterated partial derivative lies in the support. -/
theorem tsupport_pdl_subset (g : (Fin d → ℝ) → ℝ) (l : List (Fin d)) :
    tsupport (pdl l g) ⊆ tsupport g := by
  induction l with
  | nil => exact subset_rfl
  | cons i l ih => exact (tsupport_pd_subset _ i).trans ih

/-- Periodic extension commutes with partial derivatives. -/
theorem pd_periodize {g : (Fin d → ℝ) → ℝ} (hg : tsupport g ⊆ openCube d) (i : Fin d) :
    pd i (periodize g) = periodize (pd i g) := by
  funext z₀
  rw [(periodize_eventuallyEq ((tsupport_pd_subset g i).trans hg) z₀).eq_of_nhds, pd,
    (periodize_eventuallyEq hg z₀).fderiv_eq, fderiv_comp_sub (𝕜 := ℝ) (f := g)]
  rfl

/-- Periodic extension commutes with iterated partial derivatives. -/
theorem pdl_periodize {g : (Fin d → ℝ) → ℝ} (hg : tsupport g ⊆ openCube d) (l : List (Fin d)) :
    pdl l (periodize g) = periodize (pdl l g) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih, pd_periodize ((tsupport_pdl_subset g l).trans hg)]

end Parabolic
