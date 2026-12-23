/-
Sweeping a height function across finitely many events.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Data.Set.Card

/-!
# Sweeping a height function across finitely many events

Let `Ev` be a set of *events* in the plane with coordinates `(s, τ)`, finitely many of them at
a height `τ` in `[0, 1]` and none at the heights `0` and `1`, and let `r` be a relation between
*height functions* `θ : ℝ → ℝ`.  Suppose that `r` is symmetric, that it is transitive through
smooth height functions whose graph misses the events, that it relates two smooth height
functions whenever no graph of the straight-line homotopy between them meets an event, and that
at every event it relates a height function which passes just below the event along a small hill
to the one which passes just above it along the same hill and agrees with it elsewhere.  Then
`r` relates the constant height `0` to the constant height `1`.

In the monotone arc replacement the events are the meetings of the moving arc at height `τ` with
the rest of the link, and `r` says that the systems of curves cut out by two height functions
have the same class in the skein module.

## Main results

* `Skein.Homotopy.eventsBetween`: the events strictly between the graphs of two height functions.
* `Skein.Homotopy.exists_pos_isolated`: a point of a finite set in the plane is isolated from the
  other points on its vertical line and from the other vertical lines through the set.
* `Skein.Homotopy.sweep`: the sweeping principle above, by induction on the number of events
  between two height functions.
-/

open Set
open scoped ContDiff

namespace Skein.Homotopy

/-- The events of `Ev` at a height in `[0, 1]` which lie strictly between the graphs of the height
functions `θ` and `θ'`. -/
def eventsBetween (Ev : Set (ℝ × ℝ)) (θ θ' : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {e | e ∈ Ev ∧ e.2 ∈ Icc (0 : ℝ) 1 ∧ (θ e.1 < e.2 ∧ e.2 < θ' e.1 ∨ θ' e.1 < e.2 ∧ e.2 < θ e.1)}

/-- The events between two height functions do not depend on the order of the two. -/
theorem eventsBetween_comm (Ev : Set (ℝ × ℝ)) (θ θ' : ℝ → ℝ) :
    eventsBetween Ev θ θ' = eventsBetween Ev θ' θ := by
  ext e
  exact and_congr_right fun _ => and_congr_right fun _ => or_comm

/-- There are finitely many events between two height functions when there are finitely many
events at a height in `[0, 1]`. -/
theorem finite_eventsBetween {Ev : Set (ℝ × ℝ)} (hfin : {e ∈ Ev | e.2 ∈ Icc (0 : ℝ) 1}.Finite)
    (θ θ' : ℝ → ℝ) : (eventsBetween Ev θ θ').Finite :=
  hfin.subset fun _ he => ⟨he.1, he.2.1⟩

/-- If no event lies strictly between the graphs of two height functions with values in `[0, 1]`
which miss the events, then every graph of the straight-line homotopy between them misses the
events. -/
theorem notMem_of_eventsBetween_eq_empty {Ev : Set (ℝ × ℝ)} {θ θ' : ℝ → ℝ}
    (hθ : ∀ s, θ s ∈ Icc (0 : ℝ) 1) (hθ' : ∀ s, θ' s ∈ Icc (0 : ℝ) 1)
    (hθE : ∀ s, (s, θ s) ∉ Ev) (hθ'E : ∀ s, (s, θ' s) ∉ Ev)
    (h : eventsBetween Ev θ θ' = ∅) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (s, (1 - u) * θ s + u * θ' s) ∉ Ev := by
  intro hmem
  set τ := (1 - u) * θ s + u * θ' s with hτ
  have h1 : τ ≠ θ s := fun h1 => hθE s (h1 ▸ hmem)
  have h2 : τ ≠ θ' s := fun h2 => hθ'E s (h2 ▸ hmem)
  have h3 : τ - θ s = u * (θ' s - θ s) := by rw [hτ]; ring
  have h4 : θ' s - τ = (1 - u) * (θ' s - θ s) := by rw [hτ]; ring
  have hmem' : (s, τ) ∈ eventsBetween Ev θ θ' := by
    rcases le_total (θ s) (θ' s) with hle | hle
    · have h5 : θ s ≤ τ := sub_nonneg.1 (h3 ▸ mul_nonneg hu.1 (sub_nonneg.2 hle))
      have h6 : τ ≤ θ' s :=
        sub_nonneg.1 (h4 ▸ mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hle))
      exact ⟨hmem, ⟨(hθ s).1.trans h5, h6.trans (hθ' s).2⟩,
        Or.inl ⟨lt_of_le_of_ne h5 (Ne.symm h1), lt_of_le_of_ne h6 h2⟩⟩
    · have h5 : τ ≤ θ s :=
        sub_nonpos.1 (h3 ▸ mul_nonpos_of_nonneg_of_nonpos hu.1 (sub_nonpos.2 hle))
      have h6 : θ' s ≤ τ :=
        sub_nonpos.1 (h4 ▸ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2) (sub_nonpos.2 hle))
      exact ⟨hmem, ⟨(hθ' s).1.trans h6, h5.trans (hθ s).2⟩,
        Or.inr ⟨lt_of_le_of_ne h6 (Ne.symm h2), lt_of_le_of_ne h5 h1⟩⟩
  rw [h] at hmem'
  exact hmem'

/-- A point `e` of the plane is isolated from a finite set `F` in the following sense: for some
`δ > 0`, the other points of `F` on the vertical line through `e` are at distance at least `δ`
from `e`, and the other vertical lines through points of `F` are at distance at least `2 δ`. -/
theorem exists_pos_isolated {F : Set (ℝ × ℝ)} (hF : F.Finite) (e : ℝ × ℝ) :
    ∃ δ > 0, ∀ f ∈ F, f ≠ e →
      (f.1 = e.1 → δ ≤ |f.2 - e.2|) ∧ (f.1 ≠ e.1 → 2 * δ ≤ |f.1 - e.1|) := by
  let g : ℝ × ℝ → ℝ := fun f => if f.1 = e.1 then |f.2 - e.2| else |f.1 - e.1| / 2
  have hg1 : ∀ f : ℝ × ℝ, f.1 = e.1 → g f = |f.2 - e.2| := fun f h => if_pos h
  have hg2 : ∀ f : ℝ × ℝ, f.1 ≠ e.1 → g f = |f.1 - e.1| / 2 := fun f h => if_neg h
  have hg : ∀ f ∈ F \ {e}, 0 < g f := by
    intro f hf
    by_cases h : f.1 = e.1
    · rw [hg1 f h]
      exact abs_pos.2 (sub_ne_zero.2 fun h2 => hf.2 (Prod.ext h h2))
    · rw [hg2 f h]
      exact half_pos (abs_pos.2 (sub_ne_zero.2 h))
  rcases (F \ {e}).eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, fun f hf hfe => absurd (show f ∈ F \ {e} from ⟨hf, hfe⟩)
      (hE ▸ notMem_empty f)⟩
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image (F \ {e}) g (hF.subset sdiff_subset) hne
    refine ⟨g a, hg a ha, fun f hf hfe => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (hmin f ⟨hf, hfe⟩).trans (hg1 f h).le
    · have := hmin f ⟨hf, hfe⟩
      rw [hg2 f h] at this
      linarith

/-- **The step of the sweep.**  Let `e` be an event strictly above the graph of `θ` and strictly
below the graph of `θ'`.  If `r` relates any two height functions with at most `k` events
between them, it relates `θ` and `θ'` when there are at most `k + 1` events between them: lift
`θ` near `e` to a small hill passing just below `e`, cross `e`, and continue from the hill
passing just above `e`. -/
theorem sweep_step {Ev : Set (ℝ × ℝ)} (hfin : {e ∈ Ev | e.2 ∈ Icc (0 : ℝ) 1}.Finite)
    (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (htrans : ∀ θ₁ θ₂ θ₃, ContDiff ℝ ∞ θ₂ → (∀ s, (s, θ₂ s) ∉ Ev) → r θ₁ θ₂ → r θ₂ θ₃ → r θ₁ θ₃)
    (hcross : ∀ e ∈ Ev, e.2 ∈ Ioo (0 : ℝ) 1 → ∀ δ > 0, ∃ ρ₁ > 0, ρ₁ < δ ∧ ∃ r₀ > 0, r₀ < ρ₁ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ θm θp : ℝ → ℝ, ContDiff ℝ ∞ θm → ContDiff ℝ ∞ θp →
      (∀ s, (s, θm s) ∉ Ev) → (∀ s, (s, θp s) ∉ Ev) →
      (∀ s, |s - e.1| ≤ ρ₁ → θm s = e.2 - ε * hill ((s - e.1) / r₀) ∧
        θp s = e.2 + ε * hill ((s - e.1) / r₀)) →
      (∀ s, ρ₁ ≤ |s - e.1| → θm s = θp s) → r θm θp)
    {k : ℕ}
    (ih : ∀ θ θ' : ℝ → ℝ, ContDiff ℝ ∞ θ → ContDiff ℝ ∞ θ' → (∀ s, θ s ∈ Icc (0 : ℝ) 1) →
      (∀ s, θ' s ∈ Icc (0 : ℝ) 1) → (∀ s, (s, θ s) ∉ Ev) → (∀ s, (s, θ' s) ∉ Ev) →
      (eventsBetween Ev θ θ').ncard ≤ k → r θ θ')
    {θ θ' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
    (hθI : ∀ s, θ s ∈ Icc (0 : ℝ) 1) (hθ'I : ∀ s, θ' s ∈ Icc (0 : ℝ) 1)
    (hθE : ∀ s, (s, θ s) ∉ Ev) (hθ'E : ∀ s, (s, θ' s) ∉ Ev)
    (hcard : (eventsBetween Ev θ θ').ncard ≤ k + 1)
    {e : ℝ × ℝ} (he : e ∈ Ev) (he1 : θ e.1 < e.2) (he2 : e.2 < θ' e.1) : r θ θ' := by
  have heI : e.2 ∈ Ioo (0 : ℝ) 1 := ⟨(hθI e.1).1.trans_lt he1, he2.trans_le (hθ'I e.1).2⟩
  have heB : e ∈ eventsBetween Ev θ θ' := ⟨he, ⟨heI.1.le, heI.2.le⟩, Or.inl ⟨he1, he2⟩⟩
  obtain ⟨δ, hδ, hiso⟩ := exists_pos_isolated hfin e
  obtain ⟨ρ₁, hρ₁, hρ₁δ, r₀, hr₀, hr₀ρ₁, ε₀, hε₀, H⟩ := hcross e he heI δ hδ
  -- the height of the two hills
  obtain ⟨ε, hε, hεε₀, hεδ, hε1, hε2⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε < δ ∧ ε < e.2 - θ e.1 ∧
      ε < θ' e.1 - e.2 := by
    refine ⟨min (min ε₀ (δ / 2)) (min ((e.2 - θ e.1) / 2) ((θ' e.1 - e.2) / 2)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hε₀ (half_pos hδ)) (lt_min (half_pos (sub_pos.2 he1))
        (half_pos (sub_pos.2 he2)))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (sub_pos.2 he1))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (half_lt_self (sub_pos.2 he2))
  -- the cut-off around the abscissa of the event
  let b : ContDiffBump e.1 := ⟨ρ₁, 2 * ρ₁, hρ₁, by linarith⟩
  have hb1 : ∀ s, |s - e.1| ≤ ρ₁ → b s = 1 := fun s hs =>
    b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])
  have hb0 : ∀ s, 2 * ρ₁ ≤ |s - e.1| → b s = 0 := fun s hs =>
    b.zero_of_le_dist (by rwa [Real.dist_eq])
  -- the height functions passing the event at signed distance `c`
  let Θ : ℝ → ℝ → ℝ := fun c s => (1 - b s) * θ s + b s * (e.2 + c * hill ((s - e.1) / r₀))
  have hΘ : ∀ c, ContDiff ℝ ∞ (Θ c) := fun c =>
    ((contDiff_const.sub b.contDiff).mul hθ).add (b.contDiff.mul (contDiff_const.add
      (contDiff_const.mul (contDiff_hill.comp ((contDiff_id.sub contDiff_const).div_const _)))))
  have hΘfar : ∀ c s, 2 * ρ₁ ≤ |s - e.1| → Θ c s = θ s := fun c s hs => by
    simp only [Θ, hb0 s hs]
    ring
  have hΘnear : ∀ c s, |s - e.1| ≤ ρ₁ → Θ c s = e.2 + c * hill ((s - e.1) / r₀) :=
    fun c s hs => by
      simp only [Θ, hb1 s hs]
      ring
  have hΘmid : ∀ c s, ρ₁ ≤ |s - e.1| → Θ c s = (1 - b s) * θ s + b s * e.2 := fun c s hs => by
    have h1 : hill ((s - e.1) / r₀) = 0 := by
      refine hill_of_one_le ?_
      rw [abs_div, abs_of_pos hr₀, le_div_iff₀ hr₀]
      linarith
    simp only [Θ, h1]
    ring
  have hΘe : ∀ c, Θ c e.1 = e.2 + c := fun c => by
    rw [hΘnear c e.1 (by simpa using hρ₁.le)]
    simp [hill_zero]
  have hΘI : ∀ c, |c| ≤ ε → ∀ s, Θ c s ∈ Icc (0 : ℝ) 1 := by
    intro c hc s
    have h1 : |c * hill ((s - e.1) / r₀)| ≤ ε := by
      rw [abs_mul, abs_of_nonneg (hill_nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg c) (hill_le_one _)).trans hc
    have h2 := abs_le.1 h1
    have h3 : 0 ≤ e.2 + c * hill ((s - e.1) / r₀) := by linarith [(hθI e.1).1]
    have h4 : e.2 + c * hill ((s - e.1) / r₀) ≤ 1 := by linarith [(hθ'I e.1).2]
    have hb := b.nonneg (x := s)
    have hb' := b.le_one (x := s)
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 hb') (hθI s).1) (mul_nonneg hb h3)
    · calc (1 - b s) * θ s + b s * (e.2 + c * hill ((s - e.1) / r₀))
          ≤ (1 - b s) * 1 + b s * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hθI s).2 (sub_nonneg.2 hb'))
              (mul_le_mul_of_nonneg_left h4 hb)
        _ = 1 := by ring
  -- an event at an abscissa where `Θ c` differs from `θ` lies on the vertical line of `e`
  have hline : ∀ f ∈ Ev, f.2 ∈ Icc (0 : ℝ) 1 → |f.1 - e.1| < 2 * ρ₁ → f ≠ e → f.1 = e.1 := by
    intro f hf hfI hlt hfe
    by_contra hne
    have := (hiso f ⟨hf, hfI⟩ hfe).2 hne
    linarith
  have hΘE : ∀ c, c ≠ 0 → |c| ≤ ε → ∀ s, (s, Θ c s) ∉ Ev := by
    intro c hc0 hc s hmem
    by_cases hs : 2 * ρ₁ ≤ |s - e.1|
    · rw [hΘfar c s hs] at hmem
      exact hθE s hmem
    · rw [not_le] at hs
      have hfe : ((s, Θ c s) : ℝ × ℝ) ≠ e := by
        intro h
        have h1 : s = e.1 := congrArg Prod.fst h
        have h2 : Θ c s = e.2 := congrArg Prod.snd h
        rw [h1, hΘe] at h2
        exact hc0 (by linarith)
      have h1 : s = e.1 := hline _ hmem (hΘI c hc s) hs hfe
      have h2 := (hiso _ ⟨hmem, hΘI c hc s⟩ hfe).1 h1
      rw [show ((s, Θ c s) : ℝ × ℝ).2 = Θ c s from rfl, h1, hΘe, add_sub_cancel_left] at h2
      linarith
  have hεabs : |ε| ≤ ε := (abs_of_pos hε).le
  have hεabs' : |-ε| ≤ ε := by rw [abs_neg]; exact hεabs
  -- crossing the event
  have hcr : r (Θ (-ε)) (Θ ε) := by
    refine H ε hε hεε₀ _ _ (hΘ _) (hΘ _) (hΘE _ (neg_ne_zero.2 hε.ne') hεabs')
      (hΘE _ hε.ne' hεabs) (fun s hs => ⟨?_, hΘnear _ s hs⟩) fun s hs => ?_
    · rw [hΘnear _ s hs]
      ring
    · rw [hΘmid _ s hs, hΘmid _ s hs]
  -- below the event
  have hlow : r θ (Θ (-ε)) := by
    refine ih _ _ hθ (hΘ _) hθI (hΘI _ hεabs') hθE (hΘE _ (neg_ne_zero.2 hε.ne') hεabs') ?_
    have hsub : eventsBetween Ev θ (Θ (-ε)) ⊆ eventsBetween Ev θ θ' \ {e} := by
      rintro f ⟨hf, hfI, hbet⟩
      have hlt : |f.1 - e.1| < 2 * ρ₁ := by
        by_contra hge
        rw [not_lt] at hge
        rw [hΘfar _ _ hge] at hbet
        rcases hbet with h | h <;> exact lt_irrefl _ (h.1.trans h.2)
      have hfe : f ≠ e := by
        rintro rfl
        rw [hΘe] at hbet
        rcases hbet with h | h <;> linarith [h.1, h.2]
      have h1 : f.1 = e.1 := hline f hf hfI hlt hfe
      rw [h1, hΘe] at hbet
      refine ⟨⟨hf, hfI, Or.inl ?_⟩, hfe⟩
      rw [h1]
      rcases hbet with h | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · linarith [h.1, h.2]
    calc (eventsBetween Ev θ (Θ (-ε))).ncard ≤ (eventsBetween Ev θ θ' \ {e}).ncard :=
          ncard_le_ncard hsub ((finite_eventsBetween hfin θ θ').subset sdiff_subset)
      _ ≤ k := by
          rw [ncard_sdiff_singleton_of_mem heB]
          omega
  -- above the event
  have hhigh : r (Θ ε) θ' := by
    refine ih _ _ (hΘ _) hθ' (hΘI _ hεabs) hθ'I (hΘE _ hε.ne' hεabs) hθ'E ?_
    have hsub : eventsBetween Ev (Θ ε) θ' ⊆ eventsBetween Ev θ θ' \ {e} := by
      rintro f ⟨hf, hfI, hbet⟩
      by_cases hge : 2 * ρ₁ ≤ |f.1 - e.1|
      · rw [hΘfar _ _ hge] at hbet
        refine ⟨⟨hf, hfI, hbet⟩, ?_⟩
        rintro rfl
        rw [sub_self, abs_zero] at hge
        linarith
      · rw [not_le] at hge
        have hfe : f ≠ e := by
          rintro rfl
          rw [hΘe] at hbet
          rcases hbet with h | h <;> linarith [h.1, h.2]
        have h1 : f.1 = e.1 := hline f hf hfI hge hfe
        rw [h1, hΘe] at hbet
        refine ⟨⟨hf, hfI, Or.inl ?_⟩, hfe⟩
        rw [h1]
        rcases hbet with h | h
        · exact ⟨by linarith [h.1], h.2⟩
        · linarith [h.1, h.2]
    calc (eventsBetween Ev (Θ ε) θ').ncard ≤ (eventsBetween Ev θ θ' \ {e}).ncard :=
          ncard_le_ncard hsub ((finite_eventsBetween hfin θ θ').subset sdiff_subset)
      _ ≤ k := by
          rw [ncard_sdiff_singleton_of_mem heB]
          omega
  exact htrans _ _ _ (hΘ _) (hΘE _ hε.ne' hεabs)
    (htrans _ _ _ (hΘ _) (hΘE _ (neg_ne_zero.2 hε.ne') hεabs') hlow hcr) hhigh

/-- **Sweeping across finitely many events.**  Let `Ev` be a set of events `(s, τ)`, finitely
many of them at a height `τ` in `[0, 1]` and none at the heights `0` and `1`.  Let `r` be a
relation between height functions which is symmetric, transitive through smooth height functions
whose graph misses the events, and holds between two smooth height functions whenever no graph
of the straight-line homotopy between them meets an event.  Suppose that every event `e` at a
height strictly between `0` and `1` can be crossed: for arbitrarily small `ρ₁` there is a hill
of width `r₀ < ρ₁` such that, for all small heights `ε` of the hill, `r` relates any two smooth
height functions missing the events which, over `|s - e.1| ≤ ρ₁`, pass below and above `e`
along the hill of height `ε`, and which agree where `ρ₁ ≤ |s - e.1|`.  Then `r` relates the
constant height `0` to the constant height `1`. -/
theorem sweep {Ev : Set (ℝ × ℝ)} (hfin : {e ∈ Ev | e.2 ∈ Icc (0 : ℝ) 1}.Finite)
    (h0 : ∀ s, (s, (0 : ℝ)) ∉ Ev) (h1 : ∀ s, (s, (1 : ℝ)) ∉ Ev)
    (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) (hsymm : ∀ θ θ', r θ θ' → r θ' θ)
    (htrans : ∀ θ₁ θ₂ θ₃, ContDiff ℝ ∞ θ₂ → (∀ s, (s, θ₂ s) ∉ Ev) → r θ₁ θ₂ → r θ₂ θ₃ → r θ₁ θ₃)
    (hiso : ∀ θ₀ θ₁, ContDiff ℝ ∞ θ₀ → ContDiff ℝ ∞ θ₁ →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s, (s, (1 - u) * θ₀ s + u * θ₁ s) ∉ Ev) → r θ₀ θ₁)
    (hcross : ∀ e ∈ Ev, e.2 ∈ Ioo (0 : ℝ) 1 → ∀ δ > 0, ∃ ρ₁ > 0, ρ₁ < δ ∧ ∃ r₀ > 0, r₀ < ρ₁ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ θm θp : ℝ → ℝ, ContDiff ℝ ∞ θm → ContDiff ℝ ∞ θp →
      (∀ s, (s, θm s) ∉ Ev) → (∀ s, (s, θp s) ∉ Ev) →
      (∀ s, |s - e.1| ≤ ρ₁ → θm s = e.2 - ε * hill ((s - e.1) / r₀) ∧
        θp s = e.2 + ε * hill ((s - e.1) / r₀)) →
      (∀ s, ρ₁ ≤ |s - e.1| → θm s = θp s) → r θm θp) :
    r (fun _ => 0) (fun _ => 1) := by
  have key : ∀ k : ℕ, ∀ θ θ' : ℝ → ℝ, ContDiff ℝ ∞ θ → ContDiff ℝ ∞ θ' →
      (∀ s, θ s ∈ Icc (0 : ℝ) 1) → (∀ s, θ' s ∈ Icc (0 : ℝ) 1) → (∀ s, (s, θ s) ∉ Ev) →
      (∀ s, (s, θ' s) ∉ Ev) → (eventsBetween Ev θ θ').ncard ≤ k → r θ θ' := by
    intro k
    induction k with
    | zero =>
      intro θ θ' hθ hθ' hθI hθ'I hθE hθ'E hcard
      have hempty : eventsBetween Ev θ θ' = ∅ :=
        (ncard_eq_zero (finite_eventsBetween hfin θ θ')).1 (Nat.le_zero.1 hcard)
      exact hiso θ θ' hθ hθ' fun u hu s =>
        notMem_of_eventsBetween_eq_empty hθI hθ'I hθE hθ'E hempty hu s
    | succ k ih =>
      intro θ θ' hθ hθ' hθI hθ'I hθE hθ'E hcard
      rcases (eventsBetween Ev θ θ').eq_empty_or_nonempty with hempty | ⟨e, he, -, hbet⟩
      · exact hiso θ θ' hθ hθ' fun u hu s =>
          notMem_of_eventsBetween_eq_empty hθI hθ'I hθE hθ'E hempty hu s
      · rcases hbet with h | h
        · exact sweep_step hfin r htrans hcross ih hθ hθ' hθI hθ'I hθE hθ'E hcard he h.1 h.2
        · refine hsymm _ _ (sweep_step hfin r htrans hcross ih hθ' hθ hθ'I hθI hθ'E hθE ?_ he
            h.1 h.2)
          rwa [eventsBetween_comm]
  exact key _ _ _ contDiff_const contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
    (fun _ => ⟨zero_le_one, le_rfl⟩) h0 h1 le_rfl

end Skein.Homotopy
