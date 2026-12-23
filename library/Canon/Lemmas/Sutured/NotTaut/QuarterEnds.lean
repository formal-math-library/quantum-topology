/-
The quarters at a crossing of a component of the complement of some of the curves.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CrossingSides
import Canon.Lemmas.Sutured.NotTaut.PieceSides
import Canon.Lemmas.Sutured.NotTaut.StripCorners

/-!
# The quarters of a component and of a side at a crossing

Near a crossing of `A` and `B` let a closed set `W` be `A`, be `B`, or be empty.  The four small
quarters contain twice as many of a component of the complement of `W` as it has ends at the
crossing, and two of them are on each side of `B`.  So a function that is constant on the regions
and is near the crossing the indicator of the component plus a multiple of that of a side has
these numbers as the sum of its values at the four quarters.

## Main results

* `Sutured.sum_quarters_eq`: the sum of the values at the four quarters.
-/

open Set Metric Filter Topology
open FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open Manifold3 (IsCrossingChart mem_sector_iff)

noncomputable section

namespace Sutured

variable {S : Type*} [TopologicalSpace S] {A B W : Set S} {p s : S}
  {c : OpenPartialHomeomorph (univ : Set S) ℂ} {r : ℝ}

/-- The inverse of a crossing chart is open on small discs. -/
theorem isOpen_image_chartPoint (hc : IsCrossingChart univ A B p c) (hr : r ≤ 1) {V : Set ℂ}
    (hV : IsOpen V) (hVr : V ⊆ ball 0 r) : IsOpen (Isotopy.chartPoint c '' V) := by
  have h1 : IsOpen (c.symm '' V) := c.symm.isOpen_image_of_subset_source hV (by
    rw [OpenPartialHomeomorph.symm_source, hc.1]
    exact hVr.trans (ball_subset_ball hr))
  have he : Isotopy.chartPoint c '' V = Subtype.val '' (c.symm '' V) := by
    rw [image_image]; rfl
  rw [he]
  exact isOpen_univ.isOpenMap_subtype_val _ h1

/-- The quarters on a small disc have the signs of their numbers. -/
theorem sign_of_mem_sector {w : ZMod 4 → ℂ} (hw : ∀ j, w j ∈ sector j) :
    (0 < (w 0).re ∧ 0 < (w 0).im) ∧ ((w 1).re < 0 ∧ 0 < (w 1).im) ∧
      ((w 2).re < 0 ∧ (w 2).im < 0) ∧ 0 < (w 3).re ∧ (w 3).im < 0 := by
  have h : ∀ j, _ := fun j => (mem_sector_iff j (w j)).1 (hw j)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl] at h0 h1 h2 h3
  exact ⟨h0.2, h1.2, h2.2, h3.2⟩

open scoped Classical in
/-- **The sum over the quarters.**  Let a function on the regions be near a crossing the indicator
of a component of the complement of `W` plus `k` times that of the set where `F` is positive. -/
theorem sum_quarters_eq [LocallyConnectedSpace S]
    {f : S → ℤ} (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hc : IsCrossingChart univ A B p c) (hW : IsClosed W)
    (hnear : (∀ᶠ y in 𝓝 p, y ∈ W ↔ y ∈ A) ∨ (∀ᶠ y in 𝓝 p, y ∈ W ↔ y ∈ B) ∨ p ∉ W)
    {F : S → ℝ} {k : ℤ} (hk : k ≠ 0 → ∃ U ∈ 𝓝 p, ContinuousOn F U ∧
      (∀ y ∈ U, F y = 0 ↔ y ∈ B) ∧ p ∈ closure {y ∈ U | 0 < F y} ∧
      p ∈ closure {y ∈ U | F y < 0})
    (hval : ∀ᶠ y in 𝓝 p, y ∉ A ∪ B →
      f y = (connectedComponentIn Wᶜ s).indicator 1 y + if 0 < F y then k else 0) :
    ∑ j, f (quadrantPoint c j) =
      2 * circleEnds (connectedComponentIn Wᶜ s) {p} + 2 * k := by
  set P := connectedComponentIn Wᶜ s with hP
  obtain ⟨N, hN, hNk⟩ : ∃ N ∈ 𝓝 p, k ≠ 0 → ContinuousOn F N ∧ (∀ y ∈ N, F y = 0 ↔ y ∈ B) ∧
      p ∈ closure {y ∈ N | 0 < F y} ∧ p ∈ closure {y ∈ N | F y < 0} := by
    by_cases h : k = 0
    · exact ⟨univ, univ_mem, fun h' => absurd h h'⟩
    · obtain ⟨U, hU, hU'⟩ := hk h
      exact ⟨U, hU, fun _ => hU'⟩
  obtain ⟨T, hT, hTW⟩ : ∃ T ∈ 𝓝 p, (∀ y ∈ T, y ∈ W ↔ y ∈ A) ∨ (∀ y ∈ T, y ∈ W ↔ y ∈ B) ∨
      (p ∉ W ∧ T ⊆ connectedComponentIn Wᶜ p) := by
    rcases hnear with h | h | h
    · exact ⟨_, h, Or.inl fun y hy => hy⟩
    · exact ⟨_, h, Or.inr (Or.inl fun y hy => hy)⟩
    · exact ⟨_, hW.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn h),
        Or.inr (Or.inr ⟨h, subset_rfl⟩)⟩
  obtain ⟨r, hr, hr1, hmaps⟩ := Isotopy.exists_ball_subset hc (inter_mem hval (inter_mem hN hT))
  have hφ : ContinuousOn (Isotopy.chartPoint c) (ball 0 r) :=
    (continuousOn_chartPoint hc).mono (ball_subset_ball hr1)
  have hopen : ∀ V, IsOpen V → V ⊆ ball (0 : ℂ) r → IsOpen (Isotopy.chartPoint c '' V) :=
    fun V hV hVr => isOpen_image_chartPoint hc hr1 hV hVr
  have hA : ∀ z ∈ ball (0 : ℂ) r, Isotopy.chartPoint c z ∈ A ↔ z.im = 0 := fun z hz =>
    (hc.2.2 z (ball_subset_ball hr1 hz)).1
  have hB : ∀ z ∈ ball (0 : ℂ) r, Isotopy.chartPoint c z ∈ B ↔ z.re = 0 := fun z hz =>
    (hc.2.2 z (ball_subset_ball hr1 hz)).2
  choose w hwj hwr using fun j => exists_sector_point j hr
  set φ := Isotopy.chartPoint c with hφdef
  have hφ0 : φ 0 = p := hc.2.1
  obtain ⟨⟨r0, i0⟩, ⟨r1, i1⟩, ⟨r2, i2⟩, r3, i3⟩ := sign_of_mem_sector hwj
  -- the component
  have hcomp : (∑ j, P.indicator (1 : S → ℤ) (φ (w j))) = 2 * circleEnds P {p} := by
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    rcases hTW with h | h | ⟨hpW, h⟩
    · have hL : ∀ z ∈ ball (0 : ℂ) r, φ z ∈ W ↔ Complex.imCLM z = 0 := fun z hz =>
        (h _ (hmaps hz).2.2).trans (hA z hz)
      have e1 := circleEnds_singleton_of_halves (s := s) hW hφ hopen Complex.imCLM hL h0
        (map_zero _) (hwr 0) i0 (hwr 2) i2
      have e2 := circleEnds_singleton_of_halves (s := s) hW hφ hopen Complex.imCLM hL h0
        (map_zero _) (hwr 1) i1 (hwr 3) i3
      rw [hφ0, ← hP] at e1 e2
      linarith
    · have hL : ∀ z ∈ ball (0 : ℂ) r, φ z ∈ W ↔ Complex.reCLM z = 0 := fun z hz =>
        (h _ (hmaps hz).2.2).trans (hB z hz)
      have e1 := circleEnds_singleton_of_halves (s := s) hW hφ hopen Complex.reCLM hL h0
        (map_zero _) (hwr 0) r0 (hwr 2) r2
      have e2 := circleEnds_singleton_of_halves (s := s) hW hφ hopen Complex.reCLM hL h0
        (map_zero _) (hwr 3) r3 (hwr 1) r1
      rw [hφ0, ← hP] at e1 e2
      linarith
    · have hev : ∀ j, P.indicator (1 : S → ℤ) (φ (w j)) = P.indicator 1 p := fun j => by
        have hj : φ (w j) ∈ connectedComponentIn Wᶜ p := h (hmaps (hwr j)).2.2
        have hiff : φ (w j) ∈ P ↔ p ∈ P := by
          constructor <;> intro hh <;> rw [hP, connectedComponentIn_eq hh]
          · rw [← connectedComponentIn_eq hj]
            exact mem_connectedComponentIn hpW
          · exact hj
        simp only [indicator_apply, hiff, Pi.one_apply]
      rw [hev, hev, hev, hev, hP, circleEnds_singleton_of_notMem hW hpW]
      ring
  -- the side
  have hside : (∑ j, if 0 < F (φ (w j)) then k else 0) = 2 * k := by
    by_cases hk0 : k = 0
    · simp [hk0]
    obtain ⟨hFc, hF0, hpos, hneg⟩ := hNk hk0
    have hU : φ '' ball 0 r ∈ 𝓝 p :=
      (hopen _ isOpen_ball subset_rfl).mem_nhds ⟨0, mem_ball_self hr, hφ0⟩
    obtain ⟨e, he, hsign⟩ := exists_sign_of_zeros (r := r) Complex.reCLM (F := F ∘ φ)
      (hFc.comp hφ fun z hz => (hmaps hz).2.1)
      (fun z hz => (hF0 _ (hmaps hz).2.1).trans (hB z hz))
      (by
        obtain ⟨y, ⟨z, hz, rfl⟩, -, hy⟩ := mem_closure_iff_nhds.1 hpos _ hU
        exact ⟨z, hz, hy⟩)
      (by
        obtain ⟨y, ⟨z, hz, rfl⟩, -, hy⟩ := mem_closure_iff_nhds.1 hneg _ hU
        exact ⟨z, hz, hy⟩)
    have s0 := hsign _ (hwr 0) r0.ne'
    have s1 := hsign _ (hwr 1) r1.ne
    have s2 := hsign _ (hwr 2) r2.ne
    have s3 := hsign _ (hwr 3) r3.ne'
    simp only [Function.comp_apply, Complex.reCLM_apply] at s0 s1 s2 s3
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rcases he with rfl | rfl
    · rw [if_pos (pos_of_mul_pos_right s0 (by linarith)), if_neg (by nlinarith : ¬ 0 < F (φ (w 1))),
        if_neg (by nlinarith : ¬ 0 < F (φ (w 2))), if_pos (pos_of_mul_pos_right s3 (by linarith))]
      ring
    · rw [if_neg (by nlinarith : ¬ 0 < F (φ (w 0))), if_pos (pos_of_mul_pos_right s1 (by linarith)),
        if_pos (pos_of_mul_pos_right s2 (by linarith)), if_neg (by nlinarith : ¬ 0 < F (φ (w 3)))]
      ring
  rw [← hcomp, ← hside, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← CornerChart.apply_eq_quadrantPoint hf hc (hwj j)]
  exact (hmaps (hwr j)).1 (chartPoint_sector_notMem hc (hwj j))

end Sutured

end
