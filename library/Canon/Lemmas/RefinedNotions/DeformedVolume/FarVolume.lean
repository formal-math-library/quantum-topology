/-
There is volume at every distance from the axes of a cone metric.
-/
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Canon.Lemmas.RefinedNotions.DeformedVolume.Shells

/-!
# Volume far from the axes

In a cone metric of small angle there are points, and so there is volume, farther from the axes than
any number less than the radius of the tubes.

## Main results

* `RefinedNotions.measure_shell_ne_zero`: **there is volume far from the axes**.
-/

open Set Metric MeasureTheory Topology
open UniformSpace (Completion)
open scoped ENNReal

noncomputable section

namespace RefinedNotions

open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {Sing : Set Y} {π : E → Y}
  {h : IsLiftCover π}

/-- A singular point downstairs has a point over it. -/
theorem nonempty_singularSet [CompleteSpace Y] (hrange : range π = Singᶜ)
    (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, MeridianFree C π) (hne : Sing.Nonempty) :
    (singularSet h).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨C, hC⟩ := hS y hy
  have hr := C.radius_pos
  set p := InfiniteCone.ofPolar (C.radius / 8) 0 0 (by linarith)
  have hp : p ∈ ball (InfiniteCone.axisPt 0) (C.radius / 4) :=
    (InfiniteCone.mem_ball_axisPt_iff (by linarith)).2 (by
      have h1 : |C.radius / 8| < |C.radius / 4| := by
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        linarith
      simpa [p, InfiniteCone.ofPolar] using h1)
  have hp' : p ∈ ball (InfiniteCone.axisPt 0) C.radius := ball_subset_ball (by linarith) hp
  have hpS : C.fold p ∈ range π := by
    rw [hrange]
    exact fun h1 => (show (0 : ℝ) < C.radius / 8 by linarith).ne' ((C.mem_sing_iff hp').1 h1)
  obtain ⟨e, he⟩ := hpS
  obtain ⟨x, hx, -⟩ := exists_over_center (h := h) C hrange hC e (by
    show dist (π e) y < C.radius / 4
    rw [he, C.dist_fold_center hp']
    exact hp)
  exact ⟨x, (mem_singularSet_iff hrange).2 (hx ▸ hy)⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- A neighbourhood of a smooth point has volume. -/
theorem measure_ne_zero_of_mem_nhds {y : Y} (hy : ConeModel.HasSmoothChart Y y) {U : Set Y}
    (hU : U ∈ 𝓝 y) : (μHE[3] : Measure Y) U ≠ 0 := by
  obtain ⟨ε, hε, f, hf, himg⟩ := hy
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  set s := ball y (min δ ε)
  have hs : s ⊆ ball y ε := ball_subset_ball (min_le_right _ _)
  have hfs : Isometry fun x : s => f x := Isometry.of_dist_eq fun a b =>
    hf a (hs a.2) b (hs b.2)
  have h2 := hfs.euclideanHausdorffMeasure_image (d := 3) univ
  have h3 := (isometry_subtype_coe (s := s)).euclideanHausdorffMeasure_image (d := 3) univ
  rw [image_univ, Subtype.range_coe, ← h2, 
    ← Hyperbolic.UpperHalfSpace.volume_eq_euclideanHausdorffMeasure, image_univ] at h3
  have h4 : ball (f y) (min δ ε) ⊆ range fun x : s => f x := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := (himg ▸ ball_subset_ball (min_le_right _ _) hz : z ∈ f '' ball y ε)
    refine ⟨⟨a, ?_⟩, rfl⟩
    rw [mem_ball, ← hf a ha y (mem_ball_self hε)]
    exact hz
  have h5 : (volume : Measure Hyperbolic.UpperHalfSpace) (ball (f y) (min δ ε)) ≠ 0 :=
    (isOpen_ball.measure_pos _ ⟨f y, mem_ball_self (lt_min hδ hε)⟩).ne'
  refine ((pos_iff_ne_zero.2 h5).trans_le ((measure_mono h4).trans ?_)).ne'
  rw [← h3]
  exact measure_mono ((ball_subset_ball (min_le_left _ _)).trans hδU)

variable [CompleteSpace Y] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [SecondCountableTopology Y]

/-- **There is volume far from the axes.** -/
theorem measure_shell_ne_zero (hrange : range π = Singᶜ) (hcompact : IsCompact Sing) {θ R : ℝ}
    (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, C.angle = θ ∧ MeridianFree C π) (hR : 10000 ≤ R)
    (hθ0 : 0 < θ) (hθ : θ ≤ Real.exp (-R) / 10) (hne : (singularSet h).Nonempty) {a : ℝ}
    (ha : a < R) : (μHE[3] : Measure Y) (shell h (Ici a)) ≠ 0 := by
  intro h0
  have hanti : ∀ {b c : ℝ}, b ≤ c → (μHE[3] : Measure Y) (shell h (Ici c)) ≠ 0 →
      (μHE[3] : Measure Y) (shell h (Ici b)) ≠ 0 := fun hbc hc hb =>
    hc (measure_mono_null (image_mono fun p hp => hbc.trans (show _ ≤ depth h p from hp)) hb)
  set B : Set ℝ := {b | b ≤ R ∧ (μHE[3] : Measure Y) (shell h (Ici b)) ≠ 0}
  have hB : BddAbove B := ⟨a, fun b hb => not_lt.1 fun hab => hanti hab.le hb.2 h0⟩
  -- near an axis there is volume
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, -⟩ := (Completion.denseRange_coe (α := LiftedSpace h)).exists_dist_lt x one_pos
  have hp : 0 < depth h p := ((isOpen_range_coe (h := h)).isClosed_compl.notMem_iff_infDist_pos
    ⟨x, hx⟩).1 fun hp => hp ⟨p, rfl⟩
  have hp1 : shell h (Ioi (depth h p / 2)) ∈ 𝓝 (base p) :=
    (isOpen_shell isOpen_Ioi).mem_nhds ⟨p, half_lt_self hp, rfl⟩
  have hp2 := measure_ne_zero_of_mem_nhds (y := base p) (h.smooth p) hp1
  have hp3 : shell h (Ioi (depth h p / 2)) ⊆ shell h (Ici (depth h p / 2)) :=
    image_mono fun q (hq : _ < depth h q) => hq.le
  have hpB : min (depth h p / 2) R ∈ B := ⟨min_le_right _ _, hanti (min_le_left _ _) fun h1 =>
    hp2 (measure_mono_null hp3 h1)⟩
  set s := sSup B
  have hs0 : 0 < s := (lt_min (half_pos hp) (by linarith)).trans_le (le_csSup hB hpB)
  have hsa : s ≤ a := csSup_le ⟨_, hpB⟩ fun b hb => not_lt.1 fun hab => hanti hab.le hb.2 h0
  -- moving outward gives volume farther out
  set c := min (s / 2) ((R - s) / 2)
  have hc0 : 0 < c := lt_min (half_pos hs0) (by linarith)
  have hcs : c ≤ s / 2 := min_le_left _ _
  have hcR : c ≤ (R - s) / 2 := min_le_right _ _
  obtain ⟨b, hb, hsb⟩ := exists_lt_of_lt_csSup ⟨_, hpB⟩ (show s - c / 2 < sSup B by linarith)
  have hbs : b ≤ s := le_csSup hB hb
  have h1 : (μHE[3] : Measure Y) (shell h (Ico b (R - c))) ≠ 0 := fun h1 => by
    have h2 : (μHE[3] : Measure Y) (shell h (Ici (R - c))) = 0 := by
      by_contra h2
      linarith [le_csSup hB (show R - c ∈ B from ⟨by linarith, h2⟩)]
    refine hb.2 (measure_mono_null ?_ (measure_union_null h1 h2))
    rintro _ ⟨q, hq, rfl⟩
    rcases lt_or_ge (depth h q) (R - c) with hq' | hq'
    · exact Or.inl ⟨q, ⟨hq, hq'⟩, rfl⟩
    · exact Or.inr ⟨q, hq', rfl⟩
  have h2 := (pos_iff_ne_zero.2 h1).trans_le (measure_shell_le hrange hcompact hS hR hθ0 hθ hc0.le
    (show c < b by linarith) (show R - c + c ≤ R by linarith))
  have h3 : b + c ∈ B := ⟨by linarith, (h2.trans_le (measure_mono (image_mono fun q hq =>
    hq.1))).ne'⟩
  linarith [le_csSup hB h3]

end RefinedNotions
