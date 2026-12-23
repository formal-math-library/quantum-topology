/-
Slow cut-off functions on surfaces with ends in tubes.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.VortexLine.GaugeGluing
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection

/-!
# Slow cut-off functions on surfaces with ends

A surface in `ℝ × Y` whose ends are near the cores of tubes has cut-off functions that depend on the
time alone near each point, so their derivatives are as small as we like. They end where a current
has several sheets near a core.

## Main results

* `SeibergWitten.VortexSurface.mem_interior_simpleRegion`: inner points of the regions.
* `SeibergWitten.VortexSurface.exists_slowCutoff`: the cut-off functions.
-/

open Filter Manifold Set SeibergWitten.VortexLine Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

private theorem image_subset_image (T : LinearTube e) {d d' : ℝ} (h : d ≤ d') :
    T.image d ⊆ T.image d' := by
  rintro _ ⟨p, hp : ‖p.2‖ < d, rfl⟩
  exact ⟨p, hp.trans_le h, rfl⟩

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ι : Type*}
  {T : ι → LinearTube e} {k m m' : ι → ℕ}
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))

include he hTd in
/-- A point of a tube is not in other tubes. -/
private theorem eventually_eq_of_mem {p : ℝ × Y} {j : ι} (hj : p.2 ∈ (T j).image (T j).radius) :
    ∀ᶠ q : ℝ × Y in 𝓝 p, q.2 ∈ (T j).image (T j).radius ∧
      ∀ i d, d ≤ (T i).radius → q.2 ∈ (T i).image d → i = j := by
  filter_upwards [continuous_snd.continuousAt.eventually
    (((T j).isOpen_image he le_rfl).mem_nhds hj)] with q hq
  refine ⟨hq, fun i d hd h => ?_⟩
  by_contra hij
  exact disjoint_left.1 (hTd hij) (image_subset_image (T i) hd h) hq

variable (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i) {Z : Set (ℝ × Y)} {S₀ S l r : ℝ}
  (hZ : ∀ p ∈ Z, S₀ < |p.1| → ∃ i, p.2 ∈ (T i).image ((T i).radius / 4)) (hr0 : 0 < r)
  (hr : ∀ i, 4 * r < (T i).radius) (hS : S₀ ≤ S) (hSl : 0 < S + l)
  (hZr : ∀ p ∈ Z, |p.1| ≤ S + 2 * l → ∀ i, 1 < k i → p.2 ∉ (T i).image (2 * r))

include he hTd hk hZ hr0 hr hS hSl hZr

/-- The points of the surface where the current is simple are inner points of a larger part. -/
theorem mem_interior_simpleRegion [T2Space Y] [Finite ι] (hl : 1 ≤ l) {p : ℝ × Y} (hp : p ∈ Z)
    (hpS : p ∈ simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2)) :
    p ∈ interior (simpleRegion T k m m' (S + 2 * l) r (1 / 2)) := by
  rw [mem_interior_iff_mem_nhds]
  rcases lt_or_ge |p.1| (S + 2 * l) with h1 | h1
  · have h2 : ∀ᶠ q : ℝ × Y in 𝓝 p, |q.1| < S + 2 * l :=
      (continuous_fst.abs.continuousAt).eventually_lt_const h1
    have h3 : ∀ᶠ q : ℝ × Y in 𝓝 p, ∀ i, 1 < k i → q.2 ∉ (T i).image r := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : 1 < k i
      · have h4 : IsClosed (T i '' {p | ‖p.2‖ ≤ r}) :=
          LinearTube.isClosed_image (by linarith [hr i])
        have h5 : p.2 ∉ T i '' {p | ‖p.2‖ ≤ r} := by
          rintro ⟨x, hx : ‖x.2‖ ≤ r, hx'⟩
          exact hZr p hp h1.le i hi ⟨x, (by linarith : ‖x.2‖ < 2 * r), hx'⟩
        filter_upwards [continuous_snd.continuousAt.eventually (h4.isOpen_compl.mem_nhds h5)]
          with q hq _
        rintro ⟨x, hx : ‖x.2‖ < r, hx'⟩
        exact hq ⟨x, hx.le, hx'⟩
      · exact .of_forall fun q h => absurd h hi
    filter_upwards [h2, h3] with q h4 h5 i
    obtain ⟨h6, h7⟩ := abs_lt.1 h4
    exact ⟨h5 i, fun _ h => absurd h (by linarith), fun _ h => absurd h (by linarith)⟩
  · obtain ⟨j, hj⟩ := hZ p hp (by linarith)
    have hj0 := (T j).radius_pos
    have hj' := image_subset_image (T j) (d' := 1 / 2 * (T j).radius) (by linarith) hj
    have h2 := eventually_eq_of_mem he hTd (image_subset_image (T j) (by linarith) hj)
    have hpj := hpS j
    rcases le_total 0 p.1 with h0 | h0
    · rw [abs_of_nonneg h0] at h1
      have h4 : ¬ 1 < m' j := fun h => hpj.2.2 h (by linarith) hj'
      filter_upwards [h2, continuous_fst.continuousAt.eventually_const_lt
        (by linarith : -(S + 2 * l) < p.1)] with q hq hq' i
      refine ⟨fun hi h => ?_, fun _ h => absurd h hq'.not_gt, fun hi _ h => ?_⟩
      · obtain rfl := hq.2 _ _ (by linarith [hr i]) h
        exact h4 (hk i hi).2
      · obtain rfl := hq.2 _ _ (by linarith [(T i).radius_pos]) h
        exact h4 hi
    · rw [abs_of_nonpos h0] at h1
      have h4 : ¬ 1 < m j := fun h => hpj.2.1 h (by linarith) hj'
      filter_upwards [h2, continuous_fst.continuousAt.eventually_lt_const
        (by linarith : p.1 < S + 2 * l)] with q hq hq' i
      refine ⟨fun hi h => ?_, fun hi _ h => ?_, fun _ h => absurd h hq'.not_gt⟩
      · obtain rfl := hq.2 _ _ (by linarith [hr i]) h
        exact h4 (hk i hi).1
      · obtain rfl := hq.2 _ _ (by linarith [(T i).radius_pos]) h
        exact h4 hi

/-- **Slow cut-offs**: on the surface there is a function that depends on the time alone near each
point, is one where the current is simple and zero off a larger part. -/
theorem exists_slowCutoff (hl : 4 ≤ l) : ∃ β : ℝ × Y → ℝ, (∀ p, β p ∈ Icc 0 1) ∧
    (∀ p ∈ Z, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, |deriv φ t| ≤ 2 / (l - 3)) ∧
      ∀ᶠ q in 𝓝 p, β q = φ q.1) ∧
    (∀ p ∈ Z, p ∈ simpleRegion T k m m' (S + l) r (1 / 2) → β p = 1) ∧
    ∀ p ∈ Z, p ∉ simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2) → ∀ᶠ q in 𝓝 p, β q = 0 := by
  classical
  have hl3 : 0 < l - 3 := by linarith
  set φ : ℝ → ℝ := fun s => Real.smoothTransition ((S + 2 * l - 2 - s) / (l - 3)) with hφ
  have hφ1 {s : ℝ} (hs : s ≤ S + l + 1) : φ s = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div hl3]
    linarith
  have hφ0 {s : ℝ} (hs : S + 2 * l - 2 ≤ s) : φ s = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hl3.le)
  -- the bound of the derivative, for both directions of time
  have hφd (c : ℝ) (hc : |c| = 1) : ContDiff ℝ ∞ (fun s => φ (c * s)) ∧
      ∀ t, |deriv (fun s => φ (c * s)) t| ≤ 2 / (l - 3) := by
    refine ⟨Real.smoothTransition.contDiff.comp (by fun_prop), fun t => ?_⟩
    set x := (S + 2 * l - 2 - c * t) / (l - 3)
    have h1 : HasDerivAt (fun s => (S + 2 * l - 2 - c * s) / (l - 3)) (-c / (l - 3)) t := by
      simpa using ((((hasDerivAt_id t).const_mul c).const_sub (S + 2 * l - 2)).div_const (l - 3))
    have h2 : HasDerivAt (fun s => φ (c * s)) (deriv Real.smoothTransition x * (-c / (l - 3))) t :=
      HasDerivAt.comp (h₂ := Real.smoothTransition) t
        (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) x).hasDerivAt h1
    rw [h2.deriv, abs_mul, abs_div, abs_neg, hc, abs_of_pos hl3, mul_one_div]
    gcongr
    exact abs_le.2 ⟨by linarith [Real.deriv_smoothTransition_nonneg x],
      Real.deriv_smoothTransition_le_two x⟩
  let P (q : ℝ × Y) : Prop := (q.1 < 0 ∧ ∃ i, 1 < m i ∧ q.2 ∈ (T i).image (T i).radius) ∨
    (0 < q.1 ∧ ∃ i, 1 < m' i ∧ q.2 ∈ (T i).image (T i).radius)
  -- late and early points
  have hP {p : ℝ × Y} (hp : p ∈ Z) (hpl : S + l + 1 ≤ |p.1|) : ∃ j, p.2 ∈ (T j).image
      (1 / 2 * (T j).radius) ∧ ∀ᶠ q : ℝ × Y in 𝓝 p, (q.1 < 0 ↔ p.1 < 0) ∧
        (P q ↔ if p.1 < 0 then 1 < m j else 1 < m' j) := by
    obtain ⟨j, hj⟩ := hZ p hp (by linarith)
    have hj0 := (T j).radius_pos
    refine ⟨j, image_subset_image (T j) (by linarith) hj, ?_⟩
    have h2 := eventually_eq_of_mem he hTd (image_subset_image (T j) (by linarith) hj)
    rcases lt_or_ge p.1 0 with h0 | h0
    · filter_upwards [h2, continuous_fst.continuousAt.eventually_lt_const h0] with q hq hq'
      rw [if_pos h0]
      refine ⟨iff_of_true hq' h0, ⟨?_, fun h => .inl ⟨hq', j, h, hq.1⟩⟩⟩
      rintro (⟨-, i, hi, h⟩ | ⟨h, -⟩)
      · obtain rfl := hq.2 _ _ le_rfl h
        exact hi
      · exact absurd h hq'.not_gt
    · have h0' : 0 < p.1 := by
        rw [abs_of_nonneg h0] at hpl
        linarith
      filter_upwards [h2, continuous_fst.continuousAt.eventually_const_lt h0'] with q hq hq'
      rw [if_neg h0.not_gt]
      refine ⟨iff_of_false hq'.not_gt h0.not_gt, ⟨?_, fun h => .inr ⟨hq', j, h, hq.1⟩⟩⟩
      rintro (⟨h, -⟩ | ⟨-, i, hi, h⟩)
      · exact absurd h hq'.not_gt
      · obtain rfl := hq.2 _ _ le_rfl h
        exact hi
  refine ⟨fun q => if P q then φ |q.1| else 1, fun q => ?_, fun p hp => ?_, fun p hp hpS => ?_,
    fun p hp hpS => ?_⟩
  · dsimp only
    split_ifs
    exacts [⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ⟨zero_le_one, le_rfl⟩]
  · rcases lt_or_ge |p.1| (S + l + 1) with h1 | h1
    · refine ⟨fun _ => 1, contDiff_const, fun t => by simpa using by positivity, ?_⟩
      filter_upwards [(continuous_fst.abs.continuousAt).eventually_lt_const h1] with q hq
      rw [hφ1 (le_of_lt hq), ite_self]
    obtain ⟨j, -, h2⟩ := hP hp h1
    by_cases hA : if p.1 < 0 then 1 < m j else 1 < m' j
    · rcases lt_or_ge p.1 0 with h0 | h0
      · refine ⟨_, (hφd (-1) (by simp)).1, (hφd (-1) (by simp)).2, ?_⟩
        filter_upwards [h2] with q hq
        rw [if_pos (hq.2.2 hA), abs_of_neg (hq.1.2 h0), neg_one_mul]
      · refine ⟨_, (hφd 1 (by simp)).1, (hφd 1 (by simp)).2, ?_⟩
        filter_upwards [h2] with q hq
        rw [if_pos (hq.2.2 hA), abs_of_nonneg (not_lt.1 fun h => h0.not_gt (hq.1.1 h)), one_mul]
    · refine ⟨fun _ => 1, contDiff_const, fun t => by simpa using by positivity, ?_⟩
      filter_upwards [h2] with q hq
      exact if_neg fun h => hA (hq.2.1 h)
  · rcases le_or_gt |p.1| (S + l + 1) with h1 | h1
    · dsimp only
      rw [hφ1 h1, ite_self]
    obtain ⟨j, hj, h2⟩ := hP hp h1.le
    refine if_neg fun h => ?_
    have h3 := h2.self_of_nhds.2.1 h
    split_ifs at h3 with h0
    · rw [abs_of_neg h0] at h1
      exact (hpS j).2.1 h3 (by linarith) hj
    · rw [abs_of_nonneg (not_lt.1 h0)] at h1
      exact (hpS j).2.2 h3 (by linarith) hj
  · obtain ⟨i, hi⟩ := not_forall.1 hpS
    have hi0 := (T i).radius_pos
    have h1 : (p.1 < -(S + 2 * l - 2) ∧ 1 < m i ∨ S + 2 * l - 2 < p.1 ∧ 1 < m' i) ∧
        p.2 ∈ (T i).image (T i).radius := by
      simp only [not_and_or, Classical.not_imp, not_not] at hi
      rcases hi with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · have h4 : S + 2 * l < |p.1| := by
          by_contra h
          exact hZr p hp (not_lt.1 h) i h2 (image_subset_image (T i) (by linarith) h3)
        refine ⟨?_, image_subset_image (T i) (by linarith [hr i]) h3⟩
        rcases lt_abs.1 h4 with h5 | h5
        · exact .inr ⟨by linarith, (hk i h2).2⟩
        · exact .inl ⟨by linarith, (hk i h2).1⟩
      · exact ⟨.inl ⟨by linarith, h2⟩, image_subset_image (T i) (by linarith) h4⟩
      · exact ⟨.inr ⟨by linarith, h2⟩, image_subset_image (T i) (by linarith) h4⟩
    have h2 := eventually_eq_of_mem he hTd h1.2
    rcases h1.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · filter_upwards [h2, continuous_fst.continuousAt.eventually_lt_const h3] with q hq hq'
      have h0 : q.1 < 0 := by linarith
      rw [if_pos (.inl ⟨h0, i, h4, hq.1⟩), hφ0 (by rw [abs_of_neg h0]; linarith)]
    · filter_upwards [h2, continuous_fst.continuousAt.eventually_const_lt h3] with q hq hq'
      have h0 : 0 < q.1 := by linarith
      rw [if_pos (.inr ⟨h0, i, h4, hq.1⟩), hφ0 (by rw [abs_of_pos h0]; linarith)]

end SeibergWitten.VortexSurface
