/-
Values of functions on the regions of a curve pair near the curves.
-/
import Canon.Lemmas.Sutured.Decomposition.Layout

/-!
# Values near curves

A function on the regions of a curve pair may take one value at all nearby points off the curves,
and then extends across.  Near a point of the curves there are only the regions with the point in
their closure.  For a part of colour `b` all regions inside that come near the frontier of the
region along an added curve of colour `b` have value zero, also where an old curve crosses it.

## Main definition and results

* `FloerAnalysis.Cells.CurvePair.nearValue`: the value of all nearby points off the curves.
* `FloerAnalysis.Cells.CurvePair.eventually_mem_closure_regionOf`: the regions near a point.
* `FloerAnalysis.Cells.CurvePair.Refinement.IsBounded.apply_eq_zero_of_closure`: zero near the
  free edges.
-/

noncomputable section

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold

namespace FloerAnalysis.Cells.CurvePair

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
  (P : CurvePair S n)

open Classical in
/-- The value that `f` takes at all points off the curves near `q`, zero if there is none. -/
def nearValue (f : S → ℤ) (q : S) : ℤ :=
  if h : ∃ m, ∀ᶠ r in 𝓝 q, r ∈ P.off → f r = m then h.choose else 0

variable {P}

/-- A value at all nearby points is the near value. -/
theorem nearValue_eq {f : S → ℤ} {q : S} {m : ℤ} (h : ∀ᶠ r in 𝓝 q, r ∈ P.off → f r = m) :
    P.nearValue f q = m := by
  have hex : ∃ m, ∀ᶠ r in 𝓝 q, r ∈ P.off → f r = m := ⟨m, h⟩
  rw [nearValue, dif_pos hex]
  obtain ⟨r, hr, hro⟩ := ((mem_closure_iff_frequently.1 (P.dense_off q)).and_eventually
    (hex.choose_spec.and h)).exists
  exact (hro.1 hr).symm.trans (hro.2 hr)

/-- Where there is a value at all nearby points the near value is locally constant. -/
theorem eventually_nearValue_eq {f : S → ℤ} {q : S} {m : ℤ}
    (h : ∀ᶠ r in 𝓝 q, r ∈ P.off → f r = m) : ∀ᶠ r in 𝓝 q, P.nearValue f r = m := by
  filter_upwards [h.eventually_nhds] with r hr using nearValue_eq hr

/-- Only regions with the point in their closure come near it. -/
theorem eventually_mem_closure_regionOf (q : S) :
    ∀ᶠ r in 𝓝 q, r ∈ P.off → q ∈ closure (P.regionOf r) := by
  by_cases hq : q ∈ P.off
  · filter_upwards [(P.isOpen_regionOf q).mem_nhds (mem_connectedComponentIn hq)] with r hr _
    refine subset_closure ?_
    rw [regionOf, ← connectedComponentIn_eq hr]
    exact mem_connectedComponentIn hq
  obtain ⟨T⟩ := P.nonempty_star (y := q) (by
    by_contra h
    rw [mem_union, not_or] at h
    exact hq (P.mem_off_iff.2 (Bool.forall_bool.2 h)))
  filter_upwards [T.chart.open_source.mem_nhds T.mem_source] with r hr hro
  have hz : T.chart r ∈ ball (0 : ℂ) 1 := T.target_eq ▸ T.chart.map_source hr
  obtain ⟨p, hp, hzp⟩ := (T.mem_off_iff _ hz).1 (by rwa [T.chart.left_inv hr])
  have hsub : T.chart.symm '' p.1 ⊆ P.regionOf r := by
    refine ((T.convex_fst p hp).isPreconnected.image _ (T.chart.continuousOn_symm.mono fun w hw =>
      T.mem_target (T.subset_ball p hp hw))).subset_connectedComponentIn
        ⟨_, hzp, T.chart.left_inv hr⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (T.mem_off_iff w (T.subset_ball p hp hw)).2 ⟨p, hp, hw⟩
  refine closure_mono hsub (mem_closure_iff_frequently.2 ?_)
  have h0 : (0 : ℂ) ∈ T.chart.target := T.mem_target (mem_ball_self one_pos)
  have h := (T.chart.continuousAt_symm h0).tendsto.frequently_map _
    (q := fun x => x ∈ T.chart.symm '' p.1) (fun w hw => mem_image_of_mem _ hw)
    (mem_closure_iff_frequently.1 (T.zero_mem_closure p hp))
  rwa [T.symm_zero] at h

/-- At a crossing in the closure of a region there are points in that closure as near as one
likes on the curve of either family, off the crossings. -/
theorem exists_mem_closure_of_crossing {q r : S} (hq : q ∈ P.crossings)
    (hqr : q ∈ closure (P.regionOf r)) (c : Bool) {i : Fin n} (hi : q ∈ range (P.curve c i)) :
    ∃ p ∈ closure (P.regionOf r), p ∈ range (P.curve c i) ∧ p ∉ P.union (!c) := by
  set F := P.frame ⟨q, hq⟩
  have hqs : q ∈ F.chart.source :=
    mem_of_eq_of_mem F.symm_zero.symm
      (F.chart.map_target (F.target_eq ▸ mem_ball_self one_pos))
  obtain ⟨s, hs, hss⟩ := ((mem_closure_iff_frequently.1 hqr).and_eventually
    (F.chart.open_source.mem_nhds hqs)).exists
  have hso : s ∈ P.off := connectedComponentIn_subset _ _ hs
  have hz : F.chart s ∈ ball (0 : ℂ) 1 := F.target_eq ▸ F.chart.map_source hss
  obtain ⟨h1, h2⟩ := F.mem_union_iff _ hz
  rw [F.chart.left_inv hss] at h1 h2
  obtain ⟨him, hre⟩ : (F.chart s).im ≠ 0 ∧ (F.chart s).re ≠ 0 :=
    ⟨fun h => P.mem_off_iff.1 hso false (h1.2 h), fun h => P.mem_off_iff.1 hso true (h2.2 h)⟩
  set z := F.chart s
  -- the foot of the point on the axis of the family
  set a : ℂ := if c then (z.im : ℂ) * Complex.I else (z.re : ℂ)
  have hna : ‖a‖ ≤ ‖z‖ := by
    simp only [a]; cases c <;> simp [Complex.abs_re_le_norm, Complex.abs_im_le_norm]
  have hab : a ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    exact hna.trans_lt hz
  set G := fun t : ℝ => (1 - t : ℂ) * z + (t : ℂ) * a
  have hG : ∀ t ∈ Ico (0 : ℝ) 1, G t ∈ ball (0 : ℂ) 1 ∧ (G t).im ≠ 0 ∧ (G t).re ≠ 0 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff] at hz ⊢
      refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hz
      rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le), Real.norm_of_nonneg ht.1]
      nlinarith [mul_le_mul_of_nonneg_left hna ht.1]
    · have h1t : (1 : ℝ) - t ≠ 0 := (sub_pos.2 ht.2).ne'
      simp only [G, a]
      cases c <;> simp [Complex.mul_im, Complex.mul_re, h1t, him, hre] <;>
        intro h <;> first
          | exact him (by nlinarith) | exact hre (by nlinarith)
  have hcont : Continuous G := by fun_prop
  have hsub : (fun t => F.chart.symm (G t)) '' Ico (0 : ℝ) 1 ⊆ P.regionOf r := by
    rw [regionOf, connectedComponentIn_eq hs]
    refine (isPreconnected_Ico.image _ ((F.chart.continuousOn_symm.comp hcont.continuousOn
      fun t ht => F.target_eq ▸ (hG t ht).1))).subset_connectedComponentIn
        ⟨0, left_mem_Ico.2 one_pos, by simp [G, z, F.chart.left_inv hss]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k1, k2⟩ := F.mem_union_iff _ (hG t ht).1
    exact P.mem_off_iff.2 (Bool.forall_bool.2
      ⟨fun h => (hG t ht).2.1 (k1.1 h), fun h => (hG t ht).2.2 (k2.1 h)⟩)
  have hG1 : G 1 = a := by simp [G]
  have ha1 : F.chart.symm a ∈ closure (P.regionOf r) := by
    refine closure_mono hsub (mem_closure_of_tendsto (b := 𝓝[<] (1 : ℝ))
      (f := fun t => F.chart.symm (G t)) ?_ ?_)
    · have hc := (F.chart.continuousAt_symm (F.target_eq ▸ hab)).tendsto.comp
        (hcont.tendsto' 1 a hG1)
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using ⟨t, Ioo_subset_Ico_self ht, rfl⟩
  obtain ⟨k1, k2⟩ := F.mem_union_iff _ hab
  refine ⟨_, ha1, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hi
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    obtain ⟨hidx, -⟩ := P.eq_of_path_eq
      ((show P.path c i θ = q from ht).trans (F.path_angle c).symm)
    rw [hidx]
    cases c
    · have h := F.symm_dir 0 z.re (lt_of_le_of_lt (Complex.abs_re_le_norm _) (mem_ball_zero_iff.1 hz))
      simp only [a, Bool.false_eq_true, if_false]
      rw [show ((z.re : ℂ)) = (z.re : ℂ) * dir 0 by simp [dir], h]
      exact ⟨_, rfl⟩
    · have h := F.symm_dir 1 z.im (lt_of_le_of_lt (Complex.abs_im_le_norm _) (mem_ball_zero_iff.1 hz))
      simp only [a, if_true]
      rw [show ((z.im : ℂ)) * Complex.I = (z.im : ℂ) * dir 1 by simp [dir, show (1 : ZMod 4).val = 1 from rfl], h]
      exact ⟨_, rfl⟩
  · cases c
    · exact fun h => hre (by simpa [a] using k2.1 h)
    · exact fun h => him (by simpa [a] using k1.1 h)

namespace Refinement.IsBounded

variable {P₀ : CurvePair S d} {W Reg : Set S} {R : Refinement P₀ P W} (hR : R.IsBounded Reg)
include hR

/-- **Zero near the free edges.**  A part of colour `b` vanishes on every region inside with a
point of an added curve of colour `b` in its closure. -/
theorem apply_eq_zero_of_closure {f : S → ℤ} (hf : P₀.IsRegionConstant f) {b : Bool}
    (hpart : hR.layout.IsPart b (hR.layout.restrict (P.dartValue f))) (hfW : ∀ q ∈ W, f q = 0)
    {r q : S} (hr : r ∈ P.off) (hrin : r ∈ Reg) (hq : q ∈ closure (P.regionOf r))
    (hqb : q ∈ P.union b) (hqb₀ : q ∉ P₀.union b) : f r = 0 := by
  obtain ⟨p, hp, hpb, hp₀⟩ : ∃ p ∈ closure (P.regionOf r), p ∈ P.union b ∧ p ∈ P₀.off := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hqb
    have hxi : i ∉ range (R.index b) := by
      rintro ⟨k, rfl⟩
      exact hqb₀ (mem_iUnion.2 ⟨k, by rwa [← R.curve_eq]⟩)
    have key : ∀ p ∈ range (P.curve b i), p ∉ P.union (!b) → p ∈ P₀.off := by
      rintro _ ⟨t, rfl⟩ hp
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
      refine P₀.mem_off_iff.2 fun c hc => ?_
      by_cases hcb : c = b
      · exact R.notMem_union_of_notMem_range hxi θ (hcb ▸ hc)
      · exact hp (Bool.eq_not.2 hcb ▸ R.union_subset c hc)
    by_cases hc : q ∈ P.union (!b)
    · obtain ⟨p, hp, hpi, hpo⟩ := exists_mem_closure_of_crossing (P := P) (q := q)
        (by cases b; exacts [⟨hqb, hc⟩, ⟨hc, hqb⟩]) hq b hi
      exact ⟨p, hp, mem_iUnion.2 ⟨i, hpi⟩, key p hpi hpo⟩
    · exact ⟨q, hq, hqb, key q hi hc⟩
  have hpR : p ∈ Reg :=
    hR.isClosed.closure_subset (closure_mono (fun s hs => (hR.mem_iff_of_mem_regionOf hr hs).2 hrin)
      hp)
  have hfr : p ∈ frontier Reg := ⟨subset_closure hpR, fun hi =>
    P₀.mem_off_iff.1 hp₀ b (hR.interior_old p hi b hpb)⟩
  obtain ⟨s, hs, hsn⟩ := ((mem_closure_iff_frequently.1 hp).and_eventually
    ((P₀.isOpen_regionOf p).mem_nhds (mem_connectedComponentIn hp₀))).exists
  rw [← hR.apply_eq_zero_of_free hf hpart hfW hfr hp₀ hpb, ← hf p hp₀ s hsn]
  exact ((R.isRegionConstant hf) r hr s hs).symm

end Refinement.IsBounded

end FloerAnalysis.Cells.CurvePair
