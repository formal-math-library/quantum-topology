import Canon.Lemmas.Skein.SLnCut.SweepEvents
import Canon.Lemmas.Skein.SLnCut.SweepMorse
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The events of a sweep are finitely many

When at the levels of a window the edges leave the vertices across the wall and the critical points
of `x` are nondegenerate, there are only finitely many events.  Also, finitely many points can be
told apart by a smooth function which is constant near each of them.

## Main results

* `Skein.SLnCut.exists_locally_constant_injOn`: the function.
* `Skein.SLnCut.IsSweepWindow.finite_sweepEvents`: finitely many events.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

/-- Finitely many points are told apart by a smooth function which is constant near each of
them. -/
theorem exists_locally_constant_injOn {P : Set Coords} (hP : P.Finite) :
    ∃ g : Coords → ℝ, ContDiff ℝ ∞ g ∧ (∀ p ∈ P, ∀ᶠ q in 𝓝 p, g q = g p) ∧ InjOn g P := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0, contDiff_const, by simp, by simp⟩
  | @insert p P hpP hP ih =>
    obtain ⟨g, hg, hconst, hinj⟩ := ih
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hP.isClosed.isOpen_compl.mem_nhds hpP)
    let β : ContDiffBump p := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
    obtain ⟨r, hr⟩ := (infinite_univ (α := ℝ)).exists_notMem_finset (hP.image g).toFinset
    have hr' : r ∉ g '' P := fun h => hr.2 ((hP.image g).mem_toFinset.2 h)
    have hnear : ∀ᶠ q in 𝓝 p, g q + β q * (r - g q) = r := by
      filter_upwards [β.eventuallyEq_one] with q hq
      simp only [Pi.one_apply] at hq
      rw [hq, one_mul, add_sub_cancel]
    have hfar : ∀ x ∈ P, ∀ᶠ q in 𝓝 x, g q + β q * (r - g q) = g q := fun x hx => by
      have hx' : x ∉ Metric.closedBall p (ε / 2) := fun h => hball
        (Metric.closedBall_subset_ball (by linarith) h) hx
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx'] with q hq
      rw [β.zero_of_le_dist (not_le.1 fun h => hq (Metric.mem_closedBall.2 h)).le, zero_mul,
        add_zero]
    refine ⟨fun q => g q + β q * (r - g q), hg.add (β.contDiff.mul (contDiff_const.sub hg)), ?_, ?_⟩
    · rintro x (rfl | hx)
      · filter_upwards [hnear] with q hq
        rw [hq, hnear.self_of_nhds]
      · filter_upwards [hfar x hx, hconst x hx] with q hq hq'
        rw [hq, hq', (hfar x hx).self_of_nhds]
    · rw [injOn_insert hpP]
      refine ⟨fun x hx y hy h => hinj hx hy ?_, ?_⟩
      · simpa only [(hfar x hx).self_of_nhds, (hfar y hy).self_of_nhds] using h
      · rintro ⟨x, hx, h⟩
        simp only [hnear.self_of_nhds, (hfar x hx).self_of_nhds] at h
        exact hr' ⟨x, hx, h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ} [FiniteDimensional ℝ E] {o : Manifold.Orientation I S}
  {A : Set S} {ech : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : Coords → S × ℝ} {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

namespace IsSweepWindow

variable (hw : IsSweepWindow o A ech ψ χ U K)
include hw

/-- The velocity in coordinates of a circle has the period of the circle. -/
theorem curveCoord_fract {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : IsFramedCurve F univ) (hper : ∀ t, F (t + 1) = F t) {t : ℝ}
    (hr : (F t).proj ∈ range ψ) :
    curveCoord ψ F univ (Int.fract t) = curveCoord ψ F univ t ∧
      (F (Int.fract t)).proj = (F t).proj := by
  have hp : Periodic (fun r => fibreInv ψ (F r).proj) 1 := fun r => by simp only [hper]
  have h0 : F (Int.fract t) = F t := by
    rw [Int.fract]
    simpa using (show Periodic F 1 from hper).sub_int_mul_eq (x := t) ⌊t⌋
  refine ⟨?_, by rw [h0]⟩
  have h1 : HasDerivAt (fun r => fibreInv ψ (F r).proj) (curveCoord ψ F univ (Int.fract t))
      (Int.fract t) :=
    (hw.hasDerivWithinAt_curveCoord hF (mem_univ _) (by rw [h0]; exact hr)).hasDerivAt univ_mem
  have h2 := (hw.hasDerivWithinAt_curveCoord hF (mem_univ t) hr).hasDerivAt univ_mem
  refine HasDerivAt.unique ?_ h2
  have h3 := h1
  rw [Int.fract, sub_eq_add_neg] at h3
  have h4 := h3.comp_add_const t (-(⌊t⌋ : ℝ))
  refine h4.congr_of_eventuallyEq (.of_forall fun r => ?_)
  simpa [sub_eq_add_neg] using ((hp.sub_int_mul_eq (x := r) ⌊t⌋)).symm

/-- The times at which a web is at the levels of the window form a compact set. -/
theorem isCompact_levelTimes [T2Space S] {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Set ℝ} (hF : IsFramedCurve F s) (hs : Icc (0 : ℝ) 1 ⊆ s)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (F t).proj ∈ K) {d : ℝ}
    (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ d → q ∈ U) :
    IsCompact {t ∈ Icc (0 : ℝ) 1 | InLevels ψ U d (F t).proj} := by
  have hFc := hw.isWallChart.isFibreChart
  set L : Set Coords := tsupport χ ∩ (ψ ⁻¹' K ∩ {q : Coords | |q 0| ≤ d})
  have hL : IsCompact L := hw.hasCompactSupport.isCompact.inter_right
    ((hw.isCompact.isClosed.preimage hFc.contMDiff.continuous).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).abs continuous_const))
  have heq : {t ∈ Icc (0 : ℝ) 1 | InLevels ψ U d (F t).proj} =
      Icc (0 : ℝ) 1 ∩ (fun t => (F t).proj) ⁻¹' (ψ '' L) := by
    ext t
    refine ⟨fun ⟨ht, ⟨q, hq, hqt⟩, hd⟩ => ⟨ht, q, ⟨subset_tsupport _ ?_, ?_, ?_⟩, hqt⟩, ?_⟩
    · simp [hw.eq_one q hq]
    · show ψ q ∈ K
      rw [hqt]
      exact hK t ht
    · show |q 0| ≤ d
      rwa [← hqt, hFc.fibreInv_apply] at hd
    · rintro ⟨ht, q, ⟨hq, hqK, hqd⟩, hqt⟩
      have hqt' : ψ q = (F t).proj := hqt
      exact ⟨ht, ⟨q, hmargin q hq hqK hqd, hqt⟩, by rw [← hqt', hFc.fibreInv_apply]; exact hqd⟩
  rw [heq]
  exact isCompact_Icc.of_isClosed_subset ((hF.1.continuousOn.mono hs).preimage_isClosed_of_isClosed
    isClosed_Icc (hL.image hFc.contMDiff.continuous).isClosed) inter_subset_left

/-- **Finitely many events.**  If at the levels the edges leave the vertices across the wall and
the critical points are nondegenerate, there are finitely many events. -/
theorem finite_sweepEvents [T2Space S] {d : ℝ} (hp : IsWebParam n c e)
    (hK : Sigma.fst '' webFrames c e ⊆ K)
    (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ d → q ∈ U)
    (hout : IsOutward ψ U d e) (hnd : IsNondegenerate ψ U d c e) :
    (sweepEvents ψ U d c e).Finite := by
  have hFc := hw.isWallChart.isFibreChart
  set γ : Fin nC ⊕ Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := Sum.elim c e
  set s : Fin nC ⊕ Fin nE → Set ℝ := Sum.elim (fun _ => univ) fun _ => Icc 0 1
  have hfr : ∀ k, IsFramedCurve (γ k) (s k) := Sum.rec (fun i => (hp.1 i).1) fun j => (hp.2.1 j).1
  have hus : ∀ k, UniqueDiffOn ℝ (s k) :=
    Sum.rec (fun _ => uniqueDiffOn_univ) fun _ => uniqueDiffOn_Icc zero_lt_one
  have hIs : ∀ k, Icc (0 : ℝ) 1 ⊆ s k := Sum.rec (fun _ => subset_univ _) fun _ => Subset.rfl
  have hKγ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (γ k t).proj ∈ K := fun k t ht => by
    refine hK (mem_fst_webFrames_iff.2 ?_)
    rcases k with i | j
    exacts [.inl ⟨i, t, rfl⟩, .inr ⟨j, t, ht, rfl⟩]
  set P : Fin nC ⊕ Fin nE → Set ℝ := fun k =>
    {t ∈ Icc (0 : ℝ) 1 | InLevels ψ U d (γ k t).proj ∧ curveCoord ψ (γ k) (s k) t 0 = 0}
  have hP : ∀ k, (P k).Finite := fun k => by
    by_contra hinf
    have hC := hw.isCompact_levelTimes (hfr k) (hIs k) (hKγ k) hmargin
    obtain ⟨t, ⟨ht, hl⟩, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hC
      fun t ht => ⟨ht.1, ht.2.1⟩
    have hr : (γ k t).proj ∈ range ψ := image_subset_range _ _ hl.1
    have hcc : ContinuousWithinAt (fun r => curveCoord ψ (γ k) (s k) r 0) (s k) t :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.comp_continuousWithinAt
        (hw.continuousWithinAt_curveCoord (hfr k) (hus k) (hIs k ht) hr)
    have hfreq : ∃ᶠ r in 𝓝[≠] t, r ∈ P k := accPt_iff_frequently_nhdsNE.1 hacc
    have h0 : curveCoord ψ (γ k) (s k) t 0 = 0 := by
      by_contra hne
      obtain ⟨r, hr, hr'⟩ := (hfreq.and_eventually (eventually_nhdsWithin_of_eventually_nhds
        (eventually_nhdsWithin_iff.1 (hcc.eventually_ne hne)))).exists
      exact hr' (hIs k hr.1) hr.2.2
    have hst : s k ∈ 𝓝 t := by
      rcases k with i | j
      · exact univ_mem
      · refine Icc_mem_nhds (lt_of_le_of_ne ht.1 fun h => ?_) (lt_of_le_of_ne ht.2 fun h => ?_)
        · subst h
          refine absurd (hout (j, false) hl) (not_lt.2 (le_of_eq ?_))
          show endSign false * derivWithin (coordX ψ (e j)) (Icc 0 1) 0 = 0
          rw [hw.derivWithin_coordX (hp.2.1 j).1 (hus (.inr j)) (by simp) hr]
          exact (congrArg (_ * ·) h0).trans (mul_zero _)
        · subst h
          refine absurd (hout (j, true) hl) (not_lt.2 (le_of_eq ?_))
          show endSign true * derivWithin (coordX ψ (e j)) (Icc 0 1) 1 = 0
          rw [hw.derivWithin_coordX (hp.2.1 j).1 (hus (.inr j)) (by simp) hr]
          exact (congrArg (_ * ·) h0).trans (mul_zero _)
    have hd0 : deriv (coordX ψ (γ k)) t = 0 := by rw [hw.deriv_coordX (hfr k) hst hr, h0]
    have h2 : deriv (deriv (coordX ψ (γ k))) t ≠ 0 := by
      rcases k with i | j
      · exact hnd.1 i t hl hd0
      · refine hnd.2 j t ?_ hl hd0
        have h' := mem_interior_iff_mem_nhds.2 hst
        simp only [s, Sum.elim_inr, interior_Icc] at h'
        exact h'
    have hev : ∀ᶠ r in 𝓝 t, (γ k r).proj ∈ range ψ ∧ s k ∈ 𝓝 r :=
      Filter.Eventually.and ((((hfr k).1.continuousOn t (hIs k ht)).continuousAt
        hst).preimage_mem_nhds (hFc.isOpen_range.mem_nhds hr)) (eventually_mem_nhds_iff.2 hst)
    obtain ⟨r, hr, hr1, hr2, hr3⟩ := (hfreq.and_eventually
      (((differentiableAt_of_deriv_ne_zero h2).hasDerivAt.eventually_ne (c := 0) h2).and
        (eventually_nhdsWithin_of_eventually_nhds hev))).exists
    exact hr1 (by rw [hw.deriv_coordX (hfr k) hr3 hr2]; exact hr.2.2)
  refine ((((finite_iUnion fun k => (hP k).image fun t => fibreInv ψ (γ k t).proj)).union
    (finite_range fun x => fibreInv ψ (endFrame e x).proj))).subset ?_
  rintro q ⟨hq, hqd, hev⟩
  have hl : ∀ p, p = ψ q → InLevels ψ U d p := fun p hp =>
    ⟨⟨q, hq, hp.symm⟩, by rw [hp, hFc.fibreInv_apply]; exact hqd⟩
  rcases hev with ⟨i, t, ht, h0⟩ | ⟨j, t, ht, htq, h0⟩ | ⟨x, hx⟩
  · have hr : (c i t).proj ∈ range ψ := ⟨q, ht.symm⟩
    obtain ⟨h1, h2⟩ := hw.curveCoord_fract (hp.1 i).1 (hp.1 i).2.1 hr
    refine .inl (mem_iUnion.2 ⟨.inl i, Int.fract t,
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hl _ (h2.trans ht), ?_⟩, ?_⟩)
    · show curveCoord ψ (c i) univ (Int.fract t) 0 = 0
      rw [h1, ← hw.deriv_coordX (hp.1 i).1 univ_mem hr]
      exact h0
    · show fibreInv ψ (c i (Int.fract t)).proj = q
      rw [h2, ht, hFc.fibreInv_apply]
  · refine .inl (mem_iUnion.2 ⟨.inr j, t, ⟨Ioo_subset_Icc_self ht, hl _ htq, ?_⟩, ?_⟩)
    · show curveCoord ψ (e j) (Icc 0 1) t 0 = 0
      rw [← hw.deriv_coordX (hp.2.1 j).1 (Icc_mem_nhds ht.1 ht.2) ⟨q, htq.symm⟩]
      exact h0
    · show fibreInv ψ (e j t).proj = q
      rw [htq, hFc.fibreInv_apply]
  · exact .inr ⟨x, by simp only [hx, hFc.fibreInv_apply]⟩

end IsSweepWindow

end Skein.SLnCut
