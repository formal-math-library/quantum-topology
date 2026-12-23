/-
Room for fingers of circles on a surface, and discs that cross a circle once.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.PageBands
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# Room for fingers

Fingers of all circles of a family but one shall reach a point of a set and not cross the set.  This
is possible inside an open set off the set and the exceptional circle which the other circles meet
and do not separate, if the point is a limit of it.  Beside the longitude of a frame with an angle
and a least generator there is such an open set for the lower circles.

## Main definitions

* `RefinedNotions.IsFingerRoom`: the open set.
* `RefinedNotions.HasDualDisc`: the boundary of a disc in the manifold crosses a circle once.

## Main results

* `RefinedNotions.IsFingerRoom.mono`: a smaller set.
* `RefinedNotions.IsFingerRoom.map`, `RefinedNotions.HasDualDisc.map`: another surface.
* `RefinedNotions.exists_isFingerRoom_long`: room beside the longitude.
-/

open Set Filter Function Topology FloerAnalysis FurtherProofs.ContactClass
open FloerAnalysis.Surgery (WindingFrame)
open Manifold3 (circleSet)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

/-- The open set `Ω` is *room for fingers* of the circles `a` but `a i₀` to the point `w` off the
set `K`: it misses `K` and `a i₀`, the other circles meet it, no circle separates it, and `w` is a
limit of it. -/
structure IsFingerRoom {S : Type*} [TopologicalSpace S] {n : ℕ} (a : Fin n → Circle → S)
    (i₀ : Fin n) (K : Set S) (w : S) (Ω : Set S) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen Ω
  /-- It misses `K` and the exceptional circle. -/
  disjoint : Disjoint Ω (range (a i₀) ∪ K)
  /-- The circles do not separate it. -/
  isPreconnected : IsPreconnected (Ω \ circleSet a)
  /-- The other circles meet it. -/
  nonempty : ∀ i, i ≠ i₀ → (Ω ∩ range (a i)).Nonempty
  /-- It leads to the point. -/
  mem_closure : w ∈ closure Ω

/-- The circle `c` of a surface placed in a space by `ι` has a *dual disc*: a map of the surface to
the circle which is `1` exactly on `c` turns once along a curve that bounds a disc in the space. -/
def HasDualDisc {S M : Type*} [TopologicalSpace S] [TopologicalSpace M] (ι : S → M)
    (c : Circle → S) : Prop :=
  ∃ (f : C(S, Circle)) (k : C(Circle, S)) (D : C(Metric.closedBall (0 : ℂ) 1, M)),
    (∀ p, f p = 1 ↔ p ∈ range c) ∧ (∀ s, f (k s) = s) ∧
      ∀ (x : Metric.closedBall (0 : ℂ) 1) (s : Circle), (x : ℂ) = s → D x = ι (k s)

/-- Room off a smaller set. -/
theorem IsFingerRoom.mono {S : Type*} [TopologicalSpace S] {n : ℕ} {a : Fin n → Circle → S}
    {i₀ : Fin n} {K K' : Set S} {w : S} {Ω : Set S} (h : IsFingerRoom a i₀ K w Ω) (hK : K' ⊆ K) :
    IsFingerRoom a i₀ K' w Ω :=
  { h with disjoint := h.disjoint.mono_right (union_subset_union_right _ hK) }

section Map

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (e : S ≃ₜ S')

/-- Room on another surface. -/
theorem IsFingerRoom.map {n : ℕ} {a : Fin n → Circle → S} {i₀ : Fin n} {K Ω : Set S} {w : S}
    (h : IsFingerRoom a i₀ K w Ω) :
    IsFingerRoom (fun i => e ∘ a i) i₀ (e '' K) (e w) (e '' Ω) where
  isOpen := e.isOpen_image.2 h.isOpen
  disjoint := by
    rw [range_comp, ← image_union]
    exact (disjoint_image_iff e.injective).2 h.disjoint
  isPreconnected := by
    have h1 : circleSet (fun i => e ∘ a i) = e '' circleSet a := by
      simp only [circleSet, range_comp, image_iUnion]
    rw [h1, ← image_sdiff e.injective]
    exact h.isPreconnected.image e e.continuous.continuousOn
  nonempty i hi := by
    obtain ⟨x, hx, u, rfl⟩ := h.nonempty i hi
    exact ⟨e (a i u), mem_image_of_mem e hx, mem_range_self u⟩
  mem_closure := e.image_closure Ω ▸ mem_image_of_mem e h.mem_closure

/-- The dual disc on another surface. -/
theorem HasDualDisc.map {M : Type*} [TopologicalSpace M] {ι : S → M} {ι' : S' → M} {c : Circle → S}
    (h : HasDualDisc ι c) (hι : ι' ∘ e = ι) : HasDualDisc ι' (e ∘ c) := by
  obtain ⟨f, k, D, hf, hk, hD⟩ := h
  refine ⟨f.comp e.symm, (e : C(S, S')).comp k, D, fun p => ?_, fun s => ?_, fun x s hx => ?_⟩
  · refine (hf _).trans ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (congrArg e hu).trans (e.apply_symm_apply p)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, (e.symm_apply_apply _).symm⟩
  · exact (congrArg f (e.symm_apply_apply _)).trans (hk s)
  · exact (hD x s hx).trans (congrFun hι (k s)).symm

end Map

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {c : Fin d → Circle}

/-- **Room beside the longitude.**  Let a frame with an angle have a least generator, and let the
cores other than the meridian meet the lower circle `i₀`.  The free part of the meridian's band, the
parts of the other bands below the angle `1` and one side of the circle `i₀` make room for fingers
of the other lower circles off the longitude. -/
theorem exists_isFingerRoom_long (hA : IsFrameAngle F i₀ A) (hc : IsLeastTuple F A c)
    (hcore : ∀ j, j ≠ F.μ → ∃ u, F.core j u ∈ range (F.lower i₀)) {t : ℝ} (ht : |t| < 1) :
    ∃ Ω, IsFingerRoom F.lower i₀ (range F.long) (F.band F.μ (F.s₀, t)) Ω := by
  have hπ := Real.pi_pos
  have hs₀ := hA.s₀_mem
  have hband := fun j => (F.isBand j).contMDiff.continuous
  have hlow : ∀ i, IsClosed (range (F.lower i)) := fun i =>
    (isCompact_range (F.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed
  have him : Continuous fun p => (A p : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp A.continuous)
  have hone : ∀ {p}, p ∈ range (F.lower i₀) → (A p : ℂ).im = 0 := fun {p} hp => by
    simp [(hA.eq_one_iff p).2 hp]
  have hnhds : ∀ {j : Fin d} {x : ℝ}, F.band j (x, 0) ∈ range (F.lower i₀) →
      Tendsto (fun y : ℝ => F.band j (y, 0)) (𝓝 x) (𝓝ˢ (range (F.lower i₀))) := fun {j x} h =>
    (((hband j).comp (Continuous.prodMk_left 0)).tendsto x).mono_right (nhds_le_nhdsSet h)
  -- the negative side of the lower circle `i₀`
  have hμA : ∀ x, (A (F.band F.μ (x, 0)) : ℂ).im = Real.sin x := fun x => by
    rw [← F.core_exp, hA.core_self, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hμ0 : F.band F.μ (0, 0) ∈ range (F.lower i₀) := (hA.eq_one_iff _).1 (by
    rw [← F.core_exp, hA.core_self, Circle.exp_zero])
  obtain ⟨V, hV, hVp, hVd, hVev⟩ : ∃ V, IsOpen V ∧ IsPreconnected V ∧
      Disjoint V (range (F.lower i₀) ∪ (range F.long ∪ ⋃ i : {i // i ≠ i₀}, range (F.lower i))) ∧
        ∀ᶠ z in 𝓝ˢ (range (F.lower i₀)), (A z : ℂ).im < 0 → z ∈ V := by
    refine exists_negative_side (F.lower_isSmoothEmbedding i₀) him ?_
      ((hnhds hμ0).frequently ?_) ((hnhds hμ0).frequently ?_) (.union
        (isCompact_range F.isRadius.isSmoothEmbedding.contMDiff.continuous).isClosed
        (isClosed_iUnion_of_finite fun i => hlow i)) (disjoint_union_right.2 ⟨?_,
          disjoint_iUnion_right.2 fun i => F.lower_disjoint i.2.symm⟩)
    · have hre : IsOpen {z | 0 < (A z : ℂ).re} := isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_subtype_val.comp A.continuous))
      filter_upwards [hre.mem_nhdsSet.2 fun p hp => by
        simp [(hA.eq_one_iff p).2 hp]] with z hz
      exact ⟨fun h => (hA.eq_one_iff z).1 (eq_one_of_re_pos hz h), hone⟩
    · simp only [hμA]
      exact (eventually_of_mem (Ioo_mem_nhdsLT (by linarith : -π < 0)) fun x hx =>
        Real.sin_neg_of_neg_of_neg_pi_lt hx.2 hx.1).frequently.filter_mono nhdsWithin_le_nhds
    · simp only [hμA]
      exact (eventually_of_mem (Ioo_mem_nhdsGT hπ) fun x hx =>
        Real.sin_pos_of_mem_Ioo hx).frequently.filter_mono nhdsWithin_le_nhds
    · exact disjoint_left.2 fun p hp ⟨u, hu⟩ => hA.long_notMem u (hu ▸ hp)
  have hVl : ∀ p ∈ V, p ∉ circleSet F.lower ∧ p ∉ range F.long := fun p hp => by
    have h := disjoint_left.1 hVd hp
    simp only [mem_union, not_or] at h
    refine ⟨fun h' => ?_, h.2.1⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    by_cases h0 : i = i₀
    exacts [h.1 (h0 ▸ hi), h.2.2 (mem_iUnion.2 ⟨⟨i, h0⟩, hi⟩)]
  -- near an end on `i₀` the negative part of a core is in this side
  have hend : ∀ {j : Fin d} {x : ℝ}, F.band j (x, 0) ∈ range (F.lower i₀) →
      ∀ᶠ y in 𝓝 x, (A (F.band j (y, 0)) : ℂ).im < 0 → F.band j (y, 0) ∈ V := fun {j x} h =>
    (hnhds h).eventually hVev
  -- the free part of the meridian
  have hfree : ∀ p ∈ Ioo (F.s₀ - 2 * π) 0 ×ˢ Ioo (-1 : ℝ) 1,
      F.band F.μ p ∉ circleSet F.lower ∧ F.band F.μ p ∉ range F.long := fun p hp => by
    have hp2 := abs_lt.2 hp.2
    refine ⟨fun h => ?_, fun ⟨u, hu⟩ => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hA.notMem_level i _ hp.1 (((F.isRadial F.μ).mem_iff i p hp2).1 hi)
    · obtain ⟨k, hk⟩ := (F.eq_of_long_eq hp2 hu).2
      have h1 : (-1 : ℝ) < k := by nlinarith [hp.1.1]
      have h2 : (k : ℝ) < 0 := by nlinarith [hp.1.2, hs₀.1]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 0 := by exact_mod_cast h2
      omega
  -- the negative parts of the other cores
  have hneg : ∀ j : {j // j ≠ F.μ}, ∃ s l r, s ∈ Ioo l r ∧ Circle.exp s = c j ∧ r ≤ l + 2 * π ∧
      F.band j (l, 0) ∈ range (F.lower i₀) ∧ F.band j (r, 0) ∈ range (F.lower i₀) ∧
      ∀ x ∈ Ioo l r, (A (F.band j (x, 0)) : ℂ).im < 0 := fun ⟨j, hj⟩ => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective (c j)
    obtain ⟨u, hu⟩ := hcore j hj
    obtain ⟨z, rfl⟩ := Circle.exp_surjective u
    have hmem : ∀ {x}, (A (F.band j (x, 0)) : ℂ).im = 0 →
        F.band j (x, 0) ∈ range (F.lower i₀) := fun {x} h => (hA.eq_one_iff _).1 <|
      eq_one_of_re_pos ((Complex.mem_slitPlane_iff.1 (mem_slitPlane_of_ne
        (F.core_exp j x ▸ hA.core_ne j hj _))).resolve_right (not_not.2 h)) h
    obtain ⟨l, r, h1, h2, h3, h4, h5⟩ := exists_Ioo_neg
      (F := fun x => (A (F.band j (x, 0)) : ℂ).im)
      (him.comp ((hband j).comp (Continuous.prodMk_left 0))) Real.two_pi_pos
      (fun x => by simp only [(F.isBand j).periodic x 0]) (z := z) (s := s)
      (hone (F.core_exp j z ▸ hu)) (by
        rw [← F.core_exp, hs]
        exact hc.im_neg j hj)
    exact ⟨s, l, r, h1, hs, h4, hmem h2, hmem h3, h5⟩
  choose s l r hs hsc hrl hl hr hlt using hneg
  obtain ⟨e, he⟩ := hc.isCrossingTuple
  have hcross : ∀ j (p : ℝ × ℝ), p ∈ Ioo (l j) (r j) ×ˢ Ioo (-1 : ℝ) 1 → ∀ i,
      (F.band j p ∈ range (F.lower i) ↔ i = e j ∧ p.1 = s j) := fun j p hp i => by
    have hp2 := abs_lt.2 hp.2
    have hrad : F.band j p ∈ range (F.lower i) ↔ F.band j (p.1, 0) ∈ range (F.lower i) := by
      rw [(F.isRadial j).mem_iff i p hp2, (F.isRadial j).mem_iff i (p.1, 0) (by simp)]
    have hsj : F.band j (s j, 0) ∈ range (F.lower (e j)) := by
      rw [← F.core_exp, hsc]
      exact he j
    rw [hrad]
    constructor
    · intro h
      have h1 : Circle.exp p.1 = Circle.exp (s j) := by
        rw [hsc]
        exact hc.eq_of_im_neg j j.2 i _ (F.core_exp j p.1 ▸ h) (F.core_exp j p.1 ▸ hlt j _ hp.1)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
      have h2 : (-1 : ℝ) < m := by nlinarith [hp.1.1, (hs j).2, hrl j]
      have h3 : (m : ℝ) < 1 := by nlinarith [hp.1.2, (hs j).1, hrl j]
      have h2' : (-1 : ℤ) < m := by exact_mod_cast h2
      have h3' : m < 1 := by exact_mod_cast h3
      obtain rfl : m = 0 := by omega
      have h4 : p.1 = s j := by simpa using hm
      refine ⟨by_contra fun hne => disjoint_left.1 (F.lower_disjoint hne) h (h4 ▸ hsj), h4⟩
    · rintro ⟨rfl, h⟩
      exact h ▸ hsj
  have hsec : ∀ j a b, IsPreconnected (F.band j '' (Ioo a b ×ˢ Ioo (-1 : ℝ) 1)) := fun j a b =>
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hband j).continuousOn
  have hsecO : ∀ j a b, IsOpen (F.band j '' (Ioo a b ×ˢ Ioo (-1 : ℝ) 1)) := fun j a b =>
    (F.isBand j).isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp => abs_lt.2 hp.2
  have hμe : e F.μ = i₀ := hA.perm_apply_eq (fun j _ => he j) hc.im_neg
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  set P := F.band F.μ '' (Ioo (F.s₀ - 2 * π) 0 ×ˢ Ioo (-1 : ℝ) 1) with hP
  refine ⟨V ∪ (P ∪ ⋃ j : {j // j ≠ F.μ}, F.band j '' (Ioo (l j) (r j) ×ˢ Ioo (-1 : ℝ) 1)),
    hV.union ((hsecO _ _ _).union (isOpen_iUnion fun j => hsecO _ _ _)), ?_, ?_, fun i hi => ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro p (hp | ⟨q, hq, rfl⟩ | hp) h
    · exact h.elim (fun h => (hVl p hp).1 (mem_iUnion.2 ⟨_, h⟩)) (hVl p hp).2
    · exact h.elim (fun h => (hfree q hq).1 (mem_iUnion.2 ⟨_, h⟩)) (hfree q hq).2
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      rcases h with h | ⟨u, hu⟩
      · exact j.2 (e.injective (((hcross j q hq i₀).1 h).1.symm.trans hμe.symm))
      · exact F.long_notMem_band j q u j.2 (abs_lt.2 hq.2) hu
  · -- the parts of the bands lead to the negative side
    obtain ⟨x, hxV, hx⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hend hμ0)).and
      (Ioo_mem_nhdsLT (max_lt (by linarith [hs₀.2]) (by linarith) :
        max (F.s₀ - 2 * π) (-π) < 0))).exists
    replace hxV := hxV (hμA x ▸ Real.sin_neg_of_neg_of_neg_pi_lt hx.2 ((le_max_right _ _).trans_lt
      hx.1))
    have hxP : F.band F.μ (x, 0) ∈ P :=
      mem_image_of_mem _ ⟨⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩, h0⟩
    refine isPreconnected_of_forall (F.band F.μ (x, 0)) ?_
    rintro p ⟨hp | hp | hp, hpl⟩
    · exact ⟨V, fun q hq => ⟨.inl hq, (hVl q hq).1⟩, hxV, hp, hVp⟩
    · refine ⟨P, ?_, hxP, hp, hsec _ _ _⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨.inr (.inl (mem_image_of_mem _ hq)), (hfree q hq).1⟩
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      have hne : q.1 ≠ s j := fun h => hpl (mem_iUnion.2 ⟨_, (hcross j q hq _).2 ⟨rfl, h⟩⟩)
      -- one part of the band on each side of the crossing
      have key : ∀ a b, Ioo a b ⊆ Ioo (l j) (r j) → s j ∉ Ioo a b → q.1 ∈ Ioo a b →
          (∃ y ∈ Ioo a b, F.band j (y, 0) ∈ V) → ∃ T ⊆ (V ∪ (P ∪ ⋃ j : {j // j ≠ F.μ},
            F.band j '' (Ioo (l j) (r j) ×ˢ Ioo (-1 : ℝ) 1))) \ circleSet F.lower,
              F.band F.μ (x, 0) ∈ T ∧ F.band j q ∈ T ∧ IsPreconnected T := by
        rintro a b hab hsab hqab ⟨y, hy, hyV⟩
        refine ⟨V ∪ F.band j '' (Ioo a b ×ˢ Ioo (-1 : ℝ) 1), ?_, .inl hxV,
          .inr (mem_image_of_mem _ ⟨hqab, hq.2⟩),
          hVp.union _ hyV (mem_image_of_mem _ ⟨hy, h0⟩) (hsec _ _ _)⟩
        rintro _ (hz | ⟨z, hz, rfl⟩)
        · exact ⟨.inl hz, (hVl _ hz).1⟩
        · have hz' : z ∈ Ioo (l j) (r j) ×ˢ Ioo (-1 : ℝ) 1 := ⟨hab hz.1, hz.2⟩
          refine ⟨.inr (.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hz'⟩)), fun h => ?_⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact hsab (((hcross j z hz' i).1 hi).2 ▸ hz.1)
      rcases hne.lt_or_gt with h | h
      · refine key (l j) (s j) (Ioo_subset_Ioo_right (hs j).2.le) (fun h => h.2.false)
          ⟨hq.1.1, h⟩ ?_
        obtain ⟨y, hyV, hy⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hend (hl j))).and
          (Ioo_mem_nhdsGT (hs j).1)).exists
        exact ⟨y, hy, hyV (hlt j y ⟨hy.1, hy.2.trans (hs j).2⟩)⟩
      · refine key (s j) (r j) (Ioo_subset_Ioo_left (hs j).1.le) (fun h => h.1.false) ⟨h, hq.1.2⟩ ?_
        obtain ⟨y, hyV, hy⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hend (hr j))).and
          (Ioo_mem_nhdsLT (hs j).2)).exists
        exact ⟨y, hy, hyV (hlt j y ⟨(hs j).1.trans hy.1, hy.2⟩)⟩
  · obtain ⟨j, rfl⟩ := e.surjective i
    have hj : j ≠ F.μ := fun h => hi (h ▸ hμe)
    have hq : (s ⟨j, hj⟩, (0 : ℝ)) ∈ Ioo (l ⟨j, hj⟩) (r ⟨j, hj⟩) ×ˢ Ioo (-1 : ℝ) 1 := ⟨hs _, h0⟩
    exact ⟨_, .inr (.inr (mem_iUnion.2 ⟨⟨j, hj⟩, mem_image_of_mem _ hq⟩)),
      (hcross ⟨j, hj⟩ _ hq _).2 ⟨rfl, rfl⟩⟩
  · refine closure_mono (subset_union_left.trans subset_union_right) ?_
    have h1 := (F.isBand F.μ).periodic (F.s₀ - 2 * π) t
    rw [sub_add_cancel] at h1
    rw [h1]
    refine map_mem_closure (hband F.μ) (s := Ioo (F.s₀ - 2 * π) 0 ×ˢ Ioo (-1 : ℝ) 1) ?_
      fun q hq => mem_image_of_mem _ hq
    rw [closure_prod_eq, closure_Ioo (by linarith [hs₀.2])]
    exact ⟨⟨le_rfl, by linarith [hs₀.2]⟩, subset_closure (abs_lt.1 ht)⟩

end RefinedNotions

end
