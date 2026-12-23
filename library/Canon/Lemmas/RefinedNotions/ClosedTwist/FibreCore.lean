/-
A fibre of a surgery on a binding less the core of a twist is connected.
-/
import Canon.Lemmas.CircleFibration.CoverCohomology
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.RefinedNotions.ClosedTwist.TubeLifts
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.CircleBundle
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Fibration
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PositiveTwist
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Fibres less the core of a twist

Each piece of a page less the core of a twist annulus reaches the binding.  So, if the binding is
connected, the page less the core is connected.  The fibres of a surgery on the binding are also
connected, and off a solid torus they are the pages.  So a fibre less the core is connected.

## Main results

* `RefinedNotions.ClosedTwist.isPreconnected_page_diff`: the page less the core.
* `RefinedNotions.ClosedTwist.isConnected_fibration`: the fibres of a surgery on a binding.
* `RefinedNotions.ClosedTwist.isConnected_fibration_diff`: the fibre less the core.
-/

open Set Function Filter Topology Metric Bundle FloerAnalysis HeegaardFloer
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.ClosedTwist

section Page

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {ρ : M → ℂ}

/-- A closed set off the closed solid torus of radius `r` is off a larger one. -/
theorem exists_lt_forall_notMem (T : Knot.Tube K) {Q : Set M} (hQ : IsClosed Q) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → T 0 p ∉ Q) :
    ∃ R > r, ∀ p : ℝ × ℂ, ‖p.2‖ < R → T 0 p ∉ Q := by
  obtain ⟨u, v, -, hv, hu, hrv, huv⟩ := generalized_tube_lemma (s := Icc 0 (2 * π))
    (t := closedBall (0 : ℂ) r) isCompact_Icc (isCompact_closedBall _ _)
    (hQ.isOpen_compl.preimage (T.continuous 0)) fun p hp => h p (mem_closedBall_zero_iff.1 hp.2)
  obtain ⟨δ, hδ, hδv⟩ := (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hv hrv
  rw [thickening_closedBall hδ hr] at hδv
  refine ⟨δ + r, lt_add_of_pos_left r hδ, fun p hp => ?_⟩
  obtain ⟨s, hs, k, hk⟩ : ∃ s ∈ Icc 0 (2 * π), ∃ k : ℤ, p.1 = s + k * (2 * π) := by
    refine ⟨toIcoMod Real.two_pi_pos 0 p.1, ?_, toIcoDiv Real.two_pi_pos 0 p.1, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 p.1
      rw [zero_add] at this
      exact Ico_subset_Icc_self this
    · rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  have h1 := huv (a := (s, p.2)) ⟨hu hs, hδv (mem_ball_zero_iff.2 hp)⟩
  rwa [show T 0 p = T 0 (s, p.2) from (congrArg (fun t => T 0 (t, p.2)) hk).trans
    (T.apply_add_int_mul 0 s k p.2)]

variable [IsManifold (𝓡 3) ∞ M]

/-- The core of a twist annulus is compact. -/
theorem isCompact_core {o : Manifold.Orientation (𝓡 3) M} {A : ℂ → M}
    (hA : IsTwistAnnulus o K ρ A) : IsCompact (A '' sphere 0 (3 / 2)) :=
  (isCompact_sphere _ _).image_of_continuousOn (hA.contMDiffOn.continuousOn.mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    constructor <;> norm_num [hz])

/-- **A page less the core of a twist annulus** is connected. -/
theorem isPreconnected_page_diff [T2Space M] (hT : Manifold3.IsPageFramed K ρ T)
    {o : Manifold.Orientation (𝓡 3) M} {A : ℂ → M} (hA : IsTwistAnnulus o K ρ A) :
    IsPreconnected (({q | ρ q = -1} \ K.carrier) \ A '' sphere 0 (3 / 2)) := by
  set P := ({q | ρ q = -1} \ K.carrier) \ A '' sphere 0 (3 / 2)
  have hK : ∀ p : ℝ × ℂ, T 0 p ∈ K.carrier ↔ p.2 = 0 := fun p => by
    rw [K.carrier_eq_range, T.apply_mem_range_core_iff]
  obtain ⟨R, hR, hRQ⟩ := exists_lt_forall_notMem T (isCompact_core hA).isClosed le_rfl
    fun p hp ⟨z, hz, hzp⟩ => (hA.mapsTo (x := z) (by
      rw [mem_sphere_zero_iff_norm] at hz
      constructor <;> norm_num [hz])).2 (hzp ▸ (hK p).2 (norm_le_zero_iff.1 hp))
  -- the ring about the binding
  set N := (fun q : ℝ × ℝ => T 0 (q.1, -(q.2 : ℂ))) '' (univ ×ˢ Ioo 0 R)
  have hN : IsPreconnected N := (isPreconnected_univ.prod isPreconnected_Ioo).image _
    ((T.continuous 0).comp (by fun_prop)).continuousOn
  have hNP : N ⊆ P := by
    rintro _ ⟨q, ⟨-, h0, h1⟩, rfl⟩
    have h2 : ‖-(q.2 : ℂ)‖ = q.2 := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have h3 : (q.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    refine ⟨⟨?_, fun h => neg_ne_zero.2 h3 ((hK _).1 h)⟩, hRQ _ (h2.trans_lt h1)⟩
    rw [mem_ofPred_eq, hT 0 _ _ (neg_ne_zero.2 h3), h2, neg_div, div_self h3]
  refine isPreconnected_of_forall (T 0 (0, -((R / 2 : ℝ) : ℂ))) fun q hq => ⟨_,
    connectedComponentIn_subset P q, ?_, mem_connectedComponentIn hq,
      isPreconnected_connectedComponentIn⟩
  obtain ⟨x, hx, hxK⟩ := hA.nonempty_closure_inter q hq
  rw [K.carrier_eq_range] at hxK
  obtain ⟨t, rfl⟩ := hxK
  obtain ⟨y, ⟨p, hp, rfl⟩, hy⟩ := mem_closure_iff.1 hx (T 0 '' {p | ‖p.2‖ < R})
    (T.isOpenMap 0 _ (isOpen_lt (by fun_prop) continuous_const))
    ⟨(t, 0), by simpa using hR, T.core 0 t⟩
  have hyP := connectedComponentIn_subset P q hy
  have hp0 : p.2 ≠ 0 := fun h => hyP.1.2 ((hK p).2 h)
  have hpN : T 0 p ∈ N := by
    have h1 : p.2 / (‖p.2‖ : ℂ) = -1 := (hT 0 p.1 p.2 hp0).symm.trans hyP.1.1
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp0)), neg_one_mul] at h1
    exact ⟨(p.1, ‖p.2‖), ⟨mem_univ _, norm_pos_iff.2 hp0, hp⟩, congrArg (fun w => T 0 (p.1, w))
      h1.symm⟩
  rw [connectedComponentIn_eq (F := P) hy]
  exact hN.subset_connectedComponentIn hpN hNP
    ⟨(0, R / 2), ⟨mem_univ _, half_pos hR, half_lt_self hR⟩, rfl⟩

/-- A page with a twist annulus is connected. -/
theorem isPreconnected_page [T2Space M] (hT : Manifold3.IsPageFramed K ρ T)
    {o : Manifold.Orientation (𝓡 3) M} {A : ℂ → M} (hA : IsTwistAnnulus o K ρ A) :
    IsPreconnected ({q | ρ q = -1} \ K.carrier) := by
  refine (isPreconnected_page_diff hT hA).subset_closure sdiff_subset fun q hq => ?_
  by_cases hqA : q ∈ A '' sphere 0 (3 / 2)
  · obtain ⟨z, hz, rfl⟩ := hqA
    rw [mem_sphere_zero_iff_norm] at hz
    have hn : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * z‖ = t * (3 / 2) := fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hz]
    have hU : ∀ t ∈ Ico (1 : ℝ) 2, (t : ℂ) * z ∈ {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} := fun t ht => by
      rw [mem_ofPred_eq, hn t (one_pos.trans_le ht.1)]
      constructor <;> linarith [ht.1, ht.2]
    have h1 : ContinuousWithinAt (fun t : ℝ => A (t * z)) (Ioo 1 2) 1 :=
      ((hA.contMDiffOn.continuousOn.comp (by fun_prop) hU) 1 ⟨le_rfl, one_lt_two⟩).mono
        Ioo_subset_Ico_self
    have h2 := h1.mem_closure (by rw [closure_Ioo one_lt_two.ne]; exact ⟨le_rfl, one_le_two⟩)
      (t := ({q | ρ q = -1} \ K.carrier) \ A '' sphere 0 (3 / 2)) fun t ht =>
        ⟨hA.mapsTo (hU t (Ioo_subset_Ico_self ht)), fun ⟨w, hw, hwt⟩ => by
          rw [mem_sphere_zero_iff_norm] at hw
          have h3 := congrArg norm (hA.injOn (by constructor <;> norm_num [hw])
            (hU t (Ioo_subset_Ico_self ht)) hwt)
          rw [hw, hn t (one_pos.trans ht.1)] at h3
          linarith [ht.1]⟩
    simpa using h2
  · exact subset_closure ⟨hq, hqA⟩

end Page

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {ρ : X.carrier → ℂ}

/-- The identification backwards is continuous off the knot. -/
theorem continuousAt_toBase_symm (D : DualTube X X' T) {x : X.carrier} (hx : x ∉ range (K 0)) :
    ContinuousAt D.toBase.symm x :=
  (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (D.isLocalDiffeomorphAt_toBase (by
    rwa [← D.toBase_mem_core_iff, D.toBase.apply_symm_apply]))).continuousAt

/-- **A fibre of the surgered manifold less a closed set of the page** off the tube is connected if
the fibre and the page less the set are. -/
theorem isConnected_fibre_diff (D : DualTube X X' T) (hT : Manifold3.IsPageFramed K ρ T)
    {f : X'.carrier → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hf : ∀ y, D.toBase y ∉ T.closedTube → f y = ρ (D.toBase y))
    (hF : IsPreconnected {y | f y = u}) {C : Set X.carrier} (hC : IsClosed C)
    (hCT : ∀ x ∈ C, x ∉ T.closedTube) (hP : IsPreconnected (({x | ρ x = u} \ range (K 0)) \ C)) :
    IsConnected ({y | f y = u} \ D.toBase ⁻¹' C) := by
  classical
  obtain ⟨R, hR, hRC⟩ := exists_lt_forall_notMem T hC zero_le_one
    fun p hp h => hCT _ h (T.apply_mem_closedTube_iff.2 hp)
  have hsymm : ∀ x, D.toBase (D.toBase.symm x) = x := D.toBase.apply_symm_apply
  -- a ring about the solid torus
  set N := (fun q : ℝ × ℝ => T 0 (q.1, (q.2 : ℂ) * u)) '' (univ ×ˢ Ioo 1 R)
  have hN : IsPreconnected N := (isPreconnected_univ.prod isPreconnected_Ioo).image _
    ((T.continuous 0).comp (by fun_prop)).continuousOn
  have hNP : ∀ x ∈ N, (ρ x = u ∧ x ∉ range (K 0) ∧ x ∉ C) ∧ x ∉ T.closedTube := by
    rintro _ ⟨q, ⟨-, h0, h1⟩, rfl⟩
    have hq : (0 : ℝ) < q.2 := one_pos.trans h0
    have h2 : ‖(q.2 : ℂ) * u‖ = q.2 := by
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hq.le]
    have h3 : (q.2 : ℂ) * u ≠ 0 := norm_ne_zero_iff.1 (h2.trans_ne hq.ne')
    refine ⟨⟨?_, fun h => h3 (T.apply_mem_range_core_iff.1 h), hRC _ (h2.trans_lt h1)⟩, fun h => ?_⟩
    · rw [hT 0 _ _ h3, h2, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hq.ne')]
    · exact ((T.apply_mem_closedTube_iff.1 h).trans_lt' (h0.trans_eq h2.symm)).false
  have hmem : ∀ x ∈ T 0 '' {p | ‖p.2‖ < R}, x ∉ T.closedTube → ρ x = u → x ∈ N := by
    rintro _ ⟨p, hp, rfl⟩ h1 h2
    have h3 : 1 < ‖p.2‖ := not_le.1 fun h => h1 (T.apply_mem_closedTube_iff.2 h)
    have h4 : p.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans h3)
    have h5 : p.2 / (‖p.2‖ : ℂ) = u := (hT 0 p.1 p.2 h4).symm.trans h2
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h4)), mul_comm] at h5
    exact ⟨(p.1, ‖p.2‖), ⟨mem_univ _, h3, hp⟩, congrArg (fun w => T 0 (p.1, w)) h5.symm⟩
  have hO : IsOpen (T 0 '' {p | ‖p.2‖ < R}) :=
    T.isOpenMap 0 _ (isOpen_lt (by fun_prop) continuous_const)
  have hO' : IsOpen (D.tube 0 '' {p | ‖p.2‖ < R}) :=
    D.tube.isOpenMap 0 _ (isOpen_lt (by fun_prop) continuous_const)
  have hbase : ∀ y ∈ D.tube 0 '' {p | ‖p.2‖ < R}, D.toBase y ∈ T 0 '' {p | ‖p.2‖ < R} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', h1, h2⟩ := (D.exists_norm_eq_iff _ _).1 ⟨p, rfl, rfl⟩
    exact ⟨p', h1.trans_lt hp, h2⟩
  set W := {y | f y = u} \ D.toBase ⁻¹' C
  have hNW : ∀ x ∉ T.closedTube, ρ x = u → x ∉ C → D.toBase.symm x ∈ W := fun x h1 h2 h3 => by
    refine ⟨?_, ?_⟩
    · rw [mem_ofPred_eq, hf _ (by rwa [hsymm]), hsymm, h2]
    · rwa [mem_preimage, hsymm]
  set n := T 0 (0, (((1 + R) / 2 : ℝ) : ℂ) * u)
  have hn : n ∈ N :=
    ⟨(0, (1 + R) / 2), ⟨mem_univ _, by constructor <;> simp only <;> linarith⟩, rfl⟩
  have hnW : D.toBase.symm n ∈ W := hNW n (hNP n hn).2 (hNP n hn).1.1 (hNP n hn).1.2.2
  refine ⟨⟨_, hnW⟩, isPreconnected_of_forall_constant fun g hg => ?_⟩
  -- the values on the ring
  have hgN : ∀ x ∈ N, g (D.toBase.symm x) = g (D.toBase.symm n) := fun x hx =>
    hN.constant (f := g ∘ D.toBase.symm) (hg.comp (fun z hz =>
      (continuousAt_toBase_symm D (hNP z hz).1.2.1).continuousWithinAt) fun z hz =>
        hNW z (hNP z hz).2 (hNP z hz).1.1 (hNP z hz).1.2.2) hx hn
  suffices h : ∀ y ∈ W, g y = g (D.toBase.symm n) from
    fun y hy z hz => (h y hy).trans (h z hz).symm
  have hnT : ∀ x ∈ N, D.toBase.symm x ∉ D.tube.closedTube := fun x hx h => (hNP x hx).2 (by
    rwa [← D.toBase_mem_closedTube_iff, hsymm] at h)
  intro y hy
  by_cases hyT : y ∈ D.tube.closedTube
  · -- the solid torus
    have hOC : ∀ z ∈ D.tube 0 '' {p | ‖p.2‖ < R}, D.toBase z ∉ C := fun z hz => by
      obtain ⟨p, hp, h⟩ := hbase z hz
      exact h ▸ hRC p hp
    have hcase : ∀ z ∈ D.tube 0 '' {p | ‖p.2‖ < R}, f z = u →
        (if z ∈ D.tube.closedTube then g z else g (D.toBase.symm n)) = g z := fun z hz hzu => by
      split_ifs with h
      · rfl
      · have h1 : D.toBase z ∉ T.closedTube := fun h' => h ((D.toBase_mem_closedTube_iff z).1 h')
        have h2 := hgN _ (hmem _ (hbase z hz) h1 ((hf z h1).symm.trans hzu))
        rwa [D.toBase.symm_apply_apply, eq_comm] at h2
    have key : ContinuousOn (fun z => if z ∈ D.tube.closedTube then g z else
        g (D.toBase.symm n)) {y | f y = u} := by
      intro z hz
      by_cases hzO : z ∈ D.tube 0 '' {p | ‖p.2‖ < R}
      · have hz' := mem_nhdsWithin_of_mem_nhds (t := {y | f y = u}) (hO'.mem_nhds hzO)
        refine ((hg z ⟨hz, hOC z hzO⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
          (hcase z hzO hz)
        · filter_upwards [hz', self_mem_nhdsWithin] with v hv hvF using ⟨hvF, hOC v hv⟩
        · filter_upwards [hz', self_mem_nhdsWithin] with v hv hvF using hcase v hv hvF
      · have hzT : z ∉ D.tube.closedTube := fun h => by
          obtain ⟨p, hp, rfl⟩ := D.tube.mem_closedTube_iff_one.1 h
          exact hzO ⟨p, hp.trans_lt hR, rfl⟩
        refine ContinuousWithinAt.congr_of_eventuallyEq
          (f := fun _ => g (D.toBase.symm n)) continuousWithinAt_const ?_ (if_neg hzT)
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (D.tube.isClosed_closedTube.isOpen_compl.mem_nhds hzT)] with v hv using if_neg hv
    have h1 := hF.constant key hy.1 hnW.1
    rwa [if_pos hyT, if_neg (hnT n hn)] at h1
  · -- the page
    have hcase : ∀ x ∈ T 0 '' {p | ‖p.2‖ < R}, ρ x = u → (if x ∈ T.closedTube then
        g (D.toBase.symm n) else g (D.toBase.symm x)) = g (D.toBase.symm n) := fun x hx hxu => by
      split_ifs with h
      · rfl
      · exact hgN x (hmem x hx h hxu)
    have key : ContinuousOn (fun x => if x ∈ T.closedTube then g (D.toBase.symm n) else
        g (D.toBase.symm x)) (({x | ρ x = u} \ range (K 0)) \ C) := by
      intro x hx
      by_cases hxO : x ∈ T 0 '' {p | ‖p.2‖ < R}
      · refine ContinuousWithinAt.congr_of_eventuallyEq
          (f := fun _ => g (D.toBase.symm n)) continuousWithinAt_const ?_ (hcase x hxO hx.1.1)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), self_mem_nhdsWithin]
          with v hv hvP using hcase v hv hvP.1.1
      · have hxT : x ∉ T.closedTube := fun h => by
          obtain ⟨p, hp, rfl⟩ := T.mem_closedTube_iff_one.1 h
          exact hxO ⟨p, hp.trans_lt hR, rfl⟩
        have hx' := mem_nhdsWithin_of_mem_nhds (t := ({x | ρ x = u} \ range (K 0)) \ C)
          (T.isClosed_closedTube.isOpen_compl.mem_nhds hxT)
        refine ContinuousWithinAt.congr_of_eventuallyEq (f := g ∘ D.toBase.symm) ?_ ?_ (if_neg hxT)
        · refine ((hg _ (hNW x hxT hx.1.1 hx.2)).comp (t := W)
            (s := (({x | ρ x = u} \ range (K 0)) \ C) ∩ T.closedTubeᶜ)
            (continuousAt_toBase_symm D hx.1.2).continuousWithinAt
            fun v hv => hNW v hv.2 hv.1.1.1 hv.1.2).mono_of_mem_nhdsWithin
              (inter_mem self_mem_nhdsWithin hx')
        · filter_upwards [hx'] with v hv using if_neg hv
    have hyT' : D.toBase y ∉ T.closedTube := fun h => hyT ((D.toBase_mem_closedTube_iff y).1 h)
    have h1 := hP.constant key (x := D.toBase y) (y := n)
      ⟨⟨(hf y hyT').symm.trans hy.1, fun h => ?_⟩, hy.2⟩
      ⟨⟨(hNP n hn).1.1, (hNP n hn).1.2.1⟩, (hNP n hn).1.2.2⟩
    · rwa [if_neg hyT', if_neg (hNP n hn).2, D.toBase.symm_apply_apply] at h1
    · obtain ⟨t, ht⟩ := h
      exact hyT' (ht ▸ T.core 0 t ▸ T.apply_mem_closedTube_iff.2 (by simp))

/-- If the quotient of two bundles over the circle has a continuous angle, the fibres of both are
connected when those of one are. -/
theorem isConnected_fibre_of_mul_exp {N : Type*} [TopologicalSpace N] {F F' : C(N, Circle)}
    (hF : ∀ b : Circle, ∃ e : Trivialization (F ⁻¹' {b}) F, b ∈ e.baseSet)
    (hF' : ∀ b : Circle, ∃ e : Trivialization (F' ⁻¹' {b}) F', b ∈ e.baseSet) {v : C(N, ℝ)}
    (hv : ∀ x, F x = F' x * Circle.exp (v x)) {u : Circle} (hc : IsConnected (F' ⁻¹' {u})) :
    IsConnected (F ⁻¹' {u}) := by
  obtain ⟨x', rfl⟩ := hc.nonempty
  have := isConnected_iff_connectedSpace.1 hc
  obtain ⟨Φ', -, -⟩ := CircleBundle.exists_isUnwrapping F' hF' x'
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, F x₀ = F' x' := by
    obtain ⟨Ψ, _, hΨ⟩ := CircleBundle.exists_isUnwrapping F hF x'
    have h2 := (Ψ.symm (Complex.arg (F' x'), ⟨x', rfl⟩)).2
    rw [← hΨ.fst_apply, Homeomorph.apply_symm_apply] at h2
    exact ⟨_, h2.trans (Circle.exp_arg _)⟩
  obtain ⟨Φ, -, -⟩ := CircleBundle.exists_isUnwrapping F hF x₀
  rw [← hx₀]
  let e := Φ.symm.trans ((CircleBundle.unwrappedCongr F' F v hv).symm.trans Φ')
  have : ConnectedSpace (ℝ × ↥(F ⁻¹' {F x₀})) := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.2
    ((Prod.snd_surjective (α := ℝ)).connectedSpace continuous_snd)

/-- **The fibres of the extended angle** are connected if the pages are. -/
theorem isConnected_dualAngle (D : DualTube X X' T) (hT : Manifold3.IsPageFramed K ρ T) {u : Circle}
    (hP : IsPreconnected ({x | ρ x = u} \ range (K 0))) :
    IsConnected {y | dualAngle D ρ y = u} := by
  have hcore : ∀ t, D.knot 0 t = D.tube 0 (t, 0) := fun t => (D.tube.core 0 t).symm
  refine ⟨⟨D.knot 0 (-Complex.arg u), ?_⟩, (hP.image D.toBase.symm fun x hx =>
    (continuousAt_toBase_symm D hx.2).continuousWithinAt).subset_closure ?_ fun y hy => ?_⟩
  · rw [mem_ofPred_eq, hcore, dualAngle_apply D hT, Complex.ofReal_neg, neg_neg, ← Circle.coe_exp,
      Circle.exp_arg]
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, dualAngle_of_notMem D, D.toBase.apply_symm_apply, hx.1]
    rw [← D.toBase_mem_core_iff, D.toBase.apply_symm_apply]
    exact hx.2
  · have key : ∀ z ∉ range (D.knot 0), dualAngle D ρ z = u →
        z ∈ D.toBase.symm '' ({x | ρ x = u} \ range (K 0)) := fun z hz hzu =>
      ⟨D.toBase z, ⟨(dualAngle_of_notMem D hz).symm.trans hzu,
        fun h => hz ((D.toBase_mem_core_iff z).1 h)⟩, D.toBase.symm_apply_apply z⟩
    by_cases hyc : y ∈ range (D.knot 0)
    · obtain ⟨t, rfl⟩ := hyc
      rw [hcore]
      refine map_mem_closure (f := fun w => D.tube 0 (t, w)) ((D.tube.continuous 0).comp
        (by fun_prop)) (dense_compl_singleton (0 : ℂ) 0) fun w hw => key _
          (fun h => hw (D.tube.apply_mem_range_core_iff.1 h)) ?_
      rw [mem_ofPred_eq, hcore, dualAngle_apply D hT] at hy
      rw [dualAngle_apply D hT, hy]
    · exact subset_closure (key y hyc hy)

/-- **The fibration of a surgery on a binding** is the extended angle, turned by a function. -/
theorem exists_fibration_eq (S : BindingSurgery X K ρ) (hρ : ∀ x ∉ range (K 0),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (D : DualTube X S.result S.tube.1)
    (hD : ∀ y, D.toBase y ∉ S.tube.1.closedTube → S.fibration y = ρ (D.toBase y)) :
    ∃ v : S.result.carrier → ℝ, Continuous v ∧
      ∀ y, S.fibration y = dualAngle D ρ y * Complex.exp (v y * Complex.I) := by
  obtain ⟨hf, hf1, -⟩ := S.isExtended
  have hsm := contMDiff_dualAngle D S.tube.2 fun x hx => (hρ x hx).1
  have h1 := norm_dualAngle D S.tube.2 fun x hx => (hρ x hx).2.1
  have h0 : ∀ y, dualAngle D ρ y ≠ 0 := fun y => norm_ne_zero_iff.1 ((h1 y).trans_ne one_ne_zero)
  obtain ⟨v, hv, -, hvq⟩ := exists_continuous_angle_of_eq_one D.tube
    (q := fun y => S.fibration y / dualAngle D ρ y) (hf.continuous.div hsm.continuous h0)
    (fun y => by rw [norm_div, (hf1 y).1, h1 y, div_one]) fun y hy => by
      have hy' : D.toBase y ∉ S.tube.1.closedTube :=
        fun h => hy ((D.toBase_mem_closedTube_iff y).1 h)
      have h2 : dualAngle D ρ y = ρ (D.toBase y) := dualAngle_of_notMem D fun ⟨t, ht⟩ =>
        hy (ht ▸ D.tube.core 0 t ▸ D.tube.apply_mem_closedTube_iff.2 (by simp))
      rw [hD y hy', ← h2, div_self (h0 y)]
  exact ⟨v, hv, fun y => ((div_eq_iff (h0 y)).1 (hvq y)).trans (mul_comm _ _)⟩

/-- **The fibres of a surgery on a binding** are connected if the pages are. -/
theorem isConnected_fibration (S : BindingSurgery X K ρ) (hρ : ∀ x ∉ range (K 0),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (D : DualTube X S.result S.tube.1)
    (hD : ∀ y, D.toBase y ∉ S.tube.1.closedTube → S.fibration y = ρ (D.toBase y)) {u : Circle}
    (hP : IsPreconnected ({x | ρ x = u} \ range (K 0))) :
    IsConnected {y | S.fibration y = u} := by
  obtain ⟨v, hv, hvq⟩ := exists_fibration_eq S hρ D hD
  have hf := S.isExtended.1
  have hsm := contMDiff_dualAngle D S.tube.2 fun x hx => (hρ x hx).1
  let F : C(S.result.carrier, Circle) := ⟨fun y => ⟨S.fibration y,
    mem_sphere_zero_iff_norm.2 (S.isExtended.2.1 y).1⟩, hf.continuous.subtype_mk _⟩
  let F' : C(S.result.carrier, Circle) := ⟨fun y => ⟨dualAngle D ρ y, mem_sphere_zero_iff_norm.2
    (norm_dualAngle D S.tube.2 (fun x hx => (hρ x hx).2.1) y)⟩, hsm.continuous.subtype_mk _⟩
  have hset : ∀ G : C(S.result.carrier, Circle), G ⁻¹' {u} = {y | (G y : ℂ) = u} := fun G =>
    Set.ext fun y => Subtype.ext_iff
  have h3 := isConnected_fibre_of_mul_exp (F := F) (F' := F') (v := ⟨v, hv⟩) (u := u)
    (exists_trivialization_of_submersion hf fun y => (S.isExtended.2.1 y).2)
    (exists_trivialization_of_submersion hsm (mfderiv_dualAngle_ne_zero D S.tube.2
      fun x hx => ⟨(hρ x hx).1, (hρ x hx).2.2⟩))
    (fun y => Subtype.ext ((hvq y).trans (by rw [Circle.coe_mul, Circle.coe_exp]; rfl))) (by
        rw [hset]
        exact isConnected_dualAngle D S.tube.2 hP)
  rwa [hset] at h3

/-- **A fibre of a surgery on a binding less the core of a twist** is connected. -/
theorem isConnected_fibration_diff {T : Knot.Tube K} {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (h : IsTurnedBook X.orientation T ρ H) {A : ℂ → X.carrier}
    (hA : IsTwistAnnulus X.orientation K ρ A) (S : BindingSurgery X K ρ)
    (E : DualTube X S.result S.tube.1)
    (hE : ∀ y, E.toBase y ∉ S.tube.1.closedTube →
      S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1))
    (hAS : ∀ z : ℂ, ‖z‖ = 3 / 2 → H (-(π / 2)) (A z) ∉ S.tube.1.closedTube) :
    IsConnected ({y | S.fibration y = Complex.I} \
      E.toBase ⁻¹' (H (-(π / 2)) '' (A '' sphere 0 (3 / 2)))) := by
  have hE' : ∀ y, E.toBase y ∉ S.tube.1.closedTube → S.fibration y = ρ (E.toBase y) :=
    fun y hy => S.isExtended.2.2 _ hy y (hE y hy)
  -- the page turned to the angle `i`
  have hinj : Injective (H (-(π / 2))) := (H (-(π / 2))).injective
  have hexp : (Circle.exp (-(π / 2)) : ℂ) = -Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hpage : H (-(π / 2)) '' ({q | ρ q = -1} \ K.carrier) =
      {x | ρ x = Complex.I} \ range (K 0) := by
    rw [← K.carrier_eq_range]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, h.turn_notMem _ hq.2⟩
      rw [mem_ofPred_eq, h.angle_turn _ hq.2, hexp, hq.1, neg_mul_neg, mul_one]
    · intro hx
      have h1 : H (-(π / 2)) (H (π / 2) x) = x := by
        rw [← h.map_add, neg_add_cancel, h.turn_zero]
      refine ⟨H (π / 2) x, ⟨?_, h.turn_notMem _ hx.2⟩, h1⟩
      have h2 := h.angle_turn (-(π / 2)) (h.turn_notMem (π / 2) hx.2)
      rw [h1, hexp, hx.1] at h2
      rw [mem_ofPred_eq]
      linear_combination (-Complex.I) * h2 + (1 + ρ (H (π / 2) x)) * Complex.I_sq
  have h1 := (isPreconnected_page_diff S.tube.2 hA).image (H (-(π / 2)))
    (H (-(π / 2))).continuous.continuousOn
  have h2 := (isPreconnected_page S.tube.2 hA).image (H (-(π / 2)))
    (H (-(π / 2))).continuous.continuousOn
  rw [image_sdiff hinj, hpage] at h1
  rw [hpage] at h2
  have hF := isConnected_fibration S (fun x hx => ?_) E hE'
    (u := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩) h2
  · refine isConnected_fibre_diff E S.tube.2 Complex.norm_I hE' hF.isPreconnected
      ((isCompact_core hA).image (H (-(π / 2))).continuous).isClosed ?_ h1
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hAS z (mem_sphere_zero_iff_norm.1 hz)
  · rw [← K.carrier_eq_range] at hx
    exact ⟨h.contMDiffAt_angle x hx, h.norm_angle x hx, h.mfderiv_angle_ne_zero hx⟩

end RefinedNotions.ClosedTwist
