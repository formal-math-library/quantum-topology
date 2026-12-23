import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.CarriedClass
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.TietzeExtension

/-!
# Surfaces crossed coherently by a loop carry a class

A set that is the zero set of a function near it carries a class when a loop crosses it only
upwards, at least once.

## Main results

* `Canon.Chartwise.carriesClass_of_loop`,
  `Canon.Chartwise.carriesClass_connectedComponentIn_of_loop`
* `Canon.Chartwise.carriesClass_preimage_one`
* `Canon.Chartwise.not_carriesClass_of_subset_ball`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- A function that is monotone near every point is monotone. -/
theorem monotone_of_forall_monotoneOn_nhds {h : ℝ → ℝ} (H : ∀ t, ∃ V ∈ 𝓝 t, MonotoneOn h V) :
    Monotone h := by
  intro a b hab
  set S := {x | ∀ y ∈ Icc a x, h a ≤ h y}
  suffices Icc a b ⊆ S from this (right_mem_Icc.2 hab) b (right_mem_Icc.2 hab)
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (isClosed_of_closure_subset fun x hx => ?_)
    (fun y hy => (congrArg h (le_antisymm hy.1 hy.2)).le) fun x hx => ?_
  · have hxI : x ∈ Icc a b := isClosed_Icc.closure_subset_iff.2 inter_subset_right hx
    refine ⟨fun y hy => ?_, hxI⟩
    obtain ⟨V, hV, hm⟩ := H x
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.1 hx ε hε
    rw [Real.dist_eq, abs_lt] at hzx
    rcases le_or_gt y z with h' | h'
    · exact hz.1 y ⟨hy.1, h'⟩
    · exact (hz.1 z (right_mem_Icc.2 hz.2.1)).trans (hm (hεV (by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)) (hεV (by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2])) h'.le)
  · obtain ⟨V, hV, hm⟩ := H x
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x hε)] with z hz y hy
    rcases le_or_gt y x with h' | h'
    · exact hx.1 y ⟨hy.1, h'⟩
    · exact (hx.1 x (right_mem_Icc.2 hx.2.1)).trans (hm (hεV (mem_ball_self hε)) (hεV (by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.2, hy.2])) h'.le)

/-- A monotone periodic function is constant. -/
theorem eq_of_monotone_of_periodic {h : ℝ → ℝ} (hm : Monotone h) (hp : Periodic h 1) (a b : ℝ) :
    h a = h b := by
  have key : ∀ a b : ℝ, h a ≤ h b := fun a b => by
    obtain ⟨n, hn⟩ := exists_nat_ge (a - b)
    have := hp.nat_mul n b
    rw [← this]
    exact hm (by linarith)
  exact (key a b).antisymm (key b a)

/-- Two lifts of one map to the circle differ by a constant on a preconnected set. -/
private theorem sub_eq_sub_on_of_exp_eq {h k : ℝ → ℝ} {V : Set ℝ} (hV : IsPreconnected V)
    (hh : ContinuousOn h V) (hk : ContinuousOn k V)
    (he : ∀ s ∈ V, Circle.exp (h s) = Circle.exp (k s)) :
    ∀ s ∈ V, ∀ t ∈ V, h s - k s = h t - k t :=
  fun s hs t ht => hV.constant_of_mapsTo (T := Circle.exp ⁻¹' {1})
    ⟨(Circle.isCoveringMap_exp 1).1⟩ (hh.sub hk)
    (fun u hu => by simp [Circle.exp_sub, he u hu]) hs ht

namespace Chartwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A compact set that near itself is the zero set of a function carries a class when a loop
crosses it upwards wherever it meets it, and does meet it without resting in it. -/
theorem carriesClass_of_loop [LocallyCompactSpace M] {C W : Set M} (hC : IsCompact C)
    (hW : IsOpen W) (hCW : C ⊆ W) {f : M → ℝ} (hf : ContinuousOn f W)
    (hfC : ∀ x ∈ W, f x = 0 ↔ x ∈ C) {γ : ℝ → M} (hγ : Continuous γ) (hper : Periodic γ 1)
    (hmono : ∀ t, γ t ∈ C → ∃ V ∈ 𝓝 t, MonotoneOn (f ∘ γ) V)
    (hmeet : ∃ t, γ t ∈ C ∧ ∃ᶠ s in 𝓝 t, γ s ∉ C) : CarriesClass C := by
  classical
  intro U hU hCU
  -- the times without a monotone neighbourhood, and a compact neighbourhood of the set missing them
  set G : Set ℝ := {t | ∃ V ∈ 𝓝 t, MonotoneOn (f ∘ γ) V}
  have hGo : IsOpen G := isOpen_iff_mem_nhds.2 fun t ⟨V, hV, hm⟩ => by
    obtain ⟨O, hOV, hO, htO⟩ := _root_.mem_nhds_iff.1 hV
    exact mem_of_superset (hO.mem_nhds htO) fun s hs =>
      ⟨V, mem_of_superset (hO.mem_nhds hs) hOV, hm⟩
  have hGp : ∀ t, t + 1 ∈ G → t ∈ G := fun t ⟨V, hV, hm⟩ => by
    refine ⟨(fun s => s + 1) ⁻¹' V, (continuous_add_const (1 : ℝ)).continuousAt hV, ?_⟩
    intro a ha b hb hab
    simpa [Function.comp, hper a, hper b] using hm ha hb (by linarith)
  have hGn : ∀ t, t - 1 ∈ G → t ∈ G := fun t ⟨V, hV, hm⟩ => by
    refine ⟨(fun s => s - 1) ⁻¹' V, (continuous_sub_right (1 : ℝ)).continuousAt hV, ?_⟩
    intro a ha b hb hab
    simpa [Function.comp, hper.sub_eq a, hper.sub_eq b] using hm ha hb (by linarith)
  have hGz : ∀ (n : ℤ) (t : ℝ), t + n ∈ G → t ∈ G := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun t ht => ih t (hGp _ (by push_cast at ht ⊢; rwa [add_assoc]))
    | pred n ih => exact fun t ht => ih t (hGn _ (by push_cast at ht ⊢; rwa [add_sub_assoc]))
  set Z : Set M := γ '' (Icc 0 1 \ G)
  have hZc : IsCompact Z := (isCompact_Icc.diff hGo).image hγ
  have hCZ : C ⊆ W ∩ U ∩ Zᶜ := fun x hx => ⟨⟨hCW hx, hCU hx⟩, by
    rintro ⟨t, ht, rfl⟩
    exact ht.2 (hmono t hx)⟩
  obtain ⟨L, hL, hCL, hLsub⟩ :=
    exists_compact_between hC ((hW.inter hU).inter hZc.isClosed.isOpen_compl) hCZ
  have hLW : L ⊆ W := fun x hx => (hLsub hx).1.1
  have hLG : ∀ t, γ t ∈ L → t ∈ G := fun t ht => by
    by_contra htG
    refine (hLsub ht).2 ⟨Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, fun h => ?_⟩,
      by rw [← Int.self_sub_floor]; simpa using hper.sub_int_mul_eq (x := t) ⌊t⌋⟩
    exact htG (hGz (-⌊t⌋) t (by rw [← Int.self_sub_floor] at h; simpa [sub_eq_add_neg] using h))
  -- a threshold below the values on the frontier
  have hfr : IsCompact (frontier L) := hL.of_isClosed_subset isClosed_frontier
    hL.isClosed.frontier_subset
  obtain ⟨δ, hδ, hδfr⟩ : ∃ δ > 0, ∀ x ∈ frontier L, δ < |f x| := by
    rcases (frontier L).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd hx (h ▸ notMem_empty x)⟩
    obtain ⟨x₀, hx₀, hmin⟩ :=
      hfr.exists_isMinOn h ((hf.mono (hL.isClosed.frontier_subset.trans hLW)).abs)
    have hne : f x₀ ≠ 0 := fun h0 =>
      hx₀.2 (hCL ((hfC _ (hLW (hL.isClosed.frontier_subset hx₀))).1 h0))
    exact ⟨|f x₀| / 2, by positivity, fun x hx =>
      (half_lt_self (abs_pos.2 hne)).trans_le (hmin hx)⟩
  set step : ℝ → ℝ := fun u => 2 * Real.pi * max 0 (min 1 ((u / δ + 1) / 2))
  have hstep : Continuous step := by fun_prop
  have hstepm : Monotone step := fun u v huv => by
    show 2 * Real.pi * _ ≤ 2 * Real.pi * _
    gcongr
  have hstep1 : ∀ u, δ ≤ |u| → Circle.exp (step u) = 1 := fun u hu => by
    rcases le_abs'.1 hu with h | h
    · have : u / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
      simp [step, max_eq_left ((min_le_right _ _).trans (show (u / δ + 1) / 2 ≤ 0 by linarith))]
    · have : 1 ≤ u / δ := by rw [le_div_iff₀ hδ]; linarith
      simp [step, min_eq_left (show (1 : ℝ) ≤ (u / δ + 1) / 2 by linarith)]
  let g : M → Circle := fun x => if x ∈ L then Circle.exp (step (f x)) else 1
  have hgc : Continuous g := by
    refine continuous_if (fun x hx => hstep1 _ (hδfr x hx).le) ?_ continuousOn_const
    exact Circle.exp.continuous.comp_continuousOn
      (hstep.comp_continuousOn (hf.mono (hL.isClosed.closure_eq.subset.trans hLW)))
  refine ⟨⟨g, hgc⟩, fun x hx => if_neg fun h => hx (hLsub h).1.2, fun ⟨θ, hθ⟩ => ?_⟩
  set h : ℝ → ℝ := θ ∘ γ
  have hhc : Continuous h := θ.continuous.comp hγ
  have hg : ∀ t, Circle.exp (h t) = g (γ t) := fun t => hθ (γ t)
  -- the lift along the loop is monotone near every time
  have hloc : ∀ t, ∃ V ∈ 𝓝 t, MonotoneOn h V := fun t => by
    by_cases hin : γ t ∈ interior L
    · obtain ⟨V, hV, hm⟩ := hLG t (interior_subset hin)
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1
        (inter_mem hV ((isOpen_interior.preimage hγ).mem_nhds hin))
      have hk : MonotoneOn (step ∘ f ∘ γ) (ball t ε) := fun a ha b hb hab =>
        hstepm (hm (hεV ha).1 (hεV hb).1 hab)
      have hkc : ContinuousOn (step ∘ f ∘ γ) (ball t ε) := hstep.comp_continuousOn
        (hf.comp hγ.continuousOn fun s hs => hLW (interior_subset (hεV hs).2))
      have hd := sub_eq_sub_on_of_exp_eq (convex_ball t ε).isPreconnected hhc.continuousOn hkc
        fun s hs => (hg s).trans (if_pos (interior_subset (hεV hs).2))
      refine ⟨ball t ε, ball_mem_nhds t hε, fun a ha b hb hab => ?_⟩
      have h₁ := hd a ha b hb
      have h₂ := hk ha hb hab
      linarith
    · have h₁ : ∀ᶠ s in 𝓝 t, g (γ s) = 1 := by
        by_cases ht : γ t ∈ L
        · have hfr' : γ t ∈ frontier L := ⟨subset_closure ht, hin⟩
          filter_upwards [((hf.continuousAt (hW.mem_nhds (hLW ht))).comp
            hγ.continuousAt).abs.eventually (lt_mem_nhds (hδfr _ hfr'))] with s hs
          show ite _ _ _ = _
          split_ifs
          · exact hstep1 _ (le_of_lt hs)
          · rfl
        · filter_upwards [(hL.isClosed.isOpen_compl.preimage hγ).mem_nhds ht] with s hs
          exact if_neg hs
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 h₁
      have hd := sub_eq_sub_on_of_exp_eq (convex_ball t ε).isPreconnected hhc.continuousOn
        (continuousOn_const (c := (0 : ℝ))) fun s hs => by rw [hg s, hεV hs, Circle.exp_zero]
      refine ⟨ball t ε, ball_mem_nhds t hε, fun a ha b hb hab => ?_⟩
      have := hd a ha b hb
      linarith
  have hconst := eq_of_monotone_of_periodic (monotone_of_forall_monotoneOn_nhds hloc)
    fun s => by show θ (γ (s + 1)) = θ (γ s); rw [hper s]
  obtain ⟨t, ht, hfreq⟩ := hmeet
  obtain ⟨s, hs⟩ := hfreq.exists
  have heq : g (γ s) = Circle.exp Real.pi := by
    rw [← hg s, hconst s t, hg t]
    refine (if_pos (interior_subset (hCL ht))).trans ?_
    rw [(hfC _ (hCW ht)).2 ht]
    norm_num [step]
    ring_nf
  by_cases hsL : γ s ∈ L
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((if_pos hsL).symm.trans heq)
    have hb : step (f (γ s)) ∈ Icc 0 (2 * Real.pi) :=
      ⟨mul_nonneg (by positivity) (le_max_left _ _),
        mul_le_of_le_one_right (by positivity) (max_le zero_le_one (min_le_left _ _))⟩
    have hm0 : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [hb.2, Real.pi_pos]
      have h2 : (-1 : ℝ) < m := by nlinarith [hb.1, Real.pi_pos]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    rw [hm0] at hm
    simp only [step, Int.cast_zero, zero_mul, add_zero] at hm
    have hhalf : max 0 (min 1 ((f (γ s) / δ + 1) / 2)) = (1 / 2 : ℝ) :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)
    refine hs ((hfC _ (hLW hsL)).1 ?_)
    have : f (γ s) / δ = 0 := by
      rcases max_choice (0 : ℝ) (min 1 ((f (γ s) / δ + 1) / 2)) with h | h <;> rw [h] at hhalf
      · norm_num at hhalf
      rcases min_choice (1 : ℝ) ((f (γ s) / δ + 1) / 2) with h' | h' <;> rw [h'] at hhalf
      · norm_num at hhalf
      linarith
    exact (div_eq_zero_iff.1 this).resolve_right hδ.ne'
  · have h1 : (Circle.exp Real.pi : ℂ) = 1 := by
      rw [← heq]; simp [g, if_neg hsL]
    rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h1
    norm_num at h1

/-- A component of a compact set that near the component is the zero set of a function carries
a class when a loop meets it, without resting in the set, and crosses the set upwards wherever
the function is given. -/
theorem carriesClass_connectedComponentIn_of_loop [LocallyCompactSpace M] {S W : Set M}
    (hS : IsCompact S) (hW : IsOpen W) {x : M} (hx : x ∈ S) (hCW : connectedComponentIn S x ⊆ W)
    {f : M → ℝ} (hf : ContinuousOn f W) (hfS : ∀ y ∈ W, f y = 0 ↔ y ∈ S) {γ : ℝ → M}
    (hγ : Continuous γ) (hper : Periodic γ 1)
    (hmono : ∀ t, γ t ∈ S → γ t ∈ W → ∃ V ∈ 𝓝 t, MonotoneOn (f ∘ γ) V)
    (hmeet : ∃ t, γ t ∈ connectedComponentIn S x ∧ ∃ᶠ s in 𝓝 t, γ s ∉ S) :
    CarriesClass (connectedComponentIn S x) := by
  intro U hU hCU
  set C := connectedComponentIn S x
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hC : C = Subtype.val '' connectedComponent (⟨x, hx⟩ : S) := connectedComponentIn_eq_image hx
  set T : Set M := U ∩ W
  have hT : IsOpen T := hU.inter hW
  -- a part of the set, open in it, between the component and the open set
  obtain ⟨J, hJ⟩ := ((hT.preimage continuous_subtype_val).isClosed_compl (X := S)).isCompact
    |>.elim_finite_subfamily_closed
      (fun s : {s : Set S // IsClopen s ∧ ⟨x, hx⟩ ∈ s} => s.1) (fun s => s.2.1.1) (by
      rw [← connectedComponent_eq_iInter_isClopen, eq_empty_iff_forall_notMem]
      exact fun u hu => hu.1 ⟨hCU (hC.ge (mem_image_of_mem _ hu.2)),
        hCW (hC.ge (mem_image_of_mem _ hu.2))⟩)
  set K := ⋂ s ∈ J, s.1
  have hK : IsClopen K := isClopen_biInter_finset fun s _ => s.2.1
  have hKT : Subtype.val '' K ⊆ T := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra huT
    exact (eq_empty_iff_forall_notMem.1 hJ u) ⟨huT, hu⟩
  have hCK : C ⊆ Subtype.val '' K := hC ▸ image_mono
    (hK.connectedComponent_subset (mem_iInter₂.2 fun s _ => s.2.2))
  set Z := Subtype.val '' Kᶜ
  have hZ : IsClosed Z := (hK.compl.1.isCompact.image continuous_subtype_val).isClosed
  have hKZ : Subtype.val '' K ⊆ T ∩ Zᶜ := fun y hy => ⟨hKT hy, fun ⟨v, hv, hvy⟩ =>
    hv (by obtain ⟨u, hu, rfl⟩ := hy; exact Subtype.ext hvy ▸ hu)⟩
  have hKS : Subtype.val '' K ⊆ S := Subtype.coe_image_subset _ _
  obtain ⟨t, ht, hfreq⟩ := hmeet
  refine (carriesClass_of_loop (hK.1.isCompact.image continuous_subtype_val)
    (hT.inter hZ.isOpen_compl) hKZ (hf.mono fun y hy => hy.1.2) (fun y hy => ?_) hγ hper
    (fun s hs => hmono s (hKS hs) (hKT hs).2)
    ⟨t, hCK ht, hfreq.mono fun s hs hK' => hs (hKS hK')⟩) U hU fun y hy => (hKT hy).1
  refine (hfS y hy.1.2).trans ⟨fun hyS => ?_, fun h => hKS h⟩
  by_contra hyK
  exact hy.2 ⟨⟨y, hyS⟩, fun h => hyK ⟨_, h, rfl⟩, rfl⟩

omit [T2Space M] in
/-- The preimage of one under a map to the circle without lift carries a class. -/
theorem carriesClass_preimage_one [CompactSpace M] (g : C(M, Circle))
    (hg : ¬ ∃ θ : C(M, ℝ), ∀ x, Circle.exp (θ x) = g x) : CarriesClass (g ⁻¹' {1}) := by
  intro U hU hgU
  set F : Set Circle := g '' Uᶜ
  have hF : IsClosed F := (hU.isClosed_compl.isCompact.image g.continuous).isClosed
  have hne : ∀ z ∈ F, z ≠ 1 := fun z ⟨x, hx, hxz⟩ h => hx (hgU (hxz.trans h))
  -- an argument on the image of the complement, extended to the circle
  obtain ⟨d, hd⟩ := ContinuousMap.exists_restrict_eq hF
    ⟨fun z : F => -(Complex.arg (-((z : Circle) : ℂ)) + Real.pi), by
      refine continuous_iff_continuousAt.2 fun z =>
        ((ContinuousAt.comp' (g := Complex.arg) (Complex.continuousAt_arg ?_) (by fun_prop)).add
          continuousAt_const).neg
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      have h1 := Complex.normSq_apply ((z : Circle) : ℂ)
      rw [Circle.normSq_coe] at h1
      simp only [Complex.neg_re, Complex.neg_im, neg_nonpos, neg_eq_zero] at h
      exact hne z z.2 (Circle.ext (Complex.ext
        (by simp; nlinarith [h.1, h.2]) (by simpa using h.2)))⟩
  refine ⟨⟨fun x => g x * Circle.exp (d (g x)), by fun_prop⟩, fun x hx => ?_, fun ⟨θ, hθ⟩ =>
    hg ⟨θ - d.comp g, fun x => ?_⟩⟩
  · have h := DFunLike.congr_fun hd ⟨g x, mem_image_of_mem g hx⟩
    show g x * Circle.exp (d (g x)) = 1
    rw [show d (g x) = _ from h]
    refine Circle.ext ?_
    simp only [ContinuousMap.coe_mk, Circle.coe_mul, Circle.coe_exp, Circle.coe_one,
      Complex.ofReal_neg, Complex.ofReal_add, neg_mul, add_mul, Complex.exp_neg, Complex.exp_add,
      Complex.exp_pi_mul_I]
    have hn : ‖(-(g x : ℂ))‖ = 1 := by rw [norm_neg, Circle.norm_coe]
    have := Complex.norm_mul_exp_arg_mul_I (-(g x : ℂ))
    rw [hn, Complex.ofReal_one, one_mul] at this
    rw [this]
    simp [Circle.coe_ne_zero]
  · show Circle.exp (θ x - d (g x)) = g x
    rw [Circle.exp_sub, hθ x]
    exact mul_div_cancel_right _ _

/-- A set in a chart ball carries no class. -/
theorem not_carriesClass_of_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (hE : 1 < Module.rank ℝ E) (Φ : OpenPartialHomeomorph M E)
    (hΦ : Φ.target = univ) {C : Set M} (hC : C ⊆ Φ.symm '' ball 0 1) : ¬ CarriesClass C := fun h =>
  let ⟨g, hg, hlift⟩ := h _ (Φ.symm.isOpen_image_of_subset_source isOpen_ball
    (fun z _ => show z ∈ Φ.target from hΦ ▸ mem_univ z)) hC
  hlift (exists_lift_of_eq_one_off_ball hE Φ hΦ g hg)

/-- Where spheres bound balls, a regular sphere carries no class. -/
theorem SpheresBoundBalls.isEmpty_homeomorph_sphere_of_carriesClass
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {O U : Set M} (hb : SpheresBoundBalls O)
    {f : M → ℝ} (hU : IsOpen U) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hreg : ∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hO : {x | x ∈ U ∧ f x = 0} ⊆ O) (hC : CarriesClass {x | x ∈ U ∧ f x = 0}) :
    IsEmpty ({x | x ∈ U ∧ f x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨Φ, -, -, h3, h4, -⟩ := hb U f hU hf hreg hO ⟨e⟩
  set Ψ := Φ.transHomeomorph (Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num))
  refine not_carriesClass_of_subset_ball
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) Ψ
    (by simp [Ψ, h3]) ?_ hC
  rw [h4]
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨(2⁻¹ : ℝ) • w, ?_, ?_⟩
  · simp [norm_smul, mem_sphere_zero_iff_norm.1 hw]; norm_num
  · simp [Ψ]

end Chartwise

end Canon
