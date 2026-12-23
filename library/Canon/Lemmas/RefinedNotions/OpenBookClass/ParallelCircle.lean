/-
A parallel of a circle joins the two sides of an arc that crosses the circle once.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.ConnectedOff

/-!
# Parallels of a circle beside an arc

Let a circle on a surface meet a closed set in one point only, and let the circle be a graph over
the height in a band about an arc of the set.  On each side of the circle there is an arc beside it,
off the set, that begins above the arc and ends below it.

## Main results

* `RefinedNotions.OpenBookClass.exists_parallelArc`: the arc beside the circle.
* `RefinedNotions.OpenBookClass.isPreconnected_sdiff_iUnion_of_sides`: a set cut along arcs whose
  sides are joined.
-/

open Set Filter Function Topology Metric
open FloerAnalysis.Isotopy (IsBand)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- A connected set stays connected without finitely many closed sets if near each of them the rest
of the set lies in one connected part that misses all of them. -/
theorem isPreconnected_sdiff_iUnion_of_sides {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {U : Set X} {C O T : ι → Set X} (hU : IsPreconnected U) (hC : ∀ i, IsClosed (C i))
    (hO : ∀ i, IsOpen (O i)) (hCO : ∀ i, U ∩ C i ⊆ O i) (hT : ∀ i, IsPreconnected (T i))
    (hTU : ∀ i, T i ⊆ U \ ⋃ j, C j) (hOT : ∀ i, (U ∩ O i) \ C i ⊆ T i) :
    IsPreconnected (U \ ⋃ i, C i) := by
  have key : ∀ F : Set ι, F.Finite → IsPreconnected (U \ ⋃ i ∈ F, C i) := fun F hF => by
    induction F, hF using Set.Finite.induction_on with
    | empty => simpa
    | @insert i F _ _ ih =>
      rw [biUnion_insert, union_comm, ← sdiff_sdiff]
      exact FurtherProofs.ContactClass.isPreconnected_sdiff_of_sides (T := T i) ih (hC i) (hO i)
        (fun x hx => hCO i ⟨hx.1.1, hx.2⟩) (hT i) (fun x hx => ⟨⟨(hTU i hx).1, fun h => (hTU i hx).2
          (iUnion₂_subset_iUnion _ _ h)⟩, fun h => (hTU i hx).2 (mem_iUnion.2 ⟨i, h⟩)⟩)
        fun x hx => hOT i ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩
  simpa using key univ finite_univ

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {A M : ℝ × ℝ → S} {H : Set S}
  {f : ℝ → ℝ} {a r θ₀ : ℝ}

/-- **A parallel of a circle.**  The circle `M (θ, 0)` is the graph of `f` in the band `A` and meets
the closed set `H` in the point `A (0, 0)` only.  On each side of the circle, which the sign of `σ`
tells, an arc beside it and off `H` begins above the line of height zero and ends below it. -/
theorem exists_parallelArc (hA : IsBand A) (hM : IsBand M) (hH : IsClosed H) (ha : 0 < a)
    (ha' : a ≤ π) (hr : 0 < r) (hr1 : r ≤ 1) (hf : ContinuousOn f (ball 0 r)) (hf0 : f 0 = 0)
    (hC : ∀ s ∈ Ioo (-a) a, ∀ z ∈ ball (0 : ℝ) r, A (s, z) ∈ range (fun θ => M (θ, 0)) ↔ s = f z)
    (hθ₀ : M (θ₀, 0) = A (0, 0)) (hHC : ∀ θ, M (θ, 0) ∈ H → M (θ, 0) = A (0, 0)) {σ : ℝ}
    (hσ : σ ≠ 0) : ∃ P ⊆ M '' {p | p.2 ≠ 0 ∧ |p.2| < 1} \ H, IsPreconnected P ∧ ∀ τ : ℝ, τ ≠ 0 →
      ∃ s ∈ Ioo (-a) a, ∃ z ∈ ball (0 : ℝ) r, 0 < σ * (s - f z) ∧ 0 < τ * z ∧ A (s, z) ∈ P := by
  have hp := Real.pi_pos
  -- the box of the band and its parts
  let Q : Set (ℝ × ℝ) := Ioo (-a) a ×ˢ ball 0 r
  have hQo : IsOpen Q := isOpen_Ioo.prod isOpen_ball
  have hQs : ∀ p ∈ Q, |p.2| < 1 := fun p hp => (mem_ball_zero_iff.1 hp.2).trans_le hr1
  have hQi : InjOn A Q := hA.injOn hQs fun p hp q hq => by
    have := hp.1
    have := hq.1
    rw [abs_lt]
    constructor <;> simp only [mem_Ioo] at * <;> linarith
  have h0Q : ((0 : ℝ), (0 : ℝ)) ∈ Q := ⟨⟨by simpa, ha⟩, mem_ball_self hr⟩
  have hside : ∀ σ : ℝ, IsOpen (A '' {p ∈ Q | 0 < σ * (p.1 - f p.2)}) := fun σ =>
    hA.isOpen_image (ContinuousOn.isOpen_inter_preimage (t := Ioi 0) (continuousOn_const.mul
      (continuousOn_fst.sub (hf.comp continuousOn_snd fun p hp => hp.2))) hQo isOpen_Ioi)
      fun p hp => hQs p hp.1
  have hhalf : ∀ τ : ℝ, IsOpen (A '' {p ∈ Q | 0 < τ * p.2}) := fun τ =>
    hA.isOpen_image (hQo.inter (isOpen_lt continuous_const (show Continuous fun p : ℝ × ℝ =>
      τ * p.2 by fun_prop))) fun p hp => hQs p hp.1
  have hMc := hM.contMDiff.continuous
  have hMC : ∀ p : ℝ × ℝ, |p.2| < 1 → M p ∈ range (fun θ => M (θ, 0)) → p.2 = 0 :=
    fun p hp ⟨θ, h⟩ => (hM.injective (θ, 0) p (by simp) hp h).1.symm
  -- a box about the crossing
  obtain ⟨η, hη, hη1, hηQ⟩ : ∃ η > 0, η ≤ 1 ∧ MapsTo M (ball θ₀ η ×ˢ ball 0 η) (A '' Q) := by
    obtain ⟨η, hη, h⟩ := Metric.isOpen_iff.1 ((hA.isOpen_image hQo hQs).preimage hMc) (θ₀, 0)
      (by rw [mem_preimage, hθ₀]; exact mem_image_of_mem A h0Q)
    exact ⟨min η 1, by positivity, min_le_right _ _, fun p hp => h (by
      rw [← ball_prod_same]
      exact prod_mono (ball_subset_ball (min_le_left _ _)) (ball_subset_ball (min_le_left _ _)) hp)⟩
  let E : Set (ℝ × ℝ) := ball θ₀ η ×ˢ ball 0 η
  have hEs : ∀ p ∈ E, |p.2| < 1 := fun p hp => (mem_ball_zero_iff.1 hp.2).trans_le hη1
  have hEi : InjOn M E := hM.injOn hEs fun p hp q hq => by
    have h1 := Real.dist_eq p.1 θ₀ ▸ mem_ball.1 hp.1
    have h2 := Real.dist_eq q.1 θ₀ ▸ mem_ball.1 hq.1
    have h3 := Real.two_le_pi
    rw [abs_lt] at *
    constructor <;> linarith
  have hE0 : (θ₀, (0 : ℝ)) ∈ E := ⟨mem_ball_self hη, mem_ball_self hη⟩
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), p ∈ Q ∧ A p ∈ M '' E :=
    (hQo.eventually_mem h0Q).and (hA.contMDiff.continuous.continuousAt.eventually
      ((hM.isOpen_image (isOpen_ball.prod isOpen_ball) hEs).mem_nhds
        (hθ₀ ▸ mem_image_of_mem M hE0)))
  -- one side of the circle in the box
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, κ ≠ 0 ∧
      M '' {p ∈ E | 0 < κ * p.2} ⊆ A '' {p ∈ Q | 0 < σ * (p.1 - f p.2)} := by
    have h1 : Tendsto (fun t : ℝ => (σ * t, (0 : ℝ))) (𝓝[>] 0) (𝓝 (0, 0)) := by
      have : Continuous fun t : ℝ => (σ * t, (0 : ℝ)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨hQt, ⟨θ, ε⟩, hE, e⟩, ht⟩ := ((h1.eventually hnear).and self_mem_nhdsWithin).exists
    have hε : ε ≠ 0 := by
      rintro rfl
      have h2 := (hC _ hQt.1 _ hQt.2).1 ⟨θ, e⟩
      rw [hf0] at h2
      exact mul_ne_zero hσ (ne_of_gt ht) h2
    refine ⟨ε, hε, IsPreconnected.subset_left_of_subset_union (hside σ) (hside (-σ)) ?_ ?_ ?_ ?_⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      rw [hQi hq.1 hp.1 e] at hq
      linarith [hp.2, hq.2, neg_mul σ (p.1 - f p.2)]
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, e⟩ := hηQ hp.1
      have h2 : q.1 - f q.2 ≠ 0 := fun h => by
        have h3 := hMC p (hEs p hp.1) (e ▸ (hC _ hq.1 _ hq.2).2 (sub_eq_zero.1 h))
        have h4 := hp.2
        rw [h3, mul_zero] at h4
        exact lt_irrefl 0 h4
      rcases (mul_ne_zero hσ h2).lt_or_gt with h3 | h3
      · exact Or.inr ⟨q, ⟨hq, by linarith [neg_mul σ (q.1 - f q.2)]⟩, e⟩
      · exact Or.inl ⟨q, ⟨hq, h3⟩, e⟩
    · refine ⟨_, ⟨(θ, ε), ⟨hE, mul_self_pos.2 hε⟩, rfl⟩, _, ⟨hQt, ?_⟩, e.symm⟩
      simp only [hf0, sub_zero, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 hσ) ht
    · exact (((convex_ball _ _).prod (convex_ball _ _)).inter ((convex_Ioi (0 : ℝ)).linear_preimage
        (ε • LinearMap.snd ℝ ℝ ℝ))).isPreconnected.image M hMc.continuousOn
  -- points of the circle above and below the arc
  have hend : ∀ τ : ℝ, τ ≠ 0 → ∃ θ ∈ ball θ₀ η, M (θ, 0) ∈ A '' {p ∈ Q | 0 < τ * p.2} :=
    fun τ hτ => by
    have h1 : Tendsto (fun t : ℝ => (f (τ * t), τ * t)) (𝓝[>] 0) (𝓝 (0, 0)) := by
      have h2 : Tendsto (fun t : ℝ => τ * t) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => τ * t := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (hf0 ▸ (hf.continuousAt (ball_mem_nhds _ hr)).tendsto.comp h2).prodMk_nhds h2
    obtain ⟨t, ⟨hQt, ⟨θ, ε⟩, hE, e⟩, ht⟩ := ((h1.eventually hnear).and self_mem_nhdsWithin).exists
    obtain rfl : ε = 0 := hMC (θ, ε) (hEs _ hE) (e ▸ (hC _ hQt.1 _ hQt.2).2 rfl)
    exact ⟨θ, hE.1, _, ⟨hQt, by
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.2 hτ) ht⟩, e.symm⟩
  obtain ⟨x, hx, hx'⟩ := hend 1 one_ne_zero
  obtain ⟨y, hy, hy'⟩ := hend (-1) (by norm_num)
  have hne : ∀ {z τ : ℝ}, M (z, 0) ∈ A '' {p ∈ Q | 0 < τ * p.2} → z ≠ θ₀ := by
    rintro _ τ ⟨p, hp, e⟩ rfl
    rw [hQi hp.1 h0Q (e.trans hθ₀)] at hp
    exact absurd hp.2 (by simp)
  have hxy : θ₀ ∈ uIcc x y := by
    by_contra h0
    have h1 : (fun θ => M (θ, 0)) '' uIcc x y ⊆ A '' {p ∈ Q | 0 < 1 * p.2} := by
      refine IsPreconnected.subset_left_of_subset_union (hhalf 1) (hhalf (-1)) ?_ ?_
        ⟨_, mem_image_of_mem _ left_mem_uIcc, hx'⟩
        (isPreconnected_uIcc.image _ (hMc.comp (by fun_prop)).continuousOn)
      · refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
        rw [hQi hq.1 hp.1 e] at hq
        linarith [hp.2, hq.2]
      · rintro _ ⟨θ, hθ, rfl⟩
        have hθE : (θ, (0 : ℝ)) ∈ E :=
          ⟨(convex_ball θ₀ η).ordConnected.uIcc_subset hx hy hθ, mem_ball_self hη⟩
        obtain ⟨q, hq, e⟩ := hηQ hθE
        have h2 : q.2 ≠ 0 := fun h => by
          have h3 : q = (0, 0) := Prod.ext
            (((hC _ hq.1 _ hq.2).1 (e ▸ mem_range_self θ)).trans (by rw [h, hf0])) h
          rw [h3, ← hθ₀] at e
          obtain rfl : θ₀ = θ := congrArg Prod.fst (hEi hE0 hθE e)
          exact h0 hθ
        rcases h2.lt_or_gt with h | h
        · exact Or.inr ⟨q, ⟨hq, by linarith⟩, e⟩
        · exact Or.inl ⟨q, ⟨hq, by linarith⟩, e⟩
    obtain ⟨p, hp, e⟩ := h1 (mem_image_of_mem _ right_mem_uIcc)
    obtain ⟨q, hq, e'⟩ := hy'
    rw [hQi hq.1 hp.1 (e'.trans e.symm)] at hq
    linarith [hp.2, hq.2]
  have hlo : min x y < θ₀ := hxy.1.lt_of_ne (by
    rcases min_choice x y with h | h <;> rw [h]
    exacts [hne hx', hne hy'])
  have hhi : θ₀ < max x y := hxy.2.lt_of_ne' (by
    rcases max_choice x y with h | h <;> rw [h]
    exacts [hne hx', hne hy'])
  -- the rest of the circle misses the set, and so does the parallel
  have hK : ∀ θ ∈ Icc (max x y) (min x y + 2 * π), M (θ, 0) ∉ H := fun θ hθ h => by
    obtain ⟨-, k, hk⟩ := hM.injective (θ, 0) (θ₀, 0) (by simp) (by simp) ((hHC θ h).trans hθ₀.symm)
    replace hk : θ - θ₀ = k * (2 * π) := hk
    have h1 : (0 : ℝ) < k := by
      by_contra h0
      nlinarith [hθ.1]
    have h2 : (k : ℝ) < 1 := by
      by_contra h0
      nlinarith [hθ.2]
    have h3 : k < 1 := by exact_mod_cast h2
    have h4 : 0 < k := by exact_mod_cast h1
    omega
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ θ ∈ Icc (max x y) (min x y + 2 * π), M (θ, ε) ∉ H :=
    isCompact_Icc.eventually_forall_of_forall_eventually (P := fun ε θ => M (θ, ε) ∉ H)
      fun θ hθ => ((hMc.comp continuous_swap).tendsto ((0 : ℝ), θ)).eventually
        (hH.isOpen_compl.mem_nhds (hK θ hθ))
  have h2 : ∀ {z τ : ℝ}, M (z, 0) ∈ A '' {p ∈ Q | 0 < τ * p.2} →
      ∀ᶠ ε : ℝ in 𝓝 0, M (z, ε) ∈ A '' {p ∈ Q | 0 < τ * p.2} := fun {z τ} h =>
    (hMc.comp (by fun_prop : Continuous fun ε : ℝ => (z, ε))).continuousAt.eventually
      ((hhalf τ).mem_nhds h)
  have h3 : Tendsto (fun t : ℝ => κ * t) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => κ * t := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨hH', hxt, hyt, hE⟩, ht⟩ := ((h3.eventually (h1.and ((h2 hx').and ((h2 hy').and
    (ball_mem_nhds 0 hη))))).and self_mem_nhdsWithin).exists
  have hκt : 0 < κ * (κ * t) := by
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.2 hκ0) ht
  refine ⟨(fun θ => M (θ, κ * t)) '' Icc (max x y) (min x y + 2 * π), ?_,
    isPreconnected_Icc.image _ (hMc.comp (by fun_prop)).continuousOn, fun τ hτ => ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨⟨_, ⟨right_ne_zero_of_mul hκt.ne', (mem_ball_zero_iff.1 hE).trans_le hη1⟩, rfl⟩,
      hH' θ hθ⟩
  · have key : ∀ {z τ : ℝ}, z ∈ ball θ₀ η → M (z, κ * t) ∈ A '' {p ∈ Q | 0 < τ * p.2} →
        M (z, κ * t) ∈ (fun θ => M (θ, κ * t)) '' Icc (max x y) (min x y + 2 * π) →
        ∃ s ∈ Ioo (-a) a, ∃ z' ∈ ball (0 : ℝ) r, 0 < σ * (s - f z') ∧ 0 < τ * z' ∧
          A (s, z') ∈ (fun θ => M (θ, κ * t)) '' Icc (max x y) (min x y + 2 * π) := by
      rintro z τ hz ⟨q, hq, e⟩ hP
      obtain ⟨p, hp, e'⟩ := hκ ⟨(z, κ * t), ⟨⟨hz, hE⟩, hκt⟩, rfl⟩
      rw [hQi hq.1 hp.1 (e.trans e'.symm)] at hq
      exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, hq.2, e' ▸ hP⟩
    have hsub : ∀ {z : ℝ}, z = x ∨ z = y →
        M (z, κ * t) ∈ (fun θ => M (θ, κ * t)) '' Icc (max x y) (min x y + 2 * π) :=
      fun {z} hz => by
      have h4 : max x y ≤ min x y + 2 * π := by
        have h5 := Real.dist_eq x θ₀ ▸ mem_ball.1 hx
        have h6 := Real.dist_eq y θ₀ ▸ mem_ball.1 hy
        have h7 := Real.two_le_pi
        rw [abs_lt] at h5 h6
        rw [max_le_iff, ← sub_le_iff_le_add, ← sub_le_iff_le_add, le_min_iff, le_min_iff]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      have h5 : z = max x y ∨ z = min x y := by
        rcases le_total x y with h | h
        · rw [max_eq_right h, min_eq_left h]
          exact hz.symm
        · rwa [max_eq_left h, min_eq_right h]
      rcases h5 with rfl | rfl
      · exact ⟨_, left_mem_Icc.2 h4, rfl⟩
      · exact ⟨_, right_mem_Icc.2 h4, hM.periodic _ _⟩
    rcases hτ.lt_or_gt with h | h
    · obtain ⟨s, hs, z, hz, h5, h6, h7⟩ := key hy hyt (hsub (Or.inr rfl))
      exact ⟨s, hs, z, hz, h5, mul_pos_of_neg_of_neg h (by linarith), h7⟩
    · obtain ⟨s, hs, z, hz, h5, h6, h7⟩ := key hx hxt (hsub (Or.inl rfl))
      exact ⟨s, hs, z, hz, h5, mul_pos h (by linarith), h7⟩

end RefinedNotions.OpenBookClass

end
