/-
A global argument of the phases of the boundary arcs of a domain.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.Sutured.CountedSpinc.BandPhase
import Canon.Lemmas.Sutured.CountedSpinc.Bands

/-!
# The phase of a domain

Arcs on two families of circles on a surface give phases on bands about the circles.  Let an
integer function on the regions of the complement jump across every circle by the passages of its
arc.  Then the product of the phases has a real argument off its zeros, namely the function plus
the arguments on the bands, and where the function vanishes off a compact set, so does this
argument.

## Main results

* `Sutured.CountedSpinc.bandProd`, `Sutured.CountedSpinc.bandProd_eq_zero_iff`.
* `Sutured.CountedSpinc.exists_phase`.
-/

open Set Filter Topology Function Metric FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.CountedSpinc

/-- The argument of the phase of an arc, in turns, taken from below the core below it. -/
def bandArg (s t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 < 0 then bandArgBelow s t p else bandArgAbove s t p

theorem bandArg_periodic (s t y : ℝ) : Periodic (fun θ : ℝ => bandArg s t (θ, y)) (2 * π) :=
  fun θ => by simp only [bandArg, bandArgBelow_periodic, bandArgAbove_periodic]

theorem bandArg_eq_zero {s t : ℝ} {p : ℝ × ℝ} (h : 1 / 2 ≤ |p.2|) : bandArg s t p = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [bandArg, if_pos (by linarith), bandArgBelow_eq_zero h]
  · rw [bandArg, if_neg (by linarith), bandArgAbove_eq_zero h]

theorem bandFactor_eq_norm_mul_bandArg (s t : ℝ) (p : ℝ × ℝ) :
    (‖bandFactor s t p‖ : ℂ) * turns (bandArg s t p) = bandFactor s t p := by
  rw [bandArg]
  split_ifs
  exacts [(bandFactor_eq_norm_mul s t p).1, (bandFactor_eq_norm_mul s t p).2]

theorem continuousAt_bandArg {s t : ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0) (h : bandFactor s t p ≠ 0) :
    ContinuousAt (bandArg s t) p := by
  rcases hp.lt_or_gt with hlt | hgt
  · have hO : {q : ℝ × ℝ | q.2 < 0} ∈ 𝓝 p := (isOpen_Iio.preimage continuous_snd).mem_nhds hlt
    refine ((continuousWithinAt_bandArgBelow hlt.le h).continuousAt
      (mem_of_superset hO fun q (hq : q.2 < 0) => hq.le)).congr ?_
    filter_upwards [hO] with q (hq : q.2 < 0)
    rw [bandArg, if_pos hq]
  · have hO : {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 p := (isOpen_Ioi.preimage continuous_snd).mem_nhds hgt
    refine ((continuousWithinAt_bandArgAbove hgt.le h).continuousAt
      (mem_of_superset hO fun q (hq : 0 < q.2) => hq.le)).congr ?_
    filter_upwards [hO] with q (hq : 0 < q.2)
    rw [bandArg, if_neg hq.not_gt]

theorem exists_int_of_turns_eq {x y : ℝ} (h : turns x = turns y) : ∃ m : ℤ, x = y + m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ?_⟩
  have hne : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h2 : ((x : ℝ) : ℂ) = ((y + m : ℝ) : ℂ) := by
    push_cast
    refine mul_left_cancel₀ hne ?_
    linear_combination hm
  exact_mod_cast h2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- Positively oriented bands with disjoint images about the curves of a family. -/
structure IsBandFamily (c : Fin d → Circle → S) (G : Fin d → ℝ × ℝ → S) : Prop where
  /-- The bands. -/
  isBand : ∀ k, IsBand (G k)
  /-- Their cores are the curves. -/
  core : ∀ k s, G k (s, 0) = c k (Circle.exp s)
  /-- They are positive. -/
  positive : ∀ k, IsPositiveAt (G k) 0
  /-- They are disjoint. -/
  eq_of_apply_eq : ∀ k l (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G k p = G l q → k = l

/-- The product of the phases of the arcs. -/
def bandProd (G : Fin d → ℝ × ℝ → S) (s t : Fin d → ℝ) (q : S) : ℂ :=
  ∏ k, bandExtend (G k) (bandFactor (s k) (t k)) 1 q

/-- The sum of the arguments of the phases of the arcs. -/
def bandArgSum (G : Fin d → ℝ × ℝ → S) (s t : Fin d → ℝ) (q : S) : ℝ :=
  ∑ k, bandExtend (G k) (bandArg (s k) (t k)) 0 q

variable {c c' : Fin d → Circle → S} {G G' : Fin d → ℝ × ℝ → S}

omit [RiemannSurface S] in
theorem IsBandFamily.notMem_of_ne (h : IsBandFamily c G) {k l : Fin d} (hlk : l ≠ k) {p : ℝ × ℝ}
    (hp : |p.2| < 1) (r : ℝ × ℝ) (hr : |r.2| < 1) : G l r ≠ G k p :=
  fun e => hlk (h.eq_of_apply_eq l k r p hr hp e)

omit [RiemannSurface S] in
/-- In a band the product is its phase. -/
theorem IsBandFamily.bandProd_apply (h : IsBandFamily c G) (s t : Fin d → ℝ) {k : Fin d}
    {p : ℝ × ℝ} (hp : |p.2| < 1) : bandProd G s t (G k p) = bandFactor (s k) (t k) p := by
  rw [bandProd, Finset.prod_eq_single k (fun l _ hlk => bandExtend_of_notMem
    (fun r hr => h.notMem_of_ne hlk hp r hr)) (by simp)]
  exact bandExtend_apply (h.isBand k) (fun y θ => bandFactor_periodic _ _ θ y) hp

omit [RiemannSurface S] in
/-- In a band the sum is its argument. -/
theorem IsBandFamily.bandArgSum_apply (h : IsBandFamily c G) (s t : Fin d → ℝ) {k : Fin d}
    {p : ℝ × ℝ} (hp : |p.2| < 1) : bandArgSum G s t (G k p) = bandArg (s k) (t k) p := by
  rw [bandArgSum, Finset.sum_eq_single k (fun l _ hlk => bandExtend_of_notMem
    (fun r hr => h.notMem_of_ne hlk hp r hr)) (by simp)]
  exact bandExtend_apply (h.isBand k) (fun y => bandArg_periodic _ _ y) hp

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Off the bands the product is one and the sum zero. -/
theorem bandProd_of_forall_ne {s t : Fin d → ℝ} {q : S}
    (hq : ∀ k (p : ℝ × ℝ), |p.2| < 1 → G k p ≠ q) :
    bandProd G s t q = 1 ∧ bandArgSum G s t q = 0 :=
  ⟨Finset.prod_eq_one fun k _ => bandExtend_of_notMem (hq k),
    Finset.sum_eq_zero fun k _ => bandExtend_of_notMem (hq k)⟩

omit [RiemannSurface S] in
/-- The product is nowhere zero on bands other than at the ends of the arcs. -/
theorem IsBandFamily.bandProd_eq_zero_iff (h : IsBandFamily c G) {s t : Fin d → ℝ} {q : S} :
    bandProd G s t q = 0 ↔ ∃ k, Circle.exp (s k) ≠ Circle.exp (t k) ∧
      (q = c k (Circle.exp (s k)) ∨ q = c k (Circle.exp (t k))) := by
  have key : ∀ k, (∀ m : ℤ, t k ≠ s k + m * (2 * π)) ↔ Circle.exp (s k) ≠ Circle.exp (t k) :=
    fun k => by
      rw [ne_eq, eq_comm (a := Circle.exp (s k)), Circle.exp_eq_exp, not_exists]
  constructor
  · intro hq
    by_cases hin : ∃ k, ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G k p = q
    · obtain ⟨k, p, hp, rfl⟩ := hin
      rw [h.bandProd_apply s t hp, bandFactor_eq_zero_iff] at hq
      refine ⟨k, (key k).1 hq.1, ?_⟩
      obtain ⟨u, v⟩ := p
      obtain rfl : v = 0 := hq.2.1
      rw [h.core]
      exact hq.2.2.imp (fun hm => congrArg (c k) (Circle.exp_eq_exp.2 hm))
        fun hm => congrArg (c k) (Circle.exp_eq_exp.2 hm)
    · rw [(bandProd_of_forall_ne fun k p hp e => hin ⟨k, p, hp, e⟩).1] at hq
      exact absurd hq one_ne_zero
  · rintro ⟨k, hne, hq⟩
    rcases hq with rfl | rfl <;>
      rw [← h.core, h.bandProd_apply s t (by simp), bandFactor_eq_zero_iff]
    · exact ⟨(key k).2 hne, rfl, Or.inl ⟨0, by simp⟩⟩
    · exact ⟨(key k).2 hne, rfl, Or.inr ⟨0, by simp⟩⟩

/-- The product is continuous. -/
theorem IsBandFamily.continuous_bandProd (h : IsBandFamily c G) (s t : Fin d → ℝ) :
    Continuous (bandProd G s t) :=
  continuous_finsetProd _ fun k _ => continuous_bandExtend (h.isBand k)
    (fun y θ => bandFactor_periodic _ _ θ y) (fun _ hp => bandFactor_eq_one hp)
    fun _ _ => (continuous_bandFactor _ _).continuousAt

omit [RiemannSurface S] in
/-- The sum is an argument of the product, in turns. -/
theorem IsBandFamily.norm_mul_turns_bandArgSum (h : IsBandFamily c G) (s t : Fin d → ℝ) (q : S) :
    (‖bandProd G s t q‖ : ℂ) * turns (bandArgSum G s t q) = bandProd G s t q := by
  by_cases hin : ∃ k, ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G k p = q
  · obtain ⟨k, p, hp, rfl⟩ := hin
    rw [h.bandProd_apply s t hp, h.bandArgSum_apply s t hp, bandFactor_eq_norm_mul_bandArg]
  · obtain ⟨h1, h2⟩ := bandProd_of_forall_ne (s := s) (t := t) fun k p hp e => hin ⟨k, p, hp, e⟩
    simp [h1, h2, turns_zero]

/-- Off the curves the sum is continuous where the product does not vanish. -/
theorem IsBandFamily.continuousAt_bandArgSum (h : IsBandFamily c G) (s t : Fin d → ℝ) {q : S}
    (hq : ∀ k, q ∉ range (c k)) : ContinuousAt (bandArgSum G s t) q := by
  refine tendsto_finsetSum _ fun k _ => ?_
  by_cases hin : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G k p = q
  · obtain ⟨p, hp, rfl⟩ := hin
    have hp0 : p.2 ≠ 0 := fun e => hq k ⟨Circle.exp p.1, by rw [← h.core, ← e]⟩
    refine (continuousWithinAt_univ _ _).1 (continuousWithinAt_bandExtend (h.isBand k)
      (fun y => bandArg_periodic _ _ y) hp ?_)
    refine (continuousAt_bandArg hp0 fun e => ?_).continuousWithinAt
    exact hp0 (bandFactor_eq_zero_iff.1 e).2.1
  · refine ContinuousAt.congr continuousAt_const
      (bandExtend_eventuallyEq_const (h.isBand k) (fun y => bandArg_periodic _ _ y)
        (fun _ hp => bandArg_eq_zero hp) ?_).symm |>.tendsto
    rintro ⟨p, ⟨-, hp⟩, e⟩
    exact hin ⟨p, lt_of_le_of_lt (abs_le.2 hp) (by norm_num), e⟩

variable (hc : CurveFamily.IsCurveFamily c) (hc' : CurveFamily.IsCurveFamily c')
include hc hc'

/-- Across a curve off the other family the function and the two sums have one limit. -/
theorem exists_tendsto_of_mem_core (h : IsBandFamily c G) (h' : IsBandFamily c' G') {n : S → ℤ}
    (hn : ∀ u ∈ ((⋃ k, range (c k)) ∪ ⋃ k, range (c' k))ᶜ,
      ∀ w ∈ connectedComponentIn ((⋃ k, range (c k)) ∪ ⋃ k, range (c' k))ᶜ u, n w = n u)
    (s t s' t' : Fin d → ℝ) {k : Fin d} {θ : ℝ}
    (hθ : ∀ j, c k (Circle.exp θ) ∉ range (c' j))
    (hj : HasJump n (c k) θ (crossCount θ (s k) (t k)))
    (h0 : bandProd G s t (c k (Circle.exp θ)) ≠ 0) :
    c k (Circle.exp θ) ∈ closure ((⋃ k, range (c k)) ∪ ⋃ k, range (c' k))ᶜ ∧
      ∃ L, Tendsto (fun u => n u + bandArgSum G s t u + bandArgSum G' s' t' u)
        (𝓝[((⋃ k, range (c k)) ∪ ⋃ k, range (c' k))ᶜ] (c k (Circle.exp θ))) (𝓝 L) := by
  set C' := ⋃ k, range (c' k) with hC'def
  set C := (⋃ k, range (c k)) ∪ C' with hCdef
  have hcl : ∀ {e : Fin d → Circle → S}, CurveFamily.IsCurveFamily e → ∀ j, IsClosed (range (e j)) :=
    fun he j => (isCompact_range (he.continuous j)).isClosed
  have hC' : IsClosed C' := isClosed_iUnion_of_finite (hcl hc')
  have hC : IsClosed C := (isClosed_iUnion_of_finite (hcl hc)).union hC'
  set p₀ : ℝ × ℝ := (θ, 0) with hp₀
  have hGc := (h.isBand k).contMDiff.continuous
  have hq : G k p₀ = c k (Circle.exp θ) := h.core k θ
  have hqC' : G k p₀ ∉ C' := by rw [hq, hC'def, mem_iUnion, not_exists]; exact hθ
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1
    ((hC'.isOpen_compl.preimage hGc).mem_nhds hqC')
  set r := min ρ (1 / 2) with hr
  have hr0 : 0 < r := lt_min hρ (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hbox : ∀ p ∈ closedBall p₀ r, |p.2| < 1 ∧ G k p ∉ C' ∧ (p.2 ≠ 0 → G k p ∉ C) := by
    intro p hp
    have hp1 : |p.2| < 1 := by
      have : dist p.2 0 ≤ r := (le_max_right _ _).trans (mem_closedBall.1 hp)
      rw [Real.dist_eq, sub_zero] at this
      exact this.trans_lt hr1
    have hpC' : G k p ∉ C' := hρs (closedBall_subset_closedBall (min_le_left _ _) hp)
    refine ⟨hp1, hpC', fun hp0 hmem => hmem.elim (fun hm => ?_) hpC'⟩
    obtain ⟨l, z, hz⟩ := mem_iUnion.1 hm
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    rw [← h.core] at hz
    obtain rfl := h.eq_of_apply_eq l k (u, 0) p (by simp) hp1 hz
    exact hp0 ((h.isBand l).injective (u, 0) p (by simp) hp1 hz).1.symm
  have hconst : ∀ {A : Set (ℝ × ℝ)}, Convex ℝ A → A ⊆ closedBall p₀ r → (∀ p ∈ A, p.2 ≠ 0) →
      ∀ p ∈ A, ∀ p' ∈ A, n (G k p) = n (G k p') := by
    intro A hA hAr hA0 p hp p' hp'
    have hsub : G k '' A ⊆ Cᶜ := by
      rintro _ ⟨a, ha, rfl⟩
      exact (hbox a (hAr ha)).2.2 (hA0 a ha)
    exact hn _ (hsub ⟨p', hp', rfl⟩) _ ((hA.isPreconnected.image _ hGc.continuousOn)
      |>.subset_connectedComponentIn ⟨p', hp', rfl⟩ hsub ⟨p, hp, rfl⟩)
  have hmemV : ∀ v : ℝ, |v| ≤ r → (θ, v) ∈ closedBall p₀ r := fun v hv => by
    rw [mem_closedBall, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_le hr0.le hv
  have hjump : n (G k (θ, r)) - n (G k (θ, -r)) = crossCount θ (s k) (t k) := by
    refine sub_eq_of_hasJump (h.isBand k) (h.positive k) (hc.contMDiff k) (hc.injective k)
      (hc.velocity_ne_zero k) (h.core k) hC (C' := C' ∪ ⋃ l : {l // l ≠ k}, range (c l))
      (hC'.union (isClosed_iUnion_of_finite fun l => hcl hc l)) ?_ hn hj ?_ hr0
      fun v hv hv0 => (hbox _ (hmemV v (abs_le.2 hv))).2.2 hv0
    · rintro u (hu | hu)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hu
        by_cases hlk : l = k
        · exact Or.inl (hlk ▸ hl)
        · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨l, hlk⟩, hl⟩))
      · exact Or.inr (Or.inl hu)
    · rintro (hm | hm)
      · exact hqC' hm
      · obtain ⟨⟨l, hl⟩, hlm⟩ := mem_iUnion.1 hm
        rw [h.core] at hlm
        exact disjoint_left.1 (hc.disjoint hl) hlm ⟨_, rfl⟩
  have hfac : bandFactor (s k) (t k) p₀ ≠ 0 := by
    rw [← h.bandProd_apply s t (p := p₀) (by simp [hp₀]), hq]; exact h0
  have hsides := bandArgAbove_sub_bandArgBelow hfac
  set F : ℝ × ℝ → ℝ := fun p => n (G k p) + bandArgSum G s t (G k p) + bandArgSum G' s' t' (G k p)
  set L : ℝ := n (G k (θ, r)) + bandArgAbove (s k) (t k) p₀ + bandArgSum G' s' t' (G k p₀)
  have hC'q : ∀ j, G k p₀ ∉ range (c' j) := fun j hm => hqC' (mem_iUnion.2 ⟨j, hm⟩)
  have hother : ContinuousAt (fun p => bandArgSum G' s' t' (G k p)) p₀ :=
    (h'.continuousAt_bandArgSum s' t' hC'q).comp hGc.continuousAt
  have hball : closedBall p₀ r ∈ 𝓝 p₀ := closedBall_mem_nhds _ hr0
  have hhalf : Tendsto F (𝓝[{p | p.2 ≠ 0}] p₀) (𝓝 L) := by
    rw [show {p : ℝ × ℝ | p.2 ≠ 0} = {p | p.2 < 0} ∪ {p | 0 < p.2} from
      Set.ext fun p => lt_or_lt_iff_ne.symm, nhdsWithin_union]
    refine tendsto_sup.2 ⟨?_, ?_⟩
    · have hA : Convex ℝ (closedBall p₀ r ∩ {p : ℝ × ℝ | p.2 < 0}) :=
        (convex_closedBall _ _).inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
      have hLeq : L = n (G k (θ, -r)) + bandArgBelow (s k) (t k) p₀ +
          bandArgSum G' s' t' (G k p₀) := by
        have : (n (G k (θ, r)) : ℝ) - n (G k (θ, -r)) = crossCount θ (s k) (t k) := by
          exact_mod_cast hjump
        simp only [L, hp₀] at hsides ⊢
        linarith
      rw [hLeq]
      refine Tendsto.congr' ?_ ((((continuousWithinAt_bandArgBelow (le_refl (0 : ℝ)) hfac).mono
        fun p (hp : p.2 < 0) => hp.le).const_add (n (G k (θ, -r)) : ℝ)).add
        hother.continuousWithinAt).tendsto
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with p hp (hp0 : p.2 < 0)
      simp only [F, h.bandArgSum_apply s t (hbox p hp).1, bandArg, if_pos hp0]
      rw [hconst hA inter_subset_left (fun _ hp => (hp.2 : _ < _).ne) p ⟨hp, hp0⟩ (θ, -r)
        ⟨hmemV _ (by rw [abs_neg, abs_of_pos hr0]), neg_lt_zero.2 hr0⟩]
      rfl
    · have hA : Convex ℝ (closedBall p₀ r ∩ {p : ℝ × ℝ | 0 < p.2}) :=
        (convex_closedBall _ _).inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
      refine Tendsto.congr' ?_ ((((continuousWithinAt_bandArgAbove (le_refl (0 : ℝ)) hfac).mono
        fun p (hp : 0 < p.2) => hp.le).const_add (n (G k (θ, r)) : ℝ)).add
        hother.continuousWithinAt).tendsto
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with p hp (hp0 : 0 < p.2)
      simp only [F, h.bandArgSum_apply s t (hbox p hp).1, bandArg, if_neg hp0.not_gt]
      rw [hconst hA inter_subset_left (fun _ hp => (hp.2 : _ < _).ne') p ⟨hp, hp0⟩ (θ, r)
        ⟨hmemV _ (abs_of_pos hr0).le, hr0⟩]
      rfl
  have hsub : ∀ᶠ p in 𝓝 p₀, G k p ∈ Cᶜ → p.2 ≠ 0 := Eventually.of_forall fun p hp e => hp (Or.inl
    (mem_iUnion.2 ⟨k, Circle.exp p.1, by rw [← h.core, ← e]⟩))
  rw [← hq]
  constructor
  · refine mem_closure_of_tendsto (f := fun ε : ℝ => G k (θ, ε)) (b := 𝓝[>] (0 : ℝ))
      ((hGc.comp (continuous_const.prodMk continuous_id)).tendsto' 0 (G k p₀) rfl |>.mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [Ioc_mem_nhdsGT hr0] with ε hε
    exact (hbox _ (hmemV ε (by rw [abs_of_pos hε.1]; exact hε.2))).2.2 hε.1.ne'
  · refine ⟨L, ?_⟩
    rw [nhdsWithin, ← map_nhds_band (h.isBand k) (p := p₀) (by simp [hp₀]), ← Filter.push_pull,
      tendsto_map'_iff, comap_principal]
    refine hhalf.mono_left (le_inf inf_le_left (le_principal_iff.2 ?_))
    exact mem_inf_of_inter (hsub) (mem_principal_self _) fun p hp => hp.1 hp.2

omit hc hc'

variable {a b : Fin d → Circle → S} {GA GB : Fin d → ℝ × ℝ → S}

/-- **The phase of a domain.**  Off the zeros of the two products their product has a real
argument in turns, which vanishes off a compact set if the function does. -/
theorem exists_phase (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) (hA : IsBandFamily a GA) (hB : IsBandFamily b GB) {n : S → ℤ}
    (hn : ∀ u ∈ ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ,
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ u, n w = n u)
    {K : Set S} (hK : IsCompact K)
    (hnK : ∀ u ∈ ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ, u ∉ K → n u = 0) {s t s' t' : Fin d → ℝ}
    (hjA : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump n (a k) θ (crossCount θ (s k) (t k)))
    (hjB : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump n (b k) θ (crossCount θ (s' k) (t' k))) :
    ∃ N : S → ℝ, ContinuousOn N {q | bandProd GA s t q * bandProd GB s' t' q ≠ 0} ∧
      (∀ q, bandProd GA s t q * bandProd GB s' t' q ≠ 0 →
        (‖bandProd GA s t q * bandProd GB s' t' q‖ : ℂ) * turns (N q) =
          bandProd GA s t q * bandProd GB s' t' q) ∧
      ∃ K', IsCompact K' ∧ ∀ q ∉ K', N q = 0 := by
  set C := (⋃ k, range (a k)) ∪ ⋃ k, range (b k) with hCdef
  have hcl : ∀ {e : Fin d → Circle → S}, CurveFamily.IsCurveFamily e → IsCompact (⋃ j, range (e j)) :=
    fun he => isCompact_iUnion fun j => isCompact_range (he.continuous j)
  have hCk : IsCompact C := (hcl ha).union (hcl hb)
  have hCo : IsOpen Cᶜ := hCk.isClosed.isOpen_compl
  set w : S → ℂ := fun q => bandProd GA s t q * bandProd GB s' t' q with hw
  have hwc : Continuous w := (hA.continuous_bandProd s t).mul (hB.continuous_bandProd s' t')
  set N₀ : S → ℝ := fun u => n u + bandArgSum GA s t u + bandArgSum GB s' t' u with hN₀
  have hturns : ∀ u, (‖w u‖ : ℂ) * turns (N₀ u) = w u := fun u => by
    simp only [hN₀, turns_add, turns_int, one_mul, hw, norm_mul, Complex.ofReal_mul]
    linear_combination (bandProd GB s' t' u) * hA.norm_mul_turns_bandArgSum s t u +
      ((‖bandProd GA s t u‖ : ℂ) * turns (bandArgSum GA s t u)) *
        hB.norm_mul_turns_bandArgSum s' t' u
  -- off the curves
  have hoff : ∀ q ∈ Cᶜ, ContinuousAt N₀ q := fun q hq => by
    have hq1 : ∀ k, q ∉ range (a k) := fun k hm => hq (Or.inl (mem_iUnion.2 ⟨k, hm⟩))
    have hq2 : ∀ k, q ∉ range (b k) := fun k hm => hq (Or.inr (mem_iUnion.2 ⟨k, hm⟩))
    refine (ContinuousAt.add ?_ (hA.continuousAt_bandArgSum s t hq1)).add
      (hB.continuousAt_bandArgSum s' t' hq2)
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    refine (continuousAt_const (y := (n q : ℝ))).congr ?_
    filter_upwards [hCo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hq)] with u hu
    rw [hn q hq u hu]
  have hsingle : ∀ q, w q ≠ 0 → ¬(q ∈ ⋃ k, range (a k)) ∨ ¬(q ∈ ⋃ k, range (b k)) →
      q ∈ closure Cᶜ ∧ ∃ L, Tendsto N₀ (𝓝[Cᶜ] q) (𝓝 L) := by
    intro q hq0 hq1
    by_cases hqC : q ∈ C
    · simp only [hw, mul_ne_zero_iff] at hq0
      rcases hqC with hqa | hqb
      · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hqa
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        have hθ : ∀ j, a k (Circle.exp θ) ∉ range (b j) := fun j hm =>
          hq1.elim (fun h => h hqa) fun h => h (mem_iUnion.2 ⟨j, hm⟩)
        exact exists_tendsto_of_mem_core ha hb hA hB hn s t s' t' hθ (hjA k θ hθ) hq0.1
      · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hqb
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        have hθ : ∀ j, b k (Circle.exp θ) ∉ range (a j) := fun j hm =>
          hq1.elim (fun h => h (mem_iUnion.2 ⟨j, hm⟩)) fun h => h hqb
        have h := exists_tendsto_of_mem_core hb ha hB hA (n := n)
          (by rw [union_comm]; exact hn) s' t' s t hθ (hjB k θ hθ) hq0.2
        rw [union_comm, ← hCdef] at h
        obtain ⟨h1, L, h2⟩ := h
        exact ⟨h1, L, h2.congr fun u => by simp only [hN₀]; ring⟩
    · exact ⟨subset_closure hqC, N₀ q, (hoff q hqC).continuousWithinAt⟩
  set N := extendFrom Cᶜ N₀ with hN
  have hN_turns : ∀ q, q ∈ closure Cᶜ → (∃ L, Tendsto N₀ (𝓝[Cᶜ] q) (𝓝 L)) →
      (‖w q‖ : ℂ) * turns (N q) = w q := by
    rintro q hq ⟨L, hL⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hq
    rw [hN, extendFrom_eq hq hL]
    refine tendsto_nhds_unique (l := 𝓝[Cᶜ] q) ?_ ((hwc.tendsto q).mono_left nhdsWithin_le_nhds)
    exact (((Complex.continuous_ofReal.comp hwc.norm).tendsto q).mono_left nhdsWithin_le_nhds
      |>.mul ((continuous_turns.tendsto L).comp hL)).congr hturns
  -- at a crossing
  have hall : ∀ q, w q ≠ 0 → q ∈ closure Cᶜ ∧ ∃ L, Tendsto N₀ (𝓝[Cᶜ] q) (𝓝 L) := by
    intro q hq0
    by_cases hq1 : q ∉ (⋃ k, range (a k)) ∨ q ∉ ⋃ k, range (b k)
    · exact hsingle q hq0 hq1
    simp only [not_or, not_not] at hq1
    have hfin := finite_curves_inter ha hb hab
    set Z := (((⋃ k, range (a k)) ∩ ⋃ k, range (b k)) \ {q}) ∪ {u | w u = 0} with hZ
    have hZc : IsClosed Z :=
      (hfin.subset sdiff_subset).isClosed.union (isClosed_eq hwc continuous_const)
    have hqZ : q ∉ Z := fun h => h.elim (fun h => h.2 rfl) hq0
    set φ := chartAt ℂ q
    have hev : ∀ᶠ u in 𝓝 q, u ∉ Z ∧ w u / w q ∈ Complex.slitPlane :=
      (hZc.isOpen_compl.eventually_mem hqZ).and ((hwc.div_const (w q)).continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds (by simp [hq0, Complex.one_mem_slitPlane])))
    have hev' : ∀ᶠ z in 𝓝 (φ q), z ∈ φ.target ∧ φ.symm z ∉ Z ∧
        w (φ.symm z) / w q ∈ Complex.slitPlane := by
      refine Filter.Eventually.and (φ.open_target.eventually_mem (mem_chart_target ℂ q)) ?_
      exact (φ.tendsto_symm (mem_chart_source ℂ q)).eventually hev
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev'
    set V := φ.symm '' ball (φ q) r with hV
    have hVs : ball (φ q) r ⊆ φ.target := fun z hz => (hball (mem_ball.1 hz)).1
    have hVo : IsOpen V := φ.isOpen_image_symm_of_subset_target isOpen_ball hVs
    have hqV : q ∈ V := ⟨φ q, mem_ball_self hr, φ.left_inv (mem_chart_source ℂ q)⟩
    set P := φ.symm '' ((fun x : ℝ × ℝ => φ q + (x.1 : ℂ) * turns x.2) '' (Ioo 0 r ×ˢ univ)) with hP
    have hpol : ∀ x ∈ Ioo 0 r ×ˢ (univ : Set ℝ),
        φ q + (x.1 : ℂ) * turns x.2 ∈ ball (φ q) r := fun x hx => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_turns, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hx.1.1]
      exact hx.1.2
    have hPpre : IsPreconnected P := by
      refine ((isPreconnected_Ioo.prod isPreconnected_univ).image _ ?_).image _
        (φ.continuousOn_symm.mono ?_)
      · have := continuous_turns
        fun_prop
      · rintro _ ⟨x, hx, rfl⟩; exact hVs (hpol x hx)
    have hVP : ∀ u ∈ V, u ≠ q → u ∈ P := by
      rintro _ ⟨z, hz, rfl⟩ hne
      refine ⟨z, ⟨(‖z - φ q‖, (z - φ q).arg / (2 * π)), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 ?_),
        mem_ball_iff_norm.1 hz⟩, mem_univ _⟩, ?_⟩, rfl⟩
      · rintro rfl; exact hne (φ.left_inv (mem_chart_source ℂ q))
      · simp [norm_mul_turns_arg]
    have hPgood : ∀ u ∈ P, w u ≠ 0 ∧ (u ∉ (⋃ k, range (a k)) ∨ u ∉ ⋃ k, range (b k)) ∧
        w u / w q ∈ Complex.slitPlane := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hz := hpol x hx
      obtain ⟨-, h1, h2⟩ := hball (mem_ball.1 hz)
      refine ⟨fun e => h1 (Or.inr e), not_and_or.1 fun e => h1 (Or.inl ⟨e, fun e' => ?_⟩), h2⟩
      have h3 := congrArg φ (mem_singleton_iff.1 e')
      rw [φ.right_inv (hVs hz), add_eq_left] at h3
      exact (mul_ne_zero (by simpa using hx.1.1.ne') (turns_ne_zero _)) h3
    set ψ : S → ℝ := fun u => (w u / w q).arg / (2 * π) + (w q).arg / (2 * π) with hψ
    have hψc : ∀ u, w u / w q ∈ Complex.slitPlane → ContinuousAt ψ u := fun u hu =>
      ((((Complex.continuousAt_arg hu).comp (f := fun v => w v / w q)
        (hwc.div_const _).continuousAt).div_const _)).add continuousAt_const
    have hψt : ∀ u, (‖w u‖ : ℂ) * turns (ψ u) = w u := fun u => by
      have h1 := norm_mul_turns_arg (w u / w q)
      have h2 := norm_mul_turns_arg (w q)
      rw [norm_div, Complex.ofReal_div] at h1
      simp only [hψ, turns_add]
      have hne : (‖w q‖ : ℂ) ≠ 0 := by simpa using hq0
      calc _ = ((‖w u‖ : ℂ) / ‖w q‖ * turns ((w u / w q).arg / (2 * π))) *
            ((‖w q‖ : ℂ) * turns ((w q).arg / (2 * π))) := by field_simp
        _ = w u := by rw [h1, h2, div_mul_cancel₀ _ hq0]
    have hint : ∀ u ∈ P, ∃ m : ℤ, N u = ψ u + m := fun u hu => by
      obtain ⟨hu0, hu1, -⟩ := hPgood u hu
      obtain ⟨hcl', hL⟩ := hsingle u hu0 hu1
      exact exists_int_of_turns_eq (mul_left_cancel₀ (by simpa using hu0)
        ((hN_turns u hcl' hL).trans (hψt u).symm))
    have hNc : ContinuousOn N P := continuousOn_extendFrom
      (fun u hu => (hsingle u (hPgood u hu).1 (hPgood u hu).2.1).1)
      fun u hu => (hsingle u (hPgood u hu).1 (hPgood u hu).2.1).2
    choose! m hm using hint
    have hmc : ContinuousOn m P := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuousOn_iff]
      refine (hNc.sub fun u hu => (hψc u (hPgood u hu).2.2).continuousWithinAt).congr fun u hu => ?_
      simp [hm u hu]
    obtain ⟨ka, za, hza⟩ := mem_iUnion.1 hq1.1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective za
    have hclq : q ∈ closure Cᶜ := by
      have hlim : Tendsto (fun u : ℝ => a ka (Circle.exp u)) (𝓝[≠] θ) (𝓝[≠] q) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(((ha.continuous ka).comp
          Circle.exp.continuous).tendsto' θ q hza).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show θ - π < θ by linarith [Real.pi_pos])
          (show θ < θ + π by linarith [Real.pi_pos])), self_mem_nhdsWithin] with u hu hne he
        obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1
          (ha.injective ka ((mem_singleton_iff.1 he).trans hza.symm))
        have hj0 : |(j : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [hu.1, Real.pi_pos],
          by nlinarith [hu.2, Real.pi_pos]⟩
        obtain rfl : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj0)
        exact hne (by simpa using hj)
      refine isClosed_closure.mem_of_tendsto (hlim.mono_right nhdsWithin_le_nhds) ?_
      filter_upwards [hlim.eventually (inter_mem (nhdsWithin_le_nhds (hVo.mem_nhds hqV))
        self_mem_nhdsWithin)] with u hu
      exact (hsingle _ (hPgood _ (hVP _ hu.1 hu.2)).1 (hPgood _ (hVP _ hu.1 hu.2)).2.1).1
    refine ⟨hclq, ?_⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hclq
    obtain ⟨u₀, hu₀V, hu₀C⟩ := mem_closure_iff_nhds.1 hclq V (hVo.mem_nhds hqV)
    have hqC : q ∈ C := Or.inl hq1.1
    have hu₀P := hVP u₀ hu₀V fun e => hu₀C (e ▸ hqC)
    refine ⟨ψ q + m u₀, Tendsto.congr' ?_ (((hψc q (by simp [hq0, Complex.one_mem_slitPlane]))
      |>.continuousWithinAt (s := Cᶜ)).add continuousWithinAt_const).tendsto⟩
    filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hqV), self_mem_nhdsWithin] with u hu huC
    have huP := hVP u hu fun e => huC (e ▸ hqC)
    have e1 : N u = N₀ u := extendFrom_eq (subset_closure huC) (hoff u huC).continuousWithinAt
    rw [← e1, hm u huP, hPpre.constant hmc huP hu₀P]
    rfl
  refine ⟨N, continuousOn_extendFrom (fun q hq => (hall q hq).1) fun q hq => (hall q hq).2,
    fun q hq => hN_turns q (hall q hq).1 (hall q hq).2, ?_⟩
  set mid : (Fin d → ℝ × ℝ → S) → Set S :=
    fun G => ⋃ k, G k '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)) with hmid
  have hK' : IsCompact (K ∪ C ∪ (mid GA ∪ mid GB)) :=
    (hK.union hCk).union ((isCompact_iUnion fun k => isCompact_middle (hA.isBand k)).union
      (isCompact_iUnion fun k => isCompact_middle (hB.isBand k)))
  refine ⟨_, hK', fun q hq => ?_⟩
  simp only [mem_union, not_or] at hq
  obtain ⟨⟨hqK, hqC⟩, hqA, hqB⟩ := hq
  have hqC' : q ∈ Cᶜ := hqC
  rw [hN, extendFrom_eq (subset_closure hqC') (hoff q hqC').continuousWithinAt]
  simp only [hN₀, bandArgSum, hnK q hqC' hqK, Int.cast_zero, zero_add]
  have hz : ∀ {e : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S}, IsBandFamily e G →
      q ∉ mid G → ∀ (s t : Fin d → ℝ) k, bandExtend (G k) (bandArg (s k) (t k)) 0 q = 0 :=
    fun hG hm s t k => (bandExtend_eventuallyEq_const (hG.isBand k)
      (fun y => bandArg_periodic _ _ y) (fun _ hp => bandArg_eq_zero hp)
      fun h => hm (mem_iUnion.2 ⟨k, h⟩)).eq_of_nhds
  rw [Finset.sum_eq_zero fun k _ => hz hA hqA s t k,
    Finset.sum_eq_zero fun k _ => hz hB hqB s' t' k, add_zero]

end Sutured.CountedSpinc
