/-
Existence of functions with simple poles, simple critical points and given zeros.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Combination
import Mathlib.Analysis.Meromorphic.NormalForm
import Batteries.Data.Fin.Fold
import Canon.AlgebraicTopology.CohomologyRing
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

/-!
# Existence of generic covers

Suppose that on a compact Riemann surface, for every divisor of degree at least `c` on the
component of a point, some function allowed by the divisor has there exactly the order allowed.
Then for every finite set `P` with enough points on each component and every finite set `S` off
`P` there is a function with simple poles at `P`, zero and unramified on `S`, and with simple
critical points only.  Vanishing on the branches it descends to every nodal curve with special
points in `S`.

## Main definitions

* `StableMappingClass.Moduli.componentDegree`: the degree of a divisor on a component.
* `StableMappingClass.Moduli.HasSharpSeries`: sharp orders are attained in degree at least `c`.

## Main results

* `StableMappingClass.Moduli.exists_isGenericCover_of_hasSharpSeries`: generic covers exist.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The degree of a divisor on the connected component of a point, a linear function of the
divisor. -/
noncomputable def componentDegree (x : X) : (X →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ ((connectedComponent x).indicator 1)

/-- In degree at least `c` on the component of `x`, some function allowed by a divisor has exactly
the order allowed at `x`. -/
def HasSharpSeries (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    (c : ℤ) : Prop :=
  ∀ (x : X) (D : X →₀ ℤ), c ≤ componentDegree x D → ∃ f : X → ℂ,
    RiemannSurface.MeromorphicOn f univ ∧
      (∀ y, ((-D y : ℤ) : WithTop ℤ) ≤ RiemannSurface.order f y) ∧
        RiemannSurface.order f x = ((-D x : ℤ) : WithTop ℤ)

/-- A function of positive order at a point where it is holomorphic vanishes there. -/
theorem apply_eq_zero_of_order_pos {g : X → ℂ} {x : X} (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x)
    (h : 0 < RiemannSurface.order g x) : g x = 0 := by
  have hc : ContinuousAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    refine ContinuousAt.comp ?_ ((chartAt ℂ x).continuousAt_symm
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact hg.continuousAt
  have h1 := tendsto_zero_of_meromorphicOrderAt_pos h
  have h2 := tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds) h1
  rwa [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h2

open Classical in
/-- The divisor of the points of `P`, less those of `T` and `j` times `x`. -/
noncomputable def testDivisor (P T : Finset X) (x : X) (j : ℤ) : X →₀ ℤ :=
  ∑ p ∈ P, Finsupp.single p 1 - ∑ s ∈ T, Finsupp.single s 1 - Finsupp.single x j

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] in
open Classical in
/-- The values of a test divisor. -/
theorem testDivisor_apply (P T : Finset X) (x y : X) (j : ℤ) :
    testDivisor P T x j y = (if y ∈ P then 1 else 0) - (if y ∈ T then 1 else 0) -
      (if x = y then j else 0) := by
  simp [testDivisor, Finsupp.single_apply, Finset.sum_ite_eq']

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- The degree of a test divisor on the component of its point. -/
theorem le_componentDegree_testDivisor (P T : Finset X) (x : X) (j : ℤ) :
    ((((P : Set X) ∩ connectedComponent x).ncard : ℤ) - T.card - j) ≤
      componentDegree x (testDivisor P T x j) := by
  classical
  have hP : ∑ p ∈ P, (connectedComponent x).indicator (1 : X → ℤ) p =
      (((P : Set X) ∩ connectedComponent x).ncard : ℤ) := by
    rw [show (P : Set X) ∩ connectedComponent x = ↑(P.filter (· ∈ connectedComponent x)) by
      ext z; simp, Set.ncard_coe_finset]
    simp [Set.indicator_apply]
  have hT : ∑ s ∈ T, (connectedComponent x).indicator (1 : X → ℤ) s ≤ (T.card : ℤ) := by
    refine (Finset.sum_le_sum fun s _ => ?_ : _ ≤ ∑ s ∈ T, (1 : ℤ)).trans (by simp)
    by_cases hs : s ∈ connectedComponent x <;> simp [hs]
  simp only [componentDegree, testDivisor, map_sub, map_sum, Finsupp.linearCombination_single,
    Set.indicator_of_mem mem_connectedComponent, Pi.one_apply, smul_eq_mul, mul_one, one_mul]
  exact sub_le_sub (sub_le_sub hP.ge hT) le_rfl

/-- The determinant of the first two derivatives of a simple pole and a simple zero does not
vanish next to the point. -/
theorem eventually_det_ne_zero {u v : ℂ → ℂ} {c : ℂ} (hu : MeromorphicAt u c)
    (hu' : meromorphicOrderAt u c = ((-1 : ℤ) : WithTop ℤ)) (hv : AnalyticAt ℂ v c)
    (hv' : meromorphicOrderAt v c = ((1 : ℤ) : WithTop ℤ)) :
    ∀ᶠ z in 𝓝[≠] c, deriv u z * deriv (deriv v) z - deriv v z * deriv (deriv u) z ≠ 0 := by
  have hu1 : meromorphicOrderAt (deriv u) c = ((-2 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hu'
  have hu2 : meromorphicOrderAt (deriv (deriv u)) c = ((-3 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hu1
  have hv1 : meromorphicOrderAt (deriv v) c = ((0 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hv'
  have hv2 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (deriv (deriv v)) c :=
    hv.deriv.deriv.meromorphicOrderAt_nonneg
  have ha : MeromorphicAt (deriv u * deriv (deriv v)) c :=
    hu.deriv.mul hv.deriv.deriv.meromorphicAt
  have hb : MeromorphicAt (-(deriv v * deriv (deriv u))) c :=
    (hv.deriv.meromorphicAt.mul hu.deriv.deriv).neg
  have hbo : meromorphicOrderAt (-(deriv v * deriv (deriv u))) c = ((-3 : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_neg, meromorphicOrderAt_mul hv.deriv.meromorphicAt hu.deriv.deriv,
      hv1, hu2, ← WithTop.coe_add, zero_add]
  have hao : ((-2 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (deriv u * deriv (deriv v)) c := by
    rw [meromorphicOrderAt_mul hu.deriv hv.deriv.deriv.meromorphicAt, hu1]
    exact le_add_of_nonneg_right hv2
  have hlt : meromorphicOrderAt (-(deriv v * deriv (deriv u))) c <
      meromorphicOrderAt (deriv u * deriv (deriv v)) c := by
    rw [hbo]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by norm_num)) hao
  have hne := meromorphicOrderAt_add_eq_right_of_lt ha hlt
  have := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (ha.add hb)).1
    (by rw [hne, hbo]; exact WithTop.coe_ne_top)
  refine this.mono fun z hz => ?_
  simpa [sub_eq_add_neg] using hz

/-- **Functions with simple poles and simple critical points.** -/
theorem exists_generic_function [CompactSpace X] {c : ℤ} (hX : HasSharpSeries X c)
    (P S : Finset X) (hPS : Disjoint P S)
    (hP : ∀ x, c + S.card + 2 ≤ (((P : Set X) ∩ connectedComponent x).ncard : ℤ)) :
    ∃ f : X → ℂ, (∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧
      (∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ) ∧ f p = 0) ∧
      (∀ s ∈ S, f s = 0 ∧
        RiemannSurface.order (fun y => f y - f s) s = ((1 : ℤ) : WithTop ℤ)) ∧
      ∀ x ∉ P, RiemannSurface.order (fun y => f y - f x) x ≤ ((2 : ℤ) : WithTop ℤ) := by
  classical
  -- functions with the poles and zeros allowed and a prescribed order at one point
  have get : ∀ (x : X) (j : ℤ), 0 ≤ j → j ≤ 2 → (x ∉ P → 1 ≤ j) → ∃ g : X → ℂ,
      (∀ y, RiemannSurface.MeromorphicAt g y) ∧
      (∀ y ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) ∧
      (0 ≤ RiemannSurface.order g x → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x) ∧
      (∀ p ∈ P, ((-1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order g p) ∧
      (∀ s ∈ S, g s = 0) ∧
      RiemannSurface.order g x = ((j - if x ∈ P then 1 else 0 : ℤ) : WithTop ℤ) := by
    intro x j hj0 hj2 hjx
    set T := S.erase x
    have hdeg := le_componentDegree_testDivisor P T x j
    have hcard : T.card ≤ S.card := Finset.card_le_card (Finset.erase_subset x S)
    obtain ⟨f, hf, hfD, hfx⟩ :=
      hX x (testDivisor P T x j) (by have := hP x; omega)
    obtain ⟨g, hgo, hgm, hgd, -⟩ := exists_holomorphic_representative hf
    have hval : ∀ y, y ∉ P → (0 : ℤ) ≤ -testDivisor P T x j y := fun y hy => by
      rw [testDivisor_apply]
      split_ifs <;> omega
    have hpos : ∀ y, y ∉ P → (0 : WithTop ℤ) ≤ RiemannSurface.order f y := fun y hy =>
      le_trans (by exact_mod_cast hval y hy) (hfD y)
    refine ⟨g, hgm, fun y hy => hgd y (hpos y hy), fun h => hgd x (hgo x ▸ h), fun p hp => ?_,
      fun s hs => ?_, ?_⟩
    · rw [hgo]
      refine le_trans (WithTop.coe_le_coe.2 ?_) (hfD p)
      rw [testDivisor_apply]
      split_ifs <;> omega
    · have hsP : s ∉ P := Finset.disjoint_right.1 hPS hs
      refine apply_eq_zero_of_order_pos (hgd s (hpos s hsP)) ?_
      rw [hgo]
      refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) (hfD s)
      rw [testDivisor_apply, if_neg hsP]
      by_cases hsx : x = s
      · subst hsx
        simpa [T] using lt_of_lt_of_le zero_lt_one (hjx hsP)
      · simp [T, hsx, Ne.symm hsx, hs]
    · rw [hgo, hfx, testDivisor_apply]
      simp only [T, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, if_false, if_true]
      congr 1
      split_ifs <;> omega
  choose u hum hud _ hup hus hux using fun x : X =>
    get x (if x ∈ P then 0 else 1) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      fun h => by simp [h]
  choose v hvm hvd hvx' hvp hvs hvx using fun x : X =>
    get x 2 (by norm_num) le_rfl fun _ => by norm_num
  -- near every point the two functions have independent derivatives
  have hjet : ∀ x, ∀ᶠ y in 𝓝 x, y ∉ P →
      deriv (u x ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) *
          deriv (deriv (v x ∘ (chartAt ℂ x).symm)) (chartAt ℂ x y) -
        deriv (v x ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) *
          deriv (deriv (u x ∘ (chartAt ℂ x).symm)) (chartAt ℂ x y) ≠ 0 := by
    intro x
    have hxs := mem_chart_source ℂ x
    have htend : Tendsto (chartAt ℂ x) (𝓝 x) (𝓝 (chartAt ℂ x x)) :=
      ((chartAt ℂ x).continuousAt hxs).tendsto
    have hnear : ∀ᶠ y in 𝓝 x, y ∉ P.erase x :=
      (P.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    by_cases hxP : x ∈ P
    · have hu' : meromorphicOrderAt (u x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
          ((-1 : ℤ) : WithTop ℤ) := by
        have := hux x
        rwa [if_pos hxP, if_pos hxP] at this
      have hv' : meromorphicOrderAt (v x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
          ((1 : ℤ) : WithTop ℤ) := by
        have := hvx x
        rwa [if_pos hxP] at this
      have hva : AnalyticAt ℂ (v x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
        refine analyticAt_chart hxs (hnear.mono fun y hy => ?_)
        by_cases hyx : y = x
        · subst hyx
          exact hvx' y (by rw [hvx y, if_pos hxP]; norm_num)
        · exact hvd x y fun h => hy (Finset.mem_erase.2 ⟨hyx, h⟩)
      have hdet := eventually_det_ne_zero (hum x x) hu' hva hv'
      rw [eventually_nhdsWithin_iff] at hdet
      filter_upwards [htend.eventually hdet, (chartAt ℂ x).open_source.mem_nhds hxs]
        with y hy hys hyP
      exact hy fun h => hyP ((chartAt ℂ x).injOn hys hxs h ▸ hxP)
    · have hno : ∀ᶠ y in 𝓝 x, y ∉ P := hnear.mono fun y hy h => hy
        (Finset.mem_erase.2 ⟨fun e => hxP (e ▸ h), h⟩)
      have hua := analyticAt_chart hxs (hno.mono fun y hy => hud x y hy)
      have hva := analyticAt_chart hxs (hno.mono fun y hy => hvd x y hy)
      have hu1 : deriv (u x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
        have h : meromorphicOrderAt (u x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
            ((1 : ℤ) : WithTop ℤ) := by
          have := hux x
          rwa [if_neg hxP, if_neg hxP] at this
        exact hua.deriv.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.1
          (meromorphicOrderAt_deriv_eq_sub_one (by norm_num) h)
      have hv : meromorphicOrderAt (v x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
          ((2 : ℤ) : WithTop ℤ) := by
        have := hvx x
        rwa [if_neg hxP] at this
      have hv1 := meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hv
      have hv1' : deriv (v x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0 := by
        by_contra hne
        have h0 := hva.deriv.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 hne
        rw [hv1] at h0
        norm_num at h0
      have hv2 : deriv (deriv (v x ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) ≠ 0 :=
        hva.deriv.deriv.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.1
          (meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hv1)
      have hcont := ((hua.deriv.mul hva.deriv.deriv).sub
        (hva.deriv.mul hua.deriv.deriv)).continuousAt
      have hne := hcont.eventually_ne (y := (0 : ℂ)) (by simp [hu1, hv1', hv2])
      filter_upwards [htend.eventually hne] with y hy _
      simpa using hy
  choose V hV hVo hxV using fun x => eventually_nhds_iff.1
    ((hjet x).and ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  -- the family
  let F : ↥(t ∪ P ∪ S) × Bool → X → ℂ := fun k => if k.2 then v k.1 else u k.1
  have hFu : ∀ x (hx : x ∈ t ∪ P ∪ S), F (⟨x, hx⟩, false) = u x := fun x hx => rfl
  have hFv : ∀ x (hx : x ∈ t ∪ P ∪ S), F (⟨x, hx⟩, true) = v x := fun x hx => rfl
  obtain ⟨a, hpole, hsp, hle⟩ := exists_generic_combination F P S hPS
    (fun k => by rcases k with ⟨x, _ | _⟩ <;> [exact hud x.1; exact hvd x.1])
    (fun k => by rcases k with ⟨x, _ | _⟩ <;> [exact hum x.1; exact hvm x.1])
    (fun k => by rcases k with ⟨x, _ | _⟩ <;> [exact hup x.1; exact hvp x.1])
    (fun p hp => ⟨(⟨p, by simp [hp]⟩, false), by
      rw [hFu]
      have := hux p
      rwa [if_pos hp, if_pos hp] at this⟩)
    (fun s hs => ⟨(⟨s, by simp [hs]⟩, false), by
      rw [hFu]
      have := hux s
      have hsP : s ∉ P := Finset.disjoint_right.1 hPS hs
      rw [if_neg hsP, if_neg hsP] at this
      simp only [hus s s hs, sub_zero]
      exact this⟩)
    (fun x => by
      obtain ⟨x₀, hx₀, hxx₀⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      refine ⟨x₀, (⟨x₀, by simp [hx₀]⟩, false), (⟨x₀, by simp [hx₀]⟩, true),
        (hV x₀ x hxx₀).2, ?_⟩
      filter_upwards [(hVo x₀).mem_nhds hxx₀] with y hy
      exact (hV x₀ y hy).1)
  set f₀ : X → ℂ := fun y => ∑ k, a k * F k y with hf₀
  set f : X → ℂ := fun y => if y ∈ P then 0 else f₀ y with hf
  have hf₀S : ∀ s ∈ S, f₀ s = 0 := fun s hs => Finset.sum_eq_zero fun k _ => by
    rcases k with ⟨x, _ | _⟩
    · exact mul_eq_zero_of_right _ (hus x.1 s hs)
    · exact mul_eq_zero_of_right _ (hvs x.1 s hs)
  have heq : ∀ y ∉ P, f y = f₀ y := fun y hy => if_neg hy
  have hPo : IsOpen ((P : Set X)ᶜ) := P.finite_toSet.isClosed.isOpen_compl
  have hcongr : ∀ x ∉ P, RiemannSurface.order (fun y => f y - f x) x =
      RiemannSurface.order (fun y => f₀ y - f₀ x) x := fun x hx => by
    refine meromorphicOrderAt_congr (EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
    have hs := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
    rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hs
    filter_upwards [hs.eventually (hPo.mem_nhds hx)] with w hw
    simp only [Function.comp_apply, heq _ hw, heq x hx]
  refine ⟨f, fun x hx => ?_, fun p hp => ⟨?_, if_pos hp⟩, fun s hs => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · refine MDifferentiableAt.congr_of_eventuallyEq (f := f₀) ?_
      (eventually_of_mem (hPo.mem_nhds hx) fun y hy => heq y hy)
    refine MDifferentiableAt.congr_of_eventuallyEq (f := ∑ k, fun y => a k * F k y) ?_
      (Eventually.of_forall fun y => by simp [hf₀, Finset.sum_apply])
    refine Finset.sum_induction _ (fun g : X → ℂ => MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x)
      (fun _ _ => MDifferentiableAt.add) mdifferentiableAt_const fun k _ => ?_
    rcases k with ⟨z, _ | _⟩
    · exact (hud z.1 x hx).const_smul (a (z, false))
    · exact (hvd z.1 x hx).const_smul (a (z, true))
  · refine Eq.trans (meromorphicOrderAt_congr ?_) (hpole p hp)
    have hs : Tendsto (chartAt ℂ p).symm (𝓝[≠] chartAt ℂ p p) (𝓝[≠] p) := by
      have h := (chartAt ℂ p).continuousAt_symm
        ((chartAt ℂ p).map_source (mem_chart_source ℂ p))
      rw [ContinuousAt, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h
      refine tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))]
        with w hw hwt hwp
      exact hw (by rw [← (chartAt ℂ p).right_inv hwt, mem_singleton_iff.1 hwp]; rfl)
    have hPp : ∀ᶠ y in 𝓝[≠] p, y ∉ P := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp : p ∈ _)),
        self_mem_nhdsWithin] with y hy hyp h
      exact hy (Finset.mem_erase.2 ⟨hyp, h⟩)
    exact (hs.eventually hPp).mono fun w hw => heq _ hw
  · rw [heq s (Finset.disjoint_right.1 hPS hs), hf₀S s hs]
  · rw [hcongr s (Finset.disjoint_right.1 hPS hs)]
    exact hsp s hs
  · rw [hcongr x hx]
    exact hle x hx

/-- **Generic covers exist.**  Every finite set of points off the special ones with enough points
on each component is the pole set of a generic cover, which may be required to be unramified on
a further finite set. -/
theorem exists_isGenericCover_of_hasSharpSeries {n : ℕ} (C : NodalCurve n) {c : ℤ}
    (hX : HasSharpSeries C.carrier c) (P A : Finset C.carrier) (hPA : Disjoint P A)
    (hA : C.specialSet ⊆ (A : Set C.carrier))
    (hP : ∀ x, c + A.card + 2 ≤ (((P : Set C.carrier) ∩ connectedComponent x).ncard : ℤ)) :
    ∃ f, IsGenericCover C f P ∧
      ∀ s ∈ A, RiemannSurface.order (fun y => f y - f s) s = ((1 : ℤ) : WithTop ℤ) := by
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := exists_generic_function hX P A hPA hP
  have hbranch : ∀ k, f (C.node k).1 = 0 ∧ f (C.node k).2 = 0 := fun k =>
    ⟨(h₃ _ (hA (Or.inl ⟨(k, false), by simp [NodalCurve.branch]⟩))).1,
      (h₃ _ (hA (Or.inl ⟨(k, true), by simp [NodalCurve.branch]⟩))).1⟩
  refine ⟨f, ⟨h₁, fun p hp => (h₂ p hp).1, fun p hp => (h₂ p hp).2,
    fun k => (hbranch k).1.trans (hbranch k).2.symm, h₄,
    fun x hx => ⟨Finset.disjoint_right.1 hPA (hA hx), (h₃ x (hA hx)).2⟩⟩, fun s hs => (h₃ s hs).2⟩

end StableMappingClass.Moduli
