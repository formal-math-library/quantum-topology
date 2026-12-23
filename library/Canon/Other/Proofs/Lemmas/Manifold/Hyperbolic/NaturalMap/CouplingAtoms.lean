import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.DevelopedCount
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.BoundaryCoupling
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.PoissonMeanValue
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.VisualMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The target measures of a boundary coupling

The measure that a boundary coupling gives to the target sphere at a point moves with the point as
the homomorphism says. It has no atoms when the group has finite
covolume and its image keeps no finite set of ideal points: the mass of an ideal point is
continuous and equals its averages over balls, so the sum of the squared masses, which is invariant,
is at most its averages and has the same integral over a fundamental domain; hence every mass is
constant, and the heaviest points would form a finite invariant set.

## Main results

* `Canon.UpperHalfSpace3.IsBoundaryCoupling.targetMeasure_smul`
* `Canon.UpperHalfSpace3.IsBoundaryCoupling.noAtoms_targetMeasure`
-/

noncomputable section

open MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise

namespace Canon.UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {P : Measure (IdealSphere × IdealSphere)}

/-- The kernel of a point is continuous on the first sphere of a pair. -/
theorem continuous_poisson_fst (x : UpperHalfSpace3) :
    Continuous fun z : IdealSphere × IdealSphere => poisson x z.1 := by
  fun_prop

/-- The measures of the points move as the homomorphism says. -/
theorem IsBoundaryCoupling.targetMeasure_smul (hP : IsBoundaryCoupling φ P) (γ : Γ)
    (x : UpperHalfSpace3) :
    targetMeasure P (γ.1 x) = (targetMeasure P x).map (φ γ • ·) := by
  have hm : Measurable fun η : IdealSphere => φ γ • η := (continuous_const_smul _).measurable
  have hT : Measurable fun z : IdealSphere × IdealSphere => (γ.1 • z.1, φ γ • z.2) :=
    ((continuous_const_smul γ.1).comp continuous_fst).measurable.prodMk (hm.comp measurable_snd)
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hm hA, targetMeasure_apply P _ hA, targetMeasure_apply P _ (hm hA)]
  set S : Set (IdealSphere × IdealSphere) := Prod.snd ⁻¹' A
  have hS : MeasurableSet S := measurable_snd hA
  -- the pair `(γ, φ γ)` carries the weight of `x` to the ratio of two kernels
  let g : IdealSphere × IdealSphere → ℝ≥0∞ :=
    S.indicator fun z => ENNReal.ofReal (poisson (γ.1 x) z.1 / poisson (γ.1 default) z.1)
  have hg : Measurable g := (((continuous_poisson_fst _).div (continuous_poisson_fst _)
    fun z => (poisson_pos _ z.1).ne').measurable.ennreal_ofReal).indicator hS
  calc ∫⁻ z in S, ENNReal.ofReal (poisson (γ.1 x) z.1) ∂P
      = ∫⁻ z, g z ∂(P.withDensity fun z => ENNReal.ofReal (poisson (γ.1 default) z.1)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _
          (continuous_poisson_fst _).measurable.ennreal_ofReal hg, ← lintegral_indicator hS]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ S
        · simp only [g, Pi.mul_apply, indicator_of_mem hz]
          rw [← ENNReal.ofReal_mul (poisson_pos _ _).le,
            mul_div_cancel₀ _ (poisson_pos _ z.1).ne']
        · simp [g, indicator_of_notMem hz]
    _ = ∫⁻ z, g (γ.1 • z.1, φ γ • z.2) ∂P := by rw [← hP.map_smul γ, lintegral_map hg hT]
    _ = ∫⁻ z in Prod.snd ⁻¹' ((φ γ • ·) ⁻¹' A), ENNReal.ofReal (poisson x z.1) ∂P := by
        rw [← lintegral_indicator (measurable_snd (hm hA))]
        refine lintegral_congr fun z => ?_
        by_cases hz : φ γ • z.2 ∈ A
        · rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' ((φ γ • ·) ⁻¹' A) from hz)]
          simp only [g, indicator_of_mem (show (γ.1 • z.1, φ γ • z.2) ∈ S from hz)]
          rw [poisson_smul_smul, poisson_smul_smul, poisson_default, div_div_div_cancel_right₀
            (poisson_pos _ z.1).ne', div_one]
        · rw [indicator_of_notMem (show z ∉ Prod.snd ⁻¹' ((φ γ • ·) ⁻¹' A) from hz)]
          simp only [g, indicator_of_notMem (show (γ.1 • z.1, φ γ • z.2) ∉ S from hz)]

/-- The hyperbolic measure of a closed ball depends only on its radius. -/
theorem hyperbolicMeasure_closedBall_eq (p : UpperHalfSpace3) (r : ℝ) :
    hyperbolicMeasure (closedBall p r) =
      hyperbolicMeasure (closedBall (default : UpperHalfSpace3) r) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_default p
  have h := (measurePreserving_isometryEquiv (toIsometryEquiv g)).measure_preimage
    (s := closedBall (default : UpperHalfSpace3) r) measurableSet_closedBall.nullMeasurableSet
  rwa [IsometryEquiv.preimage_closedBall, show (toIsometryEquiv g).symm default = p by
    rw [← hg, ← toIsometryEquiv_apply, IsometryEquiv.symm_apply_apply]] at h

/-- A continuous function that is its own average over a ball has square at most the average of
the square, with equality only if it is constant on the ball. -/
theorem sq_mul_le_setLIntegral_sq {u : UpperHalfSpace3 → ℝ} (hu : Continuous u)
    (x : UpperHalfSpace3) {r : ℝ}
    (hmean : ∫ y in closedBall x r, u y ∂hyperbolicMeasure =
      (hyperbolicMeasure (closedBall x r)).toReal * u x) :
    ENNReal.ofReal (u x ^ 2) * hyperbolicMeasure (closedBall x r) ≤
        ∫⁻ y in closedBall x r, ENNReal.ofReal (u y ^ 2) ∂hyperbolicMeasure ∧
      (ENNReal.ofReal (u x ^ 2) * hyperbolicMeasure (closedBall x r) =
        ∫⁻ y in closedBall x r, ENNReal.ofReal (u y ^ 2) ∂hyperbolicMeasure →
          ∀ y ∈ ball x r, u y = u x) := by
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  have : hyperbolicMeasure.IsOpenPosMeasure :=
    ⟨fun U hU hne => (hyperbolicMeasure_pos_of_isOpen hU hne).ne'⟩
  have hB : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hBt := hyperbolicMeasure_ne_top_of_isCompact hB
  have hi : ∀ f : UpperHalfSpace3 → ℝ, Continuous f →
      IntegrableOn f (closedBall x r) hyperbolicMeasure :=
    fun f hf => hf.continuousOn.integrableOn_compact hB
  set V := (hyperbolicMeasure (closedBall x r)).toReal with hV
  have hvar : ∫ y in closedBall x r, (u y - u x) ^ 2 ∂hyperbolicMeasure =
      (∫ y in closedBall x r, u y ^ 2 ∂hyperbolicMeasure) - u x ^ 2 * V := by
    have e : ∀ y, (u y - u x) ^ 2 = u y ^ 2 - (2 * u x * u y - u x ^ 2) := fun y => by ring
    simp only [e]
    rw [integral_sub (hi (fun y => u y ^ 2) (hu.pow 2))
        (hi (fun y => 2 * u x * u y - u x ^ 2) ((continuous_const.mul hu).sub continuous_const)),
      integral_sub (hi (fun y => 2 * u x * u y) (continuous_const.mul hu))
        (hi (fun _ => u x ^ 2) continuous_const),
      integral_const_mul, hmean, setIntegral_const, smul_eq_mul, measureReal_def, ← hV]
    ring
  have h0 : 0 ≤ ∫ y in closedBall x r, (u y - u x) ^ 2 ∂hyperbolicMeasure :=
    setIntegral_nonneg measurableSet_closedBall fun y _ => sq_nonneg _
  have hl : ∫⁻ y in closedBall x r, ENNReal.ofReal (u y ^ 2) ∂hyperbolicMeasure =
      ENNReal.ofReal (∫ y in closedBall x r, u y ^ 2 ∂hyperbolicMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal (hi _ (hu.pow 2)) (ae_of_all _ fun y => sq_nonneg _)).symm
  have hr : ENNReal.ofReal (u x ^ 2) * hyperbolicMeasure (closedBall x r) =
      ENNReal.ofReal (u x ^ 2 * V) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), hV, ENNReal.ofReal_toReal hBt]
  rw [hl, hr]
  refine ⟨ENNReal.ofReal_le_ofReal (by linarith), fun he y hy => ?_⟩
  rw [ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
    (setIntegral_nonneg measurableSet_closedBall fun y _ => sq_nonneg _)] at he
  have hz : (fun y => (u y - u x) ^ 2) =ᵐ[hyperbolicMeasure.restrict (closedBall x r)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _)
      (hi (fun y => (u y - u x) ^ 2) ((hu.sub continuous_const).pow 2))).1 (by linarith)
  have h := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hz)
    isOpen_ball ((hu.sub continuous_const).pow 2).continuousOn continuousOn_const hy
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

/-- The mass that a set of pairs receives from a point depends continuously on the point. -/
theorem continuous_setIntegral_poisson (P : Measure (IdealSphere × IdealSphere))
    [IsFiniteMeasure P] (S : Set (IdealSphere × IdealSphere)) :
    Continuous fun x : UpperHalfSpace3 => ∫ z in S, poisson x z.1 ∂P := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod
    (isCompact_univ (X := IdealSphere))).exists_bound_of_continuousOn
      (f := fun p : UpperHalfSpace3 × IdealSphere => poisson p.1 p.2) (by fun_prop)
  refine continuousAt_of_dominated (bound := fun _ => C)
    (.of_forall fun x => (continuous_poisson_fst x).aestronglyMeasurable) ?_
    (integrable_const C) (ae_of_all _ fun z => ?_)
  · filter_upwards [closedBall_mem_nhds x₀ one_pos] with x hx
    exact ae_of_all _ fun z => hC (x, z.1) ⟨hx, mem_univ _⟩
  · have h : Continuous fun x : UpperHalfSpace3 => poisson x z.1 := by fun_prop
    exact h.continuousAt

/-- The mass of a set of pairs equals its average over a ball. -/
theorem setIntegral_closedBall_setIntegral_poisson (P : Measure (IdealSphere × IdealSphere))
    [IsFiniteMeasure P] (S : Set (IdealSphere × IdealSphere)) (x : UpperHalfSpace3) (r : ℝ) :
    ∫ y in closedBall x r, ∫ z in S, poisson y z.1 ∂P ∂hyperbolicMeasure =
      (hyperbolicMeasure (closedBall x r)).toReal * ∫ z in S, poisson x z.1 ∂P := by
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  have hc : Continuous fun p : UpperHalfSpace3 × (IdealSphere × IdealSphere) =>
      poisson p.1 p.2.1 := by fun_prop
  rw [integral_integral_swap]
  · rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => setIntegral_poisson_closedBall x r z.1)
  · rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall x r).prod isCompact_univ)).mono_set
        (prod_mono le_rfl (subset_univ _))

/-- A function that a group of finite covolume keeps and that is at most its average over the
balls of radius one equals these averages almost everywhere. -/
theorem ae_mul_eq_setLIntegral_of_invariant [Countable Γ] {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Γ s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤)
    {q : UpperHalfSpace3 → ℝ≥0∞} (hq : Measurable q) (hq1 : ∀ x, q x ≤ 1)
    (hqi : ∀ (γ : Γ) x, q (γ.1 x) = q x)
    (hsub : ∀ x, q x * hyperbolicMeasure (closedBall x 1) ≤
      ∫⁻ y in closedBall x 1, q y ∂hyperbolicMeasure) :
    ∀ᵐ x ∂hyperbolicMeasure,
      q x * hyperbolicMeasure (closedBall x 1) =
        ∫⁻ y in closedBall x 1, q y ∂hyperbolicMeasure := by
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  have hVt := hyperbolicMeasure_ne_top_of_isCompact
    (isCompact_closedBall (default : UpperHalfSpace3) 1)
  simp only [hyperbolicMeasure_closedBall_eq _ (1 : ℝ)] at hsub ⊢
  set V := hyperbolicMeasure (closedBall (default : UpperHalfSpace3) 1)
  set G := fun x : UpperHalfSpace3 => ∫⁻ y in closedBall x 1, q y ∂hyperbolicMeasure
  set m := fun y : UpperHalfSpace3 => q y * hyperbolicMeasure (closedBall y 1 ∩ s)
  -- a pair at distance at most one is weighted by the value at its second point
  let K : UpperHalfSpace3 × UpperHalfSpace3 → ℝ≥0∞ :=
    {p | dist p.1 p.2 ≤ 1}.indicator fun p => q p.2
  have hK : Measurable K := (hq.comp measurable_snd).indicator
    (isClosed_le continuous_dist continuous_const).measurableSet
  have hKG : ∀ x, ∫⁻ y, K (x, y) ∂hyperbolicMeasure = G x := fun x => by
    show _ = ∫⁻ y in closedBall x 1, q y ∂hyperbolicMeasure
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun y => ?_
    simp [K, indicator, dist_comm y x]
  have hKm : ∀ y, ∫⁻ x, K (x, y) ∂(hyperbolicMeasure.restrict s) = m y := fun y => by
    show _ = q y * hyperbolicMeasure (closedBall y 1 ∩ s)
    rw [← Measure.restrict_apply measurableSet_closedBall,
      ← lintegral_indicator_const measurableSet_closedBall]
    refine lintegral_congr fun x => ?_
    simp [K, indicator]
  have hGm : Measurable G := by
    rw [show G = fun x => ∫⁻ y, K (x, y) ∂hyperbolicMeasure from funext fun x => (hKG x).symm]
    exact hK.lintegral_prod_right'
  have hmm : Measurable m := by
    rw [show m = fun y => ∫⁻ x, K (x, y) ∂(hyperbolicMeasure.restrict s) from
      funext fun y => (hKm y).symm]
    exact hK.lintegral_prod_left'
  -- both sides have the same integral over the fundamental domain
  have hint : ∫⁻ x in s, G x ∂hyperbolicMeasure = ∫⁻ x in s, q x * V ∂hyperbolicMeasure :=
    calc ∫⁻ x in s, G x ∂hyperbolicMeasure
        = ∫⁻ x in s, ∫⁻ y, K (x, y) ∂hyperbolicMeasure ∂hyperbolicMeasure := by simp only [hKG]
      _ = ∫⁻ y, m y ∂hyperbolicMeasure := by
          rw [lintegral_lintegral_swap (f := fun x y => K (x, y)) hK.aemeasurable]
          exact lintegral_congr hKm
      _ = ∫⁻ y in s, ∑' γ : Γ, m (γ⁻¹ • y) ∂hyperbolicMeasure := by
          rw [hs.lintegral_eq_tsum', lintegral_tsum]
          exact fun γ => (hmm.comp (measurable_const_smul _)).aemeasurable
      _ = ∫⁻ y in s, q y * V ∂hyperbolicMeasure := by
          refine lintegral_congr fun y => ?_
          show _ = q y * hyperbolicMeasure (closedBall default 1)
          rw [← hyperbolicMeasure_closedBall_eq y, hs.measure_eq_tsum,
            ← ENNReal.tsum_mul_left, ← (Equiv.inv Γ).tsum_eq]
          refine tsum_congr fun γ => ?_
          show q ((γ⁻¹)⁻¹.1 y) * hyperbolicMeasure (closedBall ((γ⁻¹)⁻¹.1 y) 1 ∩ s) = _
          rw [inv_inv, hqi, show γ • closedBall y 1 = γ.1 '' closedBall y 1 from rfl,
            IsometryEquiv.image_closedBall]
  have hfin : ∫⁻ x in s, q x * V ∂hyperbolicMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [setLIntegral_const]; exact ENNReal.mul_ne_top hVt hsf)
      (lintegral_mono fun x => mul_le_of_le_one_left (zero_le) (hq1 x))
  have hae : ∀ᵐ x ∂(hyperbolicMeasure.restrict s), q x * V = G x :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hsub) hfin hGm.aemeasurable hint.le
  -- and both are invariant
  have hGi : ∀ (γ : Γ) x, G (γ.1 x) = G x := fun γ x => by
    show ∫⁻ y in closedBall (γ.1 x) 1, q y ∂hyperbolicMeasure = _
    rw [← (measurePreserving_isometryEquiv γ.1).setLIntegral_comp_preimage measurableSet_closedBall
      hq, IsometryEquiv.preimage_closedBall, IsometryEquiv.symm_apply_apply]
    simp only [hqi]
    rfl
  refine ae_iff.2 (hs.measure_zero_of_invariant _ (fun γ => ?_) ?_)
  · ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    show ¬(q (γ⁻¹.1 x) * V = G (γ⁻¹.1 x)) ↔ ¬(q x * V = G x)
    rw [hqi, hGi]
  · rw [← Measure.restrict_apply₀' hs.nullMeasurableSet]
    exact ae_iff.1 hae

/-- The measures of the points have no atoms when the group has finite covolume and its image
keeps no finite set of ideal points. -/
theorem IsBoundaryCoupling.noAtoms_targetMeasure (hP : IsBoundaryCoupling φ P) {X : Type*}
    [TopologicalSpace X] (hΓ : IsUniformizingGroup Γ X) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Γ s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤)
    (hno : ∀ S : Set IdealSphere, S.Finite → S.Nonempty → ∃ γ, ∃ η ∈ S, φ γ • η ∉ S)
    (x : UpperHalfSpace3) : NullSingletonClass (targetMeasure P x) := by
  have := hΓ.countable
  have := hP.isProbabilityMeasure
  have : hyperbolicMeasure.IsOpenPosMeasure :=
    ⟨fun U hU hne => (hyperbolicMeasure_pos_of_isOpen hU hne).ne'⟩
  have hprob := hP.isProbabilityMeasure_targetMeasure
  set h : IdealSphere → UpperHalfSpace3 → ℝ :=
    fun η y => ∫ z in Prod.snd ⁻¹' {η}, poisson y z.1 ∂P with hh
  have hh0 : ∀ η y, 0 ≤ h η y := fun η y => integral_nonneg fun z => (poisson_pos y z.1).le
  have hmass : ∀ η y, targetMeasure P y {η} = ENNReal.ofReal (h η y) := fun η y => by
    rw [targetMeasure_apply P y (measurableSet_singleton η), hh, ofReal_integral_eq_lintegral_ofReal
      ((continuous_poisson_fst y).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun z => (poisson_pos y z.1).le)]
  have hh1 : ∀ η y, h η y ≤ 1 := fun η y => by
    have h1 := (hmass η y).symm.trans_le ((measure_mono (subset_univ _)).trans_eq measure_univ)
    exact ENNReal.ofReal_le_one.1 h1
  have hequiv : ∀ (γ : Γ) η y,
      targetMeasure P (γ.1 y) {φ γ • η} = targetMeasure P y {η} := fun γ η y => by
    rw [hP.targetMeasure_smul, Measure.map_apply (continuous_const_smul _).measurable
      (measurableSet_singleton _), ← image_singleton, preimage_image_eq _ (MulAction.injective _)]
  have hhi : ∀ (γ : Γ) η y, h (φ γ • η) (γ.1 y) = h η y := fun γ η y =>
    (ENNReal.ofReal_eq_ofReal_iff (hh0 _ _) (hh0 _ _)).1 (by rw [← hmass, ← hmass, hequiv])
  have htsum : ∀ y, ∑' η, targetMeasure P y {η} ≤ 1 := fun y =>
    (tsum_meas_le_meas_iUnion_of_disjoint _ (fun η => measurableSet_singleton η)
      fun η η' hne => disjoint_singleton.2 hne).trans
        ((measure_mono (subset_univ _)).trans_eq measure_univ)
  set A : Set IdealSphere := {η | 0 < P {z | z.2 = η}}
  have hA : Countable A := (Measure.countable_meas_level_set_pos measurable_snd).to_subtype
  set q : UpperHalfSpace3 → ℝ≥0∞ := fun y => ∑' η, ENNReal.ofReal (h η y ^ 2)
  have hqA : ∀ y, q y = ∑' η : A, ENNReal.ofReal (h η.1 y ^ 2) := fun y =>
    (tsum_subtype_eq_of_support_subset fun η hη => by
      by_contra hn
      have h0 : P (Prod.snd ⁻¹' {η}) = 0 := not_lt.1 hn |>.antisymm (zero_le)
      exact hη (by simp [hh, Measure.restrict_eq_zero.2 h0])).symm
  have hqm : Measurable q := by
    rw [show q = fun y => ∑' η : A, ENNReal.ofReal (h η.1 y ^ 2) from funext hqA]
    exact Measurable.tsum fun η =>
      ((continuous_setIntegral_poisson P _).pow 2).measurable.ennreal_ofReal
  have hq1 : ∀ y, q y ≤ 1 := fun y => (ENNReal.tsum_le_tsum fun η => by
    rw [hmass]
    exact ENNReal.ofReal_le_ofReal (pow_le_of_le_one (hh0 η y) (hh1 η y) two_ne_zero)).trans
      (htsum y)
  have hqi : ∀ (γ : Γ) y, q (γ.1 y) = q y := fun γ y => by
    show ∑' η, ENNReal.ofReal (h η (γ.1 y) ^ 2) = _
    rw [← (MulAction.toPerm (φ γ) : Equiv.Perm IdealSphere).tsum_eq]
    exact tsum_congr fun η => by rw [MulAction.toPerm_apply, hhi]
  have hball : ∀ (η : IdealSphere) y, _ := fun η y =>
    sq_mul_le_setLIntegral_sq (r := 1) (continuous_setIntegral_poisson P (Prod.snd ⁻¹' {η})) y
      (setIntegral_closedBall_setIntegral_poisson P _ y 1)
  have hlint : ∀ y, ∫⁻ w in closedBall y 1, q w ∂hyperbolicMeasure =
      ∑' η : A, ∫⁻ w in closedBall y 1, ENNReal.ofReal (h η.1 w ^ 2) ∂hyperbolicMeasure :=
    fun y => by
      simp only [hqA]
      exact lintegral_tsum fun η =>
        ((continuous_setIntegral_poisson P _).pow 2).measurable.ennreal_ofReal.aemeasurable
  have hsub : ∀ y, q y * hyperbolicMeasure (closedBall y 1) ≤
      ∫⁻ w in closedBall y 1, q w ∂hyperbolicMeasure := fun y => by
    rw [hlint, hqA, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun η => (hball η.1 y).1
  -- almost everywhere every mass is constant on the ball of radius one
  have hgood : ∀ᵐ y ∂hyperbolicMeasure, ∀ η : A, ∀ w ∈ ball y 1, h η.1 w = h η.1 y := by
    filter_upwards [ae_mul_eq_setLIntegral_of_invariant hs hsf hqm hq1 hqi hsub] with y hy η
    refine (hball η.1 y).2 ((hball η.1 y).1.eq_of_not_lt fun hlt => ?_)
    have hne : q y * hyperbolicMeasure (closedBall y 1) ≠ ⊤ := ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hq1 y))
      (hyperbolicMeasure_ne_top_of_isCompact (isCompact_closedBall y 1))
    rw [hlint, hqA, ← ENNReal.tsum_mul_right] at hy
    rw [hqA, ← ENNReal.tsum_mul_right] at hne
    exact (ENNReal.tsum_lt_tsum hne (fun η => (hball η.1 y).1) hlt).ne hy
  have hconst : ∀ (η : A) y y', h η.1 y = h η.1 y' := fun η => by
    refine IsLocallyConstant.apply_eq_of_preconnectedSpace
      ((IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_)
    obtain ⟨y, hyp, hy⟩ : ∃ y ∈ ball p (1 / 2),
        ∀ η : A, ∀ w ∈ ball y 1, h η.1 w = h η.1 y := by
      by_contra hn
      push Not at hn
      exact isOpen_ball.measure_ne_zero hyperbolicMeasure
        ⟨p, mem_ball_self one_half_pos⟩
        (measure_mono_null (fun y hy => by simpa using hn y hy) (ae_iff.1 hgood))
    filter_upwards [ball_mem_nhds p one_half_pos] with w hw
    rw [mem_ball] at hyp hw
    have hp : p ∈ ball y 1 := by rw [mem_ball, dist_comm]; linarith
    have hwy : w ∈ ball y 1 := by
      rw [mem_ball]; linarith [dist_triangle w p y, dist_comm y p]
    rw [hy η w hwy, hy η p hp]
  have hconst' : ∀ η y y', targetMeasure P y {η} = targetMeasure P y' {η} := fun η y y' => by
    rw [hmass, hmass]
    by_cases hη : η ∈ A
    · rw [hconst ⟨η, hη⟩ y y']
    · have h0 : P (Prod.snd ⁻¹' {η}) = 0 := not_lt.1 hη |>.antisymm (zero_le)
      simp [hh, Measure.restrict_eq_zero.2 h0]
  -- an atom would have a finite orbit
  refine ⟨fun η₀ => by_contra fun hne => ?_⟩
  set c := targetMeasure P x {η₀}
  obtain ⟨γ, η, hη, hout⟩ := hno {η | c ≤ targetMeasure P x {η}}
    (ENNReal.finite_const_le_of_tsum_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (htsum x)) hne)
    ⟨η₀, le_refl c⟩
  refine hout ?_
  show c ≤ targetMeasure P x {φ γ • η}
  rw [hconst' _ x (γ.1 x), hequiv]
  exact hη

end Canon.UpperHalfSpace3

end
