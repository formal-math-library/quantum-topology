/-
Squashed forms on pairs read in the coordinates at a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.Manifold.PullbackCongr
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ProfileReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SquashedReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashRest

/-!
# Squashed forms on pairs at a seam

Near a pair of points let a form be the pull-back, by coordinates which small squashings keep and
by some heights, of a form regular along the strata of less than half the orders.  Squashed with a
width and read in the coordinates at a seam, where the heights are linear and scales, it is a
squashed reading, whose limit is a base part.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsHalfSquashedReading`: the hypothesis at a pair.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_squashedPair`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Squash

variable {n : ℕ} {Sm : Type} [TopologicalSpace Sm]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Sm] [CompactSpace Sm]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
  {sm : Sm → M} {V : Set M} {B : Sm × ℝ → M} {p : M → Sm} {t : M → ℝ} {δ : ℝ}
  (hC : IsSeamCollar (k := n) sm V B p t δ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hC in
/-- Small squashings of a point tend to it. -/
theorem tendsto_seamSquash (x : M) :
    Tendsto (fun y : M × ℝ => seamSquash V B p t y.2 y.1) (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 x) := by
  have hpos : ∀ᶠ y : M × ℝ in 𝓝[univ ×ˢ Ioi 0] (x, 0), 0 < y.2 :=
    eventually_nhdsWithin_of_forall fun y hy => hy.2
  by_cases hx : x ∈ range sm
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨-, hps, hts⟩ := hC.param_mem (s, 0) ⟨mem_univ _, neg_neg_of_pos hC.pos, hC.pos⟩
    rw [hC.param_zero] at hps hts
    have hp : Tendsto (fun y : M × ℝ => p y.1) (𝓝[univ ×ˢ Ioi 0] (sm s, 0)) (𝓝 s) := by
      have h : Tendsto p (𝓝 (sm s)) (𝓝 s) := by
        have h' := (hC.contMDiffOn_retraction.continuousOn.continuousAt
          (hC.isOpen.mem_nhds (hC.range_subset (mem_range_self s)))).tendsto
        rwa [hps] at h'
      exact h.comp (((continuous_fst (X := M) (Y := ℝ)).tendsto (sm s, 0)).mono_left
        nhdsWithin_le_nhds)
    have hh : Tendsto (fun y : M × ℝ => signedSquash y.2 (t y.1))
        (𝓝[univ ×ˢ Ioi 0] (sm s, 0)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro c hc
      filter_upwards [nhdsWithin_le_nhds ((continuous_snd (X := M) (Y := ℝ)).continuousAt.eventually
          (gt_mem_nhds (show (0 : ℝ) < c / 8 by positivity))),
        nhdsWithin_le_nhds (((hC.contMDiff_height.continuous.comp
          continuous_fst).abs.continuousAt).eventually
            (gt_mem_nhds (show |t (sm s)| < c by rwa [hts, abs_zero]))),
        hpos] with y h1 h2 h3
      rw [Real.dist_eq, sub_zero]
      exact abs_signedSquash_lt h3 (by linarith) h2
    have hB : ContinuousAt B (s, 0) := hC.contMDiffOn_param.continuousOn.continuousAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, neg_neg_of_pos hC.pos, hC.pos⟩)
    have h := hB.tendsto.comp (hp.prodMk_nhds hh)
    rw [hC.param_zero] at h
    refine h.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (continuousAt_fst.preimage_mem_nhds
      (hC.isOpen.mem_nhds (hC.range_subset (mem_range_self s))))] with y hy
    exact (if_pos hy).symm
  · obtain ⟨O, δ', hO, hxO, -, hδ', hid⟩ := exists_seamSquash_eq_self hC hx
    refine (tendsto_fst.mono_left (nhdsWithin_le_nhds.trans (nhds_prod_eq).le)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds ((hO.prod isOpen_Iio).mem_nhds
      (show (x, (0 : ℝ)) ∈ O ×ˢ Iio δ' from ⟨hxO, hδ'⟩)), hpos] with y hy hy0
    exact (hid _ hy.1 _ ⟨hy0, hy.2⟩).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hC in
/-- Small squashings of a pair tend to it. -/
theorem tendsto_squashWidth (x : M × M) :
    Tendsto (squashWidth V B p t) (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 x) := by
  have hπ : ∀ (f : M × M → M), Continuous f →
      Tendsto (fun y : (M × M) × ℝ => (f y.1, y.2)) (𝓝[univ ×ˢ Ioi 0] (x, 0))
        (𝓝[univ ×ˢ Ioi 0] (f x, 0)) := fun f hf =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((((hf.comp continuous_fst).prodMk continuous_snd).tendsto (x, (0 : ℝ))).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy => ⟨mem_univ _, hy.2⟩)
  exact ((tendsto_seamSquash hC x.1).comp (hπ _ continuous_fst)).prodMk_nhds
    ((tendsto_seamSquash hC x.2).comp (hπ _ continuous_snd))

end Squash

/-- Where two maps are differentiable, the pull-back along one of the pull-back along the other is
there the pull-back along the composite map. -/
private theorem pullback_pullback_at {E E' E'' H H' H'' X Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
    [TopologicalSpace Z] [ChartedSpace H'' Z] {k : ℕ}
    {g : X → Y} {h : Y → Z} {x : X} (hh : MDifferentiableAt J J' h (g x))
    (hg : MDifferentiableAt I J g x) (θ : (z : Z) → TangentSpace J' z [⋀^Fin k]→L[ℝ] ℝ) :
    Manifold.pullback I J g (Manifold.pullback J J' h θ) x =
      Manifold.pullback I J' (fun y => h (g y)) θ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change θ (h (g x)) (fun i => mfderiv J J' h (g x) (mfderiv I J g x (v i))) =
    θ (h (g x)) (fun i => mfderiv I J' (h ∘ g) x (v i))
  rw [mfderiv_comp x hh hg]
  rfl

variable {n k m N q : ℕ} {P : PolarisedManifold (n + 1)} {Sm : Type} [TopologicalSpace Sm]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Sm]
  {sm : Sm → P.M} {V : Set P.M} {B : Sm × ℝ → P.M} {pr : P.M → Sm} {δ : ℝ}
  {seam Wn : Set P.M} {t : P.M → ℝ} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector (n + 1) k m)} {K : SeamCentring P seam Wn t c e s}
  {z : ConfigurationVector (n + 1) k m} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Near the pair `x₀` the form is the pull-back, by coordinates which small squashings keep and
the heights `h`, of a form regular along the strata, of less than half the orders. -/
def IsHalfSquashedReading (V : Set P.M) (B : Sm × ℝ → P.M) (pr : P.M → Sm) (t : P.M → ℝ)
    (R : P.PairForm q) (x₀ : P.M × P.M) (h : ι → P.M × P.M → ℝ) : Prop :=
  ∃ (d : ℕ) (φ : P.M × P.M → EuclideanSpace ℝ (Fin d)) (Ω : Set (P.M × P.M))
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) × (ι → ℝ) →
      (EuclideanSpace ℝ (Fin d) × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ),
    IsOpen Ω ∧ x₀ ∈ Ω ∧
      ContMDiffOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ φ Ω ∧
      MapsTo φ Ω U ∧ IsStrataRegular (finBasis ℝ (EuclideanSpace ℝ (Fin d))) U F ∧
      (∀ (T : Finset ι) (c : T → Bool)
        (w : Fin q → Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) ⊕ T), ∃ k : T → ℝ,
        (∀ j, k j < normalCount w j / 2) ∧ HasOrder U 0 k fun z => strataPart T c F z fun l =>
          heightVector (finBasis ℝ (EuclideanSpace ℝ (Fin d))) (w l)) ∧
      (∀ y ∈ Ω, R y = Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (ι → ℝ)) (fun y => (φ y, fun i => h i y)) F y) ∧
      ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)), φ (squashWidth V B pr t x) = φ x.1

variable [CompactSpace Sm] (hC : IsSeamCollar (k := n + 1) sm V B pr t δ)

omit [DecidableEq ι] in
include hC in
/-- Near the pair and at small widths the squashed form is the pull-back by the point and the
squashed heights. -/
theorem eventually_pullback_squashWidth_eq {R : P.PairForm q} {x₀ : P.M × P.M}
    {h : ι → P.M × P.M → ℝ}
    (hh : ∀ i, ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ (h i))
    (hsq : ∀ i, ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)),
      h i (squashWidth V B pr t x) = signedSquash x.2 (h i x.1))
    {d : ℕ} {φ : P.M × P.M → EuclideanSpace ℝ (Fin d)} {Ω : Set (P.M × P.M)}
    {F : EuclideanSpace ℝ (Fin d) × (ι → ℝ) →
      (EuclideanSpace ℝ (Fin d) × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω)
    (hφ : ContMDiffOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ φ Ω)
    (hread : ∀ y ∈ Ω, R y = Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (ι → ℝ)) (fun y => (φ y, fun i => h i y)) F y)
    (hinv : ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)), φ (squashWidth V B pr t x) = φ x.1) :
    ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)), 0 < x.2 ∧ x.1 ∈ Ω ∧
      Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
          ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (squashWidth V B pr t) R x =
        Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (ι → ℝ))
          (fun y : (P.M × P.M) × ℝ => (φ y.1, fun i => signedSquash y.2 (h i y.1))) F x := by
  have hev : ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)),
      (x.2 < δ / 8 ∧ x.1 ∈ Ω) ∧ squashWidth V B pr t x ∈ Ω ∧
        φ (squashWidth V B pr t x) = φ x.1 ∧
          ∀ i, h i (squashWidth V B pr t x) = signedSquash x.2 (h i x.1) := by
    refine Eventually.and (Eventually.and ?_ ?_) (((tendsto_squashWidth hC x₀).eventually
      (hΩ.mem_nhds hx₀)).and (hinv.and (eventually_all.2 hsq)))
    · exact nhdsWithin_le_nhds (continuousAt_snd.eventually
        (gt_mem_nhds (div_pos hC.pos (by norm_num : (0 : ℝ) < 8))))
    · exact nhdsWithin_le_nhds (continuousAt_fst.eventually (hΩ.mem_nhds hx₀))
  obtain ⟨O, hO, hxO, hsub⟩ := mem_nhdsWithin.1 hev
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hxO)] with x hx hxO'
  obtain ⟨⟨hx8, hxΩ⟩, hsΩ, -, -⟩ := hsub ⟨hxO', hx⟩
  refine ⟨hx.2, hxΩ, ?_⟩
  have hgd : MDifferentiableAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (ι → ℝ)) (fun y => (φ y, fun i => h i y))
      (squashWidth V B pr t x) :=
    ((hφ.contMDiffAt (hΩ.mem_nhds hsΩ)).prodMk_space
      (contMDiffAt_pi_space.2 fun i => hh i _)).mdifferentiableAt (by simp)
  refine (Manifold.pullback_apply_congr (hread _ hsΩ)).trans ((pullback_pullback_at hgd
    ((hC.contMDiffAt_squashWidth ⟨hx.2, hx8⟩).mdifferentiableAt (by simp)) F).trans ?_)
  refine Manifold.pullback_eq_of_eventuallyEq F ?_
  filter_upwards [(hO.inter (isOpen_Ioi.preimage continuous_snd)).mem_nhds
    (show x ∈ O ∩ Prod.snd ⁻¹' Ioi (0 : ℝ) from ⟨hxO', hx.2⟩)] with y hy
  obtain ⟨-, -, hφy, hhy⟩ := hsub ⟨hy.1, mem_univ _, hy.2⟩
  simp only [hφy, hhy]

variable {A : ConfigurationVector (n + 1) k m → Fin k → Coord (n + 2) →L[ℝ] Coord N}
  {M : ConfigurationVector (n + 1) k m → Fin k →
    ConfigurationVector (n + 1) k m →L[ℝ] NormalMotions n N}
  {Sh : ConfigurationVector (n + 1) k m → Fin k →
    Coord (n + 2) →L[ℝ] ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2)}
  {ends : Fin k × Fin k}

/-- The two positions in the charts. -/
def SeamCentring.pairPosition (K : SeamCentring P seam Wn t c e s) (p p' : Fin k ⊕ Fin m)
    (w : ConfigurationVector (n + 1) k m) : Coord (n + 2) × Coord (n + 2) :=
  ((K.patch p).symm (patchPosition p w), (K.patch p').symm (patchPosition p' w))

/-- The velocities of the two positions in the charts. -/
def SeamCentring.pairVelocity (K : SeamCentring P seam Wn t c e s) (p p' : Fin k ⊕ Fin m)
    (w : ConfigurationVector (n + 1) k m) :
    ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2) × Coord (n + 2) :=
  ((fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p)).prod
    ((fderiv ℝ (K.patch p').symm (patchPosition p' w)).comp (patchPosition p'))

/-- The positions depend continuously on the configuration and lie in the chart. -/
theorem SeamCentring.pairPosition_properties (p p' : Fin k ⊕ Fin m) :
    ContinuousOn (K.pairPosition p p') K.coordsDomain ∧
      ContinuousOn (K.pairVelocity p p') K.coordsDomain ∧
      MapsTo (K.pairPosition p p') K.coordsDomain
        (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')).target := by
  refine ⟨(K.continuousOn_symm_patchPosition p).prodMk (K.continuousOn_symm_patchPosition p'),
    continuousOn_clmProd (K.continuousOn_patchVelocity p) (K.continuousOn_patchVelocity p'),
    fun w hw => ?_⟩
  rw [extChartAt_prod]
  exact ⟨(hw p).2, (hw p').2⟩

omit [CompactSpace Sm] [TopologicalSpace Sm] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Sm]
  [DecidableEq ι] in
/-- At one configuration and width the reading is the squashed one. -/
theorem SeamCentring.pairReading_pullback_squashWidth (p p' : Fin k ⊕ Fin m) {R : P.PairForm q}
    {h : ι → P.M × P.M → ℝ}
    (hh : ∀ i, ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ (h i))
    {a : ι → ConfigurationVector (n + 1) k m →L[ℝ] ℝ} {d : ℕ}
    {φ : P.M × P.M → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) × (ι → ℝ) →
      (EuclideanSpace ℝ (Fin d) × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    {η : ℝ} (hη : 0 < η) {w : ConfigurationVector (n + 1) k m} (hw : w ∈ K.coordsDomain)
    (hval : Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (squashWidth V B pr t) R
        ((extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')).symm
          (K.pairPosition p p' w), η) =
      Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (ι → ℝ))
        (fun y : (P.M × P.M) × ℝ => (φ y.1, fun i => signedSquash y.2 (h i y.1))) F
        ((extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')).symm
          (K.pairPosition p p' w), η))
    (hφ : ContMDiffAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ φ
      ((extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')).symm
        (K.pairPosition p p' w)))
    (hhw : ∀ i, (h i ∘ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (K.centre p, K.centre p')).symm) (K.pairPosition p p' w) = a i w ∧
      ∃ L : Coord (n + 2) × Coord (n + 2) →L[ℝ] ℝ,
        HasFDerivWithinAt
          (h i ∘ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')).symm)
          L (range ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))) (K.pairPosition p p' w) ∧
        L.comp (K.pairVelocity p p' w) = a i) :
    K.pairReading (Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (squashWidth V B pr t) R) p p' η w =
      squashedReading F
        (fun w => (φ ∘ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (K.centre p, K.centre p')).symm) (K.pairPosition p p' w))
        (fun w => (fderivWithin ℝ (φ ∘ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
            (K.centre p, K.centre p')).symm) (range ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))))
            (K.pairPosition p p' w)).comp (K.pairVelocity p p' w)) a η w := by
  set I₂ := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)) with hI₂
  set θ := extChartAt I₂ (K.centre p, K.centre p') with hθ
  set π := K.pairPosition p p'
  set φc : Coord (n + 2) × Coord (n + 2) → EuclideanSpace ℝ (Fin d) := φ ∘ θ.symm
  have hπm : π w ∈ θ.target := (K.pairPosition_properties p p').2.2 hw
  have hφc : ContDiffWithinAt ℝ ∞ φc (range I₂) (π w) :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      (hφ.comp_contMDiffWithinAt _ (contMDiffWithinAt_extChartAt_symm_range _ hπm))
  set I₃ := I₂.prod 𝓘(ℝ)
  set θ₃ := extChartAt I₃ ((K.centre p, K.centre p'), (0 : ℝ))
  have hsymm : ∀ (v : Coord (n + 2) × Coord (n + 2)) (τ : ℝ), θ₃.symm (v, τ) = (θ.symm v, τ) :=
    fun v τ => by
    simp only [θ₃, I₃, hθ]
    rw [extChartAt_prod, PartialEquiv.prod_coe_symm]
    simp [chartAt_self_eq]
  have htar : (π w, η) ∈ θ₃.target := by
    simp only [θ₃, I₃, extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target, mem_prod, mem_univ, and_true]
    simpa [hθ, I₂, extChartAt_prod] using hπm
  set G : (P.M × P.M) × ℝ → EuclideanSpace ℝ (Fin d) × (ι → ℝ) :=
    fun y => (φ y.1, fun i => signedSquash y.2 (h i y.1))
  set Gc : (Coord (n + 2) × Coord (n + 2)) × ℝ → EuclideanSpace ℝ (Fin d) × (ι → ℝ) :=
    fun y => (φc y.1, fun i => signedSquash y.2 ((h i ∘ θ.symm) y.1))
  have hGd : MDifferentiableAt I₃ 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (ι → ℝ)) G
      (θ₃.symm (π w, η)) := by
    rw [hsymm]
    refine ((hφ.comp (θ.symm (π w), η) contMDiffAt_fst
      ).prodMk_space (contMDiffAt_pi_space.2 fun i => ?_)).mdifferentiableAt (by simp)
    exact ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (η, h i (θ.symm (π w))) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hη, trivial⟩))).contMDiffAt).comp
        (f := fun y : (P.M × P.M) × ℝ => (y.2, h i y.1)) (θ.symm (π w), η)
      (contMDiffAt_snd.prodMk_space ((hh i _).comp (θ.symm (π w), η) contMDiffAt_fst))
  have hGeq : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (ι → ℝ)) (Gc (π w, η)) ∘ G ∘ θ₃.symm =
      Gc := funext fun ⟨v, τ⟩ => by
    simp only [comp_apply, Gc, G, φc, hsymm, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      id_eq]
  choose hval' L hL hLD using hhw
  have hr3 : range I₃ = range I₂ ×ˢ (univ : Set ℝ) := by
    simp only [I₃, ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
  have hGder : HasFDerivWithinAt Gc
      (((fderivWithin ℝ φc (range I₂) (π w)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
        (ContinuousLinearMap.pi fun i =>
          ((signedSquash 1 ((h i ∘ θ.symm) (π w) / η) - (h i ∘ θ.symm) (π w) / η *
              deriv (signedSquash 1) ((h i ∘ θ.symm) (π w) / η)) •
              ContinuousLinearMap.snd ℝ (Coord (n + 2) × Coord (n + 2)) ℝ +
            deriv (signedSquash 1) ((h i ∘ θ.symm) (π w) / η) •
              (L i).comp (ContinuousLinearMap.fst ℝ _ ℝ))))
      (range I₃) (π w, η) := by
    rw [hr3]
    refine (((hφc.differentiableWithinAt (by simp)).hasFDerivWithinAt).comp
      (f := Prod.fst) (π w, η) hasFDerivWithinAt_fst fun x hx => hx.1).prodMk
        (hasFDerivWithinAt_pi.2 fun i => ?_)
    refine ((hasFDerivAt_signedSquash (ContinuousLinearMap.id ℝ ℝ) hη.ne'
      (w := (h i ∘ θ.symm) (π w))).comp_hasFDerivWithinAt
        (f := fun y : (Coord (n + 2) × Coord (n + 2)) × ℝ => ((h i ∘ θ.symm) y.1, y.2)) (π w, η)
      (((hL i).comp (f := Prod.fst) (π w, η) hasFDerivWithinAt_fst fun x hx => hx.1).prodMk
        hasFDerivWithinAt_snd)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun u => by simp
  have hchart : Manifold.formInChartB I₃ ((K.centre p, K.centre p'), (0 : ℝ))
      (Manifold.pullback I₃ I₂ (squashWidth V B pr t) R) (π w, η) =
      (F (Gc (π w, η))).compContinuousLinearMap
        (fderivWithin ℝ Gc (range I₃) (π w, η)) := by
    have hpt : Manifold.formInChartB I₃ ((K.centre p, K.centre p'), (0 : ℝ))
        (Manifold.pullback I₃ I₂ (squashWidth V B pr t) R) (π w, η) =
        Manifold.formInChartB I₃ ((K.centre p, K.centre p'), (0 : ℝ))
          (Manifold.pullback I₃ 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (ι → ℝ)) G F) (π w, η) := by
      unfold Manifold.formInChartB
      rw [hsymm]
      exact congrArg (fun f => ContinuousAlternatingMap.compContinuousLinearMap f _) hval
    rw [hpt, formInChartB_pullback_apply_eq (y₀ := Gc (π w, η)) htar
      (by rw [extChartAt_model_space_eq_id]; exact mem_univ _) hGd F, hGeq]
    refine congrArg (fun f => ContinuousAlternatingMap.compContinuousLinearMap f _) ?_
    exact (congrFun (Manifold.formInChart_modelSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (ι → ℝ)) (V := ℝ) _ F) _).trans rfl
  refine ContinuousAlternatingMap.ext fun u => ?_
  show Manifold.formInChartB I₃ ((K.centre p, K.centre p'), (0 : ℝ))
      (Manifold.pullback I₃ I₂ (squashWidth V B pr t) R) (π w, η)
      (((K.pairVelocity p p' w).prodMap (ContinuousLinearMap.id ℝ ℝ)) ∘ u) = _
  rw [hchart, hGder.fderivWithin (I₃.uniqueDiffOn _ (extChartAt_target_subset_range _ htar)),
    squashedReading]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Gc, hval']
  refine congrArg _ (funext fun l => Prod.ext rfl (funext fun i => ?_))
  simp only [comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
    (hasFDerivAt_signedSquash (a i) hη.ne').fderiv, add_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd, ContinuousLinearMap.coe_id',
    id_eq, smul_eq_mul]
  rw [show L i (K.pairVelocity p p' w (u l).1) = a i (u l).1 from DFunLike.congr_fun (hLD i) _]

include hC in
/-- **The squashed form has a base part as its limit** where the heights are linear in the
coordinates, vanish on the stratum and are scales. -/
theorem SeamCentring.hasFlatParts_squashedPair (hW : IsSeamHeight P seam Wn t) (hs : IsCompact s)
    (hz : z ∈ K.coords '' s) (p p' : Fin k ⊕ Fin m) {R : P.PairForm q} {x₀ : P.M × P.M}
    (hx₀ : (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')).symm
      (K.pairPosition p p' z) = x₀)
    {h : ι → P.M × P.M → ℝ}
    (hh : ∀ i, ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ (h i))
    (hsq : ∀ i, ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)),
      h i (squashWidth V B pr t x) = signedSquash x.2 (h i x.1))
    (a : ι → ConfigurationVector (n + 1) k m →L[ℝ] ℝ)
    (ha : ∀ i, (∀ x, stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z x = 0 → a i x = 0) ∧ ∃ j, seamHeights j = a i)
    (hlin : ∀ i, ∀ᶠ w in 𝓝[K.coordsDomain] z,
      (h i ∘ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')).symm)
          (K.pairPosition p p' w) = a i w ∧
        ∃ L : Coord (n + 2) × Coord (n + 2) →L[ℝ] ℝ,
          HasFDerivWithinAt
            (h i ∘ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')).symm)
            L (range ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))) (K.pairPosition p p' w) ∧
          L.comp (K.pairVelocity p p' w) = a i)
    (hR : IsHalfSquashedReading V B pr t R x₀ h) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (K.pairReading (Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (squashWidth V B pr t) R) p p') := by
  classical
  obtain ⟨d, φ, Ω, U, F, hΩ, hxΩ, hφ, hmap, hF, hord, hread, hinv⟩ := hR
  set I₂ := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)) with hI₂
  set θ := extChartAt I₂ (K.centre p, K.centre p') with hθ
  set π := K.pairPosition p p'
  obtain ⟨hπc, hDc, hπm⟩ := K.pairPosition_properties p p'
  have hzd := K.image_subset_coordsDomain hz
  obtain ⟨N₀, hN₀, hxN₀, hNsub⟩ := mem_nhdsWithin.1
    (eventually_pullback_squashWidth_eq hC hh hsq hΩ hxΩ hφ hread hinv)
  obtain ⟨O₁, hO₁, B₁, hB₁, hOB⟩ := mem_nhds_prod_iff.1 (hN₀.mem_nhds hxN₀)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB₁
  have hev : ∀ᶠ w in 𝓝[K.coordsDomain] z, θ.symm (π w) ∈ O₁ ∩ Ω ∧ ∀ i,
      (h i ∘ θ.symm) (π w) = a i w ∧ ∃ L : Coord (n + 2) × Coord (n + 2) →L[ℝ] ℝ,
        HasFDerivWithinAt (h i ∘ θ.symm) L (range I₂) (π w) ∧
          L.comp (K.pairVelocity p p' w) = a i := by
    refine Eventually.and ?_ (eventually_all.2 hlin)
    have hc : ContinuousWithinAt (fun w => θ.symm (π w)) K.coordsDomain z :=
      ((continuousOn_extChartAt_symm _).comp hπc hπm) z hzd
    exact hc.preimage_mem_nhdsWithin (hx₀.symm ▸ inter_mem hO₁ (hΩ.mem_nhds hxΩ))
  obtain ⟨Ow, hOw, hOwsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  set O := Ow ∩ K.coordsDomain
  set φc : Coord (n + 2) × Coord (n + 2) → EuclideanSpace ℝ (Fin d) := φ ∘ θ.symm
  have hφc : ∀ w ∈ O, ContDiffWithinAt ℝ ∞ φc (range I₂) (π w) := fun w hw =>
    contMDiffWithinAt_iff_contDiffWithinAt.1 ((hφ.contMDiffAt
      (hΩ.mem_nhds (hOwsub hw).1.2)).comp_contMDiffWithinAt _
        (contMDiffWithinAt_extChartAt_symm_range _ (hπm hw.2)))
  have hrange : ∀ w ∈ O, π w ∈ range I₂ := fun w hw =>
    extChartAt_target_subset_range _ (hπm hw.2)
  have hφd : ∀ w ∈ O, ContinuousWithinAt (fderivWithin ℝ φc (range I₂)) (range I₂) (π w) :=
    fun w hw => ((hφc w hw).fderivWithin_right I₂.uniqueDiffOn (m := 0) (by simp)
      (hrange w hw)).continuousWithinAt
  set φw : ConfigurationVector (n + 1) k m → EuclideanSpace ℝ (Fin d) := fun w => φc (π w)
  set φw' : ConfigurationVector (n + 1) k m →
      ConfigurationVector (n + 1) k m →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun w => (fderivWithin ℝ φc (range I₂) (π w)).comp (K.pairVelocity p p' w)
  have hφwc : ContinuousOn φw O := fun w hw =>
    (hφc w hw).continuousWithinAt.comp ((hπc w hw.2).mono inter_subset_right) hrange
  have hφwc' : ContinuousOn φw' O :=
    ContinuousOn.clm_comp
      (fun w hw => (hφd w hw).comp ((hπc w hw.2).mono inter_subset_right) hrange)
      (hDc.mono inter_subset_right)
  obtain ⟨S, hS, hSc, C, ρ, hρ, -, hCsub, hmove⟩ := K.exists_compact_moves hW hs hz hOw
  set Rz := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
    (fun v => K.base (Sum.inl v)) z
  have hRz : ∀ w, Rz (Rz w) = Rz w := stratumRel_stratumRel (coordsHeight_single n)
  obtain ⟨a₀, hm, ⟨Mb, hMb⟩, hlim⟩ := exists_isFlatLimit_squashedReading
    (H := seamHeights) (D := pointSeparations) hRz hSc hF hord hφwc hφwc'
    (fun w hw => hmap (hOwsub hw).1.2) hρ (fun x hx y hy hyρ => hCsub (hmove x hx y hy hyρ)) a ∅
    (fun i _ => ha i) fun i hi => absurd hi (Finset.notMem_empty i)
  have hbase : HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (squashedReading F φw φw' a) :=
    hasFlatParts_of_base (isFlatFamily_baseFamily hRz hm hMb) hlim
      fun x _ hx => isBasePart_baseFamily hRz a₀ hx
  refine ⟨S, hS, hbase.congr (lt_min hρ (half_pos hε)) fun w hw hw1 σ hσ r hr => ?_⟩
  have hmem : radiusScale Rz r w ∈ O := by
    refine hCsub ?_
    rw [radiusScale_apply]
    refine hmove _ hw _ (by rw [map_smul, hRz]) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hw1).trans (hr.2.trans (min_le_left _ _))
  set w' := radiusScale Rz r w
  set η := r * σ
  have hη : 0 < η := mul_pos hr.1 hσ.1
  obtain ⟨⟨hxO₁, hxΩ'⟩, hhw⟩ := hOwsub hmem
  have hηε : η ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hη]
    exact ((mul_le_of_le_one_right hr.1.le hσ.2).trans (hr.2.trans (min_le_right _ _))).trans_lt
      (half_lt_self hε)
  have hmemN : (θ.symm (π w'), η) ∈ N₀ ∩ univ ×ˢ Ioi (0 : ℝ) :=
    ⟨hOB ⟨hxO₁, hεB hηε⟩, mem_univ _, hη⟩
  obtain ⟨-, -, hval⟩ := hNsub hmemN
  exact SeamCentring.pairReading_pullback_squashWidth p p' hh hη hmem.2 hval
    (hφ.contMDiffAt (hΩ.mem_nhds hxΩ')) hhw

end QuantisationTheory.BVBFV.ClusterLimit

end
