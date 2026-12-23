/-
The class of the fundamental cycle at a point with a holomorphically lifted chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.FundamentalCycle
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# The point class

An open embedding `φ` of the unit ball with a holomorphic lift `f` into the chart centred at
`φ 0` makes the group of the chart act trivially: by invariance of domain the image of `f` is
open, and it meets every orbit once.  The lift has an invertible derivative at densely many
points, so at `φ 0` the fundamental cycle is the multiple `L / weight (φ 0)` of the image of a
positive simplex of the ball.

## Main definitions

* `StableMappingClass.Moduli.ballChart`: the chart of an open embedding of the ball.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.act_eq_self_of_lift`: the group acts trivially.
* `StableMappingClass.Moduli.OrbifoldChart.exists_homologousRel_of_lift`: the point class.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology MeasureTheory

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ} {X : Type} [TopologicalSpace X]

/-- The chart given by an open embedding of the unit ball, with the trivial group. -/
def ballChart (φ : Metric.ball (0 : Fin d → ℂ) 1 → X) (hφ : IsOpenEmbedding φ) :
    OrbifoldChart d X where
  G := Unit
  act := 1
  source := Metric.ball 0 1
  isOpen_source := Metric.isOpen_ball
  convex_source := convex_ball 0 1
  zero_mem := Metric.mem_ball_self one_pos
  act_mem _ _ hv := hv
  toFun := Function.extend Subtype.val φ fun _ => φ ⟨0, Metric.mem_ball_self one_pos⟩
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hφ.continuous.congr fun v => (Subtype.val_injective.extend_apply φ _ v).symm
  isOpen_image U hU hUo := by
    convert hφ.isOpenMap _ (hUo.preimage continuous_subtype_val) using 1
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hU hv⟩, hv, (Subtype.val_injective.extend_apply φ _ ⟨v, hU hv⟩).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, Subtype.val_injective.extend_apply φ _ v⟩
  eq_iff v hv w hw := by
    rw [Subtype.val_injective.extend_apply φ _ ⟨v, hv⟩,
      Subtype.val_injective.extend_apply φ _ ⟨w, hw⟩, hφ.injective.eq_iff, Subtype.mk.injEq]
    exact ⟨fun h => ⟨1, h⟩, fun ⟨_, h⟩ => h⟩

/-- The chart map of the chart of an open embedding is the embedding. -/
theorem ballChart_map {φ : Metric.ball (0 : Fin d → ℂ) 1 → X} (hφ : IsOpenEmbedding φ)
    (v : Metric.ball (0 : Fin d → ℂ) 1) : (ballChart φ hφ).map v = φ v :=
  Subtype.val_injective.extend_apply φ (fun _ => φ ⟨0, Metric.mem_ball_self one_pos⟩) v

namespace OrbifoldChart

/-- In an open subset of the domain of an injective holomorphic map some point has an invertible
complex derivative. -/
theorem exists_det_fderiv_ne_zero {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    {f : (Fin d → ℂ) → (Fin d → ℂ)} (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    ∃ b ∈ U, LinearMap.det (fderiv ℂ f b : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hopen : IsOpen (f '' U) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hf.continuousOn hinj
  refine (hopen.measure_pos volume (hne.image f)).ne'
    (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun b => (fderiv ℂ f b).restrictScalars ℝ)
      (fun b hb => ((hf.differentiableAt (hU.mem_nhds hb)).hasFDerivAt.restrictScalars ℝ
        ).hasFDerivWithinAt) fun b hb => ?_)
  change LinearMap.det ((fderiv ℂ f b : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)).restrictScalars ℝ) = 0
  rw [LinearMap.det_restrictScalars, hall b hb, Algebra.norm_zero]

/-- **The group of a chart with a lifted embedding acts trivially.**  If a neighbourhood of `0`
maps continuously into the domain over an injective map and over the centre at `0`, then `0`
goes to the centre and every element of the group fixes every vector. -/
theorem act_eq_self_of_lift (c : OrbifoldChart d X) {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (h0 : (0 : Fin d → ℂ) ∈ U) {f : (Fin d → ℂ) → (Fin d → ℂ)} (hfc : ContinuousOn f U)
    (hfs : MapsTo f U c.source) (hinj : InjOn (c.toFun ∘ f) U)
    (hcentre : c.toFun (f 0) = c.toFun 0) :
    f 0 = 0 ∧ ∀ (γ : c.G) (v : Fin d → ℂ), c.act γ v = v := by
  have hf0 : f 0 = 0 := by
    obtain ⟨γ, hγ⟩ := (c.eq_iff 0 c.zero_mem _ (hfs h0)).1 hcentre.symm
    rw [← hγ, map_zero]
  refine ⟨hf0, fun γ v => ?_⟩
  have hopen : IsOpen (f '' U) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hfc fun a ha b hb h =>
      hinj ha hb (congrArg c.toFun h)
  have hmem : (0 : Fin d → ℂ) ∈ f '' U := ⟨0, h0, hf0⟩
  have hev : ∀ᶠ t : ℂ in 𝓝 0, t • v ∈ f '' U ∩ (c.act γ) ⁻¹' (f '' U) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℂ) 0 (zero_smul ℂ v)).eventually
      ((hopen.inter (hopen.preimage (c.act γ).continuous)).mem_nhds
        ⟨hmem, show c.act γ 0 ∈ f '' U by rwa [map_zero]⟩)
  obtain ⟨t, ⟨⟨a, ha, hav⟩, b, hb, hbv⟩, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
  have hab : a = b := hinj ha hb ((c.eq_iff _ (hfs ha) _ (hfs hb)).2 ⟨γ, by rw [hav, hbv]⟩)
  subst hab
  rw [hav, _root_.map_smul] at hbv
  exact (smul_right_injective _ ht hbv).symm

/-- The stabiliser of every point is the group when the group acts trivially. -/
theorem stabilizerCard_eq_card (c : OrbifoldChart d X) (h : ∀ (γ : c.G) v, c.act γ v = v)
    (v : Fin d → ℂ) : c.stabilizerCard v = Nat.card c.G :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun γ => h γ v)

/-- **The point class.**  If the chart map of `e` is injective and lifts holomorphically near
`0` into the chart `c` with the same centre, then at the centre a chart class of `c` is,
rationally, `L / |G|` times the image of a chain representing the orientation at `0`. -/
theorem exists_homologousRel_of_lift [T2Space X] (e c : OrbifoldChart d X)
    (he : Function.Injective e.map) {z : singularChain X (2 * d)} {L : ℤ}
    (hz : singularChainBoundary X (2 * d) z = 0) (hc : c.IsChartClass z L)
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (h0 : (0 : Fin d → ℂ) ∈ U) (hUe : U ⊆ e.source)
    {f : (Fin d → ℂ) → (Fin d → ℂ)} (hf : DifferentiableOn ℂ f U) (hfs : MapsTo f U c.source)
    (heq : EqOn (c.toFun ∘ f) e.toFun U) (hcentre : c.toFun 0 = e.toFun 0)
    {g : singularChain e.source (2 * d)} (hg : e.orientation g ⟨0, e.zero_mem⟩) :
    ∃ N : ℤ, N ≠ 0 ∧ HomologousRel {e.map ⟨0, e.zero_mem⟩}ᶜ ((N * Nat.card c.G) • z)
      ((N * L) • singularChainPush (2 * d) e.map g) := by
  have hinj : InjOn (c.toFun ∘ f) U := fun a ha b hb hab => congrArg Subtype.val
    (he (a₁ := ⟨a, hUe ha⟩) (a₂ := ⟨b, hUe hb⟩) ((heq ha).symm.trans (hab.trans (heq hb))))
  obtain ⟨-, htriv⟩ := c.act_eq_self_of_lift hU h0 hf.continuousOn hfs hinj
    ((heq h0).trans hcentre.symm)
  have hO := e.isOrientation_orientation
  have hloc : LocallyCompactSpace e.source := e.isOpen_source.locallyCompactSpace
  obtain ⟨C, hC, hC0⟩ := exists_compact_mem_nhds (⟨0, e.zero_mem⟩ : e.source)
  obtain ⟨B, hB⟩ := exists_isOrientedFundamentalChain hO hC
  set D := (Nat.card c.G : ℤ) • z - L • singularChainPush (2 * d) e.map B with hD
  have hdD : singularChainBoundary X (2 * d) D ∈
      singularChainsIn X {e.map ⟨0, e.zero_mem⟩}ᶜ (2 * d - 1) := by
    rw [hD, map_sub, map_zsmul, map_zsmul, singularChainBoundary_singularChainPush, hz,
      smul_zero, zero_sub]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn _
      e.map (S := Cᶜ) (T := {e.map ⟨0, e.zero_mem⟩}ᶜ) (fun v hv hv' => hv ?_) hB.1))
    rw [he hv']
    exact mem_of_mem_nhds hC0
  obtain ⟨N, hN, hND⟩ := e.exists_zsmul_homologousRel_zero isCompact_singleton
    (singleton_subset_iff.2 (e.range_map.subset (mem_range_self _))) hdD
    fun O hO' ⟨v₀, hv₀O, hv₀⟩ => by
    obtain rfl := he hv₀
    obtain ⟨b, ⟨⟨w, ⟨hwO, hwC⟩, rfl⟩, hbU⟩, hdet⟩ := exists_det_fderiv_ne_zero
      ((e.isOpen_source.isOpenMap_subtype_val _ (hO'.inter isOpen_interior)).inter hU)
      ⟨0, ⟨_, ⟨hv₀O, mem_interior_iff_mem_nhds.2 hC0⟩, rfl⟩, h0⟩
      (hf.mono inter_subset_right) ((hinj.mono inter_subset_right).of_comp)
    obtain ⟨v, hv⟩ : ∃ v : c.source, f w = v := ⟨⟨f w, hfs hbU⟩, rfl⟩
    have hy : c.map v = e.map w := (congrArg c.toFun hv.symm).trans (heq hbU)
    obtain ⟨U', hU'o, hvU', hU'⟩ := c.exists_isOpen_inter_fibre v
    obtain ⟨g₁, -, g₂, hg₂U, hg₁, hg₂, hgg⟩ := exists_push_eq_of_hasFDerivAt e c
      (hf.differentiableAt (hU.mem_nhds hbU)).hasFDerivAt hdet hv hU hbU
      hf.continuousOn heq isOpen_univ (mem_univ w) hU'o hvU'
    obtain ⟨b', hb'⟩ := exists_isOrientedFundamentalChain c.isOrientation_orientation
      (c.finite_fibre v).isCompact
    obtain ⟨M, hM, hMz⟩ := hc {c.map v} isCompact_singleton
      (singleton_subset_iff.2 (c.range_map.subset (mem_range_self v))) b' hb'
    have hstab := c.stabilizerCard_smul_push hU' hg₂U hg₂ hb'
    rw [c.stabilizerCard_eq_card htriv] at hstab
    have hg₁B : HomologousRel {c.map v}ᶜ (singularChainPush (2 * d) c.map g₂)
        (singularChainPush (2 * d) e.map B) := by
      rw [← hgg]
      exact homologousRel_push e.map (S := ({w}ᶜ : Set e.source)) (T := {c.map v}ᶜ)
        (fun a ha hae => ha (he ((mem_singleton_iff.1 hae).trans hy)))
        (hO.homologousRel hg₁ (hB.2 w (interior_subset hwC)))
    refine ⟨w, hwO, M * Nat.card c.G,
      mul_ne_zero hM (Int.natCast_ne_zero.2 Nat.card_pos.ne'), ?_⟩
    rw [← hy]
    have h1 := (hstab.trans (hg₁B.zsmul _)).zsmul (M * L)
    rw [smul_comm (M * L) (Nat.card c.G : ℤ)] at h1
    have h2 := ((hMz.zsmul (Nat.card c.G : ℤ)).trans h1).add (HomologousRel.refl _
      (-((M * L) • (Nat.card c.G : ℤ) • singularChainPush (2 * d) e.map B)))
    rw [add_neg_cancel, ← sub_eq_add_neg] at h2
    convert h2 using 1
    rw [hD]
    module
  refine ⟨N, hN, ?_⟩
  have hBg : HomologousRel {e.map ⟨0, e.zero_mem⟩}ᶜ (singularChainPush (2 * d) e.map B)
      (singularChainPush (2 * d) e.map g) :=
    homologousRel_push e.map (S := ({⟨0, e.zero_mem⟩}ᶜ : Set e.source))
      (T := {e.map ⟨0, e.zero_mem⟩}ᶜ) (fun a ha hae => ha (he hae))
      (hO.homologousRel (hB.2 _ (mem_of_mem_nhds hC0)) hg)
  have h3 := hND.add (HomologousRel.refl _ ((N * L) • singularChainPush (2 * d) e.map B))
  rw [zero_add, hD, smul_sub, smul_smul, smul_smul, sub_add_cancel] at h3
  exact h3.trans (hBg.zsmul _)

end OrbifoldChart

end StableMappingClass.Moduli
