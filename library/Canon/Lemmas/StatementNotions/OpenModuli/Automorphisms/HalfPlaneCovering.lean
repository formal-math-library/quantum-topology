/-
Open Riemann surfaces with non-commutative fundamental group are covered by the upper half-plane.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Kleinian.Uniformisation.DeckLifts
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.PlaneDomain
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.RiemannMap

/-!
# The covering by the upper half-plane

The universal covering of a Riemann surface that is not compact is the plane or the upper
half-plane.  Injective entire functions are affine, so holomorphic maps of the plane without fixed
points are translations and commute.  So the universal covering of a surface with non-commutative
fundamental group is the upper half-plane.

## Main results

* `StatementNotions.OpenModuli.exists_affine_of_injective`: injective entire functions.
* `StatementNotions.OpenModuli.exists_covering_upperHalfPlane`: the covering.
-/

open Set Metric Topology Function Filter Complex
open scoped Manifold ContDiff UpperHalfPlane

noncomputable section

namespace StatementNotions.OpenModuli

/-- **Injective entire functions are affine.** -/
theorem exists_affine_of_injective {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hi : Injective f) :
    ∃ a : ℂ, ∀ z, f z = a * z + f 0 := by
  have hd : deriv f 0 ≠ 0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_univ
    hf.differentiableOn hi.injOn (mem_univ 0)
  -- linear growth
  have hgrow : ∀ z, ‖deriv f 0‖ * ‖z‖ ≤ 320 * ‖f z - f 0‖ := fun z => by
    set R : ℝ := ‖z‖ + 1
    have hR : 0 < R := by positivity
    have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    have h1 := Kleinian.Univalent.mul_norm_le_norm_sub (f := fun w => f (R * w)) (z := z / R)
      (by fun_prop) (fun x _ y _ hxy => mul_left_cancel₀ hR' (hi hxy)) (by
        rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
        exact lt_add_one _)
    have h2 : deriv (fun w => f (R * w)) 0 = deriv f 0 * R := by
      have := (hf (R * 0)).hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ))
      rw [mul_one, mul_zero] at this
      exact this.deriv
    rw [h2, mul_zero, mul_div_cancel₀ _ hR', norm_mul, norm_div, norm_real,
      Real.norm_of_nonneg hR.le, mul_assoc, mul_div_cancel₀ _ hR.ne'] at h1
    exact h1
  -- the slope is bounded away from zero
  have hs : Differentiable ℂ (dslope f 0) := differentiableOn_univ.1
    ((differentiableOn_dslope univ_mem).2 hf.differentiableOn)
  have hlow : ∀ z, ‖deriv f 0‖ / 320 ≤ ‖dslope f 0 z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [dslope_same]
      linarith [norm_nonneg (deriv f 0)]
    · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, norm_div, le_div_iff₀ (norm_pos_iff.2 hz)]
      linarith [hgrow z]
  have hpos : 0 < ‖deriv f 0‖ / 320 := by positivity
  have hne : ∀ z, dslope f 0 z ≠ 0 := fun z => norm_pos_iff.1 (hpos.trans_le (hlow z))
  have hconst : ∀ z, (dslope f 0 z)⁻¹ = (dslope f 0 0)⁻¹ := fun z =>
    (hs.inv hne).apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
      ⟨(‖deriv f 0‖ / 320)⁻¹, by
        rintro _ ⟨w, rfl⟩
        rw [Pi.inv_apply, norm_inv]
        exact inv_anti₀ hpos (hlow w)⟩) z 0
  refine ⟨deriv f 0, fun z => ?_⟩
  have h1 : dslope f 0 z = deriv f 0 := by
    rw [← dslope_same f 0]
    exact inv_injective (hconst z)
  have h2 := sub_smul_dslope f 0 z
  rw [h1, sub_zero, smul_eq_mul] at h2
  linear_combination -h2

variable {E : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E]

/-- The inverse of an injective holomorphic function is holomorphic on its image. -/
theorem mdifferentiableOn_invFun [Nonempty E] {g : E → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hi : Injective g) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (invFun g) (range g) := by
  have ho := isOpenEmbedding_of_injective hg.continuous hi
  refine RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_univ ho.isOpen_range
    hg.mdifferentiableOn ⟨fun x _ => mem_range_self x, hi.injOn, fun y ⟨x, hx⟩ => ⟨x, trivial, hx⟩⟩
    ⟨fun x _ => leftInverse_invFun hi x, fun y hy => invFun_eq hy⟩ ?_
  rintro _ ⟨x, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, ← ho.map_nhds_eq, tendsto_map'_iff, leftInverse_invFun hi x]
  simp only [comp_def, leftInverse_invFun hi _]
  exact tendsto_id

/-- On a surface that is the plane holomorphic injections without fixed points commute. -/
theorem comp_comm_of_range_eq_univ {g : E → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hi : Injective g) (hr : range g = univ) {S T : E → E} (hS : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) S)
    (hT : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T) (hSi : Injective S) (hTi : Injective T)
    (hS0 : ∀ x, S x ≠ x) (hT0 : ∀ x, T x ≠ x) (x : E) : S (T x) = T (S x) := by
  have : Nonempty E := ⟨x⟩
  have hinv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (invFun g) :=
    mdifferentiableOn_univ.1 (hr ▸ mdifferentiableOn_invFun hg hi)
  have hgi : ∀ w, g (invFun g w) = w := fun w => invFun_eq (hr ▸ mem_univ w : w ∈ range g)
  have key : ∀ S : E → E, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) S → Injective S → (∀ x, S x ≠ x) →
      ∃ b : ℂ, ∀ x, g (S x) = g x + b := fun S hS hSi hS0 => by
    obtain ⟨a, ha⟩ := exists_affine_of_injective (f := g ∘ S ∘ invFun g)
      (mdifferentiable_iff_differentiable.1 (hg.comp (hS.comp hinv)))
      (hi.comp (hSi.comp (LeftInverse.injective hgi)))
    have ha' : ∀ x, g (S x) = a * g x + (g ∘ S ∘ invFun g) 0 := fun x => by
      rw [← ha, comp_apply, comp_apply, leftInverse_invFun hi x]
    have h1 : a = 1 := by_contra fun h1 => by
      have h1' : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      refine hS0 (invFun g ((g ∘ S ∘ invFun g) 0 / (1 - a))) (hi ?_)
      rw [ha', hgi]
      field_simp
      ring
    exact ⟨_, fun x => by rw [ha', h1, one_mul]⟩
  obtain ⟨b, hb⟩ := key S hS hSi hS0
  obtain ⟨c, hc⟩ := key T hT hTi hT0
  refine hi ?_
  rw [hb, hc, hc, hb]
  ring

/-- A continuous map which becomes holomorphic after a holomorphic local homeomorphism is
holomorphic. -/
theorem mdifferentiable_of_comp {X Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Z] [ChartedSpace ℂ Z] {p : E → X}
    (hp : IsLocalHomeomorph p) (hpd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) {F : Z → E}
    (hF : Continuous F) (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (p ∘ F)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := fun z => by
  obtain ⟨e, he, hpe⟩ := hp (F z)
  have hs : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
    RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target
      (hpe ▸ hpd).mdifferentiableOn e.bijOn e.invOn e.continuousOn_symm
  have hz : (p ∘ F) z ∈ e.target := by
    rw [comp_apply, hpe]
    exact e.map_source he
  refine ((hs.mdifferentiableAt (e.open_target.mem_nhds hz)).comp z (h z)).congr_of_eventuallyEq ?_
  filter_upwards [hF.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)] with a ha
  rw [comp_apply, comp_apply, hpe, e.left_inv ha]

/-- **The covering by the upper half-plane** of a Riemann surface that is not compact and has two
loops that do not commute. -/
theorem exists_covering_upperHalfPlane {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [ConnectedSpace X] [SecondCountableTopology X] [NoncompactSpace X] {x₀ : X}
    {α β : FundamentalGroup X x₀} (h : α * β ≠ β * α) :
    ∃ q : ℍ → X, IsCoveringMap q ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hss := ChartedSpace.semilocallySimplyConnected ℂ X
  have hp := UniversalCover.isCoveringMap_proj (x₀ := x₀) hss
  have := UniversalCover.simplyConnectedSpace (x₀ := x₀) hss
  set p : UniversalCover X x₀ → X := UniversalCover.proj
  let _ : ChartedSpace ℂ (UniversalCover X x₀) := hp.isLocalHomeomorph.pullbackChartedSpace
  have : T2Space (UniversalCover X x₀) := Port.t2Space_of_isCoveringMap hp
  have : IsManifold 𝓘(ℂ) ω (UniversalCover X x₀) :=
    hp.isLocalHomeomorph.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have : RiemannSurface (UniversalCover X x₀) := {}
  have : SecondCountableTopology (UniversalCover X x₀) :=
    Port.secondCountableTopology_of_isCoveringMap hp
  have : LocallyPathConnectedSpace (UniversalCover X x₀) :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  have : NoncompactSpace (UniversalCover X x₀) := ⟨fun hc => noncompact_univ X (by
    rw [← hp.surjective_of_pathConnectedSpace.range_eq, ← image_univ]
    exact hc.image hp.continuous)⟩
  have hpd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p :=
    (hp.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℂ) ω).contMDiff.mdifferentiable
      (by simp)
  obtain ⟨g, hg, hgi⟩ := exists_injective_mdifferentiable (E := UniversalCover X x₀)
  have hne : range g ≠ univ := fun hr => by
    obtain ⟨δ, hδi, hδp, hδfree, -⟩ := hp.exists_deckAction
      (⟨UniversalCover.basepoint x₀, rfl⟩ : p ⁻¹' {x₀})
    have hδd : ∀ γ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (δ γ) := fun γ =>
      mdifferentiable_of_comp hp.isLocalHomeomorph hpd (δ γ).continuous
        (by rwa [show p ∘ δ γ = p from funext (hδp γ)])
    have hα : α ≠ 1 := by
      rintro rfl
      exact h (by rw [one_mul, mul_one])
    have hβ : β ≠ 1 := by
      rintro rfl
      exact h (by rw [one_mul, mul_one])
    refine h (hδi (Homeomorph.ext fun x => ?_))
    rw [map_mul, map_mul]
    exact comp_comm_of_range_eq_univ hg hgi hr (hδd α) (hδd β) (δ α).injective (δ β).injective
      (fun x hx => hα (hδfree α x hx)) (fun x hx => hβ (hδfree β x hx)) x
  obtain ⟨b, hb, hbi, hbr⟩ := exists_range_eq_upperHalfPlane hg hgi hne
  have hbo := isOpenEmbedding_of_injective hb.continuous hbi
  let e : ℍ ≃ₜ UniversalCover X x₀ :=
    (UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans
      (.setCongr (UpperHalfPlane.range_coe.trans hbr.symm))).trans
      hbo.isEmbedding.toHomeomorph.symm
  have he : b ∘ e = UpperHalfPlane.coe := funext fun z =>
    congrArg Subtype.val (hbo.isEmbedding.toHomeomorph.apply_symm_apply _)
  exact ⟨p ∘ e, hp.comp_homeomorph e, hpd.comp (mdifferentiable_of_comp hbo.isLocalHomeomorph hb
    e.continuous (he ▸ UpperHalfPlane.mdifferentiable_coe))⟩

end StatementNotions.OpenModuli

end
