/-
The curve of the metric of an immersion onto a fibre is that fibre.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibreSlice
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Invariance
import Canon.Lemmas.StableMappingClass.Recon.Structures.SlicePositive

/-!
# Surfaces mapped onto fibres

A positive immersion of a compact oriented surface bijectively onto a fibre of a ball family is,
for a metric in the conformal class of its metric, a biholomorphism onto the curve of that fibre.

## Main results

* `StableMappingClass.Recon.exists_biholomorph_sliceMetric`.
-/

open Set Metric Filter Topology Function Complex StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ} {B : BallFamilyData g n d}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {o : Manifold.Orientation (𝓡 2) X}

/-- **A positive immersion onto a fibre is a biholomorphism** from the curve of its metric. -/
theorem exists_biholomorph_sliceMetric {b : BallBase d} {η : X → B.total}
    (hη : ContMDiff (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) 1 η) (hinjη : Injective η)
    (hrange : range η = B.proj ⁻¹' {(b : Fin d → ℂ)})
    (himm : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x))
    (hpos : IsPositiveSlice o η) {h g' : MetricField X} (hs : ∀ x u v, h x u v = h x v u)
    (hp : ∀ x u, u ≠ 0 → 0 < h x u u) (hg' : IsMetric g')
    (hscale : ∀ x, ∃ c > (0 : ℝ), g' x = c • sliceMetric h η x) :
    ∃ e : RiemannSurface.Biholomorph (IsothermalSurface o hg') (B.curve b).carrier,
      ∀ x, B.incl b (e.toEquiv (toIsothermal o hg' x)) = η x := by
  obtain ⟨hincl, hinj, himm', hrange', -⟩ := B.isFibre_incl b
  have : CompactSpace (B.curve b).carrier := (B.curve b).compactSpace
  have : Nonempty (B.curve b).carrier :=
    (B.curve b).connected.toNonempty.elim fun z => ⟨z.out⟩
  have hb : ∀ x, B.proj (η x) = (b : Fin d → ℂ) := fun x => hrange.subset (mem_range_self x)
  have hex : ∀ x, ∃ y, B.incl b y = η x := fun x => hrange'.superset (hb x)
  choose f hf using hex
  have hfc : Continuous f :=
    (hincl.continuous.isClosedEmbedding hinj).isInducing.continuous_iff.2 (by
      rw [show B.incl b ∘ f = η from funext hf]
      exact hη.continuous)
  have hfb : Bijective f := ⟨fun x x' h => hinjη (by rw [← hf, h, hf]), fun y => by
    obtain ⟨x, hx⟩ := hrange.superset (hrange'.subset (mem_range_self y))
    exact ⟨x, hinj ((hf x).trans hx)⟩⟩
  let F : X ≃ₜ (B.curve b).carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
  have hF : ∀ x, B.incl b (F x) = η x := hf
  -- coordinates of the fibre are isothermal
  have key : ∀ x : X, ∃ (ψ : OpenPartialHomeomorph (B.curve b).carrier ℂ)
      (e : OpenPartialHomeomorph X ℂ),
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (B.curve b).carrier ∧ F x ∈ ψ.source ∧
        IsIsothermalChart o g' e ∧ x ∈ e.source ∧
        (∀ y ∈ e.source, F y ∈ ψ.source ∧ ψ (F y) = e y) := by
    intro x
    obtain ⟨Φ, hΦ, hxΦ⟩ := exists_isFibredChartAt B (η x)
    obtain ⟨ψ, hψ, hψs, hψv, -, -⟩ := exists_sliceChart (b₀ := (0 : Fin d → ℂ))
      hΦ.mdifferentiableOn hΦ.mdifferentiableOn_symm (fun y hy => by simp [hΦ.snd_eq y hy])
      hincl hinj himm' hrange'
    have hxψ : F x ∈ ψ.source := by rw [hψs, mem_preimage, hF]; exact hxΦ
    have he : (F.toOpenPartialHomeomorph.trans ψ : X → ℂ) = fun y => (Φ (η y)).1 := by
      funext y
      change ψ (F y) = _
      rw [hψv, hF]
    have hmem : ∀ y ∈ (F.toOpenPartialHomeomorph.trans ψ).source,
        F y ∈ ψ.source ∧ η y ∈ Φ.source := fun y hy => by
      have h : F y ∈ ψ.source := hy.2
      rw [hψs, mem_preimage, hF] at h
      exact ⟨hy.2, h⟩
    refine ⟨ψ, F.toOpenPartialHomeomorph.trans ψ, hψ, hxψ, ⟨?_, fun y hy => ?_⟩,
      ⟨trivial, hxψ⟩, fun y hy => ⟨(hmem y hy).1, rfl⟩⟩
    · rw [he]
      intro y hy
      exact ((contDiff_fst.contMDiff.contMDiffAt.comp y
        (((hΦ.contMDiffOn.of_le (by exact_mod_cast le_top)).contMDiffAt
          (Φ.open_source.mem_nhds (hmem y hy).2)).comp y (hη y)))).contMDiffWithinAt
    · obtain ⟨c, hc, hcy⟩ := hscale y
      rw [he]
      exact (isIsothermalAt_sliceMetric o (hs y) (hp y) hΦ hb
        ((hη y).mdifferentiableAt one_ne_zero) (himm y) (hmem y hy).2
        (hpos.det_coordDeriv_pos hΦ hb ((hη y).mdifferentiableAt one_ne_zero) (himm y)
          (hmem y hy).2)).of_smul hc hcy
  refine ⟨{ toEquiv := (toIsothermal o hg').symm.toEquiv.trans F.toEquiv
            mdifferentiable_toFun := fun p => ?_
            mdifferentiable_invFun := fun q => ?_ }, hF⟩
  · obtain ⟨x, rfl⟩ := (toIsothermal o hg').surjective p
    obtain ⟨ψ, e, hψ, hxψ, he, hxe, heq⟩ := key x
    let e' : OpenPartialHomeomorph (IsothermalSurface o hg') ℂ := e
    have hm : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (IsothermalSurface o hg') :=
      mem_maximalAtlas_of_isIsothermalChart he
    have hex : ψ (F x) ∈ ψ.target := ψ.map_source hxψ
    refine ((((contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)
      ).mdifferentiableAt (ψ.open_target.mem_nhds hex)).comp_of_eq _
        (((contMDiffOn_of_mem_maximalAtlas hm).mdifferentiableOn (by simp)).mdifferentiableAt
          (e'.open_source.mem_nhds hxe)) (heq x hxe).2.symm).congr_of_eventuallyEq ?_
    filter_upwards [e'.open_source.mem_nhds hxe] with y hy
    change F ((toIsothermal o hg').symm y) = ψ.symm (e' y)
    exact ((ψ.left_inv (heq y hy).1).symm.trans (congrArg ψ.symm (heq y hy).2))
  · obtain ⟨x, rfl⟩ := F.surjective q
    obtain ⟨ψ, e, hψ, hxψ, he, hxe, heq⟩ := key x
    let e' : OpenPartialHomeomorph (IsothermalSurface o hg') ℂ := e
    have hm : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (IsothermalSurface o hg') :=
      mem_maximalAtlas_of_isIsothermalChart he
    refine ((((contMDiffOn_symm_of_mem_maximalAtlas hm).mdifferentiableOn (by simp)
      ).mdifferentiableAt (e'.open_target.mem_nhds (e'.map_source hxe))).comp_of_eq _
        (((contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)).mdifferentiableAt
          (ψ.open_source.mem_nhds hxψ)) (heq x hxe).2).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 (F x), F.symm y ∈ e.source :=
      F.symm.continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (by rwa [F.symm_apply_apply]))
    filter_upwards [hev] with y hy
    change toIsothermal o hg' (F.symm y) = e'.symm (ψ y)
    have h := (heq _ hy).2
    rw [F.apply_symm_apply] at h
    rw [h]
    exact (e'.left_inv hy).symm

end StableMappingClass.Recon
