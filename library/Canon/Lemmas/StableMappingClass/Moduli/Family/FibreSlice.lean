/-
Fibred charts read on a fibre.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Coordinates on the fibres of a family of curves

A compact Riemann surface mapped holomorphically, injectively and immersively onto a fibre
receives from each fibred chart a coordinate: the first entry of the chart.

## Main results

* `StableMappingClass.Moduli.exists_sliceChart`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  {E : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace V E] [IsManifold 𝓘(ℂ, V) ω E]
  {π : E → P} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [CompactSpace X] [Nonempty X] {i : X → E} {b b₀ : P}

omit [IsManifold 𝓘(ℂ, V) ω E] in
/-- A fibred chart gives a coordinate on a fibre. -/
theorem exists_sliceChart {Ψ : OpenPartialHomeomorph E (ℂ × P)}
    (hΨ : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Ψ Ψ.source)
    (hΨ' : MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Ψ.symm Ψ.target)
    (hsnd : ∀ y ∈ Ψ.source, (Ψ y).2 = π y - b₀) (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) i)
    (hinj : Function.Injective i)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, V) i x))
    (hrange : range i = π ⁻¹' {b}) :
    ∃ ψ : OpenPartialHomeomorph X ℂ, ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧
      ψ.source = i ⁻¹' Ψ.source ∧ (∀ x, ψ x = (Ψ (i x)).1) ∧
      ψ.target = (fun z => (z, b - b₀)) ⁻¹' Ψ.target ∧
      ∀ z ∈ ψ.target, i (ψ.symm z) = Ψ.symm (z, b - b₀) := by
  have hπi : ∀ x, π (i x) = b := fun x => hrange.subset (mem_range_self x)
  have hemb : IsEmbedding i :=
    (hi.continuous.isClosedEmbedding hinj).isEmbedding
  have hto : ∀ z : ℂ, (z, b - b₀) ∈ Ψ.target → ∃ x, i x = Ψ.symm (z, b - b₀) := fun z hz => by
    have h := hsnd _ (Ψ.map_target hz)
    rw [Ψ.right_inv hz] at h
    exact hrange.superset (sub_left_inj.1 h.symm)
  have hpair : ∀ x, i x ∈ Ψ.source → ((Ψ (i x)).1, b - b₀) = Ψ (i x) := fun x hx =>
    Prod.ext rfl (by rw [hsnd _ hx, hπi])
  let inv : ℂ → X := fun z => Function.invFun i (Ψ.symm (z, b - b₀))
  have hinv : ∀ z, (z, b - b₀) ∈ Ψ.target → i (inv z) = Ψ.symm (z, b - b₀) := fun z hz =>
    Function.invFun_eq (hto z hz)
  let ψ : OpenPartialHomeomorph X ℂ :=
  { toFun := fun x => (Ψ (i x)).1
    invFun := inv
    source := i ⁻¹' Ψ.source
    target := (fun z => (z, b - b₀)) ⁻¹' Ψ.target
    map_source' := fun x hx => by
      change ((Ψ (i x)).1, b - b₀) ∈ Ψ.target
      rw [hpair x hx]
      exact Ψ.map_source hx
    map_target' := fun z hz => by
      change i (inv z) ∈ Ψ.source
      rw [hinv z hz]
      exact Ψ.map_target hz
    left_inv' := fun x hx => hinj <| by
      show i (inv (Ψ (i x)).1) = i x
      rw [hinv _ (by rw [hpair x hx]; exact Ψ.map_source hx), hpair x hx, Ψ.left_inv hx]
    right_inv' := fun z hz => by
      show (Ψ (i (inv z))).1 = z
      rw [hinv z hz, Ψ.right_inv hz]
    open_source := Ψ.open_source.preimage hi.continuous
    open_target := Ψ.open_target.preimage (by fun_prop)
    continuousOn_toFun :=
      continuous_fst.comp_continuousOn (Ψ.continuousOn.comp hi.continuous.continuousOn fun _ h => h)
    continuousOn_invFun := hemb.continuousOn_iff.2
      ((Ψ.continuousOn_symm.comp (f := fun z : ℂ => (z, b - b₀))
        (s := (fun z => (z, b - b₀)) ⁻¹' Ψ.target) (by fun_prop) fun _ h => h).congr
          fun z hz => hinv z hz) }
  refine ⟨ψ, ?_, rfl, fun _ => rfl, rfl, fun z hz => hinv z hz⟩
  have hψd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ ψ.source :=
    ((ContinuousLinearMap.fst ℂ ℂ P).mdifferentiable.comp_mdifferentiableOn
      (hΨ.comp hi.mdifferentiableOn fun _ h => h))
  -- the derivative in a chart does not vanish
  have hne : ∀ x ∈ ψ.source,
      deriv (ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
    intro x hx h0
    set c := chartAt ℂ x
    set a := c x
    have hxc : x ∈ c.source := mem_chart_source ℂ x
    have ha : c.symm a = x := c.left_inv hxc
    set v : ℂ → ℂ × P := fun w => Ψ (i (c.symm w))
    have hcd : c.symm.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := (mdifferentiable_chart x).symm
    have hat : a ∈ c.symm.source := c.map_source hxc
    have hΨm : Ψ.MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) := ⟨hΨ, hΨ'⟩
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm a := hcd.mdifferentiableAt hat
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, V) (i ∘ c.symm) a := (hi _).comp a h1
    have h3 : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Ψ ((i ∘ c.symm) a) :=
      hΨm.mdifferentiableAt (show i (c.symm a) ∈ Ψ.source by rw [ha]; exact hx)
    have hvinj : Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × P) (Ψ ∘ i ∘ c.symm) a) := by
      rw [mfderiv_comp a h3 h2, mfderiv_comp a (hi _) h1]
      exact (hΨm.mfderiv_injective (show i (c.symm a) ∈ Ψ.source by rw [ha]; exact hx)).comp
        ((himm _).comp (hcd.mfderiv_injective hat))
    have hv : DifferentiableAt ℂ v a := mdifferentiableAt_iff_differentiableAt.1 (h3.comp a h2)
    rw [mfderiv_eq_fderiv] at hvinj
    have hvinj' : Function.Injective (fderiv ℂ v a) := hvinj
    have hev : (fun w => (v w).2) =ᶠ[𝓝 a] fun _ => b - b₀ := by
      filter_upwards [(c.continuousAt_symm (c.map_source hxc)).preimage_mem_nhds
        (ψ.open_source.mem_nhds (by rw [ha]; exact hx))] with w hw
      change (Ψ (i (c.symm w))).2 = b - b₀
      rw [hsnd _ hw, hπi]
    have hz : fderiv ℂ v a 1 = 0 := by
      refine Prod.ext ?_ ?_
      · have h := (hv.hasFDerivAt.fst).hasDerivAt.deriv
        exact h.symm.trans h0
      · have h := (hv.hasFDerivAt.snd).fderiv
        rw [hev.fderiv_eq, fderiv_fun_const] at h
        exact (congrArg (fun L : ℂ →L[ℂ] P => L 1) h).symm
    exact one_ne_zero (hvinj' (hz.trans (map_zero _).symm))
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (contMDiffOn_omega_of_mdifferentiableOn ψ.open_source hψd)
    (contMDiffOn_omega_of_mdifferentiableOn ψ.open_target fun z hz => ?_)
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  set x := ψ.symm z
  set c := chartAt ℂ x
  have hxψ : x ∈ ψ.source := ψ.map_target hz
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  set e := c.symm.trans ψ
  have hze : z ∈ e.target := ⟨hz, by simpa [e] using hxc⟩
  have hesymm : e.symm z = c x := rfl
  have hψx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ (c.symm (c x)) := by
    rw [c.left_inv hxc]
    exact (hψd x hxψ).mdifferentiableAt (ψ.open_source.mem_nhds hxψ)
  have hd : DifferentiableAt ℂ (ψ ∘ c.symm) (c x) :=
    mdifferentiableAt_iff_differentiableAt.1 (hψx.comp (c x)
      (((mdifferentiable_chart x).symm).mdifferentiableAt (c.map_source hxc)))
  have he : DifferentiableAt ℂ e.symm z :=
    (e.hasDerivAt_symm hze (hne x hxψ) (by
      rw [hesymm]
      exact hd.hasDerivAt)).differentiableAt
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c.symm ∘ e.symm) z :=
    (((mdifferentiable_chart x).symm).mdifferentiableAt
      (show e.symm z ∈ c.symm.source from c.map_source hxc)).comp z
      (mdifferentiableAt_iff_differentiableAt.2 he)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(ψ.continuousAt_symm hz).preimage_mem_nhds (c.open_source.mem_nhds hxc)] with w hw
  exact (c.left_inv hw).symm

end StableMappingClass.Moduli
