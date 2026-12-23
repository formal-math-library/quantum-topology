/-
Charts of a normed space into small neighbourhoods of a point, and the transport of micro-support
along open embeddings of normed spaces.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.CutPlus
import Canon.Lemmas.MicrolocalSheaf.Estimates.ModelSpace
import Canon.Lemmas.MicrolocalSheaf.Manifold.MicroSupport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Small charts and transport on normed spaces

Every neighbourhood of a point of a finite-dimensional normed space contains the image of an open
`C¹` embedding of the whole space that has `C¹` inverse, is a positive multiple of the identity
about the point, and has scalar differential at the origin. Along such maps micro-supports are
transported by the inverse differential.

## Main results

* `MicrolocalSheaf.exists_radial_embedding`.
* `MicrolocalSheaf.mem_microSupport_inverseImagePlus_iff`.
-/

universe w u

open CategoryTheory TopologicalSpace Set Filter Topology
open TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

/-- Inside every neighbourhood of `x₀` there is an open `C¹` embedding of the space, radial about
`x₀`, with `C¹` inverse and scalar differential at the origin. -/
theorem exists_radial_embedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x₀ : E) {U : Set E} (hU : U ∈ 𝓝 x₀) :
    ∃ (b : C(E, E)) (rb : E → E) (r : ℝ), 0 < r ∧ IsOpenEmbedding b ∧ range b ⊆ U ∧
      ContDiff ℝ 1 b ∧ ContDiffOn ℝ 1 rb (range b) ∧ (∀ x, rb (b x) = x) ∧
      (∀ x, ∃ s : ℝ, 0 < s ∧ b x = x₀ + s • x) ∧
      HasFDerivAt b (r • ContinuousLinearMap.id ℝ E) 0 ∧
      HasFDerivAt rb (r⁻¹ • ContinuousLinearMap.id ℝ E) x₀ := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (L.symm.continuous.continuousAt.preimage_mem_nhds (x := L x₀) (by simpa using hU))
  let P := OpenPartialHomeomorph.univBall (L x₀) r
  let f : E → E := fun x => L.symm (P (L x))
  let s : E → ℝ := fun x => r * (√(1 + ‖L x‖ ^ 2))⁻¹
  have hPs : P.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hPt : P.target = Metric.ball (L x₀) r := OpenPartialHomeomorph.univBall_target _ hr
  have hf : ∀ x, f x = x₀ + s x • x := fun x => by
    apply L.injective
    simp only [f, s, P, L.apply_symm_apply, map_add, map_smul, OpenPartialHomeomorph.univBall,
      dif_pos hr]
    change r • ((√(1 + ‖L x‖ ^ 2))⁻¹ • L x) + L x₀ = _
    rw [smul_smul, add_comm]
  have hfd : ContDiff ℝ 1 f :=
    L.symm.contDiff.comp (OpenPartialHomeomorph.contDiff_univBall.comp L.contDiff)
  have hrange : range f = L ⁻¹' P.target := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      simpa [f] using P.map_source (x := L x) (by simp [hPs])
    · intro hz
      exact ⟨L.symm (P.symm (L z)), by simp [f, P.right_inv hz]⟩
  let g : E → E := fun z => L.symm (P.symm (L z))
  have hgf : ∀ x, g (f x) = x := fun x => by
    simp [f, g, P.left_inv (x := L x) (by simp [hPs])]
  have hgd : ContDiffOn ℝ 1 g (range f) := by
    rw [hrange]
    refine L.symm.contDiff.comp_contDiffOn (ContDiffOn.comp ?_ L.contDiff.contDiffOn fun z hz => hz)
    rw [hPt]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hopen : IsOpenMap f := fun W hW => by
    have : f '' W = L.symm '' (P '' (L '' W)) := by simp only [f, image_image]
    rw [this]
    exact L.symm.toHomeomorph.isOpenMap _ (P.isOpen_image_of_subset_source
      (L.toHomeomorph.isOpenMap _ hW) (by simp [hPs]))
  have hsd : DifferentiableAt ℝ s 0 := by
    have h : ContDiff ℝ 1 fun x => 1 + ‖L x‖ ^ 2 :=
      contDiff_const.add ((contDiff_norm_sq ℝ).comp L.contDiff)
    exact (((h.sqrt fun x => (by positivity : (0 : ℝ) < 1 + ‖L x‖ ^ 2).ne').inv
      fun x => Real.sqrt_ne_zero'.2 (by positivity)).differentiable one_ne_zero 0).const_mul r
  have hd : HasFDerivAt f (r • ContinuousLinearMap.id ℝ E) 0 := by
    rw [show f = fun x => x₀ + s x • x from funext hf]
    have h := (hsd.hasFDerivAt.smul (hasFDerivAt_id (0 : E))).const_add x₀
    simpa [s] using h
  have h0 : f 0 = x₀ := by simp [hf]
  have hx₀ : range f ∈ 𝓝 x₀ := hopen.isOpen_range.mem_nhds ⟨0, h0⟩
  refine ⟨⟨f, hfd.continuous⟩, g, r, hr,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hfd.continuous
      (fun a b h => by rw [← hgf a, ← hgf b]; exact congrArg g h) hopen,
    fun z (hz : z ∈ range f) => by
      have := hrU (hPt ▸ (hrange ▸ hz : z ∈ L ⁻¹' P.target) : L z ∈ Metric.ball (L x₀) r)
      simpa using this,
    hfd, hgd, hgf, fun x => ⟨s x, by positivity, hf x⟩, hd, ?_⟩
  have hg : DifferentiableAt ℝ g x₀ := (hgd.differentiableOn one_ne_zero).differentiableAt hx₀
  have hcomp : HasFDerivAt id ((fderiv ℝ g x₀).comp (r • ContinuousLinearMap.id ℝ E)) (0 : E) :=
    ((h0.symm ▸ hg.hasFDerivAt :
      HasFDerivAt g (fderiv ℝ g x₀) (f 0)).comp 0 hd).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (hgf x).symm)
  have he := hcomp.unique (hasFDerivAt_id 0)
  have : fderiv ℝ g x₀ = r⁻¹ • ContinuousLinearMap.id ℝ E := by
    rw [← he]
    ext v
    simp [hr.ne']
  exact this ▸ hg.hasFDerivAt

variable {k : Type u} [Ring k] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E']
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- Along an open `C¹` embedding with `C¹` inverse the micro-support is transported by the
differential of the inverse. -/
theorem mem_microSupport_inverseImagePlus_iff {g : C(E, E')} (hg : IsOpenEmbedding g)
    (hgs : ContDiff ℝ 1 g) {r : E' → E} (hr : ContDiffOn ℝ 1 r (range g))
    (hrg : ∀ x, r (g x) = x) (F : DPlus k (TopCat.of E')) (x : E) (ξ : E →L[ℝ] ℝ) :
    (modelCovectorHomeomorph E).symm (x, ξ) ∈ microSupport 𝓘(ℝ, E)
        (DerivedCategory.Plus.ι.obj ((inverseImagePlus k (TopCat.ofHom g)).obj F)) ↔
      (modelCovectorHomeomorph E').symm (g x, ξ.comp (fderiv ℝ r (g x))) ∈
        microSupport 𝓘(ℝ, E') (DerivedCategory.Plus.ι.obj F) := by
  refine (mem_microSupport_derivedInverseImage_iff hg hgs.contMDiff hr.contMDiffOn hrg
    (DerivedCategory.Plus.ι.obj F) ((modelCovectorHomeomorph E).symm (x, ξ))).trans ?_
  rw [show covectorTransport 𝓘(ℝ, E) 𝓘(ℝ, E') g r ((modelCovectorHomeomorph E).symm (x, ξ)) =
    (modelCovectorHomeomorph E').symm (g x, ξ.comp (fderiv ℝ r (g x))) from
      cotangent_ext rfl (congrArg (ξ.comp ·) mfderiv_eq_fderiv)]

end MicrolocalSheaf
