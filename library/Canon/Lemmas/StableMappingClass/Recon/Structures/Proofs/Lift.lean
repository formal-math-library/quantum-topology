/-
Lifts of families of framed curves to families of metrics on a capped surface.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.IsoLimit
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Agreement
import Canon.Lemmas.StableMappingClass.Recon.Structures.MarkCoordinates
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Beta
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Restriction

/-!
# Adapted lifts

With a field of coordinates at the marks and a fixed model of them on the discs of a capping, a
map from the capped surface to a framed curve is adapted when near every disc it is read by the
model.  A lift of a family of framed curves over an extended simplex is a family of normalised
metrics with, locally in the parameter, smooth families of adapted conformal maps to the curves
of framed charts.  Two adapted conformal maps to isomorphic curves differ by a conformal
diffeomorphism fixing neighbourhoods of the discs, and there is only one such.

## Main definitions

* `StableMappingClass.Recon.IsAdapted`, `StableMappingClass.Recon.IsFibreMap`.
* `StableMappingClass.Recon.IsDiscConformal`: conformal diffeomorphisms fixing the discs.
* `StableMappingClass.Recon.LiftPatch`, `StableMappingClass.Recon.IsLift`.

## Main results

* `StableMappingClass.Recon.IsFibreMap.exists_isDiscConformal`: comparison of two adapted maps.
* `StableMappingClass.Recon.IsDiscConformal.unique`: uniqueness.
-/

open Set Filter Topology Function Metric HigherBord StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint)

/-- A biholomorphism is smooth for the real structures. -/
theorem contMDiff_real_biholomorph {R R' : Type} [TopologicalSpace R] [ChartedSpace ℂ R]
    [RiemannSurface R] [TopologicalSpace R'] [ChartedSpace ℂ R'] [RiemannSurface R']
    (e : RiemannSurface.Biholomorph R R') : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.toEquiv :=
  contMDiffOn_univ.1
    (contMDiffOn_real_of_mdifferentiableOn isOpen_univ e.mdifferentiable_toFun.mdifferentiableOn)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] {G n d l : ℕ}
  (o' : Manifold.Orientation (𝓡 2) X) (κ : QuantumRep.Capping S X n)
  {K : Set (FramedModuli G n)} (μ : MarkCoordinates d K) (lam : Fin n → Plane → ℂ)

/-- A map to a framed curve is adapted when near each disc it is read by the model. -/
def IsAdapted (X₀ : FramedCurve G n) (f : X → X₀.curve.carrier) : Prop :=
  ∀ j z, ‖z‖ < 2 →
    f (κ.disc j z) ∈ μ.dom X₀ j ∧ μ.coord X₀ j (f (κ.disc j z)) = lam j z

/-- An adapted diffeomorphism onto a framed curve carrying the complex structure of a metric to
that of the curve. -/
structure IsFibreMap (g : MetricField X) (X₀ : FramedCurve G n) (f : X ≃ₜ X₀.curve.carrier) :
    Prop where
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f
  contMDiff_symm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f.symm
  isIsothermalAt : ∀ x, IsIsothermalAt o' g (chartAt ℂ (f x) ∘ f) x
  adapted : IsAdapted κ μ lam X₀ f

/-- A conformal diffeomorphism fixing neighbourhoods of the closed discs. -/
structure IsDiscConformal (g g' : MetricField X) (h : X ≃ₜ X) : Prop where
  contMDiff : ContMDiff (𝓡 2) (𝓡 2) ∞ h
  contMDiff_symm : ContMDiff (𝓡 2) (𝓡 2) ∞ h.symm
  conformal : IsConformal o' o' g g' h
  conformal_symm : IsConformal o' o' g' g h.symm
  fixes : ∀ j z, ‖z‖ < 2 → h (κ.disc j z) = κ.disc j z

variable {o' κ μ lam}

/-- **Two adapted conformal maps to isomorphic curves differ by a conformal diffeomorphism fixing
the discs.** -/
theorem IsFibreMap.exists_isDiscConformal {g g' : MetricField X} {X₀ X₁ : FramedCurve G n}
    {f : X ≃ₜ X₀.curve.carrier} (hf : IsFibreMap o' κ μ lam g X₀ f) {f' : X ≃ₜ X₁.curve.carrier}
    (hf' : IsFibreMap o' κ μ lam g' X₁ f')
    {e : RiemannSurface.Biholomorph X₀.curve.carrier X₁.curve.carrier} (he : IsFramedIso X₀ X₁ e)
    (hK : FramedModuli.mk X₁ ∈ K) :
    ∃ h : X ≃ₜ X, IsDiscConformal o' κ g g' h ∧ ∀ x, f' (h x) = e.toEquiv (f x) := by
  let eh : X₀.curve.carrier ≃ₜ X₁.curve.carrier :=
    ⟨e.toEquiv, e.mdifferentiable_toFun.continuous, e.mdifferentiable_invFun.continuous⟩
  let h := (f.trans eh).trans f'.symm
  have hcomm : ∀ x, f' (h x) = e.toEquiv (f x) := fun x => f'.apply_symm_apply _
  have hsm : ContMDiff (𝓡 2) (𝓡 2) ∞ h :=
    hf'.contMDiff_symm.comp ((contMDiff_real_biholomorph e).comp hf.contMDiff)
  have hsm' : ContMDiff (𝓡 2) (𝓡 2) ∞ h.symm :=
    hf.contMDiff_symm.comp ((contMDiff_real_biholomorph (biholSymm e)).comp hf'.contMDiff)
  refine ⟨h, ⟨hsm, hsm', ?_, ?_, fun j z hz => ?_⟩, hcomm⟩
  · exact isConformal_of_comp_eq f.continuous hf.isIsothermalAt hf'.isIsothermalAt h
      (hsm.of_le (by simp)) e hcomm
  · exact isConformal_of_comp_eq f'.continuous hf'.isIsothermalAt hf.isIsothermalAt h.symm
      (hsm'.of_le (by simp)) (biholSymm e) fun x => f.apply_symm_apply _
  · refine f'.injective ((hcomm _).trans ?_)
    exact μ.apply_eq_of_iso he hK (hf.adapted j z hz).1 (hf'.adapted j z hz).1
      ((hf.adapted j z hz).2.trans (hf'.adapted j z hz).2.symm)

/-- **There is at most one conformal diffeomorphism fixing the discs.** -/
theorem IsDiscConformal.unique [T2Space X] [PreconnectedSpace X] (hn : 0 < n)
    {g g' : MetricField X} (hg : IsMetric g) (hg' : IsMetric g') {h h' : X ≃ₜ X}
    (hh : IsDiscConformal o' κ g g' h) (hh' : IsDiscConformal o' κ g g' h') (x : X) :
    h x = h' x := by
  refine hh.conformal.eq_of_eventuallyEq hh'.conformal hg hg'
    (x₀ := κ.disc ⟨0, hn⟩ 0) ?_ x
  have hopen := isOpen_disc_ball κ ⟨0, hn⟩
  filter_upwards [hopen.mem_nhds (mem_image_of_mem _ (mem_ball_self two_pos))] with y hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [mem_ball_zero_iff] at hz
  rw [hh.fixes _ z hz, hh'.fixes _ z hz]

variable (o' κ μ lam)

/-- A smooth family of adapted conformal maps to the curves of a framed chart over an open set of
parameters. -/
structure LiftPatch (σ : ExtSimplex l → FramedModuli G n)
    (g : X → ExtSimplex l → PlaneForm) where
  /-- The parameters. -/
  params : Set (Fin (l + 1) → ℝ)
  /-- The family of curves. -/
  family : BallFamilyData G n d
  /-- The vectors. -/
  framing : Framing family
  /-- The domain of the chart. -/
  chart : Set (BallBase d × (Fin n → ℂˣ))
  /-- The parameter of the family. -/
  base : (Fin (l + 1) → ℝ) → BallBase d
  /-- The scalars at the marks. -/
  factor : (Fin (l + 1) → ℝ) → Fin n → ℂˣ
  /-- The maps into the fibres. -/
  map : (Fin (l + 1) → ℝ) × X → family.total
  /-- Their inverses. -/
  inv : (Fin (l + 1) → ℝ) × family.total → X
  /-- The domain of the inverses. -/
  domain : Set ((Fin (l + 1) → ℝ) × family.total)
  isOpen_params : IsOpen params
  isHolomorphic : framing.IsHolomorphic
  isOpen_chart : IsOpen chart
  isOpenEmbedding : IsOpenEmbedding (chart.domRestrict fun q => q.2 • framing.classMap q.1)
  continuousOn_base : ContinuousOn base params
  continuousOn_factor : ContinuousOn factor params
  mem_chart : ∀ p ∈ params, (base p, factor p) ∈ chart
  contMDiffOn_map : ContMDiffOn (𝓘(ℝ, Fin (l + 1) → ℝ).prod (𝓡 2))
    𝓘(ℝ, Fin (d + 1) → ℂ) ∞ map (params ×ˢ univ)
  isOpen_domain : IsOpen domain
  contMDiffOn_inv : ContMDiffOn (𝓘(ℝ, Fin (l + 1) → ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) (𝓡 2) ∞
    inv domain
  class_eq : ∀ p ∈ params, σ (simplexPoint p) = factor p • framing.classMap (base p)
  fibre : ∀ p ∈ params, ∃ f : X ≃ₜ (family.curve (base p)).carrier,
    IsFibreMap o' κ μ lam (fun x => g x (simplexPoint p))
        ((framing.scale (factor p)).framedCurve (base p)) f ∧
      ∀ x, family.incl (base p) (f x) = map (p, x) ∧ (p, map (p, x)) ∈ domain ∧
        inv (p, map (p, x)) = x

/-- A lift: a family of normalised metrics covered by patches. -/
def IsLift (g₀ : MetricField X) [T2Space X] [CompactSpace X]
    (σ : ExtSimplex l → FramedModuli G n) (g : X → ExtSimplex l → PlaneForm) : Prop :=
  (metricClass g₀).good l g ∧
    ∀ p, ∃ P : LiftPatch o' κ μ lam σ g, p ∈ P.params

end StableMappingClass.Recon
