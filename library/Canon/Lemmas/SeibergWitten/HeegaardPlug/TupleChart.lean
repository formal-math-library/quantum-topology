/-
Linear forms on the motions of the tuples of a disc in different charts of the surface.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.MotionChange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TupleForm

/-!
# Forms on the motions of tuples in charts

A form on the motions of a tuple of a disc gives vectors along the surface of the disc. For each
point of the tuple this can be checked in one chart of the Heegaard surface.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.IsPointForm`: the form on the motions of one point.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.isTupleForm_iff`
* `SeibergWitten.HeegaardPlug.PlugField.IsPointForm.congr_chart`: it does not depend on the chart.
-/

open Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Manifold Metric
open FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- The form `l` on the motions of the tuple over `ζ` gives the vector `f p h` at one point `p` of
the surface of the disc `u`, for the only point of the tuple in a disc of the chart `φ`. Here `h` is
the tangent vector of the surface at `p` over the real direction of the strip. -/
def PlugField.IsPointForm (F : PlugField o ι a b c thin T L) (ε μ : ℝ)
    (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (σ : ℝ → M → ℍ[ℝ])
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (φ : OpenPartialHomeomorph S ℂ)
    (c' : ℂ) (r : ℝ) (ζ : ℂ) (l : (Fin g → ℂ) →L[ℝ] ℝ) (f : ℝ × M → ℍ[ℝ] → ℍ[ℝ]) : Prop :=
  let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
  let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
  let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
  ∀ (b : ℂ) (h w : ℍ[ℝ]),
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h →
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), b) = tangentVector e (p ζ) w →
      ⟪f (p ζ) h, derivMap e σ (p ζ) w⟫ = l (pointMotion Ψ u φ c' r (ζ.re, ζ.im) b)

variable {F : PlugField o ι a b c thin T L} {ε μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {σ : ℝ → M → ℍ[ℝ]} {ζ : ℂ} {l : (Fin g → ℂ) →L[ℝ] ℝ} {f : ℝ × M → ℍ[ℝ] → ℍ[ℝ]}

omit [RiemannSurface S] [Nonempty S] in
/-- A form on the motions of a tuple is a form on the motions of each point. -/
theorem PlugField.isTupleForm_iff : F.IsTupleForm ε μ e σ Ψ u ζ l f ↔
    ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
      φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))) ≠ c.symm 0 →
      F.IsPointForm ε μ e σ Ψ u φ c' r ζ l f :=
  Iff.rfl

/-- **The form on the motions of one point** does not depend on the chart of the surface. -/
theorem PlugField.IsPointForm.congr_chart {φ φ' : OpenPartialHomeomorph S ℂ} {c₁ c₂ : ℂ}
    {r₁ r₂ : ℝ} (H : F.IsPointForm ε μ e σ Ψ u φ' c₂ r₂ ζ l f) (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x) {Tα Tβ : Set (SymmetricProductSpace S g)}
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u) (hμ : 0 < μ)
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c₁ r₁ ⊆ φ.target)
    (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc' : closedBall c₂ r₂ ⊆ φ'.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c₁ r₁ g)
    (hq' : stripForm u (ζ.re, ζ.im) ∈ onePoint φ' c₂ r₂ g)
    (hs : φ.symm (c₁ + coordinate φ c₁ r₁ (stripForm u (ζ.re, ζ.im))) =
      φ'.symm (c₂ + coordinate φ' c₂ r₂ (stripForm u (ζ.re, ζ.im))))
    (h0 : φ.symm (c₁ + coordinate φ c₁ r₁ (stripForm u (ζ.re, ζ.im))) ≠ c.symm 0) :
    F.IsPointForm ε μ e σ Ψ u φ c₁ r₁ ζ l f := by
  unfold PlugField.IsPointForm
  intro s G p b h₁ w hh hw
  let s' (ζ : ℂ) : ℂ := c₂ + coordinate φ' c₂ r₂ (stripForm u (ζ.re, ζ.im))
  let G' (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ'.symm y.2))
  have hz : (ζ.re, ζ.im) ∈ openStrip := by
    have := hε.2
    refine ⟨?_, mem_univ _⟩
    constructor <;> nlinarith [hζ.1, hζ.2]
  -- the tangent vectors of the surface
  have h1 : ContinuousAt (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) ζ :=
    ((StripDisc.continuousOn_stripForm u).continuousAt (mem_of_superset
      (isOpen_openStrip.mem_nhds hz) openStrip_subset_strip)).comp
        (f := fun ζ : ℂ => (ζ.re, ζ.im)) (by fun_prop)
  have h2 : p =ᶠ[𝓝 ζ] fun ζ => G' (ζ, s' ζ) := by
    filter_upwards [h1.eventually (eventually_symm_coordinate_eq hφ hc hc' hq hq' hs)] with ζ' h3
    exact congrArg (fun s => F.pageMap (narrowPoint ε μ (ζ', s))) h3
  have h3 (w : ℍ[ℝ]) : (tangentVector e (p ζ) w : ℝ × EuclideanSpace ℝ (Fin 3)) =
      tangentVector e (G' (ζ, s' ζ)) w :=
    congrArg (fun p => (tangentVector e p w : ℝ × EuclideanSpace ℝ (Fin 3))) h2.self_of_nhds
  have h4 := (DFunLike.congr_fun h2.mfderiv_eq (1 : ℂ)).symm.trans (hh.trans (h3 h₁))
  -- the motions of the point
  obtain ⟨t, k1, k2, k3, k4⟩ := exists_points_eq_cons_coordinate hq rfl
  obtain ⟨t', k1', k2', k3', k4'⟩ := exists_points_eq_cons_coordinate hq' hs
  have h5 : s ζ = φ (φ.symm (s ζ)) :=
    (congrArg (c₁ + ·) (coordinate_eq k1 k2 k3 k4)).trans (add_sub_cancel _ _)
  have h6 : s' ζ = φ' (φ.symm (s ζ)) :=
    (congrArg (c₂ + ·) (coordinate_eq k1' k2' k3' k4')).trans (add_sub_cancel _ _)
  let T (y : ℂ × ℂ) : ℂ × ℂ := (y.1, φ' (φ.symm y.2))
  have h7 : DifferentiableAt ℂ (φ' ∘ φ.symm) (s ζ) := by
    rw [h5]
    refine (ContMDiffAt.comp (I' := 𝓘(ℂ)) _ ((contMDiffOn_of_mem_maximalAtlas hφ').contMDiffAt
      (φ'.open_source.mem_nhds ?_)) ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source k2)))).contDiffAt.differentiableAt (by simp)
    rwa [← h5]
  have h8 : HasFDerivAt T ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((deriv (φ' ∘ φ.symm) (s ζ) • (1 : ℂ →L[ℝ] ℂ)).comp (.snd ℝ ℂ ℂ))) (ζ, s ζ) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (ζ, s ζ) (g := φ' ∘ φ.symm)
      h7.hasDerivAt.complexToReal_fderiv hasFDerivAt_snd)
  have h9 : T (ζ, s ζ) = (ζ, s' ζ) := Prod.ext rfl h6.symm
  have h10 := (mdifferentiableAt_page F hε hF hζ hφ' (h6 ▸ φ'.map_source k2')
    (by rwa [← hs] : φ'.symm (s' ζ) ≠ c.symm 0)).1
  have h11 : G =ᶠ[𝓝 (ζ, s ζ)] G' ∘ T := by
    have h12 : ContinuousAt (fun y : ℂ × ℂ => φ.symm y.2) (ζ, s ζ) :=
      ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm (h5 ▸ φ.map_source k2)) continuousAt_snd
    filter_upwards [h12.eventually (φ'.open_source.mem_nhds k2')] with y hy
    simp only [G, G', T, Function.comp_apply, φ'.left_inv hy]
  have h12 : (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), b) :
      ℝ × EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G' (ζ, s' ζ)
        ((0 : ℂ), deriv (φ' ∘ φ.symm) (s ζ) * b) := by
    rw [← h9] at h10 ⊢
    exact DFunLike.congr_fun ((h10.hasMFDerivAt.comp _
      h8.hasMFDerivAt).congr_of_eventuallyEq h11).mfderiv ((0 : ℂ), b)
  rw [pointMotion_eq h hξ hφ hφ' hc' (openStrip_subset_strip hz) hq hq' hs b, h2.self_of_nhds]
  exact H _ h₁ w h4 (h12.symm.trans (hw.trans (h3 w)))

end SeibergWitten.HeegaardPlug
