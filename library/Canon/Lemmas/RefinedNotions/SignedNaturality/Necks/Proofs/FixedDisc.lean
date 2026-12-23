/-
The sign of one disc for a family of paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.LocalSigns

/-!
# The sign of one disc for a family of paths

A disc of index one that is regular for all paths of a continuous family of paths of the data has
the same sign for all of them.

## Main results

* `RefinedNotions.SignedNaturality.diskSign_eq_of_isRegularDisc`: the sign.
-/

open Set Metric Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Continuation
  FloerAnalysis.TR
open FarFloer.Signs (isStraightJoining_const)
open FloerAnalysis.Degeneration (Cls)
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **The sign of a disc** of index one is the same for all paths of a continuous family of paths of
the data for which it is regular. -/
theorem diskSign_eq_of_isRegularDisc {D : PointedDiagram} (A : AnalyticData D) {x y : D.Generator}
    {φ : Cls D.lower D.upper x y} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [PreconnectedSpace P]
    {J : P → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : Continuous J) (hpath : ∀ τ, A.IsPath (J τ))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ τ, u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J τ) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) [Fact ((1 : ℝ≥0∞) ≤ 4)]
    (hreg : ∀ τ, IsRegularDisc 4 (J τ) (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 u)
    (o : CoherentOrientation {K | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) K}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) (τ τ' : P) :
    o.diskSign (x := x) (y := y) (J τ) φ {w | IsTranslate u w} =
      o.diskSign (x := x) (y := y) (J τ') φ {w | IsTranslate u w} := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun τ => o.diskSign (x := x) (y := y) (J τ) φ {w | IsTranslate u w})
    ((IsLocallyConstant.iff_eventually_eq _).2 fun τ₀ => ?_) τ τ'
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  have hsmooth := fun (τ : P) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J τ) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ) =>
    hasSmoothDiscs A x y ⟨J τ, hpath τ⟩ w
      (mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J τ, hpath τ⟩).1 hw).1
  have hd := (mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J τ₀, hpath τ₀⟩)).1 (hu τ₀)
  obtain ⟨hsm, hends⟩ := hsmooth τ₀ u (hu τ₀)
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hD₀, ξ₁, hξ₁, -⟩ := id (hreg τ₀)
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, r, hr, hsmall⟩ :=
    GLUB.exists_small_chart hD₀ hd.1.1 hsm hends hξ₁
  obtain ⟨hsurj, -, hdim⟩ := GLUA.finrank_ker_linearisation_of_isRegularDisc (J := ⟨J τ₀, hpath τ₀⟩)
    Orientation.two_lt_four Orientation.four_ne_top
    (hasDiscIndex_of_smooth Orientation.two_lt_four Orientation.four_ne_top (hasSmoothDiscs A))
    (n := 1) hμ (hu τ₀) (hreg τ₀) hc hξ
  have he : fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J τ₀) ξ = linearisation Φ (J τ₀) ξ :=
    (GLUA.hasFDerivAt_stripMap_slice Orientation.two_lt_four Orientation.four_ne_top
      (isStripCoeff_const hc (EuclideanSpace ℝ (Fin 0)) (⟨J τ₀, hpath τ₀⟩ : A.PathsOf))
      ⟨mem_univ _, hξ.1⟩).fderiv
  have hne : ∃ z, u z ≠ x.1 := by
    by_contra! hx
    obtain ⟨z, z', hz⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses x.2 hμ one_ne_zero (hu τ₀).2.choose (hu τ₀).2.choose_spec.1
    exact hz ((hx z).trans (hx z').symm)
  exact (FarFloer.Signs.eventually_diskSign_eq o hF hJ
    (fun τ => isStraightJoining_const A.toNearlySymmetricData (hpath τ) 0) hsmooth hc (hu τ₀) hne hξ
    hr hsmall (he ▸ hsurj) (he ▸ hdim) (v := fun _ => u) tendsto_const_nhds
    (Eventually.of_forall hu)).mono fun τ hτ => hτ _ ⟨u, hu τ₀, rfl⟩ (IsTranslate.refl u) _
      ⟨u, hu τ, rfl⟩ (IsTranslate.refl u)

end RefinedNotions.SignedNaturality
