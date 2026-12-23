/-
The filled manifold of a crushing step.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Covering
import Canon.Lemmas.NormalSurfaces.Crushing.OuterBands
import Canon.Lemmas.NormalSurfaces.Crushing.StepData
import Canon.NormalSurfaces.Crushing.Proofs.OuterFilling
import Canon.NormalSurfaces.Crushing.Proofs.OuterSpace

/-!
# The filled manifold of a crushing step

A gluing of a closed manifold passes the checks before a step.  Surgery along a crushing sphere
and along the spheres through the bands round the circles of sides gives a closed manifold which
is filled in from the outer set without the open bands.  It has potentials of orders two and three,
and it is a union of spheres exactly when the manifold is one.

## Main results

* `NormalSurfaces.IsCrushingSphere.exists_stepFilling`.
-/

open Set Metric Topology Canon NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

/-- **The filled manifold of a step.** -/
theorem IsCrushingSphere.exists_stepFilling (h : IsCrushingSphere g x)
    (hM : TopManifold.IsClosedManifold 3 g.space) {μ : Fin n → ZMod 2} (hμ : IsSigning g μ)
    (hcheck : HasExactSmallCocycles g) {η ε : ℝ} (hε : 0 < ε)
    (hm : IsMargin (withLinks x) η (2 * ε)) {C₀ : Set g.space}
    (hC₀ : C₀ = outerSet g x η \ openBands hμ x (squareTypes x) η ε) :
    ∃ (κ : Type) (_ : Finite κ) (V : Type) (_ : TopologicalSpace V) (_ : T2Space V),
      CompactSpace V ∧ TopManifold.IsClosedManifold 3 V ∧
      (IsSphereUnion g.space ↔ IsSphereUnion V) ∧
      HasPotentials (Multiplicative (ZMod 2)) V ∧ HasPotentials (Multiplicative (ZMod 3)) V ∧
      ∃ (F : Filling V (SideCircle (squareTypes x) hμ × Bool) κ) (j : g.space → V),
        (∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k)) ∧
        ContinuousOn j C₀ ∧ InjOn j C₀ ∧ F.core = j '' C₀ ∧
        F.horizontal = j '' (C₀ ∩ outerBoundary g x η) ∧
        (∀ l b, F.strip (l, b) = j '' (l.band (withLinks x) η ε ''
          (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {(faceLevel b : ℝ)}))) ∧
        ∀ l b e, F.circle (l, b) e = j '' (l.band (withLinks x) η ε ''
          (sphere 0 1 ×ˢ {(faceLevel e : ℝ)} ×ˢ {(faceLevel b : ℝ)})) := by
  have hx := h.isFlatCoordinates
  have hc := isSquareChoice_squareTypes x
  obtain ⟨h2, h3⟩ := hcheck.hasPotentials
  obtain ⟨W, _, _, hWc, hWT, hW2, hWl, J, hJ, cap, s, hcap, hdisj, hsub, hout, hsph⟩ :=
    h.exists_outerSpace hM hm.eta_pos hm.eta_lt
  have := g.t2Space_space
  have := g.compactSpace_space
  have := hM.2.2.1
  let := hM.chartedSpace
  have : LocallyConnectedSpace g.space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) g.space
  obtain ⟨κ, hκ, V, _, hVT, hVc, hVM, hto, hfrom, hpot, hF⟩ :=
    exists_bandFilling (X₀ := outerSet g x η) (B₀ := outerBoundary g x η)
      (s.continuousOn_map.mono hsub) (s.injOn_map.mono hsub) hcap hdisj hout
      (fun z hz => mem_iUnion.trans (hsph z hz))
      (band := fun l : SideCircle (squareTypes x) hμ => l.band (withLinks x) η ε)
      (fun l => l.continuousOn_band hx.addLinks hc hm hε)
      (fun l p hp => hx.band_mem_outerSet hc hm l hp hε)
      (fun l l' p hp p' hp' he => l.band_inj hx.addLinks hc hm hε hp hp' he)
      (fun l p hp => hx.band_mem_outerBoundary_iff hc hm l hp hε) hC₀
  have h2W : HasPotentials (Multiplicative (ZMod 2)) W := s.hasPotentials h2
  refine ⟨κ, hκ, V, inferInstance, hVT, hVc, hVM,
    ⟨fun hg => hto (s.isSphereUnion_iff.1 hg).1, fun hV => s.isSphereUnion_iff.2
      ⟨hfrom h2W hV, fun i => h2.isSeparatingBicollar (s.isOpenEmbedding_c i)⟩⟩,
    hpot 2 h2W, hpot 3 (s.hasPotentials h3), hF⟩

end NormalSurfaces
