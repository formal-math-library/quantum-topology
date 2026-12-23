/-
Taut sutured manifolds and surfaces in the relative class of `R(γ)`.
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.OfHasChiMinus
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.Proofs.ChiMinus
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Sutured.Taut.ClassOfR
import Canon.Lemmas.Sutured.Taut.MoveOff
import Canon.Lemmas.Sutured.Taut.Surfaces

/-!
# Taut sutured manifolds

A sutured manifold `(M, γ)` is taut when `M` is irreducible and `R(γ)` is incompressible and
minimises `χ₋` among the properly embedded surfaces with the class of `R(γ)` in `H₂(M, γ; ℤ)`.  The
library's definition compares `R(γ)` with fibres of maps to the circle instead; here the two are
shown to agree.

## Main results

* `Sutured.SuturedManifold.IsClassOfR.isTaut_iff`, for a given class `[R(γ)]`.
* `Sutured.SuturedManifold.isTaut_iff_isLeast_negEulerCharacteristic`
-/

open AlgebraicTopology ComparisonTheorems.ThurstonNorm Set TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Let `r` be the class of `R(γ)` in `H₂(M, γ; ℤ)`.  The sutured manifold `(M, γ)` is taut exactly
when `M` is irreducible, `R(γ)` is incompressible, and `χ₋(R(γ))` is the least of the numbers
`χ₋(S)` of the properly embedded surfaces `S` with `[S, ∂S] = r`. -/
theorem IsClassOfR.isTaut_iff
    {r : relativeHomology ℤ (univ : Set M) (γ.annuli ∪ γ.tori) (subset_univ _) 2}
    (hr : γ.IsClassOfR r) :
    γ.IsTaut ↔ Manifold3.IsIrreducible M ∧
      ((∀ x ∈ γ.surfaceR, ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
          Manifold3.IsLoopIncompressible γ.surfaceR) ∧
      IsLeast {n | ∃ S : Set M, IsProperSubmanifold 3 2 S ∧ negEulerCharacteristic ↥S = n ∧
        IsClassOfSurface S r} (negEulerCharacteristic ↥γ.surfaceR) := by
  have hM : IsTopologicalManifold 3 M := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have hR := hr.isClassOfSurface
  have hcomplexity : ∀ {S : Set M}, IsClosed S → IsTopologicalManifold 2 ↥S →
      IsClassOfSurface S r → Surface.HasChiMinus S (negEulerCharacteristic ↥S) :=
    fun hS hS₂ ⟨_, ν, _⟩ =>
      have := isCompact_iff_compactSpace.1 hS.isCompact
      hasChiMinus_negEulerCharacteristic hS₂ ν
  have hχ : ∀ {S T : Set M}, S ≃ₜ T → ∀ {c}, Surface.HasChiMinus S c →
      negEulerCharacteristic ↥T = c := fun e _ hc =>
    (of_hasChiMinus (hc.of_homeomorph e)).2.2.2.symm
  refine and_congr_right fun _ => ?_
  rw [← and_assoc]
  refine and_congr_right fun _ => ⟨fun ⟨c, hc, hmin⟩ => ?_, fun ⟨_, hmin⟩ => ?_⟩
  · obtain rfl : negEulerCharacteristic ↥γ.surfaceR = c := hχ (Homeomorph.refl _) hc
    refine ⟨?_, ?_⟩
    · -- the copy of `R(γ)` pushed into `M`
      obtain ⟨T, e, H, hT, H0, H1, hH⟩ := γ.exists_pushed_surfaceR
      refine ⟨T, hT, hχ e hc, hR.of_homotopy ?_ e H H0 H1 fun x hx t => .inl (hH x hx t)⟩
      exact isClosed_boundary_of_forall_exists_chart
        γ.isTopologicalManifold_surfaceR.exists_halfSpace_chart
    · rintro _ ⟨S, hS, rfl, hSr⟩
      have hSχ := hcomplexity hS.2.1 (hS.isTopologicalManifold hM) hSr
      obtain ⟨T, hT, hTr, hTR, ⟨e⟩⟩ := exists_disjoint_surfaceR hS hSr
      have hTχ := hSχ.of_homeomorph e
      exact hmin T _ ((hr.isHomologousToR_iff hTχ).2 ⟨hT, hTR, hTr⟩) hTχ
  · refine ⟨_, hcomplexity γ.isClosed_surfaceR γ.isTopologicalManifold_surfaceR hR,
      fun S c hS hSχ => hmin ?_⟩
    obtain ⟨hSp, -, hSr⟩ := (hr.isHomologousToR_iff hSχ).1 hS
    exact ⟨S, hSp, hχ (Homeomorph.refl _) hSχ, hSr⟩

variable (γ) in
/-- **Taut sutured manifolds.**  A sutured manifold `(M, γ)` is taut exactly when `M` is
irreducible, `R(γ)` is incompressible, and `χ₋(R(γ))` is the least of the numbers `χ₋(S)` of the
compact oriented surfaces `(S, ∂S)` properly embedded in `(M, γ)` with `[S, ∂S] = [R(γ)]` in
`H₂(M, γ; ℤ)`.

Here `γ` is the union of the annuli and tori, and `[S, ∂S]` is the image of the fundamental class
`ζ` of `S` for one of its orientations `ν`.  The boundary of a fundamental cycle `μ` of `M` is the
sum of a chain `z₁` of `R₊(γ)`, a chain `z₂` of `R₋(γ)` and a chain of `γ`, and `[R(γ)]` is the
class of `z₁ - z₂`: `R₊(γ)` has the orientation of the boundary of `M` and `R₋(γ)` the opposite
one.  Every sutured manifold has such chains (`exists_isFundamentalCycle`), and by
`IsClassOfR.isTaut_iff` the choice does not matter.

A sphere is incompressible when it bounds no ball.  In an irreducible manifold every sphere bounds
one, so no component of `R(γ)` is a sphere. -/
theorem isTaut_iff_isLeast_negEulerCharacteristic :
    γ.IsTaut ↔ Manifold3.IsIrreducible M ∧
      ((∀ x ∈ γ.surfaceR, ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
          Manifold3.IsLoopIncompressible γ.surfaceR) ∧
      ∃ μ : singularChain M 3, Manifold.IsFundamentalCycle o μ ∧
        ∃ z₁ ∈ singularChainsIn M γ.rPlus 2, ∃ z₂ ∈ singularChainsIn M γ.rMinus 2,
          singularChainBoundary M 3 μ - z₁ - z₂ ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 2 ∧
      IsLeast {n | ∃ S : Set M, IsProperSubmanifold 3 2 S ∧ negEulerCharacteristic ↥S = n ∧
        ∃ (hS : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (manifoldBoundary 2 ↥S)
            (γ.annuli ∪ γ.tori))
          (ν : ROrientation ℤ 2 ↥(manifoldBoundary 2 ↥S)ᶜ)
          (ζ : relativeHomology ℤ (univ : Set ↥S) (manifoldBoundary 2 ↥S) (subset_univ _) 2),
          IsRelativeFundamentalClass ν ζ ∧
            (relativeHomology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M))
              (subset_univ _) (subset_univ (γ.annuli ∪ γ.tori)) (mapsTo_univ _ _) hS 2).hom ζ =
                relChainClass (γ.annuli ∪ γ.tori) 2 (z₁ - z₂)}
        (negEulerCharacteristic ↥γ.surfaceR) := by
  constructor
  · intro h
    obtain ⟨μ, hμ, z₁, h₁, z₂, h₂, h₃⟩ := γ.exists_isFundamentalCycle
    have hr := (IsClassOfR.isTaut_iff ⟨μ, hμ, z₁, h₁, z₂, h₂, h₃, rfl⟩).1 h
    exact ⟨hr.1, hr.2.1, μ, hμ, z₁, h₁, z₂, h₂, h₃, hr.2.2⟩
  · rintro ⟨hM, hR, μ, hμ, z₁, h₁, z₂, h₂, h₃, h⟩
    exact (IsClassOfR.isTaut_iff ⟨μ, hμ, z₁, h₁, z₂, h₂, h₃, rfl⟩).2 ⟨hM, hR, h⟩

end Sutured.SuturedManifold
