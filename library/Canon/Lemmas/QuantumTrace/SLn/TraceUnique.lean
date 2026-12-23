/-
Quantum traces that agree on disjoint triangles agree.
-/
import Canon.Lemmas.Skein.SplittingChain
import Canon.Lemmas.Surface.Cut.EdgeGluing
import Canon.Lemmas.Surface.FlatComparison.PuncturedBordered
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.QuantumTrace.SLn.Trace

/-!
# A quantum trace is determined by its values on disjoint triangles

The cutting maps of the Fock–Goncharov tori are injective, so by compatibility with cutting two
quantum traces that agree on all disjoint unions of triangles agree on every surface.

## Main results

* `Skein.FockGoncharovTorus.injective_cutting`: the cutting maps are injective.
* `Skein.IsSLnQuantumTrace.eq_of_eq_triangles`: agreement on triangles gives agreement.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

noncomputable section

namespace Skein

namespace FockGoncharovTorus

variable {R : Type*} [CommRing R] {w : Rˣ} {S S₀ : Type*} [TopologicalSpace S]
  [TopologicalSpace S₀] {F E E₀ : Type*} [Fintype F] {lam : IdealTriangulation S F E}
  {lam₀ : IdealTriangulation S₀ F E₀} {pr : S₀ → S}

/-- **The cutting maps of the tori are injective**: every vertex has a copy. -/
theorem injective_cutting (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) (n : ℕ) :
    Function.Injective (cutting (R := R) w h n) := by
  let φ : (lam.smallVertices n → ℤ) → lam₀.smallVertices n → ℤ :=
    fun k v => k (projectVertex h v)
  have hφ : Function.Injective φ := fun k k' e => funext fun u => by
    obtain ⟨⟨f, b⟩, hb⟩ := u.2
    obtain rfl : u = projectVertex h (lam₀.smallVertex f b) :=
      Subtype.ext (hb.symm.trans (h f _).symm)
    exact congrFun e _
  have key : ((QuantumTorus.basis w (lam₀.nForm n)).repr : _ →ₗ[R] _).comp
      (cutting w h n).toLinearMap = (Finsupp.lmapDomain R R φ).comp
        ((QuantumTorus.basis w (lam.nForm n)).repr : _ →ₗ[R] _) :=
    QuantumTorus.linearMap_ext fun a => by
      simp [cutting, QuantumTorus.lift_e, QuantumTorus.repr_e, φ]
  intro x y hxy
  refine (QuantumTorus.basis w (lam.nForm n)).repr.injective (Finsupp.mapDomain_injective hφ ?_)
  have hx := LinearMap.congr_fun key x
  have hy := LinearMap.congr_fun key y
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Finsupp.lmapDomain_apply] at hx hy
  exact hx.symm.trans ((congrArg _ hxy).trans hy)

end FockGoncharovTorus

/-- **A quantum trace is determined by disjoint triangles.**  Two quantum traces that agree on
every disjoint union of triangles agree, if splitting homomorphisms exist. -/
theorem IsSLnQuantumTrace.eq_of_eq_triangles {R : Type*} [CommRing R] {n : ℕ} {w : Rˣ}
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), IsPuncturedBordered o → IsEdgeGluing o₀ o a b pr →
      ∃ θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₀ R (w ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
    (hTr : IsSLnQuantumTrace n w Tr) (hTr' : IsSLnQuantumTrace n w Tr')
    (htri : ∀ (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
      [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) D)
      (F : Type v) (E : Type t) [Fintype F] (τ : Surface.IdealTriangulation D F E)
      (hτ : τ.IsSmooth (𝓡∂ 2) o),
      Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) →
        Tr D o F E τ hτ = Tr' D o F E τ hτ)
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
    [Fintype F] (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    Tr S o F E lam h = Tr' S o F E lam h := by
  revert h
  intro h
  induction S, o, E, lam, h using
    Surface.IdealTriangulation.induction_selfGluing_faceMap_eq_id with
  | base S o E lam h hsep => exact htri S o F E lam h hsep
  | step S₁ S o₁ o E₁ E lam₁ lam h₁ h G hG hG' hid ih =>
    have := lam₁.t2Space
    have hne : Nonempty F := by
      obtain ⟨f, -, -⟩ := lam₁.side_surjective G.edge₁
      exact ⟨f⟩
    have hmap : ∀ f x, G.map (lam₁.faceMap f x) = lam.faceMap f x := fun f x => by
      rw [G.map_faceMap, hid]
      rfl
    obtain ⟨θ, hθ⟩ := hsplit S S₁ o o₁ _ _ G.map h.isPuncturedBordered
      (G.isEdgeGluing hG hG' h₁.isPuncturedBordered)
    refine AlgHom.ext fun x => FockGoncharovTorus.injective_cutting hmap n ?_
    have e := AlgHom.congr_fun (hTr.1 S S₁ o o₁ F E E₁ lam lam₁ h h₁ _ _ G.map hmap θ hθ) x
    have e' := AlgHom.congr_fun (hTr'.1 S S₁ o o₁ F E E₁ lam lam₁ h h₁ _ _ G.map hmap θ hθ) x
    simp only [AlgHom.comp_apply] at e e'
    rw [← e, ← e', ih]

end Skein
