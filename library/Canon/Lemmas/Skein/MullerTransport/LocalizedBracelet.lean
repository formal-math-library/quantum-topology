/-
Quantum bracelets of the localized skein algebra under isomorphisms of marked surfaces.
-/
import Canon.Lemmas.Skein.MullerTransport.BraceletClass
import Canon.Skein.Muller.LocalizedBracelet

/-!
# Localized bracelets under isomorphisms of marked surfaces

An isomorphism of marked surfaces, which keeps the clockwise order of germs and carries the
boundary edges and the edge classes of one triangulation to those of another, carries the quantum
bracelets of the localized skein algebra to the quantum bracelets.

## Main results

* `Skein.MullerSkein.isLocalizedBracelet_image_iff`: the equivalence.
-/

open Set
open scoped Manifold ContDiff LaurentPolynomial

namespace Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
  {F F' E : Type*} {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {U : TopologicalSpace.Opens S} {U' : TopologicalSpace.Opens S'}

/-- The quantum bracelets of the localized skein algebra correspond along an isomorphism of marked
surfaces for triangulations with the same boundary edges and corresponding edge classes. -/
theorem isLocalizedBracelet_image_iff (Φ : S ≃ₜ S')
    (hj : IsMarkedInclusion o o' (U : Set S)ᶜ (U' : Set S')ᶜ Φ)
    (hinv : IsMarkedInclusion o' o (U' : Set S')ᶜ (U : Set S)ᶜ Φ.symm)
    (hclock : ∀ (p : S) (c c' : ℝ → S),
      IsQuantumBracelet.IsClockwiseAt o' (Φ p) (Φ ∘ c) (Φ ∘ c') ↔
        IsQuantumBracelet.IsClockwiseAt o p c c')
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) (hb' : (U' : Set S')ᶜ ⊆ (𝓡∂ 2).boundary S')
    (v : ℤ[T;T⁻¹]ˣ) {Δ : Surface.IdealTriangulation U F E}
    {Δ' : Surface.IdealTriangulation U' F' E}
    (hedge : ∀ e, Δ'.IsBoundaryEdge e ↔ Δ.IsBoundaryEdge e)
    (hclass : ∀ e x, IsEdgeClass o' v Δ' e (map hj ℤ[T;T⁻¹] (v ^ 2) x) ↔ IsEdgeClass o v Δ e x)
    {φ : MullerSkein o' ((U' : Set S')ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K}
    {L : Subalgebra ℤ[T;T⁻¹] K}
    (hL : IsLocalizedAlgebra o' v Δ' φ L ↔
      IsLocalizedAlgebra o v Δ (φ.comp (map hj ℤ[T;T⁻¹] (v ^ 2))) L) (y : K) :
    IsLocalizedBracelet o' v Δ' φ L y ↔
      IsLocalizedBracelet o v Δ (φ.comp (map hj ℤ[T;T⁻¹] (v ^ 2))) L y := by
  refine and_congr_right fun _ => and_congr hL (and_congr_right fun _ => ?_)
  have hback := map_leftInverse (R := ℤ[T;T⁻¹]) hinv hj Φ.apply_symm_apply (v ^ 2)
  constructor
  · rintro ⟨μ', b', n, x', m, hb₁, hw, hx, hm, hy⟩
    refine ⟨Finsupp.equivMapDomain (Equiv.Set.congr Φ.symm.toEquiv) μ',
      map hinv ℤ[T;T⁻¹] (v ^ 2) b', n, fun e => map hinv ℤ[T;T⁻¹] (v ^ 2) (x' e), m,
      ?_, fun e he => hw e fun h => he ((hedge e).1 h), fun e he => ?_, ?_, ?_⟩
    · refine (hb₁.image Φ.symm hinv hj (fun p c c' => ?_) (by simp) hb)
      rw [← hclock, Φ.apply_symm_apply]
      simp [Function.comp_def]
    · rw [← hclass, hback]
      exact hx e ((hedge e).2 he)
    · simpa only [AlgHom.comp_apply, hback] using hm
    · simpa only [AlgHom.comp_apply, hback] using hy
  · rintro ⟨μ, b, n, x, m, hb₁, hw, hx, hm, hy⟩
    exact ⟨_, map hj ℤ[T;T⁻¹] (v ^ 2) b, n, fun e => map hj ℤ[T;T⁻¹] (v ^ 2) (x e), m,
      hb₁.image Φ hj hinv hclock (by simp) hb', fun e he => hw e fun h => he ((hedge e).2 h),
      fun e he => (hclass e (x e)).2 (hx e ((hedge e).1 he)), hm, hy⟩

end Skein.MullerSkein
