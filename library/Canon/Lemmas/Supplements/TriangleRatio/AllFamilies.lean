/-
The ratio of two orientations over all families of structures.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FramedTriple
import Canon.Lemmas.Supplements.TriangleRatio.FamilyPath
import Canon.Lemmas.Supplements.TriangleRatio.OneFamily

/-!
# Two orientations of triangles differ by one sign on each class

For a triple of a diagram and given paths of structures at the vertices, two orientations of the
determinant lines over one class of triangles have one ratio at all operators of all families with
these paths.  So two coherent systems of orientations for triangles give the triangles of one class
the same signs, or opposite ones.

## Main results

* `Supplements.TriangleRatio.exists_isRatioAt_forall`: the ratio of two orientations.
* `Supplements.TriangleRatio.exists_triangleSign_eq_mul`: the signs of the triangles.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (IsOverTriangle TriangleOrientation triangleFamilies)

noncomputable section

namespace Supplements.TriangleRatio

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The families over the triangle of a triple with given paths at the vertices. -/
abbrev families (i j l : Fin n)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :=
  triangleFamilies (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac

/-- They are tamed. -/
theorem isTamedTriangleFamily_of_mem
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : K ∈ families Δ i j l Jab Jbc Jac) : FarFloer.Signs.IsTamedTriangleFamily
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K :=
  FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (fun c => (D.curve_isSmoothEmbedding i c).contMDiff.comp contMDiff_circleExp)
    (fun c => (D.curve_isSmoothEmbedding j c).contMDiff.comp contMDiff_circleExp)
    (fun c => (D.curve_isSmoothEmbedding l c).contMDiff.comp contMDiff_circleExp) hK.choose_spec

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
include hij hjl hil hab hbc hac

/-- **Two orientations of the determinant lines over one class of triangles have one ratio.** -/
theorem exists_isRatioAt_forall {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {sgn sgn' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
      StripRep D.d (SymmetricProductSpace D.Surface D.d) → StripBorder D.d → ℤ}
    (ho : IsClassOrientation (families Δ i j l Jab Jbc Jac) ψ sgn)
    (ho' : IsClassOrientation (families Δ i j l Jab Jbc Jac) ψ sgn') :
    ∃ ε : ℤˣ, ∀ K ∈ families Δ i j l Jab Jbc Jac, ∀ r, IsOverTriangle r K ψ →
      IsRatioAt sgn sgn' K r ε := by
  have hsm : ∀ m c, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve m c (Circle.exp θ) :=
    fun m c => (D.curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  obtain ⟨F, hF⟩ := FarFloer.Signs.exists_framedTriple (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) (hsm i) (hsm j) (hsm l)
    (FarFloer.Signs.torus_inter_inter_eq_empty D.d_pos (D.no_triple_point i j l hij hjl hil))
  have h𝒦 : ∀ K ∈ families Δ i j l Jab Jbc Jac, _ := fun K => isTamedTriangleFamily_of_mem Δ
  by_cases h : ∃ K ∈ families Δ i j l Jab Jbc Jac, ∃ r, IsOverTriangle r K ψ
  · obtain ⟨K₀, hK₀, r₀, hr₀⟩ := h
    obtain ⟨b, hb⟩ := exists_framing hF h𝒦 hK₀ hr₀
    obtain ⟨ε, hε⟩ := exists_isRatioAt ho ho' hK₀ hr₀ hb
    refine ⟨ε, fun K hK r hr => ?_⟩
    obtain ⟨H, rfl, rfl, hH, hHr, hc⟩ := exists_family_path Δ hK.choose_spec hK₀.choose_spec hr
    exact (isRatioAt_iff_of_family ho ho' hF h𝒦 (fun τ _ => hHr τ) hH.continuousOn hc).2
      (IsRatioAt.of_isOverTriangle Δ hij hjl hil hab hbc hac ho ho' hF h𝒦 hK₀ hK₀.choose_spec hε
        hr₀ (hHr 1).2)
  · exact ⟨1, fun K hK r hr => absurd ⟨K, hK, r, hr⟩ h⟩

/-- **The signs of the triangles of one class** in two systems of orientations, for any systems of
the three pairs, differ by one unit. -/
theorem exists_triangleSign_eq_mul {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l}
    {𝒥ab 𝒥bc 𝒥ac 𝒥ab' 𝒥bc' 𝒥ac' :
      Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {oab' : CoherentOrientation 𝒥ab' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc' : CoherentOrientation 𝒥bc' (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac' : CoherentOrientation 𝒥ac' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {G G' : Set (D.Generator i j)}
    (o : TriangleOrientation oab obc oac Jab Jbc Jac (families Δ i j l Jab Jbc Jac) G)
    (o' : TriangleOrientation oab' obc' oac' Jab Jbc Jac (families Δ i j l Jab Jbc Jac) G')
    (k : D.TriClass x y v) : ∃ ε : ℤˣ, ∀ K ∈ families Δ i j l Jab Jbc Jac, ∀ u,
      o'.triangleSign K k u = ε * o.triangleSign K k u := by
  obtain ⟨ε, h⟩ := exists_isRatioAt_forall Δ hij hjl hil hab hbc hac (isClassOrientation_sign o k)
    (isClassOrientation_sign o' k)
  refine ⟨ε, fun K hK u => ?_⟩
  by_cases hs : ∃ c, o.HasTriangleSign K k u c
  · obtain ⟨_, hs⟩ := hs
    obtain ⟨-, hu, r, b, hr, hm, hl, h0, h0', hb, rfl⟩ := id hs
    rw [o.triangleSign_eq hs,
      o'.triangleSign_eq ⟨hK, hu, r, b, hr, hm, hl, h0, h0', hb, h K hK r hr b hb⟩]
  · rw [o.triangleSign_eq_zero (not_exists.1 hs), mul_zero, o'.triangleSign_eq_zero]
    rintro _ ⟨-, hu, r, b, hr, hm, hl, h0, h0', hb, -⟩
    exact hs ⟨_, hK, hu, r, b, hr, hm, hl, h0, h0', hb, rfl⟩

end Supplements.TriangleRatio

end
