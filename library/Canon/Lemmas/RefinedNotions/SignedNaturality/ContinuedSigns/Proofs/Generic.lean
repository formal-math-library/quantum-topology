/-
Generic families over the triangle with the signed triangles of a given one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Proofs.Generic
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.Proofs.LevelLimit

/-!
# Generic families with the signed triangles of a given one

Near a family over the triangle that is regular for triangles of index zero there are generic
families with the same paths at the vertices.  They have the same rigid triangles of each
multiplicity up to a bound, with the same signs.

## Main results

* `RefinedNotions.exists_generic_bijOn`: the bijections.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (IsTamedTriangleFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G : Set (D.Generator i j)}

/-- **Generic families with the signed triangles of a given one.**  On a diagram with one basepoint
let non-constant discs of the paths `J₀` have positive index on the sets `A`, `B`, `C` of
generators, let the triangles of the family `K₀` with corners in these sets and multiplicities at
most `M` have non-negative index and be regular when it is zero, and let `M` bound the classes of
index zero that are nowhere negative and have a multiplicity in `Λ` at `q`.  Then generic families
with the paths `J₀` near `K₀` have the rigid triangles of `K₀` in the classes with a multiplicity in
`Λ`, with the same signs. -/
theorem exists_generic_bijOn (o : TriangleOrientation oab obc oac Jab Jbc Jac
      {K | IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) K} G) [Subsingleton (Fin D.k)]
    (m₀ : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
    {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J₀ k))
    {R : ℝ} (hR : 1 ≤ R)
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀)
    {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
    (hA : HasPositiveIndexOn D (J₀ 0) A) (hB : HasPositiveIndexOn D (J₀ 1) B)
    (hC : HasPositiveIndexOn D (J₀ 2) C) {M : ℕ}
    (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, ∀ μ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K₀ (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u))
    {q : D.Surface} {Λ : Set ℤ}
    (hM : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ Λ, IsTriangleMultiplicity q ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    {Q : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hQ : HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) Q) :
    ∃ K, Q K ∧ ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ Λ, IsTriangleMultiplicity q ψ n) →
      ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ,
          o.triangleSign K ψ (e u) = o.triangleSign K₀ ψ u := by
  obtain ⟨K, hK, H⟩ := hQ.exists_isTriangleFamilyLimit hil hJ₀ hR hK₀
  have hσ : ∀ x, Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ x = Diffeomorph.refl 𝓘(ℂ) D.Surface ∞ x :=
    fun x => rfl
  obtain ⟨n, hn⟩ := (eventually_exists_bijOn o H
    (Δ.pairData i l hil).isTrivialisedFamily_refl hσ (empty_subset _) hij hjl hil hp hp' m₀ hA hB hC
    h0 hM).exists
  exact ⟨K n, hK n, hn⟩

end RefinedNotions
