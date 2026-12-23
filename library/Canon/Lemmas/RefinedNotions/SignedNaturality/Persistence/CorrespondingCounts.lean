/-
Signed numbers of triangles that correspond class by class.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SignRule

/-!
# Triangles that correspond class by class

Let the classes of triangles of three families of circles correspond to those of three others, and
let in each class of index zero that avoids the basepoint the triangles of one family of structures
correspond to those of another, with the same signs.  Then the signed numbers of the rigid triangles
that avoid the basepoint are equal.

## Main results

* `RefinedNotions.SignedNaturality.levelCount_triangle_eq`: the signed numbers.
* `RefinedNotions.SignedNaturality.levelCount_triangle_congr`: the same circles.
-/

open Set HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {a b c : Fin d → Circle → S} {a' b' c' : Fin d → Circle → S'}

/-- **The signed numbers of triangles that correspond class by class.** -/
theorem levelCount_triangle_eq (σ : SignRule S d) (σ' : SignRule S' d) {w : S} {w' : S'}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    {x : Gen a b} {y : Gen b c} {v : Gen a c} {x' : Gen a' b'} {y' : Gen b' c'} {v' : Gen a' c'}
    (E : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1 ≃
      TriangleClass (torus (range ∘ a')) (torus (range ∘ b')) (torus (range ∘ c')) x'.1 y'.1 v'.1)
    (hμ : ∀ ψ, (triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ).Nonempty ∨
      (triangleModuli 𝓘(ℝ, Fin d → ℂ) K' (E ψ)).Nonempty →
        (IsTriangleIndex (range ∘ a') (range ∘ b') (range ∘ c') (E ψ) 0 ↔
          IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0) ∧
        (IsTriangleMultiplicity w' (E ψ) 0 ↔ IsTriangleMultiplicity w ψ 0))
    (h : ∀ ψ (h₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0)
      (h₁ : IsTriangleIndex (range ∘ a') (range ∘ b') (range ∘ c') (E ψ) 0),
      IsTriangleMultiplicity w ψ 0 → ∃ f, BijOn f (triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
          (triangleModuli 𝓘(ℝ, Fin d → ℂ) K' (E ψ)) ∧
        ∀ u (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
          (hu' : f u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K' (E ψ)),
          σ'.triangle (x := x') (y := y') (v := v') ⟨⟨E ψ, h₁⟩, f u, hu'⟩ =
            σ.triangle (x := x) (y := y) (v := v) ⟨⟨ψ, h₀⟩, u, hu⟩) :
    levelCount (fun t : Weighted.Triangle a' b' c' K' x' y' v' => σ'.triangle t)
        (fun t => IsTriangleMultiplicity w' t.1.1) 0 =
      levelCount (fun t : Weighted.Triangle a b c K x y v => σ.triangle t)
        (fun t => IsTriangleMultiplicity w t.1.1) 0 := by
  have key := fun ψ : {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x.1 y.1 v.1 // IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0 ∧
        IsTriangleIndex (range ∘ a') (range ∘ b') (range ∘ c') (E ψ) 0 ∧
          IsTriangleMultiplicity w ψ 0} => h ψ.1 ψ.2.1 ψ.2.2.1 ψ.2.2.2
  choose f hf hsign using key
  have h₁ := fun t : {t : Weighted.Triangle a b c K x y v // IsTriangleMultiplicity w t.1.1 0} =>
    hμ t.1.1.1 (.inl ⟨_, t.1.2.2⟩)
  refine (finsum_eq_of_bijective (fun t => ⟨⟨⟨E t.1.1.1, (h₁ t).1.2 t.1.1.2⟩,
    f ⟨t.1.1.1, t.1.1.2, (h₁ t).1.2 t.1.1.2, t.2⟩ t.1.2.1, (hf _).mapsTo t.1.2.2⟩,
      (h₁ t).2.2 t.2⟩) ⟨?_, ?_⟩ fun t =>
        (hsign ⟨t.1.1.1, t.1.1.2, (h₁ t).1.2 t.1.1.2, t.2⟩ _ t.1.2.2 _).symm).symm
  · rintro ⟨⟨ψ, u, hu⟩, hψ⟩ ⟨⟨ψ', u', hu'⟩, hψ'⟩ h
    obtain ⟨h, h₂⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val h)
    obtain rfl := Subtype.ext (E.injective (congrArg Subtype.val h))
    obtain rfl := (hf _).injOn hu hu' (congrArg Subtype.val (eq_of_heq h₂))
    rfl
  · rintro ⟨⟨⟨ψ', hψ'⟩, u, hu⟩, hm : IsTriangleMultiplicity w' ψ' 0⟩
    obtain ⟨ψ, rfl⟩ := E.surjective ψ'
    have h₂ := hμ ψ (.inr ⟨_, hu⟩)
    obtain ⟨u₀, hu₀, rfl⟩ := (hf ⟨ψ, h₂.1.1 hψ', hψ', h₂.2.1 hm⟩).surjOn hu
    exact ⟨⟨⟨⟨ψ, h₂.1.1 hψ'⟩, u₀, hu₀⟩, h₂.2.1 hm⟩, rfl⟩

/-- The signed number for the same circles. -/
theorem levelCount_triangle_congr (σ : SignRule S d) {w : S} {a₁ b₁ c₁ : Fin d → Circle → S}
    (ha : a₁ = a) (hb : b₁ = b) (hc : c₁ = c)
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {x : Gen a b} {y : Gen b c}
    {v : Gen a c} {x₁ : Gen a₁ b₁} {y₁ : Gen b₁ c₁} {v₁ : Gen a₁ c₁} (hx : x₁.1 = x.1)
    (hy : y₁.1 = y.1) (hv : v₁.1 = v.1) :
    levelCount (fun t : Weighted.Triangle a₁ b₁ c₁ K x₁ y₁ v₁ => σ.triangle t)
        (fun t => IsTriangleMultiplicity w t.1.1) 0 =
      levelCount (fun t : Weighted.Triangle a b c K x y v => σ.triangle t)
        (fun t => IsTriangleMultiplicity w t.1.1) 0 := by
  subst ha hb hc
  obtain rfl := Subtype.ext hx
  obtain rfl := Subtype.ext hy
  obtain rfl := Subtype.ext hv
  rfl

end RefinedNotions.SignedNaturality
