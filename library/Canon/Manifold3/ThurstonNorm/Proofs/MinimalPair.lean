/-
A minimal sheet that crosses a fibre of a forward map with fewest components.
-/
import Canon.Lemmas.CircleFibration.TransversePair
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingTransverse
import Canon.Manifold3.ThurstonNorm.Proofs.RegularLevel
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothDualSurface

/-!
# A minimal sheet with least crossing

Let `f` be a map to the circle that turns forward along a field and `β` a class of finite norm.
Among the maps `g` inducing `β` whose regular fibre over one realises the norm and crosses a fibre
of `f` transversally one has least number of crossing components and, with these, least number of
components.

## Main results

* `Manifold3.IsMinimalPair`
* `Manifold3.exists_isMinimalPair`
-/

open scoped Topology Manifold ContDiff
open Set Filter

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] {x₀ : N}

/-- The fibre of `f` over `b` and the fibre of `g` over one are a candidate for the class `β`:
they cross transversally, `g` induces `β` and its fibre realises the norm. -/
def IsPairFor (β : FundamentalGroup N x₀ →* Multiplicative ℤ) (f : C(N, Circle)) (b : Circle)
    (g : C(N, Circle)) : Prop :=
  Circle.IsTransversePair (f * ContinuousMap.const N b⁻¹) g ∧
    (∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = β γ) ∧
    ∃ c : ℕ, Surface.HasChiMinus ↥(g ⁻¹' {1}) c ∧ thurstonNormOfHom β = c

/-- The numbers of components of the crossing and of the sheet of a pair. -/
noncomputable def pairSize (f : C(N, Circle)) (b : Circle) (g : C(N, Circle)) : ℕ ×ₗ ℕ :=
  toLex (Nat.card (ConnectedComponents {x | f x = b ∧ g x = 1}),
    Nat.card (ConnectedComponents ↥(g ⁻¹' {1})))

/-- A pair for `β` of least size. -/
def IsMinimalPair (β : FundamentalGroup N x₀ →* Multiplicative ℤ) (f : C(N, Circle)) (b : Circle)
    (g : C(N, Circle)) : Prop :=
  IsPairFor β f b g ∧ ∀ b' g', IsPairFor β f b' g' → pairSize f b g ≤ pairSize f b' g'

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **A minimal pair exists.** -/
theorem exists_isMinimalPair {β : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hβ : thurstonNormOfHom β ≠ ⊤) {f : C(N, Circle)}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hpos : ∀ x, ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ 0 < Circle.angularSpeed (𝓡∂ 3) f x X) :
    ∃ b g, IsMinimalPair β f b g := by
  -- a surface of least complexity, smoothed
  obtain ⟨S, c, hS, hc, hnorm⟩ : ∃ (S : Set N) (c : ℕ),
      IsDualSurface β S ∧ Surface.HasChiMinus S c ∧ thurstonNormOfHom β = c := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hβ
    by_contra! h
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ thurstonNormOfHom β :=
      le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => by
        have h1 : (n : ℕ∞) ≤ c := hn ▸ iInf_le_of_le S (iInf_le_of_le c (iInf_le_of_le hS
          (iInf_le _ hc)))
        have h2 : c ≠ n := fun he => h S c hS hc (by rw [← hn, he])
        exact_mod_cast Nat.lt_of_le_of_ne (by exact_mod_cast h1) (Ne.symm h2)
    rw [← hn] at hle
    exact absurd (show n + 1 ≤ n by exact_mod_cast hle) (by omega)
  obtain ⟨g, hg, hreg, hwind, -, hchi⟩ := hS.exists_smooth hc
  have hreg' : ∀ x, g x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) g x X ≠ 0 := fun x hx => by
    obtain ⟨X, hX0, hX⟩ := hreg x hx
    exact ⟨X, hX0, by rwa [angularSpeed_eq_mfderiv_im hx]⟩
  obtain ⟨b, hb⟩ := Circle.exists_transverse_value hf hg hreg'
  -- linearity of the speed
  have hadd : ∀ (K : N → Circle) x (X Y : EuclideanSpace ℝ (Fin 3)),
      Circle.angularSpeed (𝓡∂ 3) K x (X + Y) =
        Circle.angularSpeed (𝓡∂ 3) K x X + Circle.angularSpeed (𝓡∂ 3) K x Y := fun K x X Y => by
    simp only [Circle.angularSpeed, map_add]
    ring
  have hshift : ∀ x (X : EuclideanSpace ℝ (Fin 3)),
      Circle.angularSpeed (𝓡∂ 3) (f * ContinuousMap.const N b⁻¹) x X =
        Circle.angularSpeed (𝓡∂ 3) f x X := fun x X => by
    show Circle.angularSpeed (𝓡∂ 3) (fun y => f y * b⁻¹) x X = _
    rw [Circle.angularSpeed_mul (hf.of_le (by simp)) contMDiff_const, Circle.angularSpeed_const,
      add_zero]
  have hone : ∀ x, (f * ContinuousMap.const N b⁻¹) x = 1 ↔ f x = b := fun x => mul_inv_eq_one
  have hpair : IsPairFor β f b g := by
    refine ⟨⟨?_, hg, fun x hx => ?_, fun x hx => ?_⟩, hwind, c, hchi, hnorm⟩
    · exact Circle.contMDiff_mul hf (Circle.contMDiff_inv contMDiff_const)
    · rw [hone] at hx
      simp only [hshift]
      by_cases hgx : g x = 1
      · obtain ⟨X, hX0, hXg, hXf⟩ := hb x hx hgx
        rcases hXf.lt_or_gt with hlt | hgt
        · refine ⟨(-1 : ℝ) • X, fun h => by simp [hX0 h], ?_, fun _ => ?_⟩
          · rw [Circle.angularSpeed_smul]
            linarith
          · rw [Circle.angularSpeed_smul, hXg, mul_zero]
        · exact ⟨X, hX0, hgt, fun _ => hXg⟩
      · obtain ⟨X, hX0, hX⟩ := hpos x
        exact ⟨X, hX0, hX, fun h => absurd h hgx⟩
    · simp only [hshift, hone]
      obtain ⟨Y, hY0, hY⟩ := hreg' x hx
      obtain ⟨Z, hZ0, hZ, hZf⟩ : ∃ Z : EuclideanSpace ℝ (Fin 3),
          ((𝓡∂ 3).IsBoundaryPoint x → Z 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) g x Z ≠ 0 ∧
            (f x = b → Circle.angularSpeed (𝓡∂ 3) f x Z = 0) := by
        by_cases hfx : f x = b
        · obtain ⟨X, hX0, hXg, hXf⟩ := hb x hfx hx
          refine ⟨Y + (-(Circle.angularSpeed (𝓡∂ 3) f x Y / Circle.angularSpeed (𝓡∂ 3) f x X)) • X,
            fun h => by simp [hY0 h, hX0 h], ?_, fun _ => ?_⟩
          · rw [hadd, Circle.angularSpeed_smul, hXg, mul_zero, add_zero]
            exact hY
          · rw [hadd, Circle.angularSpeed_smul]
            field_simp
            ring
        · exact ⟨Y, hY0, hY, fun h => absurd h hfx⟩
      rcases hZ.lt_or_gt with hlt | hgt
      · refine ⟨(-1 : ℝ) • Z, fun h => by simp [hZ0 h], ?_, fun h => ?_⟩
        · rw [Circle.angularSpeed_smul]
          linarith
        · rw [Circle.angularSpeed_smul, hZf h, mul_zero]
      · exact ⟨Z, hZ0, hgt, hZf⟩
  obtain ⟨⟨b', g'⟩, hmem, hmin⟩ := (InvImage.wf (fun q : Circle × C(N, Circle) =>
    pairSize f q.1 q.2) wellFounded_lt).has_min {q | IsPairFor β f q.1 q.2} ⟨(b, g), hpair⟩
  exact ⟨b', g', hmem, fun b'' g'' h => not_lt.1 fun hlt => hmin (b'', g'') h hlt⟩

end Manifold3
