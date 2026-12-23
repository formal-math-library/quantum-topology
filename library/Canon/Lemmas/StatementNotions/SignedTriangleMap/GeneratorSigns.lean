/-
Systems of orientations for triangles with other signs at the corners.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerApplications.Signs.Triangle.Twist

/-!
# Signs at the corners of triangles

Systems of orientations of the three pairs of tori that differ from given ones by signs at the
generators carry a system for triangles where the given ones do.  A triangle has in it its old sign
times the signs at its three corners.

## Main results

* `StatementNotions.exists_triangleOrientation_signs`: the system for triangles.
* `StatementNotions.exists_isImageOrientation_signs`: signs carried back along a diffeomorphism.
-/

open scoped Manifold ContDiff
open FarFloer.ContactIndependence FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Set
open FarFloer.Sutured (isOver_pushRep)
open FurtherProofs.ContactClass (points_eq_of_isOver)

noncomputable section

namespace StatementNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Ta Tb Tc : Set X}
  {oab oab' : CoherentOrientation 𝒥ab Ta Tb} {obc obc' : CoherentOrientation 𝒥bc Tb Tc}
  {oac oac' : CoherentOrientation 𝒥ac Ta Tc}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Ta ∩ Tb)}

/-- **Signs at the corners.** -/
theorem exists_triangleOrientation_signs (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {p : ↥(Ta ∩ Tb) → ℤˣ} {q : ↥(Tb ∩ Tc) → ℤˣ} {r : ↥(Ta ∩ Tc) → ℤˣ}
    (hp : ∀ (x x' : ↥(Ta ∩ Tb)) (φ : WhitneyClass Ta Tb (x : X) x'),
      HasSignRatio oab oab' φ (p x * p x'))
    (hq : ∀ (y y' : ↥(Tb ∩ Tc)) (φ : WhitneyClass Tb Tc (y : X) y'),
      HasSignRatio obc obc' φ (q y * q y'))
    (hr : ∀ (v v' : ↥(Ta ∩ Tc)) (φ : WhitneyClass Ta Tc (v : X) v'),
      HasSignRatio oac oac' φ (r v * r v')) :
    ∃ τ' : TriangleOrientation oab' obc' oac' Jab Jbc Jac 𝒦 G,
      ∀ (x : ↥(Ta ∩ Tb)) (y : ↥(Tb ∩ Tc)) (v : ↥(Ta ∩ Tc)) (ψ : TriangleClass Ta Tb Tc (x : X) y v)
        K u,
        (∀ ε, τ.HasTriangleSign K ψ u ε →
          τ'.HasTriangleSign K ψ u ((p x * q y * r v : ℤˣ) * ε)) ∧
        τ'.triangleSign K ψ u = (p x * q y * r v : ℤˣ) * τ.triangleSign K ψ u := by
  have e₁ : ∀ a b c d : ℤˣ, a * c * d = a * b * (b * c * d) := by decide
  have e₂ : ∀ a b c d : ℤˣ, a * b * d = b * c * (a * c * d) := by decide
  have e₃ : ∀ a b c d : ℤˣ, a * b * d = a * b * c * (c * d) := by decide
  let τ' := FarFloer.Signs.twistTriangle τ (fun x y v _ => p x * q y * r v)
    (fun x x' φ => hp x x' φ) (fun y y' φ => hq y y' φ) (fun v v' φ => hr v v' φ)
    (fun _ _ _ _ _ _ => e₁ _ _ _ _) (fun _ _ _ _ _ _ => e₂ _ _ _ _)
    fun _ _ _ _ _ _ => e₃ _ _ _ _
  have key : ∀ {x : ↥(Ta ∩ Tb)} {y : ↥(Tb ∩ Tc)} {v : ↥(Ta ∩ Tc)}
      {ψ : TriangleClass Ta Tb Tc (x : X) y v} {K u ε}, τ.HasTriangleSign K ψ u ε →
      τ'.HasTriangleSign K ψ u ((p x * q y * r v : ℤˣ) * ε) := by
    rintro x y v ψ K u _ ⟨hK, hu, s, b, hs, hm, hl, h0, h0', hb, rfl⟩
    exact ⟨hK, hu, s, b, hs, hm, hl, h0, h0', hb, rfl⟩
  refine ⟨τ', fun x y v ψ K u => ⟨fun _ => key, ?_⟩⟩
  by_cases h : ∃ ε, τ.HasTriangleSign K ψ u ε
  · obtain ⟨ε, h⟩ := h
    rw [τ.triangleSign_eq h, τ'.triangleSign_eq (key h)]
  · have h' : ∀ ε, ¬ τ'.HasTriangleSign K ψ u ε := by
      rintro _ ⟨hK, hu, s, b, hs, hm, hl, h0, h0', hb, -⟩
      exact h ⟨_, hK, hu, s, b, hs, hm, hl, h0, h0', hb, rfl⟩
    rw [τ'.triangleSign_eq_zero h', τ.triangleSign_eq_zero (not_exists.1 h), mul_zero]

section Image

variable {d d' : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {X' : Type*} [TopologicalSpace X'] [T2Space X']
  [ChartedSpace (Fin d' → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' o₁' : CoherentOrientation 𝒥' Tα' Tβ'}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯ X'} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'}

open Classical in
/-- **Signs at the generators carried back.**  Where the image of a system differs from another
system by signs at the generators, that one is the image of a system with other signs. -/
theorem exists_isImageOrientation_signs (h : IsImageOrientation Φ J J' o o')
    {ε : ↥(Tα' ∩ Tβ') → ℤˣ} (hε : ∀ (x y : ↥(Tα' ∩ Tβ')) (φ : WhitneyClass Tα' Tβ' (x : X') y),
      HasSignRatio o' o₁' φ (ε x * ε y)) :
    ∃ (δ : ↥(Tα ∩ Tβ) → ℤˣ) (o₁ : CoherentOrientation 𝒥 Tα Tβ),
      (∀ (x : ↥(Tα ∩ Tβ)) (x' : ↥(Tα' ∩ Tβ')), Φ x = x' → δ x = ε x') ∧
      (∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y), HasSignRatio o o₁ φ (δ x * δ y)) ∧
      IsImageOrientation Φ J J' o₁ o₁' := by
  obtain rfl := h.dim_eq
  let δ : ↥(Tα ∩ Tβ) → ℤˣ := fun x => if h : Φ x ∈ Tα' ∩ Tβ' then ε ⟨Φ x, h⟩ else 1
  have hδ : ∀ (x : ↥(Tα ∩ Tβ)) (x' : ↥(Tα' ∩ Tβ')), Φ x = x' → δ x = ε x' := fun x x' h =>
    (dif_pos (h ▸ x'.2)).trans (congrArg ε (Subtype.ext h))
  have e₁ : ∀ a b c : ℤˣ, a * c = a * b * (b * c) := by decide
  refine ⟨δ, twist o (fun x y _ => δ x * δ y) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => e₁ _ _ _)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, hδ, fun _ _ _ _ _ _ _ _ _ => rfl,
    ⟨rfl, h.image_lower, h.image_upper, h.mem, h.mem', h.intertwines,
      fun x y x' y' φ φ' r b hr hr' hb => ?_⟩⟩
  obtain ⟨hx, hy⟩ := points_eq_of_isOver (isOver_pushRep h.image_lower h.image_upper rfl rfl hr) hr'
  refine (hε x' y' φ' J' _ h.mem' hr' _ ?_).trans ?_
  · rwa [operator_imageRep h.intertwines]
  · rw [← hδ x x' hx, ← hδ y y' hy]
    exact congrArg _ (h.sign_eq φ φ' r b hr hr' hb)

end Image

end StatementNotions

end
