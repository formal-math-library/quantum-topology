/-
The orientations of discs and triangles are the same in all rigid frames.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.DiscPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.EdgeChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.TrianglePaths

/-!
# Orientations in rigid frames

Rigid frames of the tori of two or three families are joined by paths of fields that do not move
near the common points.  So a system of signs gives the operator over a disc or a triangle the same
orientation in all of them, whatever other families the frames are made for.

## Main results

* `RefinedNotions.SignedNaturality.orientationSign_eq_of_rigid`: discs.
* `RefinedNotions.SignedNaturality.triangleOrientationSign_eq_of_rigid`: triangles.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (IsOverTriangle)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S}
  {L L' L'' U U' U'' L₁ L₁' L₁'' U₁ U₁' U₁'' : Set (Fin d → Circle → S)}
  {x y v : SymmetricProductSpace S d} {r : StripRep d (SymmetricProductSpace S d)}
  (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hc : IsSmoothFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)

/-- Two fields have the same frame at a common point with a torus below. -/
theorem frame_eq_of_lower (A A' : CrossingField c L U) (ha : a ∈ L)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ c)) : A.frame x = A'.frame x := by
  rw [CrossingField.frame, CrossingField.frame, A.lower a ha x hx, A'.lower a ha x hx]

/-- **Discs in rigid frames.**  A system of signs gives the operator over a disc the same
orientation in all rigid frames. -/
theorem orientationSign_eq_of_rigid {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : ∀ a b, IsGeneric a → IsGeneric b → IsModelSign a b (sgn a b))
    (A : RigidFrame a L U) (B : RigidFrame b L' U') (hU : b ∈ U) (hL : a ∈ L')
    (A' : RigidFrame a L₁ U₁) (B' : RigidFrame b L₁' U₁') (hU₁ : b ∈ U₁) (hL₁ : a ∈ L₁')
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} (hr : r.IsOver φ)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) (β : StripBorder d) :
    orientationSign sgn (A'.field.tori B'.field ha hb hab hU₁ hL₁) x y J r β =
      orientationSign sgn (A.field.tori B.field ha hb hab hU hL) x y J r β := by
  obtain ⟨Ka, hKa, e0, e1⟩ := (A.mono (empty_subset _)
    (singleton_subset_iff.2 hU)).exists_isRigidPath (A'.mono (empty_subset _)
      (singleton_subset_iff.2 hU₁))
  obtain ⟨Kb, hKb, f0, f1⟩ := (B.mono (singleton_subset_iff.2 hL)
    (empty_subset _)).exists_isRigidPath (B'.mono (singleton_subset_iff.2 hL₁) (empty_subset _))
  obtain ⟨Λ, R, hΛ, he⟩ := exists_isChangePath_disc ha hb hKa hKb rfl rfl hr
  obtain ⟨hx, hy⟩ := mem_inter_of_isOver hr
  have key := orientationSign_eq_of_path (F := (Ka 0).tori (Kb 0) ha hb hab rfl rfl)
    (F' := (Ka 1).tori (Kb 1) ha hb hab rfl rfl) hr
    ⟨rfl, rfl, frame_eq_of_lower (Kb 1) (Kb 0) rfl hx, frame_eq_of_lower (Kb 1) (Kb 0) rfl hy⟩ hΛ
    ⟨fun t w => by rw [(he 1 t).1]; exact (frame_frameChange 1 _ w).symm,
      fun t w => by rw [(he 1 t).2]; exact (frame_frameChange 1 _ w).symm⟩ hs
    ((Ka 1).extendsLocally_tori (Kb 1) ha hb hab rfl rfl)
    ((Ka 0).extendsLocally_tori (Kb 0) ha hb hab rfl rfl) hJ β
  rw [e0, e1, f0, f1] at key
  exact key

/-- **Triangles in rigid frames.**  A system of signs gives the operator over a triangle the same
orientation in all rigid frames. -/
theorem triangleOrientationSign_eq_of_rigid {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (hs : IsTriangleModelSigns sgn)
    (A : RigidFrame a L U) (B : RigidFrame b L' U') (C : RigidFrame c L'' U'') (hUb : b ∈ U)
    (hUc : c ∈ U) (hLa : a ∈ L') (hUc' : c ∈ U') (hLa' : a ∈ L'') (hLb : b ∈ L'')
    (A' : RigidFrame a L₁ U₁) (B' : RigidFrame b L₁' U₁') (C' : RigidFrame c L₁'' U₁'')
    (hUb₁ : b ∈ U₁) (hUc₁ : c ∈ U₁) (hLa₁ : a ∈ L₁') (hUc₁' : c ∈ U₁') (hLa₁' : a ∈ L₁'')
    (hLb₁ : b ∈ L₁'') {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (hr : IsOverTriangle r J ψ) (hJ : IsTamedTriangleFamily (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) J) (β : StripBorder d) :
    triangleOrientationSign sgn (A'.field.triple B'.field C'.field ha hb hc hab hbc hac hUb₁ hUc₁
        hLa₁ hUc₁' hLa₁' hLb₁) x y v J r β =
      triangleOrientationSign sgn (A.field.triple B.field C.field ha hb hc hab hbc hac hUb hUc hLa
        hUc' hLa' hLb) x y v J r β := by
  have hp : ∀ {e f : Fin d → Circle → S} {V : Set (Fin d → Circle → S)}, e ∈ V → f ∈ V →
      {e, f} ⊆ V := fun he hf => insert_subset_iff.2 ⟨he, singleton_subset_iff.2 hf⟩
  obtain ⟨Ka, hKa, e0, e1⟩ := (A.mono (empty_subset _) (hp hUb hUc)).exists_isRigidPath
    (A'.mono (empty_subset _) (hp hUb₁ hUc₁))
  obtain ⟨Kb, hKb, f0, f1⟩ := (B.mono (singleton_subset_iff.2 hLa)
    (singleton_subset_iff.2 hUc')).exists_isRigidPath (B'.mono (singleton_subset_iff.2 hLa₁)
      (singleton_subset_iff.2 hUc₁'))
  obtain ⟨Kc, hKc, g0, g1⟩ := (C.mono (hp hLa' hLb) (empty_subset _)).exists_isRigidPath
    (C'.mono (hp hLa₁' hLb₁) (empty_subset _))
  have h1 : b ∈ ({b, c} : Set (Fin d → Circle → S)) := mem_insert _ _
  have h2 : c ∈ ({b, c} : Set (Fin d → Circle → S)) := mem_insert_of_mem _ rfl
  have h3 : a ∈ ({a, b} : Set (Fin d → Circle → S)) := mem_insert _ _
  have h4 : b ∈ ({a, b} : Set (Fin d → Circle → S)) := mem_insert_of_mem _ rfl
  obtain ⟨Λ, R, ρ, hΛ, hρ, h0, he⟩ :=
    exists_isChangePath_triangle ha hb hKa hKb hc hKc h1 h2 rfl rfl h3 h4 hr
  obtain ⟨hx, hy, hv⟩ := mem_inter_of_isOverTriangle hr
  have key := triangleOrientationSign_eq_of_path
    (Φ := fun u => (Ka u).triple (Kb u) (Kc u) ha hb hc hab hbc hac h1 h2 rfl rfl h3 h4) hr
    (fun u _ => ⟨rfl, rfl, rfl, frame_eq_of_lower (Kb u) (Kb 0) rfl hx,
      frame_eq_of_lower (Kc u) (Kc 0) h4 hy, frame_eq_of_lower (Kc u) (Kc 0) h3 hv⟩) hΛ
    (fun u _ => ⟨fun t w => by rw [(he u t).1]; exact (frame_frameChange u _ w).symm,
      fun t ht w => by rw [(he u t).2.1 ht]; exact (frame_frameChange u _ w).symm,
      fun t ht w => by rw [(he u t).2.2 ht]; exact (frame_frameChange u _ w).symm⟩) hρ
    (fun u _ => h0 u) hJ hs
    ((Ka 0).extendsLocally_triple (Kb 0) (Kc 0) ha hb hc hab hbc hac h1 h2 rfl rfl h3 h4) β
  simp only [e0, e1, f0, f1, g0, g1] at key
  exact key

end RefinedNotions.SignedNaturality

end
