/-
A quantum trace as the composite through the disjoint triangles.
-/
import Canon.Lemmas.QuantumTrace.SLn.TraceArcValues
import Canon.Lemmas.QuantumTrace.SLn.TraceUnique

/-!
# A quantum trace is the cutting into triangles followed by the triangle maps

Cutting a triangulated surface along all interior edges gives disjoint triangles.  Read in their
torus, every quantum trace is the composite of the splitting homomorphisms followed by its value on
the triangles, where it is the triangle map on each face.

## Main results

* `Skein.exists_triangles_composite`: the composite.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

noncomputable section

namespace Skein

namespace FockGoncharovTorus

variable {R : Type*} [CommRing R] {w : Rˣ} {S S₀ S₁ : Type*} [TopologicalSpace S]
  [TopologicalSpace S₀] [TopologicalSpace S₁] {F E E₀ E₁ : Type*} [Fintype F]
  {lam : IdealTriangulation S F E} {lam₀ : IdealTriangulation S₀ F E₀}
  {lam₁ : IdealTriangulation S₁ F E₁} {pr : S₀ → S₁} {pr' : S₁ → S}

/-- Two cuttings make one. -/
theorem cutting_comp_cutting (h : ∀ f x, pr (lam₀.faceMap f x) = lam₁.faceMap f x)
    (h' : ∀ f x, pr' (lam₁.faceMap f x) = lam.faceMap f x) (n : ℕ) :
    (cutting (R := R) w h n).comp (cutting w h' n) =
      cutting w (lam := lam) (lam₀ := lam₀) (pr := pr' ∘ pr)
        (fun f x => (congrArg pr' (h f x)).trans (h' f x)) n :=
  QuantumTorus.algHom_ext fun a => by
    simp only [AlgHom.comp_apply, cutting, QuantumTorus.lift_e]
    rfl

/-- Cutting along no edge is the identity. -/
theorem cutting_eq_id (n : ℕ) :
    cutting (R := R) w (lam := lam) (lam₀ := lam) (pr := id) (fun _ _ => rfl) n = AlgHom.id R _ :=
  QuantumTorus.algHom_ext fun a => by
    simp only [AlgHom.id_apply, cutting, QuantumTorus.lift_e]
    rfl

end FockGoncharovTorus

/-- **The composite.**  If splitting homomorphisms exist, then over every smoothly triangulated
surface lie disjoint triangles with the same faces and one homomorphism of skein algebras such
that every quantum trace, read in the torus of the triangles, is this homomorphism followed by
the trace of the triangles, which is the triangle map on each face. -/
theorem exists_triangles_composite {R : Type*} [CommRing R] {n : ℕ} {w : Rˣ}
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), IsPuncturedBordered o → IsEdgeGluing o₀ o a b pr →
      ∃ θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₀ R (w ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
    [Fintype F] (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (oD : Manifold.Orientation (𝓡∂ 2) D) (E₀ : Type t)
      (τ : Surface.IdealTriangulation D F E₀) (hτ : τ.IsSmooth (𝓡∂ 2) oD) (pr : D → S)
      (hpr : ∀ f x, pr (τ.faceMap f x) = lam.faceMap f x)
      (θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n oD R (w ^ n)),
      Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) ∧
        ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
            [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
            (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
            lam.IsSmooth (𝓡∂ 2) o →
              (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
          IsSLnQuantumTrace n w Tr →
            (FockGoncharovTorus.cutting w hpr n).comp (Tr S o F E lam h) =
                (Tr D oD F E₀ τ hτ).comp θ ∧
              ∀ f, IsSLnTriangleMap w τ f (Tr D oD F E₀ τ hτ) := by
  revert h
  intro h
  induction S, o, E, lam, h using
    Surface.IdealTriangulation.induction_selfGluing_faceMap_eq_id with
  | base S o E lam h hsep =>
    exact ⟨S, _, _, _, o, E, lam, h, id, fun _ _ => rfl, AlgHom.id R _, hsep, fun Tr hTr =>
      ⟨by rw [FockGoncharovTorus.cutting_eq_id, AlgHom.id_comp, AlgHom.comp_id],
        hTr.isSLnTriangleMap h hsep⟩⟩
  | step S₁ S o₁ o E₁ E lam₁ lam h₁ h G hG hG' hid ih =>
    obtain ⟨D, _, _, _, oD, E₀, τ, hτ, pr, hpr, θ, hsep, key⟩ := ih
    have := lam₁.t2Space
    have hne : Nonempty F := by
      obtain ⟨f, -, -⟩ := lam₁.side_surjective G.edge₁
      exact ⟨f⟩
    have hmap : ∀ f x, G.map (lam₁.faceMap f x) = lam.faceMap f x := fun f x => by
      rw [G.map_faceMap, hid]
      rfl
    obtain ⟨θ₁, hθ₁⟩ := hsplit S S₁ o o₁ _ _ G.map h.isPuncturedBordered
      (G.isEdgeGluing hG hG' h₁.isPuncturedBordered)
    refine ⟨D, _, _, _, oD, E₀, τ, hτ, G.map ∘ pr,
      fun f x => (congrArg G.map (hpr f x)).trans (hmap f x), θ.comp θ₁, hsep,
      fun Tr hTr => ⟨?_, (key Tr hTr).2⟩⟩
    rw [← FockGoncharovTorus.cutting_comp_cutting hpr hmap, AlgHom.comp_assoc,
      ← hTr.1 S S₁ o o₁ F E E₁ lam lam₁ h h₁ _ _ G.map hmap θ₁ hθ₁, ← AlgHom.comp_assoc,
      (key Tr hTr).1, AlgHom.comp_assoc]

end Skein
