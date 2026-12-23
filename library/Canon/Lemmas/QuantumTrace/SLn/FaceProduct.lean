/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.EndExponent
import Canon.Lemmas.QuantumTrace.SLn.SmallVertex
import Canon.Lemmas.Skein.SLnCut.Descent
import Canon.Lemmas.Skein.SLnCut.FaceLifts
import Canon.Surface.IdealTriangulation.FaceMapFamily

/-!
# Products of values over the faces

Given a value `φ₀` of the webs of one triangle, a family of webs of the triangle indexed by the
faces has as value the product over the faces of the values, placed on their faces in the torus
of the faces; the factors commute.  A homomorphism on the stated skein algebra of a triangulated
surface is a cut trace when it sends a web transverse to the interior edges to the sum of these
products over its lifts to the faces.

## Main definitions

* `SLnTriangle.faceProd`, `SLnTriangle.IsCutTrace`.

## Main statements

* `SLnTriangle.faceProd_mem_span`: a product of monomials is supported face by face.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v w

noncomputable section

namespace SLnTriangle

variable {n : ℕ} {F : Type v} [Fintype F] {R : Type*} [CommRing R] {w : Rˣ}
  {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  (φ₀ : Skein.StatedSLnSkein n o' R (w ^ n) →ₐ[R] Skein.FockGoncharovTorus R w τ n)

/-- The factor of a web on the face `f`. -/
def faceFactor (f : F) (U : Skein.FramedWeb (𝓡∂ 2) D n) :
    Skein.QuantumTorus R w (faceForm n F) :=
  ofTriangle τ () (fun _ => rfl) w f (φ₀ (Skein.StatedSLnSkein.mk o' R (w ^ n) U))

/-- Factors on different faces commute. -/
theorem pairwise_commute_faceFactor (L : F → Skein.FramedWeb (𝓡∂ 2) D n) (s : Set F) :
    s.Pairwise (Function.onFun Commute fun f => faceFactor φ₀ f (L f)) :=
  fun _ _ _ _ h => commute_ofTriangle τ () (fun _ => rfl) w h _ _

/-- The product over the faces of the values of a family of webs of the triangle. -/
def faceProd (L : F → Skein.FramedWeb (𝓡∂ 2) D n) : Skein.QuantumTorus R w (faceForm n F) :=
  Finset.univ.noncommProd (fun f => faceFactor φ₀ f (L f)) (pairwise_commute_faceFactor φ₀ L _)

/-- A cut trace sends a web transverse to the interior edges to the sum over its lifts to the
faces of the products of the values. -/
def IsCutTrace {E : Type w} (lam : IdealTriangulation S F E) (χ : F → D → S)
    (Φ : Skein.StatedSLnSkein n o R (w ^ n) →ₐ[R] Skein.QuantumTorus R w (faceForm n F)) : Prop :=
  ∀ W : Skein.FramedWeb (𝓡∂ 2) S n, W.IsTransverse lam.interiorEdgeSet →
    Φ (Skein.StatedSLnSkein.mk o R (w ^ n) W) = ∑ᶠ L ∈ W.faceLifts χ, faceProd φ₀ L

/-- **Products of monomials are supported face by face.**  If each factor lies in the span of the
monomials of exponents in `A f`, the product lies in the span of the exponents that are on each
face in `A f`. -/
theorem faceProd_mem_span (L : F → Skein.FramedWeb (𝓡∂ 2) D n)
    (A : F → Set (SmallVertex n → ℤ))
    (h : ∀ f, faceFactor φ₀ f (L f) ∈ Submodule.span R
      (Skein.QuantumTorus.e w (faceForm n F) '' (singleFace f '' A f))) :
    faceProd φ₀ L ∈ Submodule.span R
      (Skein.QuantumTorus.e w (faceForm n F) '' {x | ∀ f, (fun b => x (f, b)) ∈ A f}) := by
  classical
  have key : ∀ s : Finset F,
      s.noncommProd (fun f => faceFactor φ₀ f (L f)) (pairwise_commute_faceFactor φ₀ L _) ∈
        Submodule.span R (Skein.QuantumTorus.e w (faceForm n F) ''
          {x | ∀ f, (f ∈ s → (fun b => x (f, b)) ∈ A f) ∧ (f ∉ s → ∀ b, x (f, b) = 0)}) := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty =>
      rw [Finset.noncommProd_empty, ← Skein.QuantumTorus.e_zero]
      exact Submodule.subset_span
        ⟨0, fun f => ⟨fun hf => absurd hf (Finset.notMem_empty f), fun _ _ => rfl⟩, rfl⟩
    | cons a s ha ih =>
      rw [Finset.noncommProd_cons]
      have hmul := Submodule.mul_mem_mul (h a) ih
      rw [Submodule.span_mul_span] at hmul
      refine Submodule.span_le.2 ?_ hmul
      rintro _ ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      show Skein.QuantumTorus.e w (faceForm n F) (singleFace a k) *
        Skein.QuantumTorus.e w (faceForm n F) x ∈ _
      rw [Skein.QuantumTorus.e_mul_e]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun f => ?_, rfl⟩)
      by_cases hfa : f = a
      · subst hfa
        have he : (fun b => (singleFace f k + x) (f, b)) = k := funext fun b => by
          rw [Pi.add_apply, singleFace_self, (hx f).2 ha b, add_zero]
        exact ⟨fun _ => by rw [he]; exact hk, fun hf => absurd (Finset.mem_cons_self _ _) hf⟩
      · have he : (fun b => (singleFace a k + x) (f, b)) = fun b => x (f, b) := funext fun b => by
          rw [Pi.add_apply, singleFace_of_ne hfa, zero_add]
        refine ⟨fun hf => by rw [he]; exact (hx f).1 ((Finset.mem_cons.1 hf).resolve_left hfa),
          fun hf b => ?_⟩
        exact (congrFun he b).trans ((hx f).2 (fun hs => hf (Finset.mem_cons.2 (Or.inr hs))) b)
  refine Submodule.span_mono (image_mono fun x hx f => ?_) (key Finset.univ)
  exact (hx f).1 (Finset.mem_univ f)

end SLnTriangle
