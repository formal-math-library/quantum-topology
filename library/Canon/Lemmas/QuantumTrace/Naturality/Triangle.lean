/-
Diffeomorphisms of the model triangle that rotate its sides, and the triangle trace.
-/
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.QuantumTrace.Naturality.Relabel
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.Cut.Inverse
import Canon.Lemmas.Skein.VerticalArcEmbedding

/-!
# The triangle trace under a rotation of the triangle

A diffeomorphism between two smoothly triangulated surfaces which carries every face of the
first triangulation to a face of the second one is read, on the model triangle, as a
diffeomorphism of the triangle for every face.  An orientation-preserving diffeomorphism of the
model triangle that moves every side `k` to the side `k + r` acts on the stated skein algebra,
and the triangle trace intertwines this action with the rotation of the Chekhov–Fock algebra of
the triangle.

## Main results

* `Surface.IdealTriangulation.IsFaceMapFamily.contMDiff_of_comp_eq`,
  `Surface.IdealTriangulation.IsFaceMapFamily.exists_faceDiffeomorph`: a diffeomorphism of
  surfaces that carries a face to a face is read on the triangle as a diffeomorphism.
* `Skein.IsQuantumTrace.rotate_cornerValue`: the rotation of the Chekhov–Fock algebra of a
  triangle permutes the values of the corner arcs.
* `Skein.triangleTrace_mapEmbedding`: the triangle trace of the image of a class under a
  diffeomorphism that rotates the sides is the rotated triangle trace.
-/

open Set Function MulOpposite
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace Surface.IdealTriangulation.IsFaceMapFamily

variable {S₁ S₂ D : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o' : Manifold.Orientation (𝓡∂ 2) D}
  {F₁ E₁ F₂ E₂ : Type*} {lam₁ : IdealTriangulation S₁ F₁ E₁}
  {lam₂ : IdealTriangulation S₂ F₂ E₂} {τ₀ : IdealTriangulation D Unit (Fin 3)}
  {χ₁ : F₁ → D → S₁} {χ₂ : F₂ → D → S₂} {j : S₁ → S₂}

/-- **A continuous map of the triangle that covers a diffeomorphism of the surfaces is smooth
and preserves the orientation.**  Let `j` be a smooth orientation-preserving map between two
smoothly triangulated surfaces and `b` a continuous map of the triangle such that the
characteristic map of a face `g` of the second surface composed with `b` is `j` composed with
the characteristic map of a face `f` of the first one.  Then `b` is smooth and preserves the
orientation of the triangle. -/
theorem contMDiff_of_comp_eq (hχ₁ : lam₁.IsFaceMapFamily τ₀ χ₁)
    (hχ₂ : lam₂.IsFaceMapFamily τ₀ χ₂) (hτ₀ : τ₀.IsSmooth (𝓡∂ 2) o')
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂)
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j) (ho : o₁.Preserves o₂ j) (f : F₁) (g : F₂)
    {b : D → D} (hb : Continuous b) (hcomm : ∀ y, χ₂ g (b y) = j (χ₁ f y)) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ b ∧ o'.Preserves o' b := by
  have hs₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (χ₁ f) := hχ₁.contMDiff hτ₀ h₁ f
  have hs₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (χ₂ g) := hχ₂.contMDiff hτ₀ h₂ g
  have hp₁ : o'.Preserves o₁ (χ₁ f) := hχ₁.preserves hτ₀ h₁ f
  have hp₂ : o'.Preserves o₂ (χ₂ g) := hχ₂.preserves hτ₀ h₂ g
  have hcomp : χ₂ g ∘ b = j ∘ χ₁ f := funext hcomm
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ b := by
    rw [← contMDiffOn_univ]
    refine Skein.contMDiffOn_of_comp hs₂ (fun x => Skein.injective_mfderiv_of_preserves hp₂ x)
      hb.continuousOn ?_
    rw [hcomp]
    exact (hj.comp hs₁).contMDiffOn
  refine ⟨hsm, fun x => ?_⟩
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := χ₂ g) (hp₂ (b x)) ?_
    (hs₂.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  rw [hcomp]
  exact Manifold.Orientation.PreservesAt.comp (ho (χ₁ f x)) (hp₁ x)
    (hj.mdifferentiableAt (by simp)) (hs₁.mdifferentiableAt (by simp))

variable {k : S₂ → S₁}

/-- **A diffeomorphism that carries a face to a face is a diffeomorphism of the triangle.**
Let `j` be an orientation-preserving diffeomorphism between two smoothly triangulated surfaces,
with inverse `k`, which carries the face `f` of the first triangulation to the face `g` of the
second one, the two faces being matched by a homeomorphism `β` of the ideal triangle.  Then,
read on a smooth triangle through the characteristic maps of the two faces, `j` is an
orientation-preserving diffeomorphism `b` of the triangle, with inverse `c`, and `b` is `β` read
through the parametrisation of the triangle. -/
theorem exists_faceDiffeomorph (hχ₁ : lam₁.IsFaceMapFamily τ₀ χ₁)
    (hχ₂ : lam₂.IsFaceMapFamily τ₀ χ₂) (hτ₀ : τ₀.IsSmooth (𝓡∂ 2) o')
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂)
    (h1 : ∀ x, k (j x) = x) (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ k) (ho : o₁.Preserves o₂ j) (ho' : o₂.Preserves o₁ k)
    (f : F₁) (g : F₂) (β : idealTriangle ≃ₜ idealTriangle)
    (hβ : ∀ x, j (lam₁.faceMap f x) = lam₂.faceMap g (β x)) :
    ∃ b c : D → D, (∀ x, c (b x) = x) ∧ (∀ y, b (c y) = y) ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ b ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ c ∧
      o'.Preserves o' b ∧ o'.Preserves o' c ∧ (∀ y, χ₂ g (b y) = j (χ₁ f y)) ∧
      ∀ x, b (τ₀.faceMap () x) = τ₀.faceMap () (β x) := by
  set e₀ : idealTriangle ≃ₜ D := (isHomeomorph_faceMap_unit τ₀).homeomorph (τ₀.faceMap ())
    with he₀
  have he₀_apply : ∀ x, e₀ x = τ₀.faceMap () x := fun _ => rfl
  have hcomm : ∀ y, χ₂ g (e₀ (β (e₀.symm y))) = j (χ₁ f y) := fun y => by
    obtain ⟨x, rfl⟩ := e₀.surjective y
    rw [e₀.symm_apply_apply, he₀_apply, he₀_apply, hχ₂ g, hχ₁ f, hβ]
  have hcomm' : ∀ y, χ₁ f (e₀ (β.symm (e₀.symm y))) = k (χ₂ g y) := fun y => by
    obtain ⟨x, rfl⟩ := e₀.surjective y
    rw [e₀.symm_apply_apply, he₀_apply, he₀_apply, hχ₂ g, hχ₁ f, ← h1 (lam₁.faceMap f _), hβ,
      β.apply_symm_apply]
  have hbc : Continuous fun y => e₀ (β (e₀.symm y)) :=
    e₀.continuous.comp (β.continuous.comp e₀.symm.continuous)
  have hcc : Continuous fun y => e₀ (β.symm (e₀.symm y)) :=
    e₀.continuous.comp (β.symm.continuous.comp e₀.symm.continuous)
  obtain ⟨hbs, hbo⟩ := contMDiff_of_comp_eq hχ₁ hχ₂ hτ₀ h₁ h₂ hj ho f g hbc hcomm
  obtain ⟨hcs, hco⟩ := contMDiff_of_comp_eq hχ₂ hχ₁ hτ₀ h₂ h₁ hk ho' g f hcc hcomm'
  refine ⟨fun y => e₀ (β (e₀.symm y)), fun y => e₀ (β.symm (e₀.symm y)), fun x => ?_,
    fun y => ?_, hbs, hcs, hbo, hco, hcomm, fun x => ?_⟩
  · simp
  · simp
  · change e₀ (β (e₀.symm (e₀ x))) = e₀ (β x)
    rw [e₀.symm_apply_apply]

end Surface.IdealTriangulation.IsFaceMapFamily

namespace Skein

open Surface

variable {R : Type*} [CommRing R] (w : Rˣ)

/-- **The rotation of the Chekhov–Fock algebra of a triangle permutes the corner values**: it
sends the value of the corner arc from the side `k + 1` to the side `k` to the value of the
corner arc from the side `k + r + 1` to the side `k + r`, with the same states. -/
theorem IsQuantumTrace.rotate_cornerValue {E'' : Type*} {side'' : Unit → Fin 3 → E''}
    (hs : Function.Bijective (side'' ())) (r k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ChekhovFock.rotate w hs r (IsQuantumTrace.cornerValue (R := R) w side'' () k ε₁ ε₂) =
      IsQuantumTrace.cornerValue w side'' () (k + r) ε₁ ε₂ := by
  classical
  unfold IsQuantumTrace.cornerValue
  by_cases h : ε₁ = -1 ∧ ε₂ = 1
  · rw [if_pos h, if_pos h, map_zero]
  · rw [if_neg h, if_neg h, ChekhovFock.rotate_monomial]
    refine congrArg _ (funext fun e => ?_)
    have hsingle : ∀ (i : Fin 3) (n : ℤ), (Pi.single (side'' () i) n : E'' → ℤ)
        ((Surface.sideRotation side'' hs r).symm e) =
          (Pi.single (side'' () (i + r)) n : E'' → ℤ) e := by
      intro i n
      by_cases he : e = side'' () (i + r)
      · rw [he, Surface.sideRotation_symm_side, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne]
        intro he'
        apply he
        rw [← Surface.sideRotation_side side'' hs r () i, ← he', Equiv.apply_symm_apply]
    rw [Function.comp_apply, Pi.add_apply, Pi.add_apply, hsingle, hsingle, add_right_comm k 1 r]

/-- **The triangle trace intertwines a rotation of the model triangle with the rotation of its
Chekhov–Fock algebra.**  Let `b` be an embedding of marked surfaces of the model triangle into
itself which moves every side `k` into the side `k + r`, and let `B` be an algebra map of the
stated skein algebra of the model triangle which sends the class of every stated tangle to the
class of its image under `b`.  Then the triangle trace of `B x` is the triangle trace of `x`
rotated by `r`, for every element `x`. -/
theorem triangleTrace_mapEmbedding {b : ModelTriangle.{u} → ModelTriangle.{u}}
    (hb : IsMarkedEmbedding ModelTriangle.orientation.{u} ModelTriangle.orientation.{u}
      ((𝓡∂ 2).boundary ModelTriangle.{u}) ((𝓡∂ 2).boundary ModelTriangle.{u}) b) (r : Fin 3)
    (hside : ∀ (k : Fin 3) (y : ModelTriangle.{u}),
      y ∈ ModelTriangle.triangulation.{u}.edgeSet (ModelTriangle.triangulation.{u}.side () k) →
      b y ∈ ModelTriangle.triangulation.{u}.edgeSet
        (ModelTriangle.triangulation.{u}.side () (k + r)))
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ)
    {B : StatedSkein ModelTriangle.orientation.{u} R w⁻¹ →ₐ[R]
      StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hB : ∀ T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u},
      B (StatedSkein.mk ModelTriangle.orientation R w⁻¹ T) =
        StatedSkein.mk ModelTriangle.orientation R w⁻¹ (T.mapEmbedding hb))
    (hs : Function.Bijective (ModelTriangle.triangulation.{u}.side ()))
    (x : StatedSkein ModelTriangle.orientation.{u} R w⁻¹) :
    triangleTrace w ψ (B x) = ChekhovFock.rotate w hs r (triangleTrace w ψ x) := by
  -- the action of `b` on Lê's presented algebra
  set P : TriangleAlgebra R w⁻¹ →ₐ[R] TriangleAlgebra R w⁻¹ :=
    (ψ.symm.toAlgHom.comp B).comp ψ.toAlgHom with hP
  have hPgen : ∀ (k : Fin 3) (ε ε' : ℤˣ),
      P (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')) = TriangleAlgebra.gen R w⁻¹ (k + r, ε, ε') := by
    intro k ε ε'
    obtain ⟨K, p₁, p₂, hK, hp₁, hp₂⟩ :=
      exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation.{u} k ε ε'
    have h1 := hψ k ε ε' K p₁ p₂ hK hp₁ hp₂
    have hK' := StatedTangle.IsVerticalArc.mapEmbedding hb hK
    have hp₁' := hside (k + 1) p₁.1 hp₁
    rw [add_right_comm k 1 r] at hp₁'
    have h2 := hψ (k + r) ε ε' (K.mapEmbedding hb) _ _ hK' hp₁' (hside k p₂.1 hp₂)
    change ψ.symm (B (ψ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')))) = _
    rw [h1, hB, ← h2, AlgEquiv.symm_apply_apply]
  set C : (TriangleAlgebra R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock R w ModelTriangle.triangulation.{u}.side :=
    (Subalgebra.val _).comp (TriangleAlgebra.cornerHom w ModelTriangle.triangulation.{u}.side ()
      (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u})) with hC
  have hCgen : ∀ (k : Fin 3) (ε ε' : ℤˣ), C (op (TriangleAlgebra.gen R w⁻¹ (k, ε, ε'))) =
      IsQuantumTrace.cornerValue w ModelTriangle.triangulation.{u}.side () k ε ε' :=
    fun k ε ε' => TriangleAlgebra.cornerHom_op_gen w _ () _ k ε ε'
  have key : C.comp (AlgHom.op P) = (ChekhovFock.rotate w hs r).comp C := by
    apply AlgHom.opComm.symm.injective
    refine TriangleAlgebra.algHom_ext fun g => ?_
    obtain ⟨k, ε, ε'⟩ := g
    apply unop_injective
    change C (op (P (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')))) =
      ChekhovFock.rotate w hs r (C (op (TriangleAlgebra.gen R w⁻¹ (k, ε, ε'))))
    rw [hPgen, hCgen, hCgen, IsQuantumTrace.rotate_cornerValue]
  have h3 : triangleTrace w ψ (B x) = C (op (P (ψ.symm x))) := by
    change C (op (ψ.symm (B x))) = C (op (ψ.symm (B (ψ (ψ.symm x)))))
    rw [AlgEquiv.apply_symm_apply]
  rw [h3]
  exact DFunLike.congr_fun key (op (ψ.symm x))

end Skein
