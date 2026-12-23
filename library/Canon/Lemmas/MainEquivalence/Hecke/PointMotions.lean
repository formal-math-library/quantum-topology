import Canon.Lemmas.MainEquivalence.Uniformisation.CovectorValues
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.OpenClassicalPoints

/-!
# Motions of points of a curve

A point of an affine open of a curve, with values in an algebra, moves to first order along a
coordinate of the open.

## Main results

* `SatakeTheory.MainEquivalence.exists_motion`: the motion.
* `SatakeTheory.MainEquivalence.curveValue_openPoint`: the values of functions at the universal point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

attribute [local instance] DerivedGeometry.sectionsAlgebra

namespace SatakeTheory.MainEquivalence

/-- The derivation along a coordinate. -/
theorem exists_derivation_of_coordinate {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {s : A} (h : ∃ b : Module.Basis (Fin 1) A Ω[A⁄k], b 0 = KaehlerDifferential.D k A s) :
    ∃ D : Derivation k A A, D s = 1 := by
  obtain ⟨b, hb⟩ := h
  refine ⟨(b.coord 0).compDer (KaehlerDifferential.D k A), ?_⟩
  change b.coord 0 (KaehlerDifferential.D k A s) = 1
  rw [← hb, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}
  {s : Γ(X.left, V)}

/-- **The motion of a point along a coordinate.** -/
theorem exists_motion (hs : IsCoordinate X.hom s) {K : CommAlgCat.{u} k}
    (q : CommAlgCat.of k Γ(X.left, V) ⟶ K) :
    ∃ b : CommAlgCat.of k Γ(X.left, V) ⟶ dualNumbers K,
      b ≫ ofDualNumbers K = q ∧ (b.hom s : DualNumber K).snd = 1 := by
  obtain ⟨D, hD⟩ := exists_derivation_of_coordinate (k := k) hs
  let v : tangentVectors q.hom := ⟨q.hom.toLinearMap ∘ₗ D.toLinearMap,
    fun a b => by
      change q.hom (D (a * b)) = q.hom a * q.hom (D b) + q.hom b * q.hom (D a)
      rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]⟩
  exact ⟨CommAlgCat.ofHom (expansionAlong q.hom v),
    CommAlgCat.hom_ext (AlgHom.ext (fst_expansionAlong q.hom v)),
    (snd_expansionAlong q.hom v s).trans ((congrArg q.hom hD).trans (map_one q.hom))⟩

/-- The values at the points of an affine open. -/
theorem curveValue_openPoint (hV : IsAffineOpen V)
    (h : ⊤ ≤ (SmoothCrystalsLight.openPoint hV).left ⁻¹ᵁ V) (a : Γ(X.left, V)) :
    curveValue (R := .of k Γ(X.left, V)) (SmoothCrystalsLight.openPoint hV) h a = a := by
  have h₁ : hV.fromSpec.appLE V ⊤ h = (Scheme.ΓSpecIso Γ(X.left, V)).inv := by
    refine (congrArg (· ≫ _) hV.fromSpec_app_self).trans ((Category.assoc _ _ _).trans ?_)
    rw [← Functor.map_comp]
    exact (congrArg (_ ≫ ·) ((Spec Γ(X.left, V)).presheaf.map_id _)).trans (Category.comp_id _)
  refine (congrArg (fun f => (Scheme.ΓSpecIso Γ(X.left, V)).hom.hom (f.hom a)) h₁).trans ?_
  exact congrArg (fun f => f.hom a) (Scheme.ΓSpecIso Γ(X.left, V)).inv_hom_id

end SatakeTheory.MainEquivalence

end
