import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicSummand
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.Covectors

/-!
# Covectors of a summand of a crystal

Let an algebra `B` act on a crystal and a smaller algebra `A` on a summand.  Then the covectors of
the summand at geometric points are covectors of the crystal.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.exists_of_retract`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {F G : StableHomotopy (isStableCategory_qcoh X.deRham)}
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B] [Algebra.FiniteType A B] {α : A →ₐ[k] End F}
  {β : B →ₐ[k] End G} {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x}

/-- **The covectors of a summand with fewer endomorphisms.**  The crystal `F`, on which `A` acts, is
a summand of `G`, on which a larger algebra `B` acts, and elements of `B` are projected to elements
of `A`.  Then the covectors of `F` are covectors of `G`. -/
theorem IsCharacteristic.exists_of_retract (ι : F ⟶ G) (π : G ⟶ F)
    (hι : ∀ a, α a ≫ ι = ι ≫ β (algebraMap A B a)) (hπ : ∀ a, β (algebraMap A B a) ≫ π = π ≫ α a)
    (ρ : B →ₗ[A] A) (hρ : ρ 1 = 1) (h : ∀ b, ι ≫ β b ≫ π = α (ρ b)) (hx : IsField (X.p.obj x))
    (hx' : letI := hx.toField; IsAlgClosed (X.p.obj x)) {ξ : Covector x}
    (hξ : IsCharacteristic α χ ξ) : ∃ χ' : B →ₐ[k] X.p.obj x,
      χ'.comp (IsScalarTower.toAlgHom k A B) = χ ∧ IsCharacteristic β χ' ξ := by
  obtain ⟨w, hw, n, c, g, _, i, hc⟩ := hξ
  let _ := hx.toField
  let T := chartCohomology w i
  obtain ⟨q, hq, hqc⟩ := c.exists_isCharacteristic_of_retract (α := chartAction α c i)
    (β := chartAction β c i) (T.map ι) (T.map π)
    (fun a => (T.map_comp _ _).symm.trans ((congrArg T.map (hι a)).trans (T.map_comp _ _)))
    (fun a => (T.map_comp _ _).symm.trans ((congrArg T.map (hπ a)).trans (T.map_comp _ _))) ρ hρ
    (fun b => ((T.map_comp _ _).trans (congrArg (T.map ι ≫ ·) (T.map_comp _ _))).symm.trans
      (congrArg T.map (h b))) hc
  have hA (a : A) (r : X.p.obj w) : q (algebraMap A B a ⊗ₜ r) = χ a * (X.p.map g).hom r :=
    (DFunLike.congr_fun hq (a ⊗ₜ r)).trans (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _)
  let χ' : B →ₐ[k] X.p.obj x :=
    { q.comp (Algebra.TensorProduct.includeLeftRingHom) with
      commutes' := fun r => by
        have h1 := hA (algebraMap k A r) 1
        rw [map_one, mul_one, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] at h1
        exact h1 }
  refine ⟨χ', AlgHom.ext fun a => ?_, w, hw, n, c, g, ‹_›, i, ?_⟩
  · exact (hA a 1).trans (by rw [map_one, mul_one])
  · have h1 : (Algebra.TensorProduct.productMap χ' (X.p.map g).hom).toRingHom = q := by
      refine RingHom.ext fun z => ?_
      induction z with
      | zero => rw [map_zero, map_zero]
      | add y z hy hz => rw [map_add, map_add, hy, hz]
      | tmul b r =>
        have h2 := hA 1 r
        rw [map_one, map_one, one_mul] at h2
        have h3 : b ⊗ₜ[k] r = (b ⊗ₜ 1) * (1 ⊗ₜ r) := by simp
        rw [h3, map_mul q, h2, ← h3]
        exact Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
    rw [h1]
    exact hqc

end SatakeTheory.CoarseFunctor.Joint
