import Canon.Lemmas.DerivedGeometry.Covectors.Chart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.Covectors

/-!
# The covectors of a crystal vanish on vertical fields

A covector in the characteristic variety of a module of a crystal on a chart is the value of a
covector of the prestack. A vertical field moves the points of the chart inside their isomorphism
classes, so the covector vanishes on it.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_covector_of_isCharacteristic`: covectors on a chart.
* `SatakeTheory.CoarseFunctor.Joint.sum_eq_zero_of_isVertical`: covectors of a crystal.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] (α : A →ₐ[k] End F)

variable (hX : X.HasFibreProducts) {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
  (hw : X.HasInfinitesimalLifting w) {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n)) {i : ℤ}
  {L : Type u} [Field L] {q : A ⊗[k] X.p.obj w →+* L} {η : Fin n → L}
  (h : c.IsCharacteristic (chartAction α c i) q η)

include hX hw h

/-- **A covector of a module of a crystal** on a chart with values in a field is the value of a
covector of the crystal. -/
theorem exists_covector_of_isCharacteristic : ∃ (x : X.obj) (_ : IsDomain (X.p.obj x))
    (χ : A →ₐ[k] X.p.obj x) (ξ : Covector x) (g : w ⟶ x) (τ : L ≃+* X.p.obj x),
      IsCharacteristic α χ ξ ∧ ξ.coordinates c g = τ ∘ η ∧
        ∀ r, (X.p.map g).hom r = τ (q (1 ⊗ₜ r)) := by
  let _ : Algebra k L := (q.comp (algebraMap k (A ⊗[k] X.p.obj w))).toAlgebra
  let q' : A ⊗[k] X.p.obj w →ₐ[k] L := { q with commutes' := fun _ => rfl }
  obtain ⟨x, g, e, hg⟩ := X.exists_lift_iso w (S := .of k L)
    (CommAlgCat.ofHom (q'.comp Algebra.TensorProduct.includeRight))
  let τ : L ≃ₐ[k] X.p.obj x := CommAlgCat.algEquivOfIso e
  have hgτ (r : X.p.obj w) : (X.p.map g).hom r = τ (q (1 ⊗ₜ r)) := congrArg (fun f => f.hom r) hg
  have hx : IsField (X.p.obj x) := τ.symm.toMulEquiv.isField (Field.toIsField L)
  have : IsDomain (X.p.obj x) := hx.isDomain
  let χ : A →ₐ[k] X.p.obj x := τ.toAlgHom.comp (q'.comp Algebra.TensorProduct.includeLeft)
  have hq : (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom =
      (τ : L →+* X.p.obj x).comp q := by
    refine congrArg AlgHom.toRingHom (a₂ := τ.toAlgHom.comp q') (Algebra.TensorProduct.ext'
      fun a r => ?_)
    rw [Algebra.TensorProduct.productMap_apply_tmul, hgτ]
    refine (map_mul τ (q (a ⊗ₜ 1)) (q (1 ⊗ₜ r))).symm.trans (congrArg τ ?_)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  have h1 : IsChartCharacteristic α χ c g (τ ∘ η) := ⟨inferInstance, i, by
    rw [hq]
    exact (c.isCharacteristic_comp_iff _ τ.injective q η).2 h⟩
  obtain ⟨ξ, hξ, hξ'⟩ := exists_isCharacteristic hX hx hw c g h1
  exact ⟨x, this, χ, ξ, g, τ, hξ, hξ', hgτ⟩

/-- **The covectors of a crystal vanish on vertical fields** of a chart. -/
theorem sum_eq_zero_of_isVertical {D : Derivation k (X.p.obj w) (X.p.obj w)}
    (hD : IsVertical (w := w) D) : ∑ l, q (1 ⊗ₜ D (c.coord l)) * η l = 0 := by
  obtain ⟨x, _, χ, ξ, g, τ, -, hξ, hg⟩ := exists_covector_of_isCharacteristic α hX hw c h
  have h2 := ξ.sum_eq_zero_of_isVertical c g hD
  rw [hξ] at h2
  refine τ.injective ?_
  rw [map_sum, map_zero]
  refine (Finset.sum_congr rfl fun l _ => ?_).trans h2
  rw [map_mul, ← hg]
  rfl

end SatakeTheory.CoarseFunctor.Joint

end
