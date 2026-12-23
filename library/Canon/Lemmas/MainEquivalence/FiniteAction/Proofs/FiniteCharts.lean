import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Crystals
import Canon.Lemmas.MainEquivalence.Families.FamilyModules

/-!
# Crystals on which an algebra acts with finite charts

A commutative algebra `A` acts on a crystal on a prestack. The crystal is finite on charts if its
cohomology on each smooth chart is a finite module over the differential operators with coefficients
in `A`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Joint.HasFiniteCharts`
* `SatakeTheory.CoarseFunctor.Joint.HasFiniteCharts.of_iso`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open ModuleCat (tensorModule tensorModule_tmul_smul)

/-- Isomorphic modules with the same action of an algebra are finite together. -/
theorem ModuleCat.finite_tensorModule_of_iso {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring Λ] [Algebra k Λ] {N N' : ModuleCat.{u} Λ} {β : R →ₐ[k] End N} {β' : R →ₐ[k] End N'}
    (f : N ≅ N') (h : ∀ r, β r ≫ f.hom = f.hom ≫ β' r)
    (hN : letI := tensorModule β; Module.Finite (R ⊗[k] Λ) N) :
    letI := tensorModule β'
    Module.Finite (R ⊗[k] Λ) N' := by
  let := tensorModule β
  let := tensorModule β'
  let g : N →ₗ[R ⊗[k] Λ] N' :=
    { toFun := f.hom.hom
      map_add' := map_add _
      map_smul' a x := by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul r a =>
          rw [tensorModule_tmul_smul, RingHom.id_apply]
          refine Eq.trans ?_ (tensorModule_tmul_smul β' r a _).symm
          rw [← map_smul]
          exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h r)) (a • x)
        | add a b ha hb =>
          rw [add_smul, map_add, ha, hb, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply]
          exact (add_smul _ _ _).symm }
  exact Module.Finite.of_surjective g f.toLinearEquiv.surjective

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {A : Type u} [CommRing A] [Algebra k A]
  {F F' : StableHomotopy (isStableCategory_qcoh X.deRham)}

/-- **Finite on charts**: on smooth charts the cohomology is finite over the differential operators
with coefficients in the algebra that acts. -/
def HasFiniteCharts (α : A →ₐ[k] End F) : Prop :=
  ∀ (w : X.obj) (_ : Algebra.Smooth k (X.p.obj w)) (n : ℕ)
    (_ : CoordinateSystem k (X.p.obj w) (Fin n)) (i : ℤ), X.HasInfinitesimalLifting w →
    letI := tensorModule (chartAction α w i)
    Module.Finite (A ⊗[k] differentialOperators k (X.p.obj w)) ((chartModule w).obj (F⟦i⟧))

/-- **Isomorphic crystals** with the same action are finite on charts together. -/
theorem HasFiniteCharts.of_iso {α : A →ₐ[k] End F} (h : HasFiniteCharts α) (e : F ≅ F')
    {α' : A →ₐ[k] End F'} (he : ∀ a, α a ≫ e.hom = e.hom ≫ α' a) : HasFiniteCharts α' := by
  intro w _ n c i hw
  let T := shiftFunctor _ i ⋙ chartModule w
  exact ModuleCat.finite_tensorModule_of_iso (T.mapIso e) (fun a =>
    (T.map_comp _ _).symm.trans ((congrArg T.map (he a)).trans (T.map_comp _ _)))
    (h w inferInstance n c i hw)

end SatakeTheory.CoarseFunctor.Joint

end
