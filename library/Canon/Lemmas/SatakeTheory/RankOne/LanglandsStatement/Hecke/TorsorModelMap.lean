import Canon.ClassicalLanglands.TorsorMap
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SchemeTorsor.Order

/-!
# Maps of affine torsors and maps of their models

A map of torsors over a map of affine bases is the same as an equivariant map of their algebras
over the map of rings, and such a map exhibits the algebra of the source as the base change of
that of the target.

## Main results

* `AlgebraicGeometry.SchemeTorsor.IsModel.exists_algHom_of_mapOver`
* `AlgebraicGeometry.SchemeTorsor.IsModel.exists_mapOver_of_algHom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv Limits
open scoped MonObj TensorProduct

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.IsModel

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {S : Type u} [CommRing S] [Algebra k S] {R : Type u} [CommRing R] [Algebra k R]
  {A A' : Type u} [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
  [CommRing A'] [Algebra k A'] [Algebra R A'] [IsScalarTower k R A']
  {ρ : RightComodule k H A} {hρ : ρ.IsAlgebraCoaction}
  {ρ' : RightComodule k H A'} {hρ' : ρ'.IsAlgebraCoaction}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of S)).asOver (Spec (.of k)))}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of R)).asOver (Spec (.of k)))}
  {e : P.tot ≅ (Spec (.of A)).asOver (Spec (.of k))}
  {e' : Q.tot ≅ (Spec (.of A')).asOver (Spec (.of k))}

/-- A map of torsors over a map of affine bases comes from an equivariant map of algebras. -/
theorem exists_algHom_of_mapOver (h : IsModel P hρ e) (h' : IsModel Q hρ' e') {j : S →ₐ[k] R}
    (m : MapOver (algHomEquivSpec j) Q P) :
    ∃ φ : A →ₐ[k] A', (∀ s, φ (algebraMap S A s) = algebraMap R A' (j s)) ∧
      ρ.IsEquivariant ρ' φ.toLinearMap ∧ m.hom = e'.hom ≫ algHomEquivSpec φ ≫ e.inv := by
  let φ : A →ₐ[k] A' := algHomEquivSpec.symm (e'.inv ≫ m.hom ≫ e.hom)
  have hm : m.hom = e'.hom ≫ algHomEquivSpec φ ≫ e.inv := by simp [φ]
  refine ⟨φ, ?_, h'.isEquivariant_of_act_comp h φ m.hom hm m.act_hom, hm⟩
  have hφ : φ.comp (IsScalarTower.toAlgHom k S A) = (IsScalarTower.toAlgHom k R A').comp j := by
    apply algHomEquivSpec.injective
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp, ← h.inv_proj, ← h'.inv_proj]
    simp [φ, m.isPullback.w]
  exact DFunLike.congr_fun hφ

/-- An equivariant map of algebras over a map of rings gives a map of torsors. -/
theorem exists_mapOver_of_algHom (h : IsModel P hρ e) (h' : IsModel Q hρ' e') {j : S →ₐ[k] R}
    (φ : A →ₐ[k] A') (hS : ∀ s, φ (algebraMap S A s) = algebraMap R A' (j s))
    (hφ : ρ.IsEquivariant ρ' φ.toLinearMap) :
    ∃ m : MapOver (algHomEquivSpec j) Q P, m.hom = e'.hom ≫ algHomEquivSpec φ ≫ e.inv := by
  let q := e'.hom ≫ algHomEquivSpec φ ≫ e.inv
  have hw : q ≫ P.proj = Q.proj ≫ algHomEquivSpec j := by
    rw [← cancel_epi e'.inv, ← Category.assoc e'.inv Q.proj, h'.inv_proj, ← algHomEquivSpec_comp]
    simp only [q, Category.assoc, Iso.inv_hom_id_assoc, h.inv_proj, ← algHomEquivSpec_comp]
    exact congrArg algHomEquivSpec (AlgHom.ext hS)
  have ha : Q.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act := by
    have : IsIso (lift (fst ((Spec (.of A')).asOver (Spec (.of k)))
        ((Spec (.of H)).asOver (Spec (.of k))) ≫ e'.inv) (snd _ _)) :=
      ⟨lift (fst _ _ ≫ e'.hom) (snd _ _),
        by apply CartesianMonoidalCategory.hom_ext <;> simp,
        by apply CartesianMonoidalCategory.hom_ext <;> simp⟩
    rw [← cancel_epi ((specTensorIso A' H).hom ≫ lift (fst _ _ ≫ e'.inv) (snd _ _))]
    rw [← Category.assoc _ Q.act, Category.assoc (specTensorIso A' H).hom
      (lift (fst _ _ ≫ e'.inv) (snd _ _)) Q.act, h'.act_eq]
    simp only [q, Category.assoc, comp_lift_assoc, lift_fst_assoc, lift_snd,
      specTensorIso_hom_fst_assoc, Iso.inv_hom_id_assoc, specTensorIso_hom_snd]
    rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    refine Eq.trans ?_ (h.lift_act
      ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H).comp φ)
      (toConv Algebra.TensorProduct.includeRight)).symm
    rw [← hρ.act_comp_of_isEquivariant hρ' hφ, ← RightComodule.IsAlgebraCoaction.algHom_eq_act]
  exact ⟨⟨q, isPullback_of_equivariant q hw ha, ha⟩, rfl⟩

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.IsModel
