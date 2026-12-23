import Canon.Lemmas.AffineGroup.Torsor.Descent
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.OfAlgebra
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.InvariantTheory.Comodule.FreeAction

/-!
# Trivialised torsors and torsor orders

Let `S → K` be injective. A torsor on `Spec S` with a section over `Spec K` has an order inside
the functions `K ⊗ H`; this identifies such pairs up to isomorphism with torsor orders, naturally
in `S → K`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv Limits HopfAlgebra
open scoped MonObj TensorProduct

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S : Type u} [CommRing S]
  [Algebra k S]

section Equivariant

variable {A A' : Type u} [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
  {R : Type u} [CommRing R] [Algebra k R]
  [CommRing A'] [Algebra k A'] [Algebra R A'] [IsScalarTower k R A']
  {ρ : RightComodule k H A} {hρ : ρ.IsAlgebraCoaction}
  {ρ' : RightComodule k H A'} {hρ' : ρ'.IsAlgebraCoaction}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of S)).asOver (Spec (.of k)))}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of R)).asOver (Spec (.of k)))}
  {e : P.tot ≅ (Spec (.of A)).asOver (Spec (.of k))}
  {e' : Q.tot ≅ (Spec (.of A')).asOver (Spec (.of k))}

/-- The algebra map of an equivariant map of total spaces is equivariant. -/
theorem IsModel.isEquivariant_of_act_comp (h : IsModel P hρ e) (h' : IsModel Q hρ' e')
    (f : A' →ₐ[k] A) (φ : P.tot ⟶ Q.tot) (hφ : φ = e.hom ≫ algHomEquivSpec f ≫ e'.inv)
    (ha : P.act ≫ φ = lift (fst _ _ ≫ φ) (snd _ _) ≫ Q.act) :
    ρ'.IsEquivariant ρ f.toLinearMap := by
  have h₁ := congrArg (((specTensorIso A H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _)) ≫ ·) ha
  simp only [hφ] at h₁
  rw [← Category.assoc _ P.act, Category.assoc (specTensorIso A H).hom
    (lift (fst _ _ ≫ e.inv) (snd _ _)) P.act, h.act_eq] at h₁
  simp only [Category.assoc, comp_lift_assoc, lift_fst_assoc, lift_snd,
    specTensorIso_hom_fst_assoc, Iso.inv_hom_id_assoc, specTensorIso_hom_snd] at h₁
  rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc,
    show (algHomEquivSpec (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H)) =
      algHomEquivSpec (toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H)).ofConv
      from rfl, h'.lift_act] at h₁
  have h₂ := algHomEquivSpec_inv_injective h₁
  refine LinearMap.ext fun a ↦ Eq.trans ?_ (DFunLike.congr_fun h₂ a).symm
  rw [hρ'.act_apply, LinearMap.comp_apply]
  induction ρ'.coact a using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp
  | add u v hu hv => simp only [map_add, hu, hv]

end Equivariant

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor
