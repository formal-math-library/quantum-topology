/-
The connected étale algebra of a central functor.
-/
import Canon.Lemmas.TensorCat.CentralAlgebra.Algebra
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.TensorCat.Condensable
import Canon.TensorCat.DrinfeldCenter

/-!
# The connected étale algebra of a central functor

Let `C` be a braided fusion category over an algebraically closed field of characteristic zero,
`D` a fusion category and `G : C ⥤ Z(D)` a braided functor; the composite `F` with the forgetful
functor is then a central functor.  The value `A` at `𝟙` of the right adjoint of `F` is a
connected étale algebra of `C` (Davydov, Müger, Nikshych and Ostrik, Lemma 3.5):
`TensorCat.exists_condensable_of_central`.  Commutativity comes from the half-braidings,
separability from the image of `F`, which is a fusion category, and connectedness from the
simplicity of the unit of `D`.
-/

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- The half-braiding of an object of the centre at itself does not change the square of a
morphism to the unit object. -/
theorem halfBraiding_self_comp_tensorHom (X : DrinfeldCenter D)
    (e : (DrinfeldCenter.forget D).obj X ⟶ 𝟙_ D) :
    (DrinfeldCenter.halfBraiding X ((DrinfeldCenter.forget D).obj X)).hom ≫
        (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom = (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom := by
  have hn := DrinfeldCenter.halfBraiding_naturality X e
  have h1 : (DrinfeldCenter.halfBraiding X (𝟙_ D)).hom =
      (ρ_ ((DrinfeldCenter.forget D).obj X)).hom ≫
        (λ_ ((DrinfeldCenter.forget D).obj X)).inv :=
    HalfBraiding.β_tensorUnit_hom_eq (show Center D from X).2
  rw [h1] at hn
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [← reassoc_of% hn, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
    ← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality]

/-- An algebra `A` with a multiplicative morphism `e : F A ⟶ 𝟙` that detects morphisms into `A`
is commutative when `F` factors through a braided functor to the Drinfeld centre. -/
theorem isCommMonObj_of_central (G : C ⥤ DrinfeldCenter D) [G.Braided] (A : C) [MonObj A]
    (e : (G ⋙ DrinfeldCenter.forget D).obj A ⟶ 𝟙_ D)
    (hinj : ∀ {X : C} (f g : X ⟶ A), (G ⋙ DrinfeldCenter.forget D).map f ≫ e =
      (G ⋙ DrinfeldCenter.forget D).map g ≫ e → f = g)
    (hmul : (G ⋙ DrinfeldCenter.forget D).map μ[A] ≫ e =
      δ (G ⋙ DrinfeldCenter.forget D) A A ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom) :
    IsCommMonObj A where
  mul_comm := by
    apply hinj
    have hβ : (G ⋙ DrinfeldCenter.forget D).map (β_ A A).hom ≫
        δ (G ⋙ DrinfeldCenter.forget D) A A =
        δ (G ⋙ DrinfeldCenter.forget D) A A ≫
          (DrinfeldCenter.halfBraiding (G.obj A) ((G ⋙ DrinfeldCenter.forget D).obj A)).hom := by
      have h : G.map (β_ A A).hom ≫ δ G A A = δ G A A ≫ (β_ (G.obj A) (G.obj A)).hom := by
        rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
          Category.comp_id]
      have h' := congrArg (DrinfeldCenter.forget D).map h
      rw [Functor.map_comp, Functor.map_comp, DrinfeldCenter.forget_map_braiding_hom] at h'
      change (DrinfeldCenter.forget D).map (G.map (β_ A A).hom) ≫
          (DrinfeldCenter.forget D).map (δ G A A) ≫ 𝟙 _ =
        ((DrinfeldCenter.forget D).map (δ G A A) ≫ 𝟙 _) ≫ _
      rw [Category.comp_id]
      exact h'
    rw [Functor.map_comp, Category.assoc, hmul, ← Category.assoc, hβ, Category.assoc]
    refine congrArg (δ (G ⋙ DrinfeldCenter.forget D) A A ≫ ·) ?_
    exact halfBraiding_self_comp_tensorHom (G.obj A) e

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive D] [Linear k D] [IsFusion k D]
  [MonoidalPreadditive D] [MonoidalLinear k D]

omit [MonoidalLinear k C] in
include k in
/-- The algebra `A` that represents `X ↦ Hom(F X, 𝟙)` for the central functor `F` of a braided
functor to the Drinfeld centre of a fusion category is commutative, separable and connected. -/
theorem exists_condensable_of_central [CharZero k] (G : C ⥤ DrinfeldCenter D) [G.Braided]
    [(G ⋙ DrinfeldCenter.forget D).Additive] [(G ⋙ DrinfeldCenter.forget D).Linear k] :
    ∃ (A : C) (_ : MonObj A), IsCondensable k A ∧
      ∀ X : C, Module.finrank k (X ⟶ A) =
        Module.finrank k ((G ⋙ DrinfeldCenter.forget D).obj X ⟶ 𝟙_ D) := by
  let F := G ⋙ DrinfeldCenter.forget D
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  let P : ObjectProperty D := fun Y => ∃ X : C, Nonempty (Retract Y (F.obj X))
  have hP : IsThickMonoidal P := isThickMonoidal_retract_obj F
  have hfus : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
  have hF : ∀ X, P (F.obj X) := fun X => ⟨X, ⟨Retract.refl _⟩⟩
  let F' : C ⥤ P.FullSubcategory := P.lift F hF
  let _ : F'.Monoidal := SubcategoryLift.monoidal P F hF
  have : F'.Additive := SubcategoryLift.additive P F hF
  have : F'.Linear k := SubcategoryLift.linear P F hF
  obtain ⟨A, mA, e, hbij, hmul, -, hsep⟩ := exists_separableAlgebra_of_surjective k F' fun d => by
    obtain ⟨X, ⟨r⟩⟩ := d.property
    exact ⟨X, ObjectProperty.homMk r.i, ObjectProperty.homMk r.r,
      ObjectProperty.hom_ext _ r.retract⟩
  have hbij' : ∀ X : C, Function.Bijective fun g : X ⟶ A => F.map g ≫ e.hom := fun X => by
    refine ⟨fun f g h => (hbij X).1 (ObjectProperty.hom_ext _ h), fun f => ?_⟩
    obtain ⟨g, hg⟩ := (hbij X).2 (ObjectProperty.homMk f)
    exact ⟨g, congrArg InducedCategory.Hom.hom hg⟩
  have heq : ∀ X : C,
      Module.finrank k (X ⟶ A) = Module.finrank k (F.obj X ⟶ 𝟙_ D) := fun X => by
    let l : (X ⟶ A) →ₗ[k] (F.obj X ⟶ 𝟙_ D) :=
      { toFun := fun g => F.map g ≫ e.hom
        map_add' := fun f g => by rw [F.map_add, Preadditive.add_comp]
        map_smul' := fun r f => by rw [F.map_smul, Linear.smul_comp, RingHom.id_apply] }
    exact (LinearEquiv.ofBijective l (hbij' X)).finrank_eq
  refine ⟨A, mA, ⟨isCommMonObj_of_central G A e.hom (fun f g h => (hbij' _).1 h)
    (congrArg InducedCategory.Hom.hom hmul), hsep, ?_⟩, heq⟩
  rw [heq, (Linear.homCongr k (Functor.Monoidal.εIso F).symm (Iso.refl (𝟙_ D))).finrank_eq]
  have := IsLocallyFinite.hasKernels k D
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
  have : Simple (𝟙_ D) := IsFusion.simple_unit k D
  exact finrank_endomorphism_simple_eq_one k (𝟙_ D)

end TensorCat
