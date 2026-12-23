/-
A ribbon finite tensor category with trivial Müger centre is unimodular.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.Setup
import Canon.Lemmas.TensorCat.RadfordFourth.Socle
import Canon.Lemmas.TensorCat.Shimizu.TransparentPairing
import Canon.TensorCat.DistinguishedInvertible
import Canon.TensorCat.Ribbon

/-!
# Trivial Müger centre implies unimodular, for ribbon categories

The twist is an endomorphism of the identity functor, so it commutes with the maps that a Serre
trace attaches to morphisms of projective objects.  Read through the comparison `D ⊗ Qᘁᘁ ≅ S Q`
of a presentation of the unit this says `θ_{D ⊗ X} = D ◁ θ_X`; with the balancing axiom, `D`
centralizes every object.  So if the Müger centre is trivial, `D` is the unit, and the unit is
the socle of its projective cover.

* `TensorCat.IsTwist.app_tensorUnit`: the twist of the unit is the identity.
* `TensorCat.Presentation.twist_tensor_obj`: `θ_{D ⊗ X} = D ◁ θ_X`.
* `TensorCat.Presentation.mugerCenter_obj`: `D` is transparent.
* `TensorCat.isDistinguishedInvertible_unit_of_hasTrivialMugerCenter`: unimodularity.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits ExactPairing

/-- The twist of the unit object is the identity. -/
theorem IsTwist.app_tensorUnit {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) : θ.hom.app (𝟙_ C) = 𝟙 _ := by
  have hn : θ.hom.app (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ θ.hom.app (𝟙_ C) :=
    (θ.hom.naturality _).symm
  rw [h] at hn
  simp only [braiding_tensorUnit_right, Category.assoc,
    MonoidalCategory.tensorHom_def] at hn
  have key : θ.hom.app (𝟙_ C) ≫ θ.hom.app (𝟙_ C) = θ.hom.app (𝟙_ C) := by
    rw [← cancel_epi (λ_ (𝟙_ C)).hom]
    refine Eq.trans ?_ hn
    simp [unitors_equal, unitors_inv_equal]
  rw [← cancel_mono (θ.hom.app (𝟙_ C)), Category.id_comp]
  exact key

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)

namespace Presentation

variable (A : Presentation k C) [EnoughProjectives C]
  (hS : ∀ Q : C, Projective Q → ∃ (Z : C) (t : (Q ⟶ Z) →ₗ[k] k), IsSerreTrace t)

include hθ hS in
/-- The twist of `D ⊗ X` is the twist of `X` beside `D`. -/
theorem twist_tensor_obj (X : C) : θ.hom.app (A.obj ⊗ X) = A.obj ◁ θ.hom.app X := by
  -- at double duals of projective objects
  have hproj : ∀ (Q : C) [Projective Q],
      θ.hom.app (A.obj ⊗ (Qᘁ : C)ᘁ) = A.obj ◁ θ.hom.app ((Qᘁ : C)ᘁ : C) := by
    intro Q hQ
    obtain ⟨Z, t, ht⟩ := hS Q hQ
    have hmap : ht.map ht (θ.hom.app Q) = θ.hom.app Z := (ht.eq_map ht _ fun a => by
      rw [show a ≫ θ.hom.app Z = θ.hom.app Q ≫ a from θ.hom.naturality a]).symm
    let τ : ∀ Y : C, Y ⟶ Y := fun Y => θ.hom.app Y
    have hd : ∀ Y : C, ((τ Y)ᘁ) = τ (Yᘁ : C) := hθ.2
    have h1 : AreMates (τ Q) (τ (Qᘁ : C)) := by
      rw [← hd Q]; exact areMates_rightAdjointMate _
    have h2 : AreMates (τ (Qᘁ : C)) (τ ((Qᘁ : C)ᘁ : C)) := by
      rw [← hd (Qᘁ : C)]; exact areMates_rightAdjointMate _
    have h := A.right_naturality h1 h2 ht ht
    rw [show ht.map ht (τ Q) = θ.hom.app Z from hmap] at h
    have := A.isIso_right Q (Qᘁ : C) ((Qᘁ : C)ᘁ : C) ht
    rw [← cancel_mono (A.right Q (Qᘁ : C) ((Qᘁ : C)ᘁ : C) ht), h]
    exact (θ.hom.naturality _).symm
  -- every object is a quotient of one of them
  have := doubleDualFunctor_isEquivalence (C := C) fun X => ⟨inferInstance⟩
  let R := (doubleDualFunctor C).inv.obj X
  let π : (doubleDualFunctor C).obj (Projective.over R) ⟶ X :=
    (doubleDualFunctor C).map (Projective.π R) ≫
      ((doubleDualFunctor C).asEquivalence.counitIso.app X).hom
  have : Epi ((doubleDualFunctor C).map (Projective.π R)) := (doubleDualFunctor C).map_epi _
  have : Epi π := @epi_comp _ _ _ _ _ _ inferInstance _
    (IsIso.epi_of_iso ((doubleDualFunctor C).asEquivalence.counitIso.app X).hom)
  have : Epi (A.obj ◁ π) := (tensorLeft A.obj).map_epi π
  rw [← cancel_epi (A.obj ◁ π)]
  refine (θ.hom.naturality (A.obj ◁ π)).trans ?_
  have hQ : θ.hom.app (A.obj ⊗ (doubleDualFunctor C).obj (Projective.over R)) =
      A.obj ◁ θ.hom.app ((doubleDualFunctor C).obj (Projective.over R)) := hproj (Projective.over R)
  rw [← MonoidalCategory.whiskerLeft_comp,
    show π ≫ θ.hom.app X = θ.hom.app _ ≫ π from θ.hom.naturality π]
  exact (congrArg (fun e => e ≫ A.obj ◁ π) hQ).trans (MonoidalCategory.whiskerLeft_comp _ _ _).symm

include hθ hS in
/-- The object `D` of a presentation centralizes every object. -/
theorem mugerCenter_obj : mugerCenter C A.obj := by
  intro X _
  have h1 := twist_tensor_obj hθ A hS (𝟙_ C)
  rw [hθ.1.app_tensorUnit, MonoidalCategory.whiskerLeft_id] at h1
  have hD : θ.hom.app A.obj = 𝟙 _ := by
    rw [← cancel_epi (ρ_ A.obj).hom, show (ρ_ A.obj).hom ≫ θ.hom.app A.obj =
      θ.hom.app (A.obj ⊗ 𝟙_ C) ≫ (ρ_ A.obj).hom from θ.hom.naturality _, h1]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have h := twist_tensor_obj hθ A hS X
  rw [hθ.1, hD] at h
  change (β_ A.obj X).hom ≫ (β_ X A.obj).hom = 𝟙 _
  rw [← cancel_mono (A.obj ◁ θ.hom.app X), Category.id_comp, Category.assoc]
  conv_rhs => rw [← h]
  exact congrArg (fun e => (β_ A.obj X).hom ≫ (β_ X A.obj).hom ≫ e) (id_tensorHom _ _).symm

end Presentation

variable [IsFiniteTensorCategory k C] [Simple (𝟙_ C)]

variable (k) in
include k hθ in
/-- In a ribbon finite tensor category with trivial Müger centre the unit is the socle of its
projective cover. -/
theorem isDistinguishedInvertible_unit_of_hasTrivialMugerCenter
    (h : HasTrivialMugerCenter C) : IsDistinguishedInvertible (𝟙_ C) := by
  obtain ⟨P, p, hp⟩ := exists_isUniversalProjectiveCover_of_simple k (𝟙_ C)
  obtain ⟨A, rfl, hA, ι, hι, hess⟩ := exists_presentation k hp
  have : EnoughProjectives C := CategoryTheory.IsFiniteAbelian.enoughProjectives k
  have hS := fun (Q : C) (_ : Projective Q) => exists_isSerreTrace_of_projective k Q
  have hfin := IsFiniteAbelian.finiteDimensional_hom (k := k) (C := C)
  have := A.isIso_coevaluation hS hfin
  have := A.isIso_evaluation hS hfin
  obtain ⟨i, hD, hi, hsoc⟩ := A.exists_socle hA hess
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h _ (mugerCenter_leftDual (Presentation.mugerCenter_obj hθ A hS))
  have hne : ∃ j, b.ι j ≫ e.inv ≠ 0 := by
    by_contra hn
    push Not at hn
    refine id_nonzero (ᘁA.obj : C) ?_
    have h0 : e.inv = 0 := hb.isColimit.hom_ext fun j => by
      exact (hn j.as).trans comp_zero.symm
    rw [← e.hom_inv_id, h0, comp_zero]
  obtain ⟨j, hj⟩ := hne
  have := hD
  have := isIso_of_hom_simple hj
  refine ⟨A.P₀, A.p, hA, (b.ι j ≫ e.inv) ≫ i, inferInstance, fun S s hS' hs => ?_,
    fun D' i' hi' hall => ?_⟩
  · obtain ⟨f, hf⟩ := hsoc S s hS' hs
    exact ⟨f ≫ inv (b.ι j ≫ e.inv), by rw [Category.assoc, IsIso.inv_hom_id_assoc, hf]⟩
  · exact hall (𝟙_ C) _ inferInstance inferInstance

end TensorCat
