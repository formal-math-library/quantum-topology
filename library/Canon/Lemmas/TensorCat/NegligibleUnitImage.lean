/-
Objects that a functor sends to the unit, read modulo the negligible morphisms.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.NegligibleKernel
import Canon.Lemmas.TensorCat.QuotientTraceRepresentative
import Canon.TensorCat.Invertible
import Canon.TensorCat.Modular
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal

/-!
# Objects sent to the unit object

Let `F : C ⥤ D` be a braided linear functor that preserves the twists and kills only the zero
endomorphism of the unit, and let `I` be a tensor ideal of `C` containing the morphisms that `F`
kills, but not the identity of the unit.  If `F` sends `A` to the unit object then the class of
`A` modulo `I` is invertible and transparent, of dimension `1` and with trivial twist
(`TensorCat.unit_image_quotient`).  The ideal of negligible morphisms is one such.
-/

open CategoryTheory MonoidalCategory

universe w v v' u u'

namespace TensorCat

section Unit

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Of two composites of morphisms between the unit and an object isomorphic to it, one is the
identity when the other is. -/
theorem comp_eq_id_of_iso_unit {W : D} (i : W ≅ 𝟙_ D) {u : 𝟙_ D ⟶ W} {r : W ⟶ 𝟙_ D}
    (h : u ≫ r = 𝟙 (𝟙_ D)) : r ≫ u = 𝟙 W := by
  have hcomm : ∀ f g : 𝟙_ D ⟶ 𝟙_ D, f ≫ g = g ≫ f := fun f g => by
    have hl : ∀ a : 𝟙_ D ⟶ 𝟙_ D, 𝟙_ D ◁ a ≫ (λ_ _).hom = (λ_ _).hom ≫ a := leftUnitor_naturality
    have hr : ∀ a : 𝟙_ D ⟶ 𝟙_ D, a ▷ 𝟙_ D ≫ (λ_ _).hom = (λ_ _).hom ≫ a := fun a => by
      rw [unitors_equal, rightUnitor_naturality]
    rw [← cancel_epi (λ_ (𝟙_ D)).hom, ← reassoc_of% hl f, ← hr g, whisker_exchange_assoc, hl f,
      reassoc_of% hr g]
  have hc : (i.inv ≫ r) ≫ (u ≫ i.hom) = (u ≫ i.hom) ≫ (i.inv ≫ r) := hcomm _ _
  rw [Category.assoc, Category.assoc, i.hom_inv_id_assoc, h] at hc
  rw [← cancel_epi i.inv, ← cancel_mono i.hom, Category.assoc, Category.assoc, hc]
  simp

end Unit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  [Preadditive D] [MonoidalPreadditive D] (F : C ⥤ D) [F.Braided] [F.Additive]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

omit [MonoidalPreadditive D] [F.Additive] in
/-- An object sent to the unit has a dimension that is sent to the identity. -/
theorem map_ribbonDim_of_iso_unit (h : PreservesTwist F θ θ') (hθ' : IsTwist θ') {A : C}
    (e : F.obj A ≅ 𝟙_ D) : F.map (ribbonDim θ A) = F.map (𝟙 (𝟙_ C)) := by
  have hd := ribbonDim_map F h A
  rw [ribbonDim_eq_of_iso θ' e, ribbonDim_unit θ' hθ'.app_unit] at hd
  rw [← cancel_epi (Functor.LaxMonoidal.ε F), ← cancel_mono (Functor.OplaxMonoidal.η F),
    Category.assoc, ← hd, F.map_id]
  simp

omit [MonoidalPreadditive D] in
/-- **An object sent to the unit** is invertible and transparent, of dimension `1` and trivial
twist, modulo any tensor ideal that contains the kernel and not the identity of the unit. -/
theorem unit_image_quotient (h : PreservesTwist F θ θ') (hθ' : IsTwist θ') (I : TensorIdeal k C)
    (hI : ∀ {X Y : C} (f : X ⟶ Y), F.map f = 0 → f ∈ I.hom X Y)
    (h1 : 𝟙 (𝟙_ C) ∉ I.hom (𝟙_ C) (𝟙_ C)) {A : C} (e : F.obj A ≅ 𝟙_ D) :
    letI := I.quotientRightRigid
    IsInvertible (I.quotientFunctor.obj A) ∧
      ribbonScalarDim k (TensorIdeal.Quotient.natIsoId I θ) (I.quotientFunctor.obj A) = 1 ∧
      twistScalar k (TensorIdeal.Quotient.natIsoId I θ) (I.quotientFunctor.obj A) = 1 ∧
      BraidedCategory.IsTransparent (I.quotientFunctor.obj A) := by
  let q := I.quotientFunctor
  let _ := I.quotientRightRigid
  have heq : ∀ {X Y : C} {f g : X ⟶ Y}, F.map f = F.map g → q.map f = q.map g := by
    intro X Y f g hfg
    rw [TensorIdeal.quotientFunctor_map_eq_iff]
    exact hI _ (by rw [F.map_sub, hfg, sub_self])
  have hu : 𝟙 (𝟙_ I.Quotient) ≠ 0 := fun h0 => h1
    ((TensorIdeal.quotientFunctor_map_eq_zero_iff I _).1 ((q.map_id (𝟙_ C)).trans h0))
  -- the dual is sent to the unit object too
  let p : ExactPairing (F.obj A) (F.obj (Aᘁ : C)) :=
    Functor.Monoidal.mapExactPairing F A (Aᘁ : C)
  let p' : ExactPairing (F.obj A) (𝟙_ D) := exactPairingCongrLeft e
  let e' : F.obj (Aᘁ : C) ≅ 𝟙_ D := rightDualIso p p'
  -- twist and dimension
  have htw : F.map (θ.hom.app A) = F.map (𝟙 A) := by
    rw [h A, F.map_id]
    have hn : θ'.hom.app (F.obj A) ≫ e.hom = e.hom ≫ θ'.hom.app (𝟙_ D) :=
      (θ'.hom.naturality e.hom).symm
    rw [hθ'.app_unit, Category.comp_id] at hn
    exact (cancel_mono e.hom).1 (hn.trans (Category.id_comp _).symm)
  have hdim : F.map (ribbonDim θ A) = F.map (𝟙 (𝟙_ C)) := map_ribbonDim_of_iso_unit F h hθ' e
  have hdim' : ribbonDim (TensorIdeal.Quotient.natIsoId I θ) (q.obj A) = 𝟙 (𝟙_ I.Quotient) := by
    refine ((congrArg (ribbonTrace (TensorIdeal.Quotient.natIsoId I θ)) (q.map_id A).symm).trans
      (I.ribbonTrace_quotientFunctor_map (TensorIdeal.Quotient.natIsoId I θ) (X' := (Aᘁ : C))
        (𝟙 A) (θ.hom.app A) (β_ A (Aᘁ : C)).hom rfl rfl)).trans ?_
    rw [← ribbonTrace_eq_of_exactPairing θ A (Aᘁ : C) (𝟙 A)]
    exact (heq hdim).trans (q.map_id _)
  refine ⟨?_, ?_, ?_, fun Y => ?_⟩
  · -- the evaluation and the coevaluation become isomorphisms
    let c : 𝟙_ C ⟶ (Aᘁ : C) ⊗ A := η_ A (Aᘁ : C) ≫ θ.hom.app A ▷ _ ≫ (β_ A (Aᘁ : C)).hom
    let d : A ⊗ (Aᘁ : C) ⟶ 𝟙_ C := θ.hom.app A ▷ _ ≫ (β_ A (Aᘁ : C)).hom ≫ ε_ A (Aᘁ : C)
    have hc : c ≫ ε_ A (Aᘁ : C) = ribbonDim θ A := by
      rw [ribbonDim, ribbonTrace_eq_of_exactPairing θ A (Aᘁ : C), Category.id_comp]
      simp [c]
    have hd : η_ A (Aᘁ : C) ≫ d = ribbonDim θ A := by
      rw [ribbonDim, ribbonTrace_eq_of_exactPairing θ A (Aᘁ : C), Category.id_comp]
    have key : ∀ {X Y : C} (iX : F.obj X ≅ 𝟙_ D) (iY : F.obj Y ≅ 𝟙_ D) (u : 𝟙_ C ⟶ X ⊗ Y)
        (r : X ⊗ Y ⟶ 𝟙_ C), u ≫ r = ribbonDim θ A →
        q.map u ≫ q.map r = 𝟙 _ ∧ q.map r ≫ q.map u = 𝟙 _ := by
      intro X Y iX iY u r hur
      let iW : F.obj (X ⊗ Y) ≅ 𝟙_ D :=
        (Functor.Monoidal.μIso F X Y).symm ≪≫ (iX ⊗ᵢ iY) ≪≫ λ_ (𝟙_ D)
      constructor
      · rw [← q.map_comp, hur, heq hdim, q.map_id]
      · rw [← q.map_comp, ← q.map_id]
        refine heq ?_
        have h' : (Functor.LaxMonoidal.ε F ≫ F.map u) ≫ F.map r ≫ Functor.OplaxMonoidal.η F =
            𝟙 (𝟙_ D) := by
          rw [Category.assoc, ← F.map_comp_assoc, hur, hdim, F.map_id]
          simp
        have := comp_eq_id_of_iso_unit iW h'
        simp only [Category.assoc, Functor.Monoidal.η_ε_assoc] at this
        rw [F.map_comp, this, F.map_id]
    obtain ⟨h₁, h₂⟩ := key e' e c (ε_ A (Aᘁ : C)) hc
    obtain ⟨h₃, h₄⟩ := key e e' (η_ A (Aᘁ : C)) d hd
    refine ⟨((q.obj A)ᘁ : I.Quotient), inferInstance, ?_, ?_⟩
    · exact ⟨q.map c, h₂, h₁⟩
    · exact ⟨q.map d, h₃, h₄⟩
  · exact (congrArg (endScalar k) hdim').trans (endScalar_id k hu)
  · have hA : 𝟙 (q.obj A) ≠ 0 := by
      intro h0
      refine hu (hdim'.symm.trans ?_)
      unfold ribbonDim
      rw [h0]
      exact ribbonTrace_zero _ _
    refine (congrArg (endScalar k) ?_).trans (endScalar_id k hA)
    exact (heq htw).trans (q.map_id A)
  · obtain ⟨Y, rfl⟩ : ∃ Y' : C, q.obj Y' = Y := ⟨Y.as, rfl⟩
    change q.map (β_ A Y).hom ≫ q.map (β_ Y A).hom = _
    rw [← q.map_comp]
    refine (heq ?_).trans (q.map_id (A ⊗ Y))
    rw [map_braiding_comp_braiding F A Y, F.map_id]
    have h₁ : (β_ (F.obj A) (F.obj Y)).hom = e.hom ▷ _ ≫ (β_ (𝟙_ D) (F.obj Y)).hom ≫ _ ◁ e.inv := by
      rw [BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp, e.hom_inv_id]
      simp
    have h₂ : (β_ (F.obj Y) (F.obj A)).hom = _ ◁ e.hom ≫ (β_ (F.obj Y) (𝟙_ D)).hom ≫ e.inv ▷ _ := by
      rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight, e.hom_inv_id]
      simp
    rw [h₁, h₂, braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp

end TensorCat
