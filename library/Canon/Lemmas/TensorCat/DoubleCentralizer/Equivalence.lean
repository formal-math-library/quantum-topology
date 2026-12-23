/-
Morita invariance of the Drinfeld centre: the centre of a fusion category is braided equivalent
to the centre of a dual category with the reversed tensor product.
-/
import Canon.Lemmas.Ostrik.Representable
import Canon.Lemmas.TensorCat.DoubleCentralizer.CenterFunctor
import Canon.Lemmas.TensorCat.DoubleCentralizer.Commutant
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.DrinfeldCenter

/-!
# The centre of a fusion category is the centre of its dual

Let `C` be a fusion category over an algebraically closed field and `M` a semisimple module
category over `C` that has a nonzero object `m`. The functor
`TensorCat.DoubleCentralizer.centerFunctor` from the centre of `C` to the centre of the dual
category with the reversed tensor product is a braided equivalence:

* `TensorCat.DoubleCentralizer.isEquivalence_centerFunctor`: the functor is an equivalence, as
  soon as the unit `𝟙_ C ⟶ Hom(m, m)` has a retraction and idempotents split in `C`;
* `TensorCat.DoubleCentralizer.exists_retraction_unit`: it has one, as the unit object is simple;
* `TensorCat.DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop`: the braided
  equivalence, for the linear structures of the centres of this library.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat.DoubleCentralizer

/-- Equal morphisms of the reversed dual category have equal components. -/
theorem natTrans_app_congr {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] {X Y : (ModuleEnd k C M)ᴹᵒᵖ} {f g : X ⟶ Y} (h : f = g) (n : M) :
    (ModuleEnd.natTrans f.unmop).app n = (ModuleEnd.natTrans g.unmop).app n := by
  rw [h]

section Equivalence

variable {k : Type w} [Ring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- **The centre and the double centralizer property.** For an action with the double centralizer
property the centre of `C` is the centre of the dual category with the reversed tensor product. -/
theorem IsDoubleCentralizer.isEquivalence_centerFunctor (h : IsDoubleCentralizer k C M) :
    (centerFunctor k C M).IsEquivalence :=
  have : (centerFunctor k C M).Faithful := ⟨fun {X Y f g} h' => Center.ext _ _ (h.hom_ext
    fun n => natTrans_app_congr (congrArg Center.Hom.f h') n)⟩
  have : (centerFunctor k C M).Full := by
    refine ⟨fun {X Y} f => ?_⟩
    let η : ∀ n : M, X.1 ⊙ₗ n ⟶ Y.1 ⊙ₗ n := (ModuleEnd.natTrans f.f.unmop).app
    obtain ⟨φ, hφ⟩ := h.exists_hom η
      (fun g => (ModuleEnd.natTrans f.f.unmop).naturality g)
      (fun H n => natTrans_app_congr (f.comm (mop H)) n)
    have hcomm : ∀ c : C, φ ▷ c ≫ (Y.2.β c).hom = (X.2.β c).hom ≫ c ◁ φ := by
      intro c
      refine h.hom_ext fun n => ?_
      have hη : (centerAction X c n).inv ≫ c ⊴ₗ η n = η (c ⊙ₗ n) ≫ (centerAction Y c n).inv :=
        ModuleEnd.δₗ_natTrans f.f.unmop c n
      rw [← hφ, ← hφ, centerAction_inv, centerAction_inv] at hη
      simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
        Category.assoc]
      rw [← cancel_epi (αₗ X.1 c n).inv, Iso.inv_hom_id_assoc]
      simp only [Category.assoc] at hη
      rw [reassoc_of% hη]
      simp
    exact ⟨⟨φ, hcomm⟩, Center.ext _ _ (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext hφ))⟩
  have : (centerFunctor k C M).EssSurj := by
    refine ⟨fun Y => ?_⟩
    let γ : ∀ H : ModuleEnd k C M, H ⊗ Y.1.unmop ≅ Y.1.unmop ⊗ H :=
      fun H => (Y.2.β (mop H)).unmop
    obtain ⟨Z, e, he⟩ := h.exists_centerObj_iso Y.1.unmop γ
      (fun g => congrArg Quiver.Hom.unmop (Y.2.naturality g.mop))
      (fun H H' n => by
        have hm : swapApp Y.1.unmop γ (H ⊗ H') n =
            𝟙 _ ≫ H.toFunctor.map (swapApp Y.1.unmop γ H' n) ≫ 𝟙 _ ≫
              swapApp Y.1.unmop γ H (H'.toFunctor.obj n) ≫ 𝟙 _ :=
          natTrans_app_congr (Y.2.monoidal (mop H') (mop H)) n
        rw [hm]
        simp)
    let f : (centerFunctor k C M).obj Z ⟶ Y :=
      ⟨e.hom.mop, fun U => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n => he U.unmop n)⟩
    have : IsIso f.f := inferInstanceAs (IsIso e.hom.mop)
    exact ⟨Z, ⟨Center.isoMk f⟩⟩
  { }

end Equivalence

section Retraction

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [IsIdempotentComplete C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsLocallyFinite k M]
  [IsSemisimple M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
  {m : M} (ih : ∀ p : M, InternalHom C m p) {u' : (ih m).obj ⟶ 𝟙_ C}
  (hu : (ih m).unit ≫ u' = 𝟙 _)

include hu in
/-- **Double centralizer theorem.** The centre of `C` is the centre of the dual category with
the reversed tensor product. -/
theorem isEquivalence_centerFunctor : (centerFunctor k C M).IsEquivalence :=
  (isDoubleCentralizer ih hu).isEquivalence_centerFunctor

end Retraction

section Fusion

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]

include k in
/-- In a category acted on by a fusion category the unit of the internal endomorphisms of a
nonzero object has a retraction: it is a nonzero morphism out of a simple unit object, so a
split monomorphism in a semisimple category. -/
theorem exists_retraction_unit {m : M} (hm : ¬ IsZero m) (ih : ∀ p : M, InternalHom C m p) :
    ∃ u' : (ih m).obj ⟶ 𝟙_ C, (ih m).unit ≫ u' = 𝟙 _ := by
  have : HasKernels C := IsLocallyFinite.hasKernels k C
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hne : (ih m).unit ≠ 0 := by
    intro h0
    apply hm
    rw [IsZero.iff_id_eq_zero]
    have h := (ih m).unit_ev
    have hz : (0 : 𝟙_ C ⟶ (ih m).obj) ⊵ₗ m = 0 :=
      haveI : (actionRight C m).Additive :=
        ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
      (actionRight C m).map_zero _ _
    rw [h0, hz, zero_comp] at h
    rw [← (λₗ[C] m).inv_hom_id, ← h, comp_zero]
  obtain ⟨t, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k (ih m).obj
  obtain ⟨i, hi⟩ : ∃ i, (ih m).unit ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra! h
    apply hne
    calc (ih m).unit = (ih m).unit ≫ e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          rw [IsBilimit.total hb]
          simp
      _ = ∑ i, ((ih m).unit ≫ e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 0 := by simp only [h, zero_comp, Finset.sum_const_zero]
  have := hS i
  have : IsIso ((ih m).unit ≫ e.hom ≫ b.π i) := isIso_of_hom_simple hi
  exact ⟨e.hom ≫ b.π i ≫ inv ((ih m).unit ≫ e.hom ≫ b.π i), by
    simpa only [Category.assoc] using IsIso.hom_inv_id ((ih m).unit ≫ e.hom ≫ b.π i)⟩

variable (C M) in
omit [IsFusion k C] in
/-- The monoidal opposite of the dual category has bilinear tensor product. -/
theorem monoidalPreadditive_moduleEnd_mop : MonoidalPreadditive (ModuleEnd k C M)ᴹᵒᵖ where
  whiskerLeft_zero {X Y Z} := Quiver.Hom.unmop_inj
    (MonoidalPreadditive.zero_whiskerRight (X := X.unmop) (Y := Y.unmop) (Z := Z.unmop))
  zero_whiskerRight {X Y Z} := Quiver.Hom.unmop_inj
    (MonoidalPreadditive.whiskerLeft_zero (X := X.unmop) (Y := Y.unmop) (Z := Z.unmop))
  whiskerLeft_add f g := Quiver.Hom.unmop_inj
    (MonoidalPreadditive.add_whiskerRight f.unmop g.unmop)
  add_whiskerRight f g := Quiver.Hom.unmop_inj
    (MonoidalPreadditive.whiskerLeft_add f.unmop g.unmop)

variable (C M) in
omit [IsFusion k C] in
/-- The monoidal opposite of the dual category has linear tensor product. -/
theorem monoidalLinear_moduleEnd_mop :
    haveI := monoidalPreadditive_moduleEnd_mop k C M
    MonoidalLinear k (ModuleEnd k C M)ᴹᵒᵖ :=
  letI := monoidalPreadditive_moduleEnd_mop k C M
  { whiskerLeft_smul := fun X {_ _} r f => Quiver.Hom.unmop_inj
      (MonoidalLinear.smul_whiskerRight r f.unmop X.unmop)
    smul_whiskerRight := fun r {_ _} f X => Quiver.Hom.unmop_inj
      (MonoidalLinear.whiskerLeft_smul X.unmop r f.unmop) }

variable (C M) in
/-- **Morita invariance of the Drinfeld centre.** For a fusion category `C` and a semisimple
module category `M` with a nonzero object `m`, the centre of `C` is braided equivalent to the
centre of the dual category of `M` with the reversed tensor product. -/
theorem isBraidedEquivalent_center_moduleEnd_mop [IsAlgClosed k] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsLocallyFinite k M] [IsSemisimple M] (m : M) (hm : ¬ IsZero m) :
    haveI := monoidalPreadditive_moduleEnd_mop k C M
    haveI := monoidalLinear_moduleEnd_mop k C M
    IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter (ModuleEnd k C M)ᴹᵒᵖ) := by
  have := monoidalPreadditive_moduleEnd_mop k C M
  have := monoidalLinear_moduleEnd_mop k C M
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : ∀ X : C, PreservesFiniteColimits (actionLeft M X) := fun X =>
    TensorCat.preservesFiniteColimits_actionLeft M X
  have : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have ih : ∀ p : M, InternalHom C m p := fun p => (nonempty_internalHom k m p).some
  obtain ⟨u', hu⟩ := exists_retraction_unit k hm ih
  let F : DrinfeldCenter C ⥤ DrinfeldCenter (ModuleEnd k C M)ᴹᵒᵖ := centerFunctor k C M
  let _ : F.Braided := centerFunctorBraided k C M
  have : F.IsEquivalence := isEquivalence_centerFunctor k ih hu
  have : F.Additive := ⟨fun {X Y f g} => Center.ext _ _ (Quiver.Hom.unmop_inj
    (ModuleEnd.hom_ext fun n => ActionLinear.add_actionHomLeft (k := k) f.f g.f n))⟩
  have : F.Linear k := ⟨fun {X Y} f r => Center.ext _ _ (Quiver.Hom.unmop_inj
    (ModuleEnd.hom_ext fun n => ActionLinear.smul_actionHomLeft (k := k) r f.f n))⟩
  exact ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩

end Fusion

end TensorCat.DoubleCentralizer
