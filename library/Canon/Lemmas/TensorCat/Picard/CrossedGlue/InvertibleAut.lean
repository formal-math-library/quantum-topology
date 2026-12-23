/-
The invertible objects of a non-degenerate braided fusion category as automorphisms of the
identity in the categorical group of braided autoequivalences.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Sinh
import Canon.Lemmas.TensorCat.Picard.MonoidalAutomorphisms
import Canon.Lemmas.TensorCat.UniversalGrading.InvertibleDual
import Canon.TensorCat.Picard.BraidedAutGroup

/-!
# `π₁ Aut^br(C)` is the group of invertible objects

* `TensorCat.monodromyAut`: the monoidal automorphism of the identity that an invertible object
  defines by the double braiding.
* `TensorCat.exists_units_mulEquiv_aut_unit`: in a non-degenerate braided fusion category this is
  an isomorphism onto `Aut (𝟙_ Aut^br(C))`, equivariant for braided autoequivalences.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup BraidedEquivalenceGroupoid

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {x : C}

/-- Whiskering with an invertible object on the right is bijective on morphisms. -/
theorem whiskerRight_bijective_of_isInvertible (hx : IsInvertible x) (a b : C) :
    Function.Bijective fun f : a ⟶ b => f ▷ x := by
  obtain ⟨y, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff x).1 hx
  have := isEquivalence_tensorLeft_of_tensorIso e₁ e₂
  have : (tensorRight x).IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight x)
  exact ⟨fun f f' h => (tensorRight x).map_injective h, (tensorRight x).map_surjective⟩

variable (hx : IsInvertible x)

/-- The endomorphism whose whiskering with an invertible object is the double braiding with it. -/
def monodromyApp (z : C) : z ⟶ z :=
  ((whiskerRight_bijective_of_isInvertible hx z z).2 ((β_ z x).hom ≫ (β_ x z).hom)).choose

theorem monodromyApp_whiskerRight (z : C) :
    monodromyApp hx z ▷ x = (β_ z x).hom ≫ (β_ x z).hom :=
  ((whiskerRight_bijective_of_isInvertible hx z z).2 ((β_ z x).hom ≫ (β_ x z).hom)).choose_spec

instance isIso_monodromyApp (z : C) : IsIso (monodromyApp hx z) := by
  obtain ⟨g, hg⟩ := (whiskerRight_bijective_of_isInvertible hx z z).2
    ((β_ x z).inv ≫ (β_ z x).inv)
  refine ⟨g, (whiskerRight_bijective_of_isInvertible hx z z).1 ?_,
    (whiskerRight_bijective_of_isInvertible hx z z).1 ?_⟩ <;>
    simp only [comp_whiskerRight, monodromyApp_whiskerRight, id_whiskerRight] <;>
    rw [show g ▷ x = (β_ x z).inv ≫ (β_ z x).inv from hg] <;> simp

/-- The monoidal automorphism of the identity that an invertible object defines by the double
braiding. -/
def monodromyAut : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (fun z => (@asIso _ _ z z (monodromyApp hx z) (isIso_monodromyApp hx z) :)) fun {z z'} f =>
    (whiskerRight_bijective_of_isInvertible hx z z').1 (by
      simp [comp_whiskerRight, monodromyApp_whiskerRight])

instance monodromyAut_isMonoidal : NatTrans.IsMonoidal (monodromyAut hx).hom where
  unit := by
    refine (Category.id_comp _).trans ((whiskerRight_bijective_of_isInvertible hx _ _).1 ?_)
    change monodromyApp hx (𝟙_ C) ▷ x = 𝟙 (𝟙_ C) ▷ x
    rw [monodromyApp_whiskerRight]
    simp
  tensor z z' := by
    change 𝟙 (z ⊗ z') ≫ monodromyApp hx (z ⊗ z') =
      (monodromyApp hx z ⊗ₘ monodromyApp hx z') ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    refine (whiskerRight_bijective_of_isInvertible hx _ _).1 ?_
    change monodromyApp hx (z ⊗ z') ▷ x = (monodromyApp hx z ⊗ₘ monodromyApp hx z') ▷ x
    rw [monodromyApp_whiskerRight, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom, MonoidalCategory.tensorHom_def, comp_whiskerRight]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, ← monodromyApp_whiskerRight hx z]
    rw [whisker_assoc z (monodromyApp hx z') x, monodromyApp_whiskerRight hx z',
      associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
      ← associator_naturality_left_assoc]
    simp

/-- The double braidings with two invertible objects compose to that with their product. -/
theorem monodromyApp_comp {y : C} (hy : IsInvertible y) (z : C) :
    monodromyApp hy z ≫ monodromyApp hx z = monodromyApp (hx.tensor hy) z := by
  refine (whiskerRight_bijective_of_isInvertible (hx.tensor hy) z z).1 ?_
  change (monodromyApp hy z ≫ monodromyApp hx z) ▷ (x ⊗ y) =
    monodromyApp (hx.tensor hy) z ▷ (x ⊗ y)
  rw [monodromyApp_whiskerRight, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_hom]
  have h : (β_ z x).hom ▷ y ≫ (α_ x z y).hom ≫ x ◁ ((β_ z y).hom ≫ (β_ y z).hom) =
      (monodromyApp hy z ▷ x ≫ (β_ z x).hom) ▷ y ≫ (α_ x z y).hom := by
    rw [← monodromyApp_whiskerRight hy z, BraidedCategory.braiding_naturality_left,
      comp_whiskerRight, Category.assoc, associator_naturality_middle]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc] at h ⊢
  rw [reassoc_of% h]
  simp only [whiskerRight_tensor, comp_whiskerRight, monodromyApp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The double braiding does not depend on the object up to isomorphism. -/
theorem monodromyApp_congr {y : C} (e : x ≅ y) (hy : IsInvertible y) (z : C) :
    monodromyApp hx z = monodromyApp hy z := by
  refine (whiskerRight_bijective_of_isInvertible hx z z).1 ?_
  change monodromyApp hx z ▷ x = monodromyApp hy z ▷ x
  rw [monodromyApp_whiskerRight, ← cancel_mono (z ◁ e.hom), ← whisker_exchange,
    monodromyApp_whiskerRight]
  simp

end Braided

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

variable (k) in
/-- The automorphism of the unit of `Aut^br(C)` that an invertible object defines. -/
def monodromyUnitAut {x : C} (hx : IsInvertible x) : Aut (𝟙_ (BraidedAutGroupoid k C)) :=
  BraidedEquivalenceGroupoid.isoMk (F := 𝟙_ (BraidedAutGroupoid k C))
    (G := 𝟙_ (BraidedAutGroupoid k C)) (monodromyAut hx) (monodromyAut_isMonoidal hx)

omit [IsAlgClosed k] [CharZero k] [IsFusion k C] in
/-- The double braiding with an invertible object is carried by a braided autoequivalence to the
double braiding with its image. -/
theorem map_monodromyApp {x y : C} (hx : IsInvertible x) (hy : IsInvertible y)
    (F : BraidedAutGroupoid k C) (e : F.of.obj.toFunctor.obj x ≅ y) (z : C) :
    F.of.obj.toFunctor.map (monodromyApp hx z) = monodromyApp hy (F.of.obj.toFunctor.obj z) := by
  obtain ⟨⟨_, _⟩, -, -, hβ⟩ := F.of.property
  rw [← monodromyApp_congr (hy.of_iso e.symm) e hy]
  refine (whiskerRight_bijective_of_isInvertible (hy.of_iso e.symm) _ _).1 ?_
  change F.of.obj.toFunctor.map (monodromyApp hx z) ▷ F.of.obj.toFunctor.obj x =
    monodromyApp (hy.of_iso e.symm) (F.of.obj.toFunctor.obj z) ▷ F.of.obj.toFunctor.obj x
  rw [monodromyApp_whiskerRight, ← cancel_mono (μ F.of.obj.toFunctor z x),
    Functor.LaxMonoidal.μ_natural_left, monodromyApp_whiskerRight, Functor.map_comp,
    ← Category.assoc, hβ, Category.assoc, hβ, ← Category.assoc]

/-- **The invertible objects of a non-degenerate braided fusion category are the automorphisms of
the unit of `Aut^br(C)`**, by the double braiding, equivariantly. -/
theorem exists_units_mulEquiv_aut_unit (hC : HasTrivialMugerCenter C) :
    Finite (Skeleton C)ˣ ∧ (∀ a b : (Skeleton C)ˣ, a * b = b * a) ∧
      ∃ Φ : (Skeleton C)ˣ ≃* Aut (𝟙_ (BraidedAutGroupoid k C)),
        (∀ (a : (Skeleton C)ˣ) (x : C), toSkeleton x = a → ∀ X : C,
          ((Φ a).hom.iso.hom.hom.hom.app X : X ⟶ X) ▷ x = (β_ X x).hom ≫ (β_ x X).hom) ∧
        ∀ (F : BraidedAutGroupoid k C) (a b : (Skeleton C)ˣ) (x : C),
          toSkeleton x = a → toSkeleton (F.of.obj.toFunctor.obj x) = b →
            conjHom (toSkeleton F) (Φ a) = Φ b := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hrep : ∀ (a : (Skeleton C)ˣ) (x : C), toSkeleton x = a → IsInvertible x := fun a x h =>
    (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 (h ▸ a.isUnit))
  have hout : ∀ a : (Skeleton C)ˣ, IsInvertible ((fromSkeleton C).obj a.1) := fun a =>
    hrep a _ (toSkeleton_fromSkeleton_obj _)
  have happ : ∀ (a : (Skeleton C)ˣ) (x : C) (h : toSkeleton x = a) (z : C),
      monodromyApp (hout a) z = monodromyApp (hrep a x h) z := fun a x h z =>
    monodromyApp_congr _ (_root_.Quotient.exact
      ((toSkeleton_fromSkeleton_obj a.1).trans h.symm)).some _ z
  let φ : (Skeleton C)ˣ →* Aut (𝟙_ (BraidedAutGroupoid k C)) :=
    MonoidHom.mk' (fun a => monodromyUnitAut k (hout a)) fun a b => by
      refine Iso.ext (BraidedEquivalenceGroupoid.hom_ext fun z => ?_)
      refine (happ (a * b) ((fromSkeleton C).obj a.1 ⊗ (fromSkeleton C).obj b.1) ?_ z).trans
        (monodromyApp_comp (hout a) (hout b) z).symm
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj,
        Units.val_mul]
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).2 fun a ha => ?_
    have hz : ∀ z, monodromyApp (hout a) z = 𝟙 z := fun z => congrArg
      (fun e : Aut (𝟙_ (BraidedAutGroupoid k C)) =>
        ((e.hom.iso.hom.hom.hom.app z) : z ⟶ z)) ha
    obtain ⟨i⟩ := nonempty_iso_unit_of_invertible_transparent k hC (hout a) fun z _ => by
      have h := monodromyApp_whiskerRight (hout a) z
      rw [hz, id_whiskerRight] at h
      change (β_ _ z).hom ≫ (β_ z _).hom = 𝟙 _
      rw [← cancel_epi (β_ z ((fromSkeleton C).obj a.1)).hom, ← Category.assoc, ← h]
      simp
    refine Units.ext ?_
    rw [← toSkeleton_fromSkeleton_obj a.1, congr_toSkeleton_of_iso i]
    exact Skeleton.one_eq.symm
  have hsurj : Function.Surjective φ := fun A => by
    let σ : 𝟭 C ≅ 𝟭 C :=
      ⟨A.inv.iso.hom.hom.hom, A.hom.iso.hom.hom.hom,
        congrArg (fun f : 𝟙_ (BraidedAutGroupoid k C) ⟶ 𝟙_ _ => f.iso.hom.hom.hom) A.inv_hom_id,
        congrArg (fun f : 𝟙_ (BraidedAutGroupoid k C) ⟶ 𝟙_ _ => f.iso.hom.hom.hom) A.hom_inv_id⟩
    have : NatTrans.IsMonoidal σ.hom := A.inv.iso.hom.hom.isMonoidal
    obtain ⟨g, hg, h⟩ := exists_invertible_of_monoidalAut k hC σ
    let a : (Skeleton C)ˣ :=
      ((isUnit_toSkeleton_iff g).2 ((exists_exactPairing_isIso_iff g).1 hg)).unit
    refine ⟨a, Iso.ext (BraidedEquivalenceGroupoid.hom_ext fun z => ?_)⟩
    refine (happ a g rfl z).trans ((whiskerRight_bijective_of_isInvertible hg z z).1 ?_)
    change monodromyApp (hrep a g rfl) z ▷ g = σ.inv.app z ▷ g
    have hg' : monodromyApp (hrep a g rfl) z ▷ g = (β_ z g).hom ≫ (β_ g z).hom :=
      monodromyApp_whiskerRight _ z
    have : IsIso (σ.hom.app z ▷ g) := inferInstance
    rw [← cancel_epi (σ.hom.app z ▷ g), ← comp_whiskerRight, ← comp_whiskerRight,
      Iso.hom_inv_id_app, comp_whiskerRight, hg', h]
    simp
  refine ⟨finite_units_skeleton k, fun a b => mul_comm a b,
    MulEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun a x h z => ?_, fun F a b x hxa hxb => ?_⟩
  · refine (congrArg (fun f => f ▷ x) (happ a x h z)).trans ?_
    exact monodromyApp_whiskerRight _ z
  · refine (conjHom_toSkeleton F).symm ▸ conj_eq_iff.2
      (Iso.ext (BraidedEquivalenceGroupoid.hom_ext fun z => ?_))
    change 𝟙 _ ≫ monodromyApp (hout b) (F.of.obj.toFunctor.obj z) ≫ 𝟙 _ =
      𝟙 _ ≫ F.of.obj.toFunctor.map (monodromyApp (hout a) z) ≫ 𝟙 _
    rw [happ a x hxa, happ b _ hxb]
    simp only [Category.id_comp, Category.comp_id]
    exact (map_monodromyApp (hrep a x hxa) (hrep b _ hxb) F (Iso.refl _) z).symm

end Fusion

end TensorCat
