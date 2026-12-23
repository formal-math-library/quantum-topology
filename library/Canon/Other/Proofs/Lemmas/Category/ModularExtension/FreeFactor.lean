import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.FreeCentral
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.ChargeRatio

/-!
# Free modules on one factor over the gluing algebra

Let two extensions map to a category `Q` in which products of their simple objects are the simple
objects, and let `L` be a connected algebra supported on pairs from `B`, with the unit paired only
with the unit. Then each extension stays fully faithful among the free modules over `L`, and no
non-zero map joins two of its free modules across a pair of odd objects.
-/

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace Canon

universe v u v₁ u₁ v₂ u₂

open CentralAlgebra (centralOf)

/-- Morphisms out of the image of an object of a semisimple category agree when they do on the
images of simple classes. -/
theorem map_hom_ext_of_simpleClass {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [IsSemisimpleCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] {X : C} {Z : D} {g g' : F.obj X ⟶ Z}
    (h : ∀ (d : SimpleClass C) (f : d.rep ⟶ X), F.map f ≫ g = F.map f ≫ g') : g = g' := by
  obtain ⟨n, T, p, i, hT, -, htot⟩ := (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  rw [← Category.id_comp g, ← Category.id_comp g', ← F.map_id, ← htot, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hT a
  obtain ⟨e⟩ := SimpleClass.rep_mk (T a)
  rw [show p a ≫ i a = (p a ≫ e.inv) ≫ e.hom ≫ i a by simp, F.map_comp, Category.assoc,
    Category.assoc, h]

namespace MinimalModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]
  (M' M : MinimalModularExtension B) {Q : Type u₁} [Category.{v₁} Q] [Abelian Q]
  [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q]
  [BraidedCategory Q] [IsFusionCategory ℂ Q]
  (J' : M'.carrier ⥤ Q) [J'.Monoidal] [J'.Additive] (J : M.carrier ⥤ Q) [J.Monoidal] [J.Additive]
  (eqv : SimpleClass M'.carrier × SimpleClass M.carrier ≃ SimpleClass Q)
  (heqv : ∀ p, Nonempty ((eqv p).rep ≅ J'.obj p.1.rep ⊗ J.obj p.2.rep))
  (L : Q)

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

include heqv in
/-- Maps out of a value of the second functor into a value tensored with `L` number the maps in the
extension. -/
theorem finrank_hom_obj_tensor
    (hsupp : ∀ p, multiplicity ℂ L (eqv p) ≠ 0 →
      p.1 = unitClass ℂ M'.carrier → p.2 = unitClass ℂ M.carrier)
    (hconn : Module.finrank ℂ (𝟙_ Q ⟶ L) = 1) (d : SimpleClass M.carrier) (y : M.carrier) :
    Module.finrank ℂ (J.obj d.rep ⟶ J.obj y ⊗ L) = Module.finrank ℂ (d.rep ⟶ y) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M'.carrier)
  have : Finite (SimpleClass Q) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass Q)
  set u' := unitClass ℂ M'.carrier
  set u := unitClass ℂ M.carrier
  have eu' : J'.obj u'.rep ≅ 𝟙_ Q :=
    J'.mapIso (nonempty_unitClass_iso (k := ℂ)).some ≪≫ (Functor.Monoidal.εIso J').symm
  have eu : J.obj u.rep ≅ 𝟙_ Q :=
    J.mapIso (nonempty_unitClass_iso (k := ℂ)).some ≪≫ (Functor.Monoidal.εIso J).symm
  have i : (eqv (u', d)).rep ≅ J.obj d.rep :=
    (heqv (u', d)).some ≪≫ whiskerRightIso eu' _ ≪≫ λ_ _
  rw [(Linear.homCongr ℂ i.symm (Iso.refl _)).finrank_eq, ← multiplicity_eq_finrank_hom,
    ← multiplicity_eq_finrank_hom]
  change multiplicity ℂ ((tensorLeft (J.obj y)).obj L) _ = _
  rw [multiplicity_map (k := ℂ), Finset.sum_eq_single (eqv (u', u))]
  · have hL : multiplicity ℂ L (eqv (u', u)) = 1 := by
      rw [multiplicity_eq_finrank_hom, ← hconn]
      exact HomFinrank.finrank_hom_congr
        ((heqv (u', u)).some ≪≫ (eu' ⊗ᵢ eu) ≪≫ λ_ _) (Iso.refl _)
    rw [hL, one_mul, multiplicity_congr ℂ (show (tensorLeft (J.obj y)).obj (eqv (u', u)).rep ≅
      J'.obj u'.rep ⊗ J.obj y from whiskerLeftIso _ ((heqv (u', u)).some ≪≫ (eu' ⊗ᵢ eu) ≪≫ λ_ _) ≪≫
        ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso eu'.symm _),
      M'.multiplicity_obj_tensor_obj M J' J eqv heqv, multiplicity_simple, SimpleClass.mk_rep,
      if_pos rfl, one_mul]
  · intro s _ hs
    obtain ⟨q, rfl⟩ := eqv.surjective s
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hq => ?_)
    rw [multiplicity_congr ℂ (show (tensorLeft (J.obj y)).obj (eqv q).rep ≅
      J'.obj q.1.rep ⊗ J.obj (y ⊗ q.2.rep) from whiskerLeftIso _ (heqv q).some ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (Functor.Monoidal.μIso J _ _)),
      M'.multiplicity_obj_tensor_obj M J' J eqv heqv, multiplicity_simple, SimpleClass.mk_rep,
      if_neg fun h => hs (congrArg eqv (Prod.ext h (hsupp q hq h))), zero_mul]
  · simp

variable [MonObj L]

include heqv in
/-- The second extension stays fully faithful among the free modules over `L`. -/
theorem full_and_faithful_free [J.Linear ℂ] [J.Full] [J.Faithful]
    (hsupp : ∀ p, multiplicity ℂ L (eqv p) ≠ 0 →
      p.1 = unitClass ℂ M'.carrier → p.2 = unitClass ℂ M.carrier)
    (hconn : Module.finrank ℂ (𝟙_ Q ⟶ L) = 1) :
    (J ⋙ ModuleCompletion.free (centralOf L)).Full ∧
      (J ⋙ ModuleCompletion.free (centralOf L)).Faithful := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  have := simple_unit ℂ (C := Q)
  have hη0 : η[L] ≠ 0 := fun h => by
    have hid : 𝟙 L = 0 := by
      rw [← (λ_ L).inv_hom_id, ← MonObj.one_mul L, h]
      simp
    have h0 : ∀ g : 𝟙_ Q ⟶ L, g = 0 := fun g => by rw [← Category.comp_id g, hid, comp_zero]
    have : Subsingleton (𝟙_ Q ⟶ L) := ⟨fun a b => (h0 a).trans (h0 b).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at hconn
    exact zero_ne_one hconn
  have := mono_of_nonzero_from_simple hη0
  obtain ⟨t, ht⟩ := exists_retraction_of_simple η[L]
  refine ModuleCompletion.full_and_faithful_comp_free (A := centralOf L) J t ht fun x y g =>
    map_hom_ext_of_simpleClass J fun d f => ?_
  -- every map on a simple class comes from the extension
  let Φ : (d.rep ⟶ y) →ₗ[ℂ] (J.obj d.rep ⟶ J.obj y ⊗ L) :=
    (Linear.rightComp ℂ _ ((ρ_ (J.obj y)).inv ≫ J.obj y ◁ η[L])).comp (J.mapLinearMap ℂ)
  have hΦ : Function.Injective Φ := fun a b hab => J.map_injective <| by
    have h : (J.map a ≫ (ρ_ (J.obj y)).inv ≫ J.obj y ◁ η[L]) ≫ J.obj y ◁ t ≫ (ρ_ _).hom =
        (J.map b ≫ (ρ_ (J.obj y)).inv ≫ J.obj y ◁ η[L]) ≫ J.obj y ◁ t ≫ (ρ_ _).hom :=
      congrArg (· ≫ J.obj y ◁ t ≫ (ρ_ _).hom) hab
    simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ht,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id] using h
  obtain ⟨f', hf'⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (M'.finrank_hom_obj_tensor M J' J eqv heqv L hsupp hconn d y).symm).1 hΦ (J.map f ≫ g)
  change J.map f ≫ g = J.map f ≫ g ≫ J.obj y ◁ (t ≫ η[L])
  rw [← Category.assoc (J.map f), ← hf']
  simp [Φ, ← MonoidalCategory.whiskerLeft_comp, reassoc_of% ht]

variable [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [IsFusionCategory ℂ B]
  {f : B}

omit [MonObj L] in
include heqv in
/-- No non-zero map joins values of the second functor across a simple pair with odd first member,
tensored with `L`. -/
theorem eq_zero_of_odd (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hpos : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    (hsupp : ∀ p, multiplicity ℂ L (eqv p) ≠ 0 → M'.incl.essImage p.1.rep)
    (p : SimpleClass M'.carrier × SimpleClass M.carrier) (hp : ¬ M'.incl.essImage p.1.rep)
    {x y : M.carrier} (g : J.obj x ⟶ (J.obj y ⊗ (eqv p).rep) ⊗ L) : g = 0 := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  have : Finite (SimpleClass Q) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass Q)
  refine map_hom_ext_of_simpleClass J fun d h => ?_
  rw [comp_zero]
  set u' := unitClass ℂ M'.carrier
  have i : (eqv (u', d)).rep ≅ J.obj d.rep :=
    (heqv (u', d)).some ≪≫ whiskerRightIso
      (J'.mapIso (nonempty_unitClass_iso (k := ℂ)).some ≪≫ (Functor.Monoidal.εIso J').symm) _ ≪≫
      λ_ _
  suffices h0 : multiplicity ℂ ((tensorLeft (J.obj y ⊗ (eqv p).rep)).obj L) (eqv (u', d)) = 0 by
    rw [multiplicity_eq_finrank_hom] at h0
    have h1 := Module.finrank_zero_iff.1 h0
    rw [← cancel_epi i.hom, comp_zero]
    exact h1.elim _ _
  rw [multiplicity_map (k := ℂ)]
  refine Finset.sum_eq_zero fun s _ => ?_
  obtain ⟨q, rfl⟩ := eqv.surjective s
  refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hq => ?_)
  rw [multiplicity_congr ℂ (show (tensorLeft (J.obj y ⊗ (eqv p).rep)).obj (eqv q).rep ≅
      J'.obj (p.1.rep ⊗ q.1.rep) ⊗ J.obj ((y ⊗ p.2.rep) ⊗ q.2.rep) from
    ((whiskerLeftIso _ (heqv p).some ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (Functor.Monoidal.μIso J _ _)) ⊗ᵢ (heqv q).some) ≪≫
      ⟨tensorμ _ _ _ _, tensorδ (J'.obj p.1.rep) (J.obj (y ⊗ p.2.rep)) (J'.obj q.1.rep)
        (J.obj q.2.rep), by simp, by simp⟩ ≪≫
      (Functor.Monoidal.μIso J' _ _ ⊗ᵢ Functor.Monoidal.μIso J _ _)),
    M'.multiplicity_obj_tensor_obj M J' J eqv heqv]
  refine mul_eq_zero.2 (.inl (by_contra fun h1 => hp ?_))
  obtain ⟨a, ⟨ia⟩⟩ := hsupp q hq
  rw [multiplicity_congr ℂ (β_ _ _ ≪≫ whiskerRightIso ia.symm _)] at h1
  exact (M'.essImage_iff_of_multiplicity_ne_zero hf hfc hall hpos a _ _ h1).1
    ⟨𝟙_ B, ⟨(Functor.Monoidal.εIso M'.incl).symm ≪≫
      (nonempty_unitClass_iso (k := ℂ) (C := M'.carrier)).some.symm⟩⟩

end MinimalModularExtension

end Canon
