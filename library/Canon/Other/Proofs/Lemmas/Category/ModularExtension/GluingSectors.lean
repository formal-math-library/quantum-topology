import Canon.Other.Proofs.Lemmas.Category.ModularExtension.GluingData
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddSector
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image

/-!
# The sectors of a gluing of two extensions

Consequences of gluing two categories along `B`: the algebra is supported on pairs which are
trivial together, it centralizes the images of transparent objects, only transparent objects of
`B` centralize it, and the images of a fermion braid with the odd pairs by `-1`.
-/

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal (μ)

namespace Canon

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CentralAlgebra (centralOf)

section Monodromy

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding by `-1` is invariant under isomorphisms of the first object. -/
theorem monodromy_eq_neg_of_iso {X X' W : C} (e : X ≅ X')
    (h : (β_ X W).hom ≫ (β_ W X).hom = -𝟙 _) :
    (β_ X' W).hom ≫ (β_ W X').hom = -𝟙 _ := by
  have hn := monodromy_naturality e.hom (𝟙 W)
  rw [← Category.assoc (β_ X W).hom, h, Preadditive.neg_comp, Category.id_comp] at hn
  rw [← cancel_epi (e.hom ⊗ₘ 𝟙 W), hn, Preadditive.comp_neg, Category.comp_id]

/-- A factor centralizing an object does not change its double braiding by `-1`. -/
theorem monodromy_tensor_eq_neg [MonoidalPreadditive C] {X Y W : C} (hX : Centralizes X W)
    (hY : (β_ Y W).hom ≫ (β_ W Y).hom = -𝟙 _) :
    (β_ (X ⊗ Y) W).hom ≫ (β_ W (X ⊗ Y)).hom = -𝟙 _ := by
  have hw : ∀ {U : C}, X ◁ (-𝟙 U) = -𝟙 (X ⊗ U) := fun {U} =>
    ((tensorLeft X).map_neg).trans (by simp)
  calc _ = (α_ X Y W).hom ≫ X ◁ (β_ Y W).hom ≫ (α_ X W Y).inv ≫
        ((β_ X W).hom ≫ (β_ W X).hom) ▷ Y ≫ (α_ X W Y).hom ≫ X ◁ (β_ W Y).hom ≫
          (α_ X Y W).inv := by
        simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
    _ = (α_ X Y W).hom ≫ X ◁ ((β_ Y W).hom ≫ (β_ W Y).hom) ≫ (α_ X Y W).inv := by
        rw [show (β_ X W).hom ≫ (β_ W X).hom = 𝟙 _ from hX]
        simp
    _ = _ := by simp [hY, hw]

end Monodromy

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear ℂ C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory ℂ C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear ℂ C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory ℂ C₂]
  {Q : Type u₃} [Category.{v₃} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsFusionCategory ℂ Q]
  {K₁ : B ⥤ C₁} [K₁.Braided] {K₂ : B ⥤ C₂} [K₂.Braided]
  {J₁ : C₁ ⥤ Q} [J₁.Braided] {J₂ : C₂ ⥤ Q} [J₂.Monoidal]
  {e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q} {L : Q} [MonObj L] [IsCommMonObj L]
  [ExactPairing L L] {t : L ⟶ 𝟙_ Q} (h : IsGluing K₁ K₂ J₁ J₂ e L t)

namespace IsGluing

include h

/-- A pair meeting the algebra is trivial in one factor exactly if it is in the other. -/
theorem eq_unitClass_iff (p : SimpleClass C₁ × SimpleClass C₂)
    (hp : multiplicity ℂ L (e p) ≠ 0) :
    p.1 = unitClass ℂ C₁ ↔ p.2 = unitClass ℂ C₂ := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  rw [multiplicity_eq_finrank_hom, ← pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero] at hp
  obtain ⟨g, hg⟩ := hp
  obtain ⟨i⟩ := h.rep_iso p
  constructor <;> intro hu
  · let j : (e p).rep ≅ J₂.obj p.2.rep := i ≪≫ whiskerRightIso (J₁.mapIso
      (eqToIso (congrArg SimpleClass.rep hu) ≪≫ (nonempty_unitClass_iso (k := ℂ)).some) ≪≫
        (Functor.Monoidal.εIso J₁).symm) _ ≪≫ λ_ _
    obtain ⟨k⟩ := h.iso_unit_right p.2.rep inferInstance (j.inv ≫ g)
      fun h0 => hg ((cancel_epi j.inv).1 (h0.trans comp_zero.symm))
    exact SimpleClass.eq_of_iso (k ≪≫ (nonempty_unitClass_iso (k := ℂ)).some.symm)
  · let j : (e p).rep ≅ J₁.obj p.1.rep := i ≪≫ whiskerLeftIso _ (J₂.mapIso
      (eqToIso (congrArg SimpleClass.rep hu) ≪≫ (nonempty_unitClass_iso (k := ℂ)).some) ≪≫
        (Functor.Monoidal.εIso J₂).symm) ≪≫ ρ_ _
    obtain ⟨k⟩ := h.iso_unit_left p.1.rep inferInstance (j.inv ≫ g)
      fun h0 => hg ((cancel_epi j.inv).1 (h0.trans comp_zero.symm))
    exact SimpleClass.eq_of_iso (k ≪≫ (nonempty_unitClass_iso (k := ℂ)).some.symm)

/-- The double braiding of images in the second factor is the inverse of that in `C₂`. -/
theorem μ_comp_map_monodromy_right (x y : C₂) :
    μ J₂ x y ≫ J₂.map ((β_ y x).inv ≫ (β_ x y).inv) =
      ((β_ (J₂.obj x) (J₂.obj y)).hom ≫ (β_ (J₂.obj y) (J₂.obj x)).hom) ≫ μ J₂ x y := by
  rw [J₂.map_comp, ← Category.assoc, h.map_braiding_inv, Category.assoc, h.map_braiding_inv,
    Category.assoc]

/-- The second factor preserves centralizing pairs. -/
theorem centralizes_map_right {x y : C₂} (hxy : Centralizes x y) :
    Centralizes (J₂.obj x) (J₂.obj y) := by
  have h' := h.μ_comp_map_monodromy_right x y
  have hi : (β_ y x).inv ≫ (β_ x y).inv = 𝟙 _ :=
    congrArg Iso.inv (Iso.ext hxy : β_ x y ≪≫ β_ y x = Iso.refl (x ⊗ y))
  rw [hi, J₂.map_id, Category.comp_id] at h'
  unfold Centralizes
  rw [← cancel_mono (μ J₂ x y), Category.id_comp]
  exact h'.symm

/-- The second factor, if faithful, reflects centralizing pairs. -/
theorem centralizes_of_map_right [J₂.Faithful] {x y : C₂}
    (hxy : Centralizes (J₂.obj x) (J₂.obj y)) : Centralizes x y := by
  have h' := h.μ_comp_map_monodromy_right x y
  rw [hxy, Category.id_comp] at h'
  have hi : (β_ y x).inv ≫ (β_ x y).inv = 𝟙 _ := J₂.map_injective (by
    rw [← cancel_epi (μ J₂ x y), h']
    simp)
  exact congrArg Iso.hom (Iso.ext_inv hi : β_ x y ≪≫ β_ y x = Iso.refl (x ⊗ y))

/-- The images of a transparent object of `B` centralize the algebra. -/
theorem centralizes_algebra {z : B} (hz : muegerCentre B z) :
    Centralizes (J₁.obj (K₁.obj z)) L ∧ Centralizes (J₂.obj (K₂.obj z)) L := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  obtain ⟨n, g, hg, b, ⟨hb⟩, ⟨i⟩⟩ := IsSemisimpleCategory.isSemisimpleObject L
  have key : ∀ W : Q, (∀ a c : B, Centralizes W (J₁.obj (K₁.obj a) ⊗ J₂.obj (K₂.obj c))) →
      Centralizes W L := fun W hW => by
    refine (Centralizes.of_isBilimit_right hb fun j => ?_).of_iso_right i.symm
    have := hg j
    obtain ⟨k⟩ := SimpleClass.rep_mk (g j)
    obtain ⟨p, hp⟩ := e.surjective (SimpleClass.mk (g j))
    have hne : multiplicity ℂ L (e p) ≠ 0 := by
      rw [hp, multiplicity_eq_finrank_hom, ← pos_iff_ne_zero,
        Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨k.hom ≫ b.ι j ≫ i.inv, fun h0 => id_nonzero (g j) ?_⟩
      simpa using congrArg (fun q => k.inv ≫ q ≫ i.hom ≫ b.π j) h0
    obtain ⟨⟨a, ⟨ia⟩⟩, c, ⟨ic⟩⟩ := h.essImage_of_multiplicity_ne_zero p hne
    exact (hW a c).of_iso_right ((J₁.mapIso ia ⊗ᵢ J₂.mapIso ic) ≪≫ (h.rep_iso p).some.symm ≪≫
      eqToIso (congrArg SimpleClass.rep hp) ≪≫ k)
  refine ⟨key _ fun a c => Centralizes.tensor_right ?_ (h.centralizes _ _),
    key _ fun a c => Centralizes.tensor_right (h.centralizes _ _).symm ?_⟩
  · exact ((muegerCentre_iff.1 hz a).map K₁).map J₁
  · exact h.centralizes_map_right ((muegerCentre_iff.1 hz c).map K₂)

/-- The first factor carries double braidings by `-1` to double braidings by `-1` of the pair. -/
theorem monodromy_eq_neg_left [J₁.Additive] (p : SimpleClass C₁ × SimpleClass C₂) {w : C₁}
    (hw : (β_ p.1.rep w).hom ≫ (β_ w p.1.rep).hom = -𝟙 _) :
    (β_ (e p).rep (J₁.obj w)).hom ≫ (β_ (J₁.obj w) (e p).rep).hom = -𝟙 _ := by
  refine monodromy_eq_neg_of_iso (β_ _ _ ≪≫ (h.rep_iso p).some.symm)
    (monodromy_tensor_eq_neg (h.centralizes _ _).symm ?_)
  have h' := μ_comp_map_monodromy J₁ p.1.rep w
  rw [hw, J₁.map_neg, J₁.map_id, Preadditive.comp_neg, Category.comp_id] at h'
  rw [← cancel_mono (μ J₁ p.1.rep w), ← h', Preadditive.neg_comp, Category.id_comp]

/-- The second factor carries double braidings by `-1` to double braidings by `-1` of the pair. -/
theorem monodromy_eq_neg_right [J₂.Additive] (p : SimpleClass C₁ × SimpleClass C₂) {w : C₂}
    (hw : (β_ p.2.rep w).hom ≫ (β_ w p.2.rep).hom = -𝟙 _) :
    (β_ (e p).rep (J₂.obj w)).hom ≫ (β_ (J₂.obj w) (e p).rep).hom = -𝟙 _ := by
  refine monodromy_eq_neg_of_iso (h.rep_iso p).some.symm
    (monodromy_tensor_eq_neg (h.centralizes _ _) ?_)
  have hi : (β_ w p.2.rep).inv ≫ (β_ p.2.rep w).inv = -𝟙 _ := by
    rw [← cancel_epi ((β_ p.2.rep w).hom ≫ (β_ w p.2.rep).hom)]
    conv_rhs => rw [hw]
    simp
  have h' := h.μ_comp_map_monodromy_right p.2.rep w
  rw [hi, J₂.map_neg, J₂.map_id, Preadditive.comp_neg, Category.comp_id] at h'
  rw [← cancel_mono (μ J₂ p.2.rep w), ← h', Preadditive.neg_comp, Category.id_comp]

/-- The second factor preserves self-braidings by `-1`. -/
theorem braiding_self_eq_neg [J₂.Additive] {y : C₂} (hy : (β_ y y).hom = -𝟙 _) :
    (β_ (J₂.obj y) (J₂.obj y)).hom = -𝟙 _ := by
  have hi : (β_ y y).inv = -𝟙 _ := by
    rw [← cancel_epi (β_ y y).hom, Iso.hom_inv_id, hy]
    simp
  have h' := h.map_braiding_inv y y
  rw [hi, J₂.map_neg, J₂.map_id, Preadditive.comp_neg, Category.comp_id] at h'
  rw [← cancel_mono (μ J₂ y y), ← h', Preadditive.neg_comp, Category.id_comp]

/-- An object of `B` whose image in the second factor centralizes the algebra is transparent. -/
theorem muegerCentre_of_centralizes [K₂.Faithful] [J₂.Faithful] {d : B}
    (hd : Centralizes (J₂.obj (K₂.obj d)) L) : muegerCentre B d := by
  refine muegerCentre_iff.2 fun a => ?_
  obtain ⟨θ⟩ := h.nonempty_free_iso a
  let i : J₁.obj (K₁.obj a) ⊗ L ≅ J₂.obj (K₂.obj a) ⊗ L :=
    ⟨θ.hom.map, θ.inv.map, congrArg FreeModule.Hom.map θ.hom_inv_id,
      congrArg FreeModule.Hom.map θ.inv_hom_id⟩
  refine Centralizes.of_map K₂ (h.centralizes_of_map_right
    ((((h.centralizes _ _).symm.tensor_right hd).of_iso_right i).of_retract_right
      ⟨(ρ_ _).inv ≫ _ ◁ MonObj.one (X := L), _ ◁ t ≫ (ρ_ _).hom, ?_⟩))
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h.one_comp,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

end IsGluing

section Extension

variable (M' M : MinimalModularExtension B) {J' : M'.carrier ⥤ Q} [J'.Braided] [J'.Additive]
  {J : M.carrier ⥤ Q} [J.Monoidal] [J.Additive]
  {eqv : SimpleClass M'.carrier × SimpleClass M.carrier ≃ SimpleClass Q}
  {f : B} (hf : IsFermion f) (hfc : muegerCentre B f)
  (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))

include hf hfc hall

omit [J'.Additive] in
/-- The fermion of the second extension braids with its odd pairs by `-1`. -/
theorem IsGluing.monodromy_fermion_right
    (h : letI := M.ribbon; letI := M'.ribbon; IsGluing M'.incl M.incl J' J eqv L t)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (p : SimpleClass M'.carrier × SimpleClass M.carrier) (hp : ¬ M.incl.essImage p.2.rep) :
    (β_ (eqv p).rep (J.obj (M.incl.obj f))).hom ≫ (β_ (J.obj (M.incl.obj f)) (eqv p).rep).hom =
      -𝟙 _ :=
  let _ := M.ribbon
  let _ := M'.ribbon
  IsGluing.monodromy_eq_neg_right h p (M.monodromy_eq_neg_of_not_centralizes hf hM
    fun hc => hp ((M.essImage_iff_centralizes hfc hall _).2 hc))

omit [J.Additive] in
/-- The fermion of the first extension braids with its odd pairs by `-1`. -/
theorem IsGluing.monodromy_fermion_left
    (h : letI := M.ribbon; letI := M'.ribbon; IsGluing M'.incl M.incl J' J eqv L t)
    (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    (p : SimpleClass M'.carrier × SimpleClass M.carrier) (hp : ¬ M'.incl.essImage p.1.rep) :
    (β_ (eqv p).rep (J'.obj (M'.incl.obj f))).hom ≫
      (β_ (J'.obj (M'.incl.obj f)) (eqv p).rep).hom = -𝟙 _ :=
  let _ := M.ribbon
  let _ := M'.ribbon
  IsGluing.monodromy_eq_neg_left h p (M'.monodromy_eq_neg_of_not_centralizes hf hM'
    fun hc => hp ((M'.essImage_iff_centralizes hfc hall _).2 hc))

end Extension

end Canon
