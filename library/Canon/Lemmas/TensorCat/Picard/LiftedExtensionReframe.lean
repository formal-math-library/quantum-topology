/-
Extensions with a given lift whose identification with `C` is changed by an isomorphism.
-/
import Canon.TensorCat.Picard.LiftedExtension
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedFunctor

/-!
# Changing the identification with the trivial component

An extension with lift `L` whose functor from `C` is replaced by a naturally isomorphic one is an
equivalent extension with lift `L`; it is a different one as soon as the functor is different.

* `TensorCat.BraidedGCrossedExtension.reframe`, `TensorCat.LiftedExtension.reframe`: the
  extensions.
* `TensorCat.LiftedExtension.isEquivalent_reframe`: they are equivalent to the given one.
* `TensorCat.LiftedExtension.exists_isEquivalent_ne`: a different equivalent extension.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u t

variable {k : Type w} [Field k]

/-- A functor isomorphic to a tensor functor is one, with the transported monoidal structure. -/
theorem isTensorFunctor_transport {A : Type*} [Category A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] {B : Type*} [Category B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] {F F' : A ⥤ B} [F.Monoidal] (θ : F ≅ F') (h : IsTensorFunctor k F) :
    letI := Functor.Monoidal.transport θ
    IsTensorFunctor k F' := by
  obtain ⟨ha, hl, hf, hp, hc⟩ := h
  have e : ∀ {X Y : A} (f : X ⟶ Y), F'.map f = θ.inv.app X ≫ F.map f ≫ θ.hom.app Y := fun f => by
    rw [θ.hom.naturality, Iso.inv_hom_id_app_assoc]
  refine ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f r => ?_⟩, Functor.Faithful.of_iso θ,
    preservesFiniteLimits_of_natIso θ, preservesFiniteColimits_of_natIso θ⟩
  · simp only [e, F.map_add, Preadditive.add_comp, Preadditive.comp_add]
  · simp only [e, F.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- An isomorphism is monoidal for the structure that it transports. -/
theorem isMonoidal_transport {A : Type*} [Category A] [MonoidalCategory A] {B : Type*} [Category B]
    [MonoidalCategory B] {F F' : A ⥤ B} [F.Monoidal] (θ : F ≅ F') :
    letI := Functor.Monoidal.transport θ
    NatTrans.IsMonoidal θ.hom :=
  let _ := Functor.Monoidal.transport θ
  { unit := (Functor.Monoidal.transport_ε θ).symm
    tensor := fun X Y => by
      rw [Functor.Monoidal.transport_μ, tensorHom_comp_tensorHom_assoc]
      simp }

/-- A composite with a cancelling pair under a functor inserted. -/
private theorem comp_cancel_map {A : Type*} [Category A] {B : Type*} [Category B] (F : A ⥤ B)
    {X₀ X₁ X₂ X₃ : A} {Y₁ Y₂ Y₃ Z : B} {p : X₀ ⟶ X₁} {l : X₁ ⟶ X₂} {a : X₂ ⟶ X₃}
    {b : X₃ ⟶ X₂} {l₂ : F.obj X₂ ⟶ Y₁} {t : Y₁ ⟶ Y₂} {q : Y₂ ⟶ Z} {r : Y₁ ⟶ Y₃} {s : Y₃ ⟶ Z}
    (h₁ : a ≫ b = 𝟙 X₂) (h₂ : t ≫ q = r ≫ s) :
    F.map p ≫ F.map l ≫ l₂ ≫ t ≫ q = F.map (p ≫ l ≫ a) ≫ (F.map b ≫ l₂ ≫ r) ≫ s := by
  simp only [Functor.map_comp, Category.assoc, h₂]
  rw [← Functor.map_comp_assoc F a b, h₁, CategoryTheory.Functor.map_id, Category.id_comp]

namespace BraidedGCrossedExtension

variable {G : Type w'} [Group G] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A]

/-- The extension with the identification of `A` replaced by an isomorphic functor. -/
@[reducible]
def reframe (E : BraidedGCrossedExtension k G A)
    {J : A ⥤ (E.total.crossed.grading.component 1).FullSubcategory} (θ : E.emb ≅ J) :
    BraidedGCrossedExtension k G A where
  total := E.total
  isFaithful := E.isFaithful
  emb := J
  monoidal := Functor.Monoidal.transport θ
  isTensorFunctor := isTensorFunctor_transport θ E.isTensorFunctor
  isEquivalence := @Functor.isEquivalence_of_iso _ _ _ _ _ _ θ E.isEquivalence
  map_braiding X Y := by
    let _ := E.total.crossed.trivialComponentBraided
    let _ := Functor.Monoidal.transport θ
    rw [Functor.Monoidal.transport_μ, Functor.Monoidal.transport_μ, Category.assoc, Category.assoc,
      ← θ.hom.naturality, ← BraidedCategory.braiding_naturality_assoc,
      ← reassoc_of% E.map_braiding X Y]

/-- A different functor gives a different extension. -/
theorem reframe_ne (E : BraidedGCrossedExtension k G A)
    {J : A ⥤ (E.total.crossed.grading.component 1).FullSubcategory} (θ : E.emb ≅ J)
    (h : E.emb ≠ J) : E.reframe θ ≠ E := by
  intro he
  obtain ⟨⟩ := E
  simp only [reframe, BraidedGCrossedExtension.mk.injEq, heq_eq_eq, true_and] at he
  exact h he.1.symm

end BraidedGCrossedExtension

namespace LiftedExtension

variable {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier] {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- The extension with lift `L` with the identification of `C` replaced by an isomorphic
functor. -/
def reframe (E : LiftedExtension L)
    {J : C.carrier ⥤ (E.extension.total.crossed.grading.component 1).FullSubcategory}
    (θ : E.extension.emb ≅ J) : LiftedExtension L where
  extension := E.extension.reframe θ
  liftIso g := Functor.isoWhiskerRight θ.symm _ ≪≫ E.liftIso g ≪≫ Functor.isoWhiskerLeft _ θ
  liftIso_monoidal g := by
    have := E.liftIso_monoidal g
    let _ := Functor.Monoidal.transport θ
    have h₁ : NatTrans.IsMonoidal θ.hom := isMonoidal_transport θ
    have h₂ : NatTrans.IsMonoidal θ.inv := inferInstance
    have h₃ : NatTrans.IsMonoidal (Functor.whiskerRight θ.inv
        (E.extension.total.crossed.translateComponent g)) := inferInstance
    have h₄ : NatTrans.IsMonoidal (Functor.whiskerLeft (autFunctor L g) θ.hom) := inferInstance
    exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight θ.inv
      (E.extension.total.crossed.translateComponent g) ≫ (E.liftIso g).hom ≫
        Functor.whiskerLeft (autFunctor L g) θ.hom))
  liftIso_γ g h b := by
    have h₀ := E.liftIso_γ g h b
    have hinv : ∀ b, (θ.hom.app b).hom ≫ (θ.inv.app b).hom = 𝟙 _ := fun b =>
      congrArg (fun m => m.hom) (θ.hom_inv_id_app b)
    have nθ := fun {X Y : C.carrier} (f : X ⟶ Y) => congrArg (fun m => m.hom) (θ.hom.naturality f)
    change (E.extension.total.crossed.action.γ g h).hom.app (J.obj b).obj ≫
        (E.extension.total.crossed.action.F (g * h)).map (θ.inv.app b).hom ≫
          ((E.liftIso (g * h)).hom.app b).hom ≫ (θ.hom.app ((autFunctor L (g * h)).obj b)).hom =
      (E.extension.total.crossed.action.F g).map
          ((E.extension.total.crossed.action.F h).map (θ.inv.app b).hom ≫
            ((E.liftIso h).hom.app b).hom ≫ (θ.hom.app ((autFunctor L h).obj b)).hom) ≫
        ((E.extension.total.crossed.action.F g).map (θ.inv.app ((autFunctor L h).obj b)).hom ≫
          ((E.liftIso g).hom.app ((autFunctor L h).obj b)).hom ≫
            (θ.hom.app ((autFunctor L g).obj ((autFunctor L h).obj b))).hom) ≫
          (J.map (autTensorator L (rfl : g * h = g * h) b)).hom
    have hn := (E.extension.total.crossed.action.γ g h).hom.naturality (θ.inv.app b).hom
    dsimp only [Functor.comp_map] at hn
    rw [← reassoc_of% hn]
    refine (congrArg (fun m => (E.extension.total.crossed.action.F g).map
      ((E.extension.total.crossed.action.F h).map (θ.inv.app b).hom) ≫ m)
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫
        (θ.hom.app ((autFunctor L (g * h)).obj b)).hom) h₀).trans ((Category.assoc _ _ _).trans
          (congrArg (fun m => _ ≫ m) (Category.assoc _ _ _)))))).trans ?_
    exact comp_cancel_map _ (hinv _) (nθ _)

/-- **Changing the identification with `C` by an isomorphism gives an equivalent extension.** -/
theorem isEquivalent_reframe (E : LiftedExtension L)
    {J : C.carrier ⥤ (E.extension.total.crossed.grading.component 1).FullSubcategory}
    (θ : E.extension.emb ≅ J) : E.IsEquivalent (E.reframe θ) := by
  let _ := Functor.Monoidal.transport θ
  have h₁ : NatTrans.IsMonoidal θ.hom := isMonoidal_transport θ
  refine ⟨BraidedGCrossed.Hom.id _, inferInstanceAs (𝟭 _).IsEquivalence,
    Functor.rightUnitor _ ≪≫ Functor.isoWhiskerRight θ _, ?_, fun g b => ?_⟩
  · exact inferInstanceAs (NatTrans.IsMonoidal ((Functor.rightUnitor _).hom ≫
      Functor.whiskerRight θ.hom (E.extension.total.crossed.grading.component 1).ι))
  · change ((E.liftIso g).hom.app b).hom ≫ 𝟙 _ ≫ (θ.hom.app ((autFunctor L g).obj b)).hom =
      (𝟙 _ ≫ 𝟙 _) ≫ (E.extension.total.crossed.action.F g).map (𝟙 _ ≫ (θ.hom.app b).hom) ≫
        (E.extension.total.crossed.action.F g).map (θ.inv.app b).hom ≫
          ((E.liftIso g).hom.app b).hom ≫ (θ.hom.app ((autFunctor L g).obj b)).hom
    simp only [Category.id_comp, Category.comp_id]
    have hinv : (θ.hom.app b).hom ≫ (θ.inv.app b).hom = 𝟙 _ :=
      congrArg (fun m => m.hom) (θ.hom_inv_id_app b)
    rw [← Functor.map_comp_assoc, hinv, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

/-- Changing the functor changes the extension. -/
theorem reframe_ne (E : LiftedExtension L)
    {J : C.carrier ⥤ (E.extension.total.crossed.grading.component 1).FullSubcategory}
    (θ : E.extension.emb ≅ J) (h : E.extension.emb ≠ J) : E.reframe θ ≠ E :=
  fun he => E.extension.reframe_ne θ h (congrArg LiftedExtension.extension he)

/-- **An equivalent but different extension**: with a non-zero morphism between two different
objects and a scalar other than `1`, some other extension with lift `L` is equivalent to a given
one. -/
theorem exists_isEquivalent_ne (E : LiftedExtension L) {X Y : C.carrier} (hXY : X ≠ Y)
    (f : X ⟶ Y) (hf : f ≠ 0) {c : kˣ} (hc : c ≠ 1) :
    ∃ E' : LiftedExtension L, E' ≠ E ∧ E.IsEquivalent E' := by
  classical
  let e : ∀ Z : C.carrier, E.extension.emb.obj Z ≅ E.extension.emb.obj Z := fun Z =>
    if Z = Y then
      { hom := (c : k) • 𝟙 _
        inv := ((c⁻¹ : kˣ) : k) • 𝟙 _
        hom_inv_id := by simp [smul_smul]
        inv_hom_id := by simp [smul_smul] }
    else Iso.refl _
  refine ⟨_, E.reframe_ne (E.extension.emb.isoCopyObj _ e) fun h => ?_, E.isEquivalent_reframe _⟩
  obtain ⟨hadd, hlin, hfaith, -⟩ := E.extension.isTensorFunctor
  have h' := Functor.congr_hom h f
  simp only [Category.id_comp, Category.comp_id, Functor.copyObj, e, hXY, if_false,
    if_true, Iso.refl_inv, Linear.comp_smul] at h'
  rw [← E.extension.emb.map_smul] at h'
  refine hc (Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 (?_ : ((c : k) - 1) • f = 0)).resolve_right
    hf)))
  rw [sub_smul, one_smul, sub_eq_zero]
  exact (E.extension.emb.map_injective (h'.trans ((Category.id_comp _).trans
    (Category.comp_id _)))).symm

end LiftedExtension

end TensorCat

end
