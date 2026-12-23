/-
The homomorphism of Grothendieck rings given by alpha-induction into a dual category.
-/
import Canon.Lemmas.TensorCat.MoritaPointed

/-!
# Alpha-induction on Grothendieck rings

Let `D` be a braided fusion category over a field acting on a linear category `M`, and let
`C` be a fusion category tensor equivalent to the monoidal opposite of
the dual category of `M`. Alpha-induction, followed by the inverse of the equivalence, is an
additive functor from `D` to `C` that carries tensor products to tensor products, and every
object of its image commutes, up to isomorphism, with every object of `C`.

* `TensorCat.exists_ringHom_mk_of_additive`: an additive functor between fusion categories that
  carries the unit object to the unit object and tensor products to tensor products, up to
  isomorphism, induces a homomorphism of Grothendieck rings.
* `TensorCat.exists_ringHom_central_of_dual`: in the situation above there is a ring
  homomorphism from the Grothendieck ring of `D` to that of `C` which sends classes of objects
  to classes of objects and whose values are central.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module MonoidalLeftAction

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Pullback

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]

include k in
/-- **The homomorphism of Grothendieck rings of an additive functor that respects tensor
products up to isomorphism.** Let `Φ` be an additive functor between fusion categories that
sends the unit object to an object isomorphic to the unit object and a tensor product `X ⊗ Y`
to an object isomorphic to `Φ X ⊗ Φ Y`; no coherence is asked. Then there is a ring
homomorphism between the Grothendieck rings that sends the class of each object `X` to the
class of `Φ X`. Short exact sequences of the source split, so that `Φ` sends them to short
exact sequences. -/
theorem exists_ringHom_mk_of_additive (Φ : C ⥤ D) [Φ.Additive]
    (hunit : Nonempty (Φ.obj (𝟙_ C) ≅ 𝟙_ D))
    (htensor : ∀ X Y : C, Nonempty (Φ.obj (X ⊗ Y) ≅ Φ.obj X ⊗ Φ.obj Y)) :
    ∃ f : GrothendieckRing C →+* GrothendieckRing D,
      ∀ X : C, f (GrothendieckRing.mk X) = GrothendieckRing.mk (Φ.obj X) := by
  have hiso : ∀ X Y : C, Nonempty (X ≅ Y) →
      (GrothendieckRing.mk (Φ.obj X) : GrothendieckRing D) = GrothendieckRing.mk (Φ.obj Y) := by
    rintro X Y ⟨e⟩
    rw [GrothendieckRing.mk_eq_of_iso (Φ.mapIso e)]
  let φ : Skeleton C →* GrothendieckRing D :=
    { toFun := fun x => GrothendieckRing.mk (Φ.obj ((fromSkeleton C).obj x))
      map_one' := by
        obtain ⟨e⟩ := hunit
        have h1 : (fromSkeleton C).obj (1 : Skeleton C) ≅ 𝟙_ C := fromSkeletonToSkeletonIso (𝟙_ C)
        rw [hiso _ _ ⟨h1⟩, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit]
      map_mul' := by
        intro x y
        obtain ⟨e⟩ := htensor ((fromSkeleton C).obj x) ((fromSkeleton C).obj y)
        have hsk : toSkeleton ((fromSkeleton C).obj (x * y)) =
            toSkeleton ((fromSkeleton C).obj x ⊗ (fromSkeleton C).obj y) := by
          rw [Skeleton.toSkeleton_tensorObj (C := C), toSkeleton_fromSkeleton_obj,
            toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj]
        obtain ⟨h1⟩ := toSkeleton_eq_iff.mp hsk
        rw [hiso _ _ ⟨h1 ≪≫ fromSkeletonToSkeletonIso _⟩, GrothendieckRing.mk_eq_of_iso e,
          GrothendieckRing.mk_tensor] }
  have hφ : ∀ X : C, φ (toSkeleton X) = GrothendieckRing.mk (Φ.obj X) := fun X =>
    hiso _ _ ⟨fromSkeletonToSkeletonIso X⟩
  have hses : ∀ S : ShortComplex C, S.ShortExact →
      φ (toSkeleton S.X₂) = φ (toSkeleton S.X₁) + φ (toSkeleton S.X₃) := by
    intro S hS
    rw [hφ, hφ, hφ]
    have hsemi : IsSemisimple C := inferInstance
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    obtain ⟨a', ha'⟩ := IsLocallyFinite.abelian (k := k) (C := D)
    subst ha ha'
    obtain ⟨s⟩ := CategoryTheory.Semisimple.nonempty_splitting_of_shortExact
      hsemi.isSemisimpleObject S hS
    let b : BinaryBicone S.X₁ S.X₃ :=
      { pt := S.X₂
        fst := s.r
        snd := S.g
        inl := S.f
        inr := s.s
        inl_fst := s.f_r
        inl_snd := S.zero
        inr_fst := s.s_r
        inr_snd := s.s_g }
    have hb : b.IsBilimit := isBinaryBilimitOfTotal b s.id
    have : PreservesBinaryBiproducts Φ := preservesBinaryBiproducts_of_preservesBiproducts Φ
    have hb' : (Φ.mapBinaryBicone b).IsBilimit := isBinaryBilimitOfPreserves Φ hb
    exact GrothendieckRing.mk_shortExact (ShortComplex.shortExact_of_binaryBicone _ hb')
  exact ⟨GrothendieckRing.liftRingHom φ hses, fun X => by
    rw [GrothendieckRing.liftRingHom_mk, hφ]⟩

end Pullback

section Dual

variable {k : Type w} [Field k]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction D M]
  [ActionLinear k D M]

/-- **Alpha-induction on Grothendieck rings.** Let `D` be a braided fusion category over a
field acting on a linear category `M`, and let `C` be a fusion category
tensor equivalent to the monoidal opposite of the dual category of `M`. Then there is a ring
homomorphism from the Grothendieck ring of `D` to that of `C` that sends the class of every
object to the class of an object and whose values commute with every element. It is induced by
the composite of three functors: the action of an object on `M`, as an object of the dual
category; the passage to the monoidal opposite; and the inverse of the tensor equivalence. The
composite reverses tensor products, which the braiding of `D` puts back in order, and the
module structure of a module endofunctor is an isomorphism between its two composites with
the action of an object. -/
theorem exists_ringHom_central_of_dual (hCE : IsTensorEquivalent k C (ModuleEnd k D M)ᴹᵒᵖ) :
    ∃ f : GrothendieckRing D →+* GrothendieckRing C,
      (∀ X : D, ∃ Y : C, f (GrothendieckRing.mk X) = GrothendieckRing.mk Y) ∧
        ∀ (x : GrothendieckRing D) (y : GrothendieckRing C), f x * y = y * f x := by
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have : ∀ X : D, PreservesFiniteColimits (actionLeft M X) := fun X =>
    preservesFiniteColimits_actionLeft M X
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := hCE
  have iF : F.asEquivalence.functor.Monoidal := ‹F.Monoidal›
  have iG : F.asEquivalence.inverse.Monoidal := F.asEquivalence.inverseMonoidal
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have : (alphaInduction k D M ⋙ Center.forget (ModuleEnd k D M) ⋙
      mopFunctor (ModuleEnd k D M) ⋙ F.asEquivalence.inverse).Additive := by
    have : (mopFunctor (ModuleEnd k D M)).Additive := ⟨rfl⟩
    exact inferInstanceAs ((alphaInduction k D M ⋙ Center.forget (ModuleEnd k D M)) ⋙
      mopFunctor (ModuleEnd k D M) ⋙ F.asEquivalence.inverse).Additive
  set Φ : D ⥤ C := alphaInduction k D M ⋙ Center.forget (ModuleEnd k D M) ⋙
      mopFunctor (ModuleEnd k D M) ⋙ F.asEquivalence.inverse with hΦ
  have hunit : Nonempty (Φ.obj (𝟙_ D) ≅ 𝟙_ C) :=
    ⟨F.asEquivalence.inverse.mapIso ((mopFunctor (ModuleEnd k D M)).mapIso
        (Functor.Monoidal.εIso
          (alphaInduction k D M ⋙ Center.forget (ModuleEnd k D M))).symm) ≪≫
      (Functor.Monoidal.εIso F.asEquivalence.inverse).symm⟩
  have hrev : ∀ X Y : D, Nonempty (Φ.obj (X ⊗ Y) ≅ Φ.obj Y ⊗ Φ.obj X) := fun X Y =>
    ⟨F.asEquivalence.inverse.mapIso ((mopFunctor (ModuleEnd k D M)).mapIso
        (Functor.Monoidal.μIso
          (alphaInduction k D M ⋙ Center.forget (ModuleEnd k D M)) X Y).symm) ≪≫
      (Functor.Monoidal.μIso F.asEquivalence.inverse _ _).symm⟩
  have htensor : ∀ X Y : D, Nonempty (Φ.obj (X ⊗ Y) ≅ Φ.obj X ⊗ Φ.obj Y) := fun X Y => by
    obtain ⟨e⟩ := hrev Y X
    exact ⟨Φ.mapIso (β_ X Y) ≪≫ e⟩
  obtain ⟨f, hf⟩ := exists_ringHom_mk_of_additive k Φ hunit htensor
  -- the image of an object commutes with every object, by the half-braiding
  have hcomm : ∀ (X : D) (Z : C), Nonempty (Φ.obj X ⊗ Z ≅ Z ⊗ Φ.obj X) := by
    intro X Z
    let U : ModuleEnd k D M := (F.obj Z).unmop
    let eZ : Z ≅ F.asEquivalence.inverse.obj (MonoidalOpposite.mop U) :=
      F.asEquivalence.unitIso.app Z
    let e1 : F.asEquivalence.inverse.obj (MonoidalOpposite.mop (alphaObj k D M X)) ⊗
          F.asEquivalence.inverse.obj (MonoidalOpposite.mop U) ≅
        F.asEquivalence.inverse.obj (MonoidalOpposite.mop (U ⊗ alphaObj k D M X)) :=
      Functor.Monoidal.μIso F.asEquivalence.inverse _ _
    let e2 : F.asEquivalence.inverse.obj (MonoidalOpposite.mop U) ⊗
          F.asEquivalence.inverse.obj (MonoidalOpposite.mop (alphaObj k D M X)) ≅
        F.asEquivalence.inverse.obj (MonoidalOpposite.mop (alphaObj k D M X ⊗ U)) :=
      Functor.Monoidal.μIso F.asEquivalence.inverse _ _
    let e3 : F.asEquivalence.inverse.obj (MonoidalOpposite.mop (U ⊗ alphaObj k D M X)) ≅
        F.asEquivalence.inverse.obj (MonoidalOpposite.mop (alphaObj k D M X ⊗ U)) :=
      F.asEquivalence.inverse.mapIso ((mopFunctor (ModuleEnd k D M)).mapIso
        (alphaHalfBraidingIso k X U).symm)
    exact ⟨(Iso.refl (Φ.obj X) ⊗ᵢ eZ) ≪≫ e1 ≪≫ e3 ≪≫ e2.symm ≪≫ (eZ.symm ⊗ᵢ Iso.refl (Φ.obj X))⟩
  have hmk : ∀ (X : D) (Z : C), f (GrothendieckRing.mk X) * GrothendieckRing.mk Z =
      GrothendieckRing.mk Z * f (GrothendieckRing.mk X) := by
    intro X Z
    obtain ⟨e⟩ := hcomm X Z
    rw [hf, ← GrothendieckRing.mk_tensor, ← GrothendieckRing.mk_tensor,
      GrothendieckRing.mk_eq_of_iso e]
  refine ⟨f, fun X => ⟨Φ.obj X, hf X⟩, fun x y => ?_⟩
  induction x using GrothendieckRing.induction_on with
  | h_mk X =>
    induction y using GrothendieckRing.induction_on with
    | h_mk Z => exact hmk X Z
    | h_add y y' hy hy' => rw [mul_add, add_mul, hy, hy']
    | h_neg y hy => rw [mul_neg, neg_mul, hy]
  | h_add x x' hx hx' => rw [map_add, add_mul, mul_add, hx, hx']
  | h_neg x hx => rw [map_neg, neg_mul, mul_neg, hx]

end Dual

end TensorCat
