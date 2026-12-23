/-
Braided fusion categories with a module category whose dual category is pointed: their
Frobenius–Perron dimensions are integers.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.AlphaInduction
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.Integral
import Canon.TensorCat.Invertible
import Canon.TensorCat.ModuleEnd
import Canon.TensorCat.Functor

/-!
# Integrality from a pointed dual category

Let `C` be a braided fusion category over an algebraically closed field, acting on a linear
category `M` in such a way that the monoidal opposite of the dual category of `M` is tensor
equivalent to a pointed fusion category `D`. This is the situation of a categorical Morita
equivalence between `C` and a pointed fusion category.

* In the pointed category `D` the number of simple constituents is a ring homomorphism from
  the Grothendieck ring to the integers: `TensorCat.exists_ringHom_mk_simple_eq_one_of_isPointed`.
* An additive functor between fusion categories that carries tensor products to tensor
  products in the reverse order pulls such a homomorphism back:
  `TensorCat.exists_ringHom_comp_of_additive`.
* The braiding makes the action of an object of `C` on `M` a module endofunctor of `M`;
  followed by the inverse of the tensor equivalence between `D` and the monoidal opposite of
  the dual category, this is such a functor from `C` to `D`. So the Grothendieck ring of `C`
  has a homomorphism to the integers that is non-negative on objects:
  `TensorCat.exists_ringHom_nonneg_of_dual_isPointed`.
* A homomorphism that is non-negative on the simple classes is the Frobenius–Perron
  dimension, which is therefore an integer on every object:
  `TensorCat.isIntegral_of_dual_isPointed`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module MonoidalLeftAction

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Augmentation

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [IsFusion k D]

include k in
/-- **The augmentation of a pointed fusion category.** In a pointed fusion category over an
algebraically closed field there is a ring homomorphism from the Grothendieck ring to the
integers that takes the value `1` on the class of every simple object and a non-negative value
on the class of every object: the number of simple constituents. It is multiplicative because
the tensor product of two simple objects, one of them invertible, is simple. -/
theorem exists_ringHom_mk_simple_eq_one_of_isPointed (hD : IsPointed D) :
    ∃ ε : GrothendieckRing D →+* ℤ,
      (∀ Y : D, Simple Y → ε (GrothendieckRing.mk Y) = 1) ∧
        ∀ Y : D, 0 ≤ ε (GrothendieckRing.mk Y) := by
  classical
  obtain ⟨b, hb, hr, -, -⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k (C := D)
  have hfin : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have := Fintype.ofFinite (SimpleClass D)
  let ε₀ : GrothendieckRing D →ₗ[ℤ] ℤ := b.constr ℤ fun _ => (1 : ℤ)
  have hε₀ : ∀ a, ε₀ (b a) = 1 := fun a => by simp [ε₀]
  have hsum : ∀ x : GrothendieckRing D, ε₀ x = ∑ a, b.repr x a := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, hε₀, smul_eq_mul, mul_one]
  have hsimple : ∀ Y : D, Simple Y → ∃ a, GrothendieckRing.mk Y = b a := by
    intro Y hY
    refine ⟨SimpleClass.mk Y, ?_⟩
    rw [hb]
    exact GrothendieckRing.mk_eq_of_iso (SimpleClass.nonempty_out_mk_iso Y).some.symm
  have hmulb : ∀ a a', ε₀ (b a * b a') = 1 := by
    intro a a'
    have hs : Simple (a.out ⊗ a'.out) :=
      IsInvertible.simple_tensor_left k (hD a.out inferInstance) a'.out
    obtain ⟨c, hc⟩ := hsimple _ hs
    rw [hb, hb, ← GrothendieckRing.mk_tensor, hc, hε₀]
  have hmul : ∀ x y : GrothendieckRing D, ε₀ (x * y) = ε₀ x * ε₀ y := by
    intro x y
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    rw [Finset.sum_mul_sum, map_sum, hsum x, hsum y, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [smul_mul_smul_comm, map_smul, hmulb, smul_eq_mul, mul_one]
  have hone : ε₀ 1 = 1 := by
    obtain ⟨c, hc⟩ := hsimple _ (IsFusion.simple_unit k D)
    rw [← GrothendieckRing.mk_unit, hc, hε₀]
  refine ⟨{ toFun := ε₀, map_one' := hone, map_mul' := hmul, map_zero' := map_zero ε₀,
            map_add' := map_add ε₀ }, ?_, ?_⟩
  · intro Y hY
    obtain ⟨a, ha⟩ := hsimple Y hY
    change ε₀ _ = 1
    rw [ha, hε₀]
  · intro Y
    change 0 ≤ ε₀ _
    rw [hsum]
    exact Finset.sum_nonneg fun a _ => GrothendieckRing.repr_mk_nonneg_of_isFusion k b hr Y a

end Augmentation

section Biproduct

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

include k in
/-- In a fusion category, the class of a binary direct sum in the Grothendieck ring is the sum
of the classes of the two summands. -/
theorem GrothendieckRing.mk_pt_eq_add_of_isBilimit {X Y : C} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) :
    (GrothendieckRing.mk b.pt : GrothendieckRing C) =
      GrothendieckRing.mk X + GrothendieckRing.mk Y := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact GrothendieckRing.mk_shortExact (ShortComplex.shortExact_of_binaryBicone b hb)

end Biproduct

section Pullback

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]

include k in
/-- **Pulling a character back along an additive functor that reverses tensor products.** Let
`Φ` be an additive functor between fusion categories that sends the unit object to an object
isomorphic to the unit object and a tensor product `X ⊗ Y` to an object isomorphic to
`Φ Y ⊗ Φ X`. Then every ring homomorphism `ε` from the Grothendieck ring of the target to the
integers gives a ring homomorphism from the Grothendieck ring of the source with the value
`ε [Φ X]` on the class of each object `X`. Short exact sequences of the source split, so that
`Φ` sends them to short exact sequences. -/
theorem exists_ringHom_comp_of_additive (Φ : C ⥤ D) [Φ.Additive]
    (hunit : Nonempty (Φ.obj (𝟙_ C) ≅ 𝟙_ D))
    (htensor : ∀ X Y : C, Nonempty (Φ.obj (X ⊗ Y) ≅ Φ.obj Y ⊗ Φ.obj X))
    (ε : GrothendieckRing D →+* ℤ) :
    ∃ χ : GrothendieckRing C →+* ℤ,
      ∀ X : C, χ (GrothendieckRing.mk X) = ε (GrothendieckRing.mk (Φ.obj X)) := by
  have hiso : ∀ X Y : C, Nonempty (X ≅ Y) →
      ε (GrothendieckRing.mk (Φ.obj X)) = ε (GrothendieckRing.mk (Φ.obj Y)) := by
    rintro X Y ⟨e⟩
    rw [GrothendieckRing.mk_eq_of_iso (Φ.mapIso e)]
  let φ : Skeleton C →* ℤ :=
    { toFun := fun x => ε (GrothendieckRing.mk (Φ.obj ((fromSkeleton C).obj x)))
      map_one' := by
        obtain ⟨e⟩ := hunit
        have h1 : (fromSkeleton C).obj (1 : Skeleton C) ≅ 𝟙_ C := fromSkeletonToSkeletonIso (𝟙_ C)
        rw [hiso _ _ ⟨h1⟩, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit, map_one]
      map_mul' := by
        intro x y
        obtain ⟨e⟩ := htensor ((fromSkeleton C).obj x) ((fromSkeleton C).obj y)
        have hsk : toSkeleton ((fromSkeleton C).obj (x * y)) =
            toSkeleton ((fromSkeleton C).obj x ⊗ (fromSkeleton C).obj y) := by
          rw [Skeleton.toSkeleton_tensorObj (C := C), toSkeleton_fromSkeleton_obj,
            toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj]
        obtain ⟨h1⟩ := toSkeleton_eq_iff.mp hsk
        rw [hiso _ _ ⟨h1 ≪≫ fromSkeletonToSkeletonIso _⟩, GrothendieckRing.mk_eq_of_iso e,
          GrothendieckRing.mk_tensor, map_mul, mul_comm] }
  have hφ : ∀ X : C, φ (toSkeleton X) = ε (GrothendieckRing.mk (Φ.obj X)) := fun X =>
    hiso _ _ ⟨fromSkeletonToSkeletonIso X⟩
  have hses : ∀ S : ShortComplex C, S.ShortExact →
      φ (toSkeleton S.X₂) = φ (toSkeleton S.X₁) + φ (toSkeleton S.X₃) := by
    intro S hS
    rw [hφ, hφ, hφ, ← map_add]
    congr 1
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

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M]

/-- **A dimension character from a pointed dual category.** Let `C` be a braided fusion
category over an algebraically closed field acting on a linear category `M`, and suppose that
the monoidal opposite of the dual category of `M` is tensor equivalent to a pointed fusion
category `D`. Then the Grothendieck ring of `C` has a ring homomorphism to the integers that is
non-negative on the class of every object. It counts the simple constituents in `D` of the
image of an object under the composite of three functors: the action of the object on `M`, as
an object of the dual category; the passage to the monoidal opposite; and the inverse of the
tensor equivalence with `D`. -/
theorem exists_ringHom_nonneg_of_dual_isPointed (hD : IsPointed D)
    (hDE : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) :
    ∃ χ : GrothendieckRing C →+* ℤ, ∀ X : C, 0 ≤ χ (GrothendieckRing.mk X) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : ∀ X : C, PreservesFiniteColimits (actionLeft M X) := fun X =>
    preservesFiniteColimits_actionLeft M X
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := hDE
  have iF : F.asEquivalence.functor.Monoidal := ‹F.Monoidal›
  have iG : F.asEquivalence.inverse.Monoidal := F.asEquivalence.inverseMonoidal
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have : (alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M) ⋙
      mopFunctor (ModuleEnd k C M) ⋙ F.asEquivalence.inverse).Additive := by
    have : (mopFunctor (ModuleEnd k C M)).Additive := ⟨rfl⟩
    exact inferInstanceAs ((alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M)) ⋙
      mopFunctor (ModuleEnd k C M) ⋙ F.asEquivalence.inverse).Additive
  obtain ⟨ε, -, hε⟩ := exists_ringHom_mk_simple_eq_one_of_isPointed k hD
  obtain ⟨χ, hχ⟩ := exists_ringHom_comp_of_additive k
    (alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M) ⋙
      mopFunctor (ModuleEnd k C M) ⋙ F.asEquivalence.inverse)
    ⟨F.asEquivalence.inverse.mapIso ((mopFunctor (ModuleEnd k C M)).mapIso
        (Functor.Monoidal.εIso
          (alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M))).symm) ≪≫
      (Functor.Monoidal.εIso F.asEquivalence.inverse).symm⟩
    (fun X Y => ⟨F.asEquivalence.inverse.mapIso ((mopFunctor (ModuleEnd k C M)).mapIso
        (Functor.Monoidal.μIso
          (alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M)) X Y).symm) ≪≫
      (Functor.Monoidal.μIso F.asEquivalence.inverse _ _).symm⟩) ε
  exact ⟨χ, fun X => by rw [hχ]; exact hε _⟩

/-- **Integrality from a pointed dual category.** Let `C` be a braided fusion category over an
algebraically closed field acting on a linear category `M`. If the monoidal opposite of the
dual category of `M` is tensor equivalent to a pointed fusion category, the Frobenius–Perron
dimension of every object of `C` is an integer. -/
theorem isIntegral_of_dual_isPointed (hD : IsPointed D)
    (hDE : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) : IsIntegral k C := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_nonneg_of_dual_isPointed M hD hDE
  refine ⟨inferInstance, fun X => ?_⟩
  refine ⟨χ (GrothendieckRing.mk X), ?_⟩
  have := GrothendieckRing.perronEigenvalue_mk_eq_of_ringHom_nonneg k
    ((Int.castRingHom ℝ).comp χ) (fun Y _ => by simpa using hχ Y) X
  simpa [FPdim] using this

end Dual

end TensorCat
