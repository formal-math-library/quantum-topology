/-
Objects whose tensor square is the direct sum of the unit object and the object itself.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.AlphaInduction
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SelfTensorSimple
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.Functor
import Canon.TensorCat.ModuleEnd

/-!
# Objects with `X ⊗ X ≅ 𝟙 ⊕ X`

In a fusion category, an object `Y` whose tensor square is the direct sum of the unit object
and `Y` has a Frobenius–Perron dimension `d` with `d * d = 1 + d`, so `1 < d < 2`. Hence:

* `TensorCat.simple_of_tensor_self_iso`: `Y` is simple;
* `TensorCat.hasSelfTensorSimple_of_tensor_self_iso`: over an algebraically closed field the
  category has the property `TensorCat.HasSelfTensorSimple`, which no category built from the
  vector spaces by graded extensions has.

For a braided fusion category `C` acting on a linear category `M`, the action of an object is
a module endofunctor of `M` through the braiding, and this carries tensor products of `C` to
composites of endofunctors:

* `TensorCat.exists_functor_of_dual`: when `D` is tensor equivalent to the monoidal opposite
  of the dual category of `M`, there is an additive functor from `C` to `D` that preserves
  the unit object and reverses tensor products, up to isomorphism;
* `TensorCat.hasSelfTensorSimple_of_dual_of_tensor_self_iso`: if moreover `D` is a fusion
  category, the field is algebraically closed and `C` has an object `X` with
  `X ⊗ X ≅ 𝟙 ⊕ X`, then `D` has the property `TensorCat.HasSelfTensorSimple`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction ZPlusRingB

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Fusion

variable (k : Type w) [Field k] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [IsFusion k D]

include k in
/-- In a fusion category, an object `Y` with `Y ⊗ Y ≅ 𝟙 ⊕ Y` has Frobenius–Perron dimension
`d` with `d * d = 1 + d`. -/
theorem perronEigenvalue_mk_mul_self_of_tensor_self_iso (Y : D) (b : BinaryBicone (𝟙_ D) Y)
    (hb : b.IsBilimit) (e : Y ⊗ Y ≅ b.pt) :
    perronEigenvalue (GrothendieckRing.mk Y : GrothendieckRing D) *
        perronEigenvalue (GrothendieckRing.mk Y : GrothendieckRing D) =
      1 + perronEigenvalue (GrothendieckRing.mk Y : GrothendieckRing D) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  subst ha
  rw [← GrothendieckRing.perronEigenvalue_mk_tensor_of_isFusion k,
    GrothendieckRing.perronEigenvalue_mk_eq_of_iso e,
    GrothendieckRing.perronEigenvalue_mk_shortExact_of_isFusion k
      (ShortComplex.shortExact_of_binaryBicone b hb),
    GrothendieckRing.perronEigenvalue_mk_unit_of_isFusion k]

include k in
/-- In a fusion category, an object `Y` with `Y ⊗ Y ≅ 𝟙 ⊕ Y` is simple: its Frobenius–Perron
dimension is smaller than `2`, while each of two non-zero parts of `Y` would contribute at
least `1`. -/
theorem simple_of_tensor_self_iso (Y : D) (b : BinaryBicone (𝟙_ D) Y) (hb : b.IsBilimit)
    (e : Y ⊗ Y ≅ b.pt) : Simple Y := by
  have h1 := perronEigenvalue_mk_mul_self_of_tensor_self_iso k Y b hb e
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  subst ha
  have hY : ¬ IsZero Y := fun h => by
    rw [GrothendieckRing.perronEigenvalue_mk_of_isZero h] at h1
    norm_num at h1
  have hlt : perronEigenvalue (GrothendieckRing.mk Y : GrothendieckRing D) < 2 := by
    by_contra hge
    push Not at hge
    nlinarith
  refine ⟨fun {A} f _ => ⟨fun hf h0 => ?_, fun hf => ?_⟩⟩
  · subst h0
    apply hY
    rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : A ⟶ Y), comp_zero]
  · by_contra hiso
    have hA : ¬ IsZero A := fun h => hf (h.eq_of_src f 0)
    have hQ : ¬ IsZero (cokernel f) := fun h => by
      have : Epi f := Preadditive.epi_of_isZero_cokernel f h
      exact hiso (isIso_of_mono_of_epi f)
    have hT : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_cokernel f }
    have h2 := GrothendieckRing.perronEigenvalue_mk_shortExact_of_isFusion k hT
    have h3 := GrothendieckRing.one_le_perronEigenvalue_mk_of_isFusion k A hA
    have h4 := GrothendieckRing.one_le_perronEigenvalue_mk_of_isFusion k (cokernel f) hQ
    simp only at h2
    linarith

include k in
/-- A fusion category over an algebraically closed field with an object `Y` such that
`Y ⊗ Y ≅ 𝟙 ⊕ Y` has the property `HasSelfTensorSimple`: the object `Y` is simple, it is not
isomorphic to the unit object, whose dimension is `1`, and the inclusion of the second
summand is a non-zero morphism from `Y` to `Y ⊗ Y`. -/
theorem hasSelfTensorSimple_of_tensor_self_iso [IsAlgClosed k] (Y : D)
    (b : BinaryBicone (𝟙_ D) Y) (hb : b.IsBilimit) (e : Y ⊗ Y ≅ b.pt) :
    HasSelfTensorSimple k D := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  subst ha
  have h1 := perronEigenvalue_mk_mul_self_of_tensor_self_iso k Y b hb e
  have hY : Simple Y := simple_of_tensor_self_iso k Y b hb e
  have hunit : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have hend := IsLocallyFinite.bijective_algebraMap_end k Y
  refine ⟨Y, id_nonzero Y, fun φ => ?_, fun φ => ?_, b.inr ≫ e.inv, fun h0 => ?_⟩
  · obtain ⟨c, hc⟩ := exists_smul_id_eq hend φ
    exact ⟨c, hc.symm⟩
  · by_contra hφ
    have : IsIso φ := isIso_of_hom_simple hφ
    rw [GrothendieckRing.perronEigenvalue_mk_eq_of_iso (asIso φ),
      GrothendieckRing.perronEigenvalue_mk_unit_of_isFusion k] at h1
    norm_num at h1
  · apply id_nonzero Y
    have h2 : b.inr = 0 := by
      rw [← cancel_mono e.inv, h0, zero_comp]
    rw [← b.inr_snd, h2, zero_comp]

end Fusion

section Dual

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M]

/-- **From a braided category to the dual category of a module category.** Let `C` be a
braided fusion category acting on a linear category `M`, and let `D` be tensor equivalent to
the monoidal opposite of the dual category of `M`. There is an additive functor from `C` to
`D` that carries the unit object to an object isomorphic to the unit object and a tensor
product `X ⊗ Y` to an object isomorphic to `Φ Y ⊗ Φ X`: the action of an object on `M`, a
module endofunctor through the braiding, followed by the inverse of the equivalence. -/
theorem exists_functor_of_dual (hDE : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) :
    ∃ (Φ : C ⥤ D) (_ : Φ.Additive), Nonempty (Φ.obj (𝟙_ C) ≅ 𝟙_ D) ∧
      ∀ X Y : C, Nonempty (Φ.obj (X ⊗ Y) ≅ Φ.obj Y ⊗ Φ.obj X) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : ∀ X : C, PreservesFiniteColimits (actionLeft M X) := fun X =>
    preservesFiniteColimits_actionLeft M X
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := hDE
  have iF : F.asEquivalence.functor.Monoidal := ‹F.Monoidal›
  have iG : F.asEquivalence.inverse.Monoidal := F.asEquivalence.inverseMonoidal
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have hadd : (alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M) ⋙
      mopFunctor (ModuleEnd k C M) ⋙ F.asEquivalence.inverse).Additive := by
    have : (mopFunctor (ModuleEnd k C M)).Additive := ⟨rfl⟩
    exact inferInstanceAs ((alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M)) ⋙
      mopFunctor (ModuleEnd k C M) ⋙ F.asEquivalence.inverse).Additive
  exact ⟨alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M) ⋙
      mopFunctor (ModuleEnd k C M) ⋙ F.asEquivalence.inverse, hadd,
    ⟨F.asEquivalence.inverse.mapIso ((mopFunctor (ModuleEnd k C M)).mapIso
        (Functor.Monoidal.εIso
          (alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M))).symm) ≪≫
      (Functor.Monoidal.εIso F.asEquivalence.inverse).symm⟩,
    fun X Y => ⟨F.asEquivalence.inverse.mapIso ((mopFunctor (ModuleEnd k C M)).mapIso
        (Functor.Monoidal.μIso
          (alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M)) X Y).symm) ≪≫
      (Functor.Monoidal.μIso F.asEquivalence.inverse _ _).symm⟩⟩

/-- Let `C` be a braided fusion category over an algebraically closed field acting on a linear
category `M`, and let the fusion category `D` be tensor equivalent to the monoidal opposite
of the dual category of `M`. If `C` has an object `X` with `X ⊗ X ≅ 𝟙 ⊕ X`, then `D` has the
property `HasSelfTensorSimple`: the image of `X` in `D` has the same property as `X`. -/
theorem hasSelfTensorSimple_of_dual_of_tensor_self_iso [IsAlgClosed k] [IsFusion k D]
    (hDE : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) (X : C)
    (b : BinaryBicone (𝟙_ C) X) (hb : b.IsBilimit) (e : X ⊗ X ≅ b.pt) :
    HasSelfTensorSimple k D := by
  obtain ⟨Φ, _, ⟨u⟩, hΦ⟩ := exists_functor_of_dual M hDE
  obtain ⟨t⟩ := hΦ X X
  let b' : BinaryBicone (𝟙_ D) (Φ.obj X) :=
    { pt := Φ.obj b.pt
      fst := Φ.map b.fst ≫ u.hom
      snd := Φ.map b.snd
      inl := u.inv ≫ Φ.map b.inl
      inr := Φ.map b.inr
      inl_fst := by
        rw [Category.assoc, ← Φ.map_comp_assoc, b.inl_fst, Φ.map_id, Category.id_comp,
          u.inv_hom_id]
      inl_snd := by rw [Category.assoc, ← Φ.map_comp, b.inl_snd, Φ.map_zero, comp_zero]
      inr_fst := by rw [← Φ.map_comp_assoc, b.inr_fst, Φ.map_zero, zero_comp]
      inr_snd := by rw [← Φ.map_comp, b.inr_snd, Φ.map_id] }
  have hb' : b'.IsBilimit := isBinaryBilimitOfTotal b' (by
    change (Φ.map b.fst ≫ u.hom) ≫ u.inv ≫ Φ.map b.inl + Φ.map b.snd ≫ Φ.map b.inr = 𝟙 _
    rw [Category.assoc, u.hom_inv_id_assoc, ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_add,
      IsBilimit.binary_total hb, Φ.map_id])
  exact hasSelfTensorSimple_of_tensor_self_iso k (Φ.obj X) b' hb' (t.symm ≪≫ Φ.mapIso e)

end Dual

end TensorCat
