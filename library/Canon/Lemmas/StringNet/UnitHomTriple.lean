/-
Non-zero morphisms from the unit object to a product of three simple objects.
-/
import Canon.CombinatorialMap.Branching
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.StringNet.Decoration
import Canon.Lemmas.StringNet.VecG
import Canon.Lemmas.StringNet.Walk
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# Morphisms from the unit object to a product of three objects

A triple of objects `X`, `Y`, `Z` of a monoidal category is called admissible here when there is
a non-zero morphism from the unit object to `X ⊗ Y ⊗ Z`. This file collects what is needed to
decide this for simple objects of a fusion category.

## Main results

* `StringNet.exists_unit_hom_ne_zero_congr`: the condition only depends on the three objects
  up to isomorphism.
* `StringNet.exists_unit_hom_ne_zero_rotate`: in a pivotal category the condition for
  `X, Y, Z` is the condition for `Y, Z, X`.
* `StringNet.exists_unit_hom_ne_zero_iff_fusionCoeff`: in a multifusion category the condition
  says that the fusion multiplicity of the dual of the third object in the product of the first
  two is not zero.
* `StringNet.exists_unit_hom_ne_zero_unit`: the unit object taken three times.
* `TensorCat.VecG.exists_unit_hom_ne_zero_iff`: for graded vector spaces of a group, the product
  of the three degrees is trivial.
* `mul_mul_eq_one_iff_rotate`: a trivial product of three elements of a group may be rotated.
* `CombinatorialMapB.eq_or_eq_or_eq_of_face_eq`: a triangular face has three sides.
-/

universe w v u t

open CategoryTheory MonoidalCategory TensorCat Module

namespace StringNet

section Congr

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An isomorphism of the targets carries non-zero morphisms to non-zero morphisms. -/
theorem exists_hom_ne_zero_congr {A B B' : C} (e : B ≅ B') :
    (∃ φ : A ⟶ B, φ ≠ 0) ↔ ∃ φ : A ⟶ B', φ ≠ 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ ≫ e.hom, fun h => hφ ?_⟩
    rw [← Category.comp_id φ, ← e.hom_inv_id, ← Category.assoc, h, Limits.zero_comp]
  · rintro ⟨φ, hφ⟩
    refine ⟨φ ≫ e.inv, fun h => hφ ?_⟩
    rw [← Category.comp_id φ, ← e.inv_hom_id, ← Category.assoc, h, Limits.zero_comp]

variable [MonoidalCategory C]

/-- Whether there is a non-zero morphism from the unit object to a product of three objects
only depends on the three objects up to isomorphism. -/
theorem exists_unit_hom_ne_zero_congr {X Y Z X' Y' Z' : C} (hX : Nonempty (X ≅ X'))
    (hY : Nonempty (Y ≅ Y')) (hZ : Nonempty (Z ≅ Z')) :
    (∃ φ : 𝟙_ C ⟶ X ⊗ Y ⊗ Z, φ ≠ 0) ↔ ∃ φ : 𝟙_ C ⟶ X' ⊗ Y' ⊗ Z', φ ≠ 0 := by
  obtain ⟨eX⟩ := hX
  obtain ⟨eY⟩ := hY
  obtain ⟨eZ⟩ := hZ
  exact exists_hom_ne_zero_congr (eX ⊗ᵢ eY ⊗ᵢ eZ)

end Congr

section Rotate

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

include k in
/-- In a pivotal category there is a non-zero morphism from the unit object to `X ⊗ Y ⊗ Z` if
and only if there is one to `Y ⊗ Z ⊗ X`: the first factor is turned around to the last place. -/
theorem exists_unit_hom_ne_zero_rotate (X Y Z : C) :
    (∃ φ : 𝟙_ C ⟶ X ⊗ Y ⊗ Z, φ ≠ 0) ↔ ∃ φ : 𝟙_ C ⟶ Y ⊗ Z ⊗ X, φ ≠ 0 := by
  refine Iff.trans ?_ (exists_hom_ne_zero_congr (α_ Y Z X))
  exact ⟨fun ⟨φ, hφ⟩ => ⟨rotateHom k X (Y ⊗ Z) φ, (LinearEquiv.map_ne_zero_iff _).2 hφ⟩,
    fun ⟨ψ, hψ⟩ => ⟨(rotateHom k X (Y ⊗ Z)).symm ψ, (LinearEquiv.map_ne_zero_iff _).2 hψ⟩⟩

end Rotate

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a multifusion category there is a non-zero morphism from the unit object to the product
of objects `X`, `Y` and the chosen object of a class `c` of simple objects if and only if the
fusion multiplicity of the chosen object of the dual class of `c` in `X ⊗ Y` is not zero. -/
theorem exists_unit_hom_ne_zero_iff_fusionCoeff [IsMultifusion k C] (X Y : C)
    (c : SimpleClass C) :
    (∃ φ : 𝟙_ C ⟶ X ⊗ Y ⊗ c.out, φ ≠ 0) ↔
      fusionCoeff k X Y (SimpleClass.dual k c).out ≠ 0 := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have := IsLocallyFinite.finite_hom (k := k) (SimpleClass.dual k c).out (X ⊗ Y)
  obtain ⟨p⟩ : Nonempty (ExactPairing (SimpleClass.dual k c).out c.out) := by
    have h := SimpleClass.nonempty_exactPairing_out_dual k (SimpleClass.dual k c)
    rwa [SimpleClass.dual_dual] at h
  have h1 : (∃ φ : 𝟙_ C ⟶ X ⊗ Y ⊗ c.out, φ ≠ 0) ↔
      ∃ ψ : 𝟙_ C ⊗ (SimpleClass.dual k c).out ⟶ X ⊗ Y, ψ ≠ 0 := by
    refine (exists_hom_ne_zero_congr (α_ X Y c.out).symm).trans ?_
    have h0 : ∀ ψ : 𝟙_ C ⊗ (SimpleClass.dual k c).out ⟶ X ⊗ Y,
        tensorRightHomEquiv (𝟙_ C) (SimpleClass.dual k c).out c.out (X ⊗ Y) ψ = 0 ↔ ψ = 0 := by
      intro ψ
      have hz : tensorRightHomEquiv (𝟙_ C) (SimpleClass.dual k c).out c.out (X ⊗ Y) 0 = 0 := by
        simp [tensorRightHomEquiv]
      exact ⟨fun h => (tensorRightHomEquiv _ _ _ _).injective (h.trans hz.symm),
        fun h => h ▸ hz⟩
    exact ⟨fun ⟨φ, hφ⟩ => ⟨(tensorRightHomEquiv _ _ _ _).symm φ, fun h => hφ (by
        rw [← (tensorRightHomEquiv (𝟙_ C) (SimpleClass.dual k c).out c.out (X ⊗ Y)).apply_symm_apply
          φ]
        exact (h0 _).2 h)⟩,
      fun ⟨ψ, hψ⟩ => ⟨tensorRightHomEquiv _ _ _ _ ψ, fun h => hψ ((h0 ψ).1 h)⟩⟩
  have h2 : (∃ ψ : 𝟙_ C ⊗ (SimpleClass.dual k c).out ⟶ X ⊗ Y, ψ ≠ 0) ↔
      ∃ ψ : (SimpleClass.dual k c).out ⟶ X ⊗ Y, ψ ≠ 0 := by
    constructor
    · rintro ⟨ψ, hψ⟩
      refine ⟨(λ_ _).inv ≫ ψ, fun h => hψ ?_⟩
      rw [← Category.id_comp ψ, ← (λ_ _).hom_inv_id, Category.assoc, h, Limits.comp_zero]
    · rintro ⟨ψ, hψ⟩
      refine ⟨(λ_ _).hom ≫ ψ, fun h => hψ ?_⟩
      rw [← Category.id_comp ψ, ← (λ_ _).inv_hom_id, Category.assoc, h, Limits.comp_zero]
  rw [h1, h2, fusionCoeff, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]

/-- In a fusion category there is a non-zero morphism from the unit object to the product of
three copies of the chosen object of the class of the unit object. -/
theorem exists_unit_hom_ne_zero_unit [IsFusion k C] :
    ∃ φ : 𝟙_ C ⟶ (SimpleClass.unit k C).out ⊗ (SimpleClass.unit k C).out ⊗
      (SimpleClass.unit k C).out, φ ≠ 0 := by
  have := IsFusion.simple_unit k C
  have e : Nonempty ((SimpleClass.unit k C).out ≅ 𝟙_ C) := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  refine (exists_unit_hom_ne_zero_congr e e e).2 ?_
  refine (exists_hom_ne_zero_congr ((λ_ (𝟙_ C ⊗ 𝟙_ C)) ≪≫ λ_ (𝟙_ C))).2 ⟨𝟙 (𝟙_ C), id_nonzero _⟩

end Fusion

end StringNet

namespace TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- For graded vector spaces of a group, there is a non-zero morphism from the unit object to
the product of the chosen objects of three classes of simple objects if and only if the product
of the degrees of the three classes is trivial. -/
theorem exists_unit_hom_ne_zero_iff (a b c : SimpleClass (VecG k ω)) :
    (∃ φ : 𝟙_ (VecG k ω) ⟶ a.out ⊗ b.out ⊗ c.out, φ ≠ 0) ↔
      classDeg k ω a * classDeg k ω b * classDeg k ω c = 1 := by
  classical
  obtain ⟨ea⟩ := nonempty_out_iso_single_classDeg a
  obtain ⟨eb⟩ := nonempty_out_iso_single_classDeg b
  obtain ⟨ec⟩ := nonempty_out_iso_single_classDeg c
  obtain ⟨t₁⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) (classDeg k ω b)
    (classDeg k ω c)
  obtain ⟨t₂⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) (classDeg k ω a)
    (classDeg k ω b * classDeg k ω c)
  obtain ⟨u⟩ := nonempty_unit_iso_single (k := k) (ω := ω)
  have := fun X Y : VecG k ω => finite_hom X Y
  have h := LinearEquiv.finrank_eq (Linear.homCongr k u
    ((ea ⊗ᵢ eb ⊗ᵢ ec) ≪≫ (Iso.refl _ ⊗ᵢ t₁) ≪≫ t₂))
  rw [finrank_single_hom_single] at h
  rw [← Module.finrank_pos_iff_exists_ne_zero (R := k), h, mul_assoc]
  by_cases hp : (1 : G) = classDeg k ω a * (classDeg k ω b * classDeg k ω c)
  · simp [hp.symm]
  · simp [hp, eq_comm]

/-- For graded vector spaces of a group, there is a non-zero morphism from the unit object to
the product of the chosen objects of the classes of the one-dimensional objects of degrees
`x`, `y`, `z` if and only if `x * y * z = 1`. -/
theorem exists_unit_hom_ne_zero_simpleClassEquiv_iff (x y z : G) :
    (∃ φ : 𝟙_ (VecG k ω) ⟶ (simpleClassEquiv k ω x).out ⊗ (simpleClassEquiv k ω y).out ⊗
      (simpleClassEquiv k ω z).out, φ ≠ 0) ↔ x * y * z = 1 := by
  rw [exists_unit_hom_ne_zero_iff, classDeg_simpleClassEquiv, classDeg_simpleClassEquiv,
    classDeg_simpleClassEquiv]

end TensorCat.VecG

/-- In a group, a product of three elements is trivial if and only if the product of the same
elements taken in the next cyclic order is. -/
theorem mul_mul_eq_one_iff_rotate {G : Type*} [Group G] (x y z : G) :
    x * y * z = 1 ↔ y * z * x = 1 := by
  rw [mul_assoc, mul_eq_one_iff_eq_inv, mul_eq_one_iff_inv_eq, eq_comm]

namespace CombinatorialMapB

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- A face of a combinatorial map whose dual is trivalent has three sides: a dart with the same
face as the dart `b` is `b`, the next side of the face or the side after it. -/
theorem eq_or_eq_or_eq_of_face_eq (hM : M.dual.IsTrivalent) {b d : D}
    (h : M.face b = M.face d) :
    d = b ∨ d = M.dual.rot b ∨ d = M.dual.rot (M.dual.rot b) := by
  obtain ⟨i, hi⟩ := (M.face_eq_iff b d).1 h
  have h3 : (M.rot⁻¹ * M.flip) ^ (3 : ℤ) = 1 := by
    ext x
    exact (hM x).1
  have hd : d = ((M.rot⁻¹ * M.flip) ^ (i % 3)) b := by
    rw [← hi]
    conv_lhs => rw [← Int.mul_ediv_add_emod i 3]
    rw [zpow_add, zpow_mul, h3, one_zpow, one_mul]
  have h0 := Int.emod_nonneg i (by norm_num : (3 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos i (by norm_num : (0 : ℤ) < 3)
  obtain h | h | h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  · exact Or.inl (by rw [hd, h]; rfl)
  · exact Or.inr (Or.inl (by rw [hd, h]; rfl))
  · exact Or.inr (Or.inr (by rw [hd, h]; rfl))

end CombinatorialMapB
