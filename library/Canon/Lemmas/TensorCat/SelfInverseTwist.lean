/-
An invariant of an object whose tensor square is the unit object, and its value in the
matrix model of graded vector spaces.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.VecG.Basic
import Canon.TensorCat.VecG
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# The twist of an object whose tensor square is the unit object

For an object `X` of a monoidal category with an isomorphism `φ : X ⊗ X ≅ 𝟙`, the composite
`X ≅ X ⊗ 𝟙 ≅ X ⊗ (X ⊗ X) ≅ (X ⊗ X) ⊗ X ≅ 𝟙 ⊗ X ≅ X` built from `φ`, the associator and the
unitors is an endomorphism of `X`, `TensorCat.selfInverseTwist X φ`. Monoidal functors
preserve it (`TensorCat.map_selfInverseTwist`).

In the category `Vec_G^ω` an object `Y` with `Y ⊗ Y ≅ 𝟙` has one basis vector, of a degree
`y`, and its twist is the scalar `(ω y 1 1)⁻¹ * (ω y y y)⁻¹ * (ω 1 1 y)⁻¹`
(`TensorCat.VecG.mat_selfInverseTwist`). Hence a category `Vec_G^ω` in which this scalar is
not `1` for some `g` with `g * g = 1` is not tensor equivalent to one in which it is `1`
everywhere, such as the category of the trivial cocycle
(`TensorCat.VecG.not_isTensorEquivalent_of_selfInverseTwist`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u v

section General

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D]

/-- The twist of an object `X` with an isomorphism `φ : X ⊗ X ≅ 𝟙`: the endomorphism
`X ≅ X ⊗ 𝟙 ≅ X ⊗ (X ⊗ X) ≅ (X ⊗ X) ⊗ X ≅ 𝟙 ⊗ X ≅ X` of `X`. -/
def selfInverseTwist (X : C) (φ : X ⊗ X ≅ 𝟙_ C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ φ.inv ≫ (α_ X X X).inv ≫ φ.hom ▷ X ≫ (λ_ X).hom

/-- The image of an isomorphism `X ⊗ X ≅ 𝟙` under a monoidal functor. -/
def mapSelfInverseIso (F : C ⥤ D) [F.Monoidal] (X : C) (φ : X ⊗ X ≅ 𝟙_ C) :
    F.obj X ⊗ F.obj X ≅ 𝟙_ D :=
  Functor.Monoidal.μIso F X X ≪≫ F.mapIso φ ≪≫ (Functor.Monoidal.εIso F).symm

/-- A monoidal functor carries the twist of `X` and `φ` to the twist of the image of `X` and
the image of `φ`. -/
theorem map_selfInverseTwist (F : C ⥤ D) [F.Monoidal] (X : C) (φ : X ⊗ X ≅ 𝟙_ C) :
    F.map (selfInverseTwist X φ) =
      selfInverseTwist (F.obj X) (mapSelfInverseIso F X φ) := by
  simp only [selfInverseTwist, mapSelfInverseIso, Functor.map_comp,
    Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight]

end General

namespace VecG

open groupCohomology

section Entries

variable {k : Type u} [CommRing k] [Nontrivial k] {G : Type v} [Group G]
  {ω : mulCocycles₃ G kˣ}

/-- An object of `Vec_G^ω` whose tensor square is the unit object has exactly one basis
vector. -/
theorem card_ι_of_tensor_self_iso (Y : VecG k ω) (φ : Y ⊗ Y ≅ 𝟙_ (VecG k ω)) :
    Fintype.card Y.ι = 1 := by
  have h := Matrix.square_of_invertible (mat φ.hom) (mat φ.inv)
    (by rw [← mat_comp, φ.hom_inv_id, mat_id]) (by rw [← mat_comp, φ.inv_hom_id, mat_id])
  change Fintype.card (Y.ι × Y.ι) = Fintype.card PUnit at h
  rw [Fintype.card_prod, Fintype.card_punit] at h
  exact Nat.eq_one_of_mul_eq_one_left h

omit [Nontrivial k] in
/-- A composite through an object with at most one basis vector has a product as entry. -/
theorem mat_comp_apply_of_subsingleton {X Y Z : VecG k ω} (hY : Subsingleton Y.ι) (f : X ⟶ Y)
    (g : Y ⟶ Z) (i : X.ι) (j : Y.ι) (l : Z.ι) :
    mat (f ≫ g) i l = mat f i j * mat g j l := by
  rw [mat_comp_apply]
  exact Fintype.sum_eq_single j (fun q hq => absurd (Subsingleton.elim q j) hq)

/-- In `Vec_G^ω`, the twist of an object `Y` with `Y ⊗ Y ≅ 𝟙` is, on its basis vector, of
degree `y`, the scalar `(ω y 1 1)⁻¹ * (ω y y y)⁻¹ * (ω 1 1 y)⁻¹`. -/
theorem mat_selfInverseTwist (Y : VecG k ω) (φ : Y ⊗ Y ≅ 𝟙_ (VecG k ω)) (i : Y.ι) :
    mat (selfInverseTwist Y φ) i i =
      (((ω.1 (Y.deg i) 1 1)⁻¹ * (ω.1 (Y.deg i) (Y.deg i) (Y.deg i))⁻¹ *
        (ω.1 1 1 (Y.deg i))⁻¹ : kˣ) : k) := by
  have hsub : Subsingleton Y.ι :=
    Fintype.card_le_one_iff_subsingleton.1 (card_ι_of_tensor_self_iso Y φ).le
  have hs2 : Subsingleton (Y ⊗ Y).ι := inferInstanceAs (Subsingleton (Y.ι × Y.ι))
  have hs3 : Subsingleton (Y ⊗ Y ⊗ Y).ι := inferInstanceAs (Subsingleton (Y.ι × Y.ι × Y.ι))
  have hφ : mat φ.inv PUnit.unit (i, i) * mat φ.hom (i, i) PUnit.unit = 1 := by
    rw [← mat_comp_apply_of_subsingleton hs2 φ.inv φ.hom PUnit.unit (i, i) PUnit.unit,
      φ.inv_hom_id, mat_id]
    exact Matrix.one_apply_eq _
  have h1 : mat (selfInverseTwist Y φ) i i =
      (((ω.1 (Y.deg i) 1 1)⁻¹ : kˣ) : k) * (mat φ.inv PUnit.unit (i, i) *
        ((((ω.1 (Y.deg i) (Y.deg i) (Y.deg i))⁻¹ : kˣ) : k) *
          (mat φ.hom (i, i) PUnit.unit * (((ω.1 1 1 (Y.deg i))⁻¹ : kˣ) : k)))) := by
    unfold selfInverseTwist
    rw [mat_rightUnitor_inv_comp,
      mat_comp_apply_of_subsingleton hs3 (Y ◁ φ.inv) _ (i, PUnit.unit) (i, (i, i)) i,
      mat_whiskerLeft, if_pos rfl, mat_associator_inv_comp, mat_comp_leftUnitor_hom,
      mat_whiskerRight, if_pos rfl]
  rw [h1]
  simp only [Units.val_mul]
  calc (((ω.1 (Y.deg i) 1 1)⁻¹ : kˣ) : k) * (mat φ.inv PUnit.unit (i, i) *
        ((((ω.1 (Y.deg i) (Y.deg i) (Y.deg i))⁻¹ : kˣ) : k) *
          (mat φ.hom (i, i) PUnit.unit * (((ω.1 1 1 (Y.deg i))⁻¹ : kˣ) : k))))
      = (((ω.1 (Y.deg i) 1 1)⁻¹ : kˣ) : k) *
          (((ω.1 (Y.deg i) (Y.deg i) (Y.deg i))⁻¹ : kˣ) : k) *
          (((ω.1 1 1 (Y.deg i))⁻¹ : kˣ) : k) *
          (mat φ.inv PUnit.unit (i, i) * mat φ.hom (i, i) PUnit.unit) := by ring
    _ = _ := by rw [hφ, mul_one]

end Entries

/-- Let `ω` and `ω'` be 3-cocycles on a group `G` with values in the units of a field `k`. If
the scalar `ω g 1 1 * ω g g g * ω 1 1 g` is not `1` for some `g` with `g * g = 1`, and the
scalars `ω' y 1 1 * ω' y y y * ω' 1 1 y` are all `1`, then `Vec_G^ω` and `Vec_G^ω'` are not
tensor equivalent: the twist of the object `δ_g`, whose tensor square is the unit object, is
not the identity, and in `Vec_G^ω'` all such twists are identities. -/
theorem not_isTensorEquivalent_of_selfInverseTwist {k : Type u} [Field k] {G : Type v}
    [Group G] {ω ω' : mulCocycles₃ G kˣ} (g : G) (hg : g * g = 1)
    (hω : ω.1 g 1 1 * ω.1 g g g * ω.1 1 1 g ≠ 1)
    (hω' : ∀ y : G, ω'.1 y 1 1 * ω'.1 y y y * ω'.1 1 1 y = 1) :
    ¬ IsTensorEquivalent k (VecG k ω) (VecG k ω') := by
  rintro ⟨F, hF, hT, -⟩
  have := hT.linear
  let X : VecG k ω := single k ω g
  let φ : X ⊗ X ≅ 𝟙_ (VecG k ω) :=
    monoIso (X := X ⊗ X) (Y := 𝟙_ (VecG k ω)) (Equiv.prodPUnit PUnit) (fun _ => hg.symm)
      fun _ => 1
  have h1 : selfInverseTwist X φ =
      ((((ω.1 g 1 1)⁻¹ * (ω.1 g g g)⁻¹ * (ω.1 1 1 g)⁻¹ : kˣ) : k)) • 𝟙 X := by
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_selfInverseTwist, mat_smul, Matrix.smul_apply, mat_id, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  have h2 := map_selfInverseTwist F X φ
  rw [h1, F.map_smul, F.map_id] at h2
  have hcard := card_ι_of_tensor_self_iso (F.obj X) (mapSelfInverseIso F X φ)
  obtain ⟨i⟩ : Nonempty (F.obj X).ι := Fintype.card_pos_iff.1 (by rw [hcard]; exact one_pos)
  have h3 : mat ((((ω.1 g 1 1)⁻¹ * (ω.1 g g g)⁻¹ * (ω.1 1 1 g)⁻¹ : kˣ) : k) • 𝟙 (F.obj X)) i i =
      mat (selfInverseTwist (F.obj X) (mapSelfInverseIso F X φ)) i i := by rw [h2]
  rw [mat_smul, Matrix.smul_apply, mat_id, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    mat_selfInverseTwist] at h3
  have h4 := Units.ext h3
  have h5 : (ω'.1 ((F.obj X).deg i) 1 1)⁻¹ *
      (ω'.1 ((F.obj X).deg i) ((F.obj X).deg i) ((F.obj X).deg i))⁻¹ *
      (ω'.1 1 1 ((F.obj X).deg i))⁻¹ = 1 := by
    rw [← mul_inv, ← mul_inv, hω' ((F.obj X).deg i), inv_one]
  rw [h5, ← mul_inv, ← mul_inv, inv_eq_one] at h4
  exact hω h4

end VecG

end TensorCat
