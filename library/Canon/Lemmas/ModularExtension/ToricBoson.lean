import Canon.Lemmas.ModularExtension.ToricSquare
import Canon.Lemmas.TensorCat.SimpleGroup

/-!
# Bosons of the toric code and of the three fermion category

A boson of a braided monoidal category is an object `X`, not isomorphic to the unit object,
with `X ⊗ X ≅ 𝟙` and trivial self-braiding.  The electric line `e = δ_(1,0)` of the toric
code is a boson; it has double braiding `-1` with the image of the fermion of super vector
spaces and admits no non-zero morphism to the unit object or to that image.  The three
fermion category has no boson.

## Main results

* `TensorCat.VecG.nonempty_iso_unit_of_braiding_self_eq_id`: if the braiding scalar `c g g`
  is `1` only for `g = 1`, an object `X` with `X ⊗ X ≅ 𝟙` and trivial self-braiding is
  isomorphic to the unit object.
* `TensorCat.VecG.nonempty_iso_unit_of_braiding_self_eq_id_threeFermion`: the case of the
  three fermion category.
* `TensorCat.VecG.nonempty_toricElectric_tensor_self_iso_unit`,
  `TensorCat.VecG.braiding_toricElectric_self`,
  `TensorCat.VecG.braiding_toricElectric_comp_braiding_fermion`,
  `TensorCat.VecG.toricElectric_hom_unit_eq_zero`,
  `TensorCat.VecG.toricElectric_hom_fermion_eq_zero`: the properties of the electric line.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

section NoBoson

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- If the braiding scalar `c g g` is `1` only for `g = 1`, then an object `X` of the category
of `G`-graded vector spaces with `X ⊗ X` isomorphic to the unit object and with trivial
self-braiding is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_braiding_self_eq_id (hζ : ∀ g : G, ζ.1.2 g g = 1 → g = 1)
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (e : X ⊗ X ≅ 𝟙_ _)
    (h : (β_ X X).hom = 𝟙 (X ⊗ X)) :
    Nonempty (X ≅ 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) := by
  have hs := subsingleton_of_braiding_self_eq_id X h
  obtain ⟨⟨i, -⟩, -⟩ := exists_deg_eq_of_iso e PUnit.unit
  have hi : X.deg i = 1 := hζ _ (braid_self_eq_one_of_braiding_self_eq_id X h i)
  refine ⟨monoIso (Y := 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
    ⟨fun _ => PUnit.unit, fun _ => i, fun j => Subsingleton.elim _ _, fun _ => rfl⟩
    (fun j => ?_) fun _ => 1⟩
  rw [Subsingleton.elim j i, hi]
  rfl

end NoBoson

section ThreeFermion

/-- The three fermion category has no boson: an object `Y` with `Y ⊗ Y` isomorphic to the
unit object and with trivial self-braiding is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_braiding_self_eq_id_threeFermion
    (Y : VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ)))
    (e : Nonempty (Y ⊗ Y ≅ 𝟙_ _)) (h : (β_ Y Y).hom = 𝟙 (Y ⊗ Y)) :
    Nonempty
      (Y ≅ 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ)))) := by
  obtain ⟨e⟩ := e
  refine nonempty_iso_unit_of_braiding_self_eq_id (threeFermionCocycle ℂ) (fun g hg => ?_) Y e
    h
  rw [threeFermionCocycle_braid_self] at hg
  by_contra hg1
  rw [if_neg hg1] at hg
  have h2 : (-1 : ℂ) = 1 := by simpa using congrArg Units.val hg
  norm_num at h2

end ThreeFermion

section Electric

/-- The electric line `e = δ_(1,0)` of the toric code, the category of `ℤ/2 × ℤ/2`-graded
complex vector spaces with braiding `(-1)^(a b')`. -/
noncomputable abbrev toricElectric :
    VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) :=
  single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))

/-- The tensor square of the electric line of the toric code is the unit object. -/
theorem nonempty_toricElectric_tensor_self_iso_unit :
    Nonempty (toricElectric ⊗ toricElectric ≅
      𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))) :=
  nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))

/-- The electric line of the toric code has trivial self-braiding. -/
theorem braiding_toricElectric_self :
    (β_ toricElectric toricElectric).hom = 𝟙 (toricElectric ⊗ toricElectric) := by
  rw [braiding_single_self, toricCocycle_braid_self, if_neg (by decide), Units.val_one,
    one_smul]

/-- The double braiding of the electric line of the toric code with an object isomorphic to
the fermion line `δ_(1,1)` is `-1`. -/
theorem braiding_toricElectric_comp_braiding_of_iso
    {ψ : VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))}
    (e : ψ ≅ single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))) :
    (β_ toricElectric ψ).hom ≫ (β_ ψ toricElectric).hom =
      (-1 : ℂ) • 𝟙 (toricElectric ⊗ ψ) := by
  have h1 : (β_ toricElectric ψ).hom =
      toricElectric ◁ e.hom ≫ (β_ toricElectric _).hom ≫ e.inv ▷ toricElectric := by
    rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight, e.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  have h2 : (β_ ψ toricElectric).hom =
      e.hom ▷ toricElectric ≫ (β_ _ toricElectric).hom ≫ toricElectric ◁ e.inv := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp, e.hom_inv_id,
      whiskerLeft_id, Category.comp_id]
  have h3 := braiding_single_comp_braiding_single (k := ℂ) (toricCocycle ℂ)
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
    (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))
  rw [toricCocycle_pairing] at h3
  have h4 : ((zsign ℂ ((Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)).toAdd.1 *
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)).toAdd.2 +
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)).toAdd.1 *
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)).toAdd.2) : ℂˣ) : ℂ) = -1 := by
    have : (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)).toAdd.1 *
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)).toAdd.2 +
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)).toAdd.1 *
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)).toAdd.2 = 1 := by decide
    rw [this, zsign_one]
    simp
  rw [h4] at h3
  rw [h1, h2]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp,
    reassoc_of% h3, Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← whiskerLeft_comp,
    e.hom_inv_id, whiskerLeft_id]

/-- The double braiding of the electric line of the toric code with the image of the fermion
of super vector spaces is `-1`. -/
theorem braiding_toricElectric_comp_braiding_fermion :
    (β_ toricElectric ((ofSVec (sVecToToric ℂ)).obj SVec.fermion)).hom ≫
        (β_ ((ofSVec (sVecToToric ℂ)).obj SVec.fermion) toricElectric).hom =
      (-1 : ℂ) • 𝟙 (toricElectric ⊗ (ofSVec (sVecToToric ℂ)).obj SVec.fermion) := by
  obtain ⟨e⟩ := nonempty_ofSVec_fermion_iso (sVecToToric ℂ)
  exact braiding_toricElectric_comp_braiding_of_iso e

/-- There is no non-zero morphism from the electric line of the toric code to the unit
object. -/
theorem toricElectric_hom_unit_eq_zero
    (g : toricElectric ⟶ 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))) :
    g = 0 :=
  single_hom_eq_zero (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
    (g := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) (h := 1) (by decide) g

/-- There is no non-zero morphism from the electric line of the toric code to the image of the
fermion of super vector spaces. -/
theorem toricElectric_hom_fermion_eq_zero
    (g : toricElectric ⟶ (ofSVec (sVecToToric ℂ)).obj SVec.fermion) : g = 0 := by
  obtain ⟨e⟩ := nonempty_ofSVec_fermion_iso (sVecToToric ℂ)
  have h : g ≫ e.hom = 0 :=
    single_hom_eq_zero (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
      (g := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
      (h := Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)) (by decide) (g ≫ e.hom)
  calc g = (g ≫ e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    _ = 0 := by rw [h, Limits.zero_comp]

end Electric

end VecG

end TensorCat
