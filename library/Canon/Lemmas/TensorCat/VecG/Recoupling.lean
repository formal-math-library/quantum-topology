/-
The associator of graded vector spaces on families of simple objects: the 3-cocycle.
-/
import Canon.Lemmas.TensorCat.MultiplicityDecomposition
import Canon.Lemmas.TensorCat.VecG.Lines

/-!
# The two bracketings of a triple product in `Vec_G^ω`

Let `X : G → Vec_G^ω` be a family of objects with `X x` isomorphic to the one-dimensional
object `δ_x` of degree `x`, for instance chosen representatives of the classes of simple
objects. The morphisms `X_{xy} ⟶ X_x ⊗ X_y` form a line, and there are non-zero vectors
`φ_{x,y}` in these lines such that the associator compares the two ways to split `X_{xyz}` into
three factors by the scalar `ω(x, y, z)`:

`φ_{xy,z} ≫ (φ_{x,y} ▷ X_z) ≫ α = ω(x, y, z) • φ_{x,yz} ≫ (X_x ◁ φ_{y,z})`
(`TensorCat.VecG.exists_fusion_family`).

For a morphism `F : 𝟙 ⟶ X_x ⊗ X_x` the two bracketings with the unit constraints are compared
without any choice: the associator turns `λ⁻¹ ≫ (F ▷ X_x)` into
`ω(1, 1, x) ω(x, x, x) ω(x, 1, 1) • ρ⁻¹ ≫ (X_x ◁ F)`
(`TensorCat.VecG.leftUnitor_inv_comp_whiskerRight_comp_associator_of_iso_single`).
-/

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- For objects `X x` of `Vec_G^ω` isomorphic to the one-dimensional objects `δ_x`, there are
non-zero morphisms `φ_{x,y} : X_{xy} ⟶ X_x ⊗ X_y` for which the associator of `X_x`, `X_y`,
`X_z` turns `φ_{xy,z} ≫ (φ_{x,y} ▷ X_z)` into `ω(x, y, z) • φ_{x,yz} ≫ (X_x ◁ φ_{y,z})`. The
morphism `φ_{x,y}` is indexed by `w` and a proof of `w = x * y`, so that `φ_{x,yz}` has the
source `X_{xyz}`. -/
theorem exists_fusion_family (X : G → VecG k ω) (ε : ∀ x, X x ≅ single k ω x) :
    ∃ φ : ∀ x y w : G, w = x * y → (X w ⟶ X x ⊗ X y),
      (∀ x y w h, φ x y w h ≠ 0) ∧
      ∀ x y z : G,
        φ (x * y) z (x * y * z) rfl ≫ φ x y (x * y) rfl ▷ X z ≫ (α_ (X x) (X y) (X z)).hom =
          ((ω.1 x y z : kˣ) : k) • φ x (y * z) (x * y * z) (mul_assoc x y z) ≫
            X x ◁ φ y z (y * z) rfl := by
  refine ⟨fun x y w h => (ε w).hom ≫ eqToHom (congrArg (single k ω) h) ≫ fusionHom x y ≫
    ((ε x).inv ⊗ₘ (ε y).inv), fun x y w h h0 => ?_, fun x y z => ?_⟩
  · subst h
    have h1 : fusionHom (k := k) (ω := ω) x y = 0 := by
      have h2 := congrArg (fun t => (ε (x * y)).inv ≫ t ≫ ((ε x).hom ⊗ₘ (ε y).hom)) h0
      simpa using h2
    have h3 := congrArg (fun f => mat f PUnit.unit (PUnit.unit, PUnit.unit)) h1
    rw [mat_fusionHom] at h3
    exact one_ne_zero h3
  · simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    rw [conj_whiskerRight_comp_associator_hom (ε x) (ε y) (ε z) (ε (x * y)) (fusionHom x y),
      conj_whiskerLeft (ε x) (ε y) (ε z) (ε (y * z)) (fusionHom y z),
      ← Category.assoc (fusionHom (x * y) z), ← Category.assoc (fusionHom (x * y) z ≫ _),
      Category.assoc (fusionHom (x * y) z), fusionHom_assoc]
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul]

/-- In `Vec_G^ω` the associator turns the first bracketing of a morphism
`f : 𝟙 ⟶ δ_x ⊗ δ_x` with the left unit constraint into the second bracketing with the right
unit constraint, up to the scalar `ω(1, 1, x) ω(x, x, x) ω(x, 1, 1)`. -/
theorem leftUnitor_inv_comp_whiskerRight_comp_associator_single (x : G)
    (f : 𝟙_ (VecG k ω) ⟶ single k ω x ⊗ single k ω x) :
    (λ_ (single k ω x)).inv ≫ f ▷ single k ω x ≫
        (α_ (single k ω x) (single k ω x) (single k ω x)).hom =
      ((ω.1 1 1 x * ω.1 x x x * ω.1 x 1 1 : kˣ) : k) •
        ((ρ_ (single k ω x)).inv ≫ single k ω x ◁ f) := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
  rw [mat_smul, Matrix.smul_apply, mat_leftUnitor_inv_comp, mat_comp_associator_hom,
    mat_whiskerRight, if_pos rfl, mat_rightUnitor_inv_comp, mat_whiskerLeft, if_pos rfl]
  simp only [Units.val_mul, smul_eq_mul]
  have h1 : (((ω.1 x 1 1)⁻¹ : kˣ) : k) * (ω.1 x 1 1 : k) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hd : Obj.deg (single k ω x) PUnit.unit = x := rfl
  rw [hd]
  linear_combination (-((ω.1 1 1 x : kˣ) : k) * ((ω.1 x x x : kˣ) : k) *
    mat f PUnit.unit (PUnit.unit, PUnit.unit)) * h1

/-- The same for an object `S` isomorphic to `δ_x`, for instance a chosen representative of
its class: the associator turns `λ⁻¹ ≫ (F ▷ S)` into
`ω(1, 1, x) ω(x, x, x) ω(x, 1, 1) • ρ⁻¹ ≫ (S ◁ F)` for every morphism `F : 𝟙 ⟶ S ⊗ S`. -/
theorem leftUnitor_inv_comp_whiskerRight_comp_associator_of_iso_single {S : VecG k ω} (x : G)
    (ε : S ≅ single k ω x) (F : 𝟙_ (VecG k ω) ⟶ S ⊗ S) :
    (λ_ S).inv ≫ F ▷ S ≫ (α_ S S S).hom =
      ((ω.1 1 1 x * ω.1 x x x * ω.1 x 1 1 : kˣ) : k) • ((ρ_ S).inv ≫ S ◁ F) := by
  rw [← cancel_mono (ε.hom ⊗ₘ (ε.hom ⊗ₘ ε.hom)),
    leftUnitor_inv_comp_whiskerRight_comp_associator_hom_conj, Linear.smul_comp,
    rightUnitor_inv_comp_whiskerLeft_conj,
    leftUnitor_inv_comp_whiskerRight_comp_associator_single, Linear.comp_smul]

end VecG

end TensorCat
