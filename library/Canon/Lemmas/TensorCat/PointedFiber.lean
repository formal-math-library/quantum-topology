import Canon.Lemmas.DrinfeldCenter.PointedCenter
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The pointed category of a bicharacter in modules

The pointed category `TensorCat.Pointed b` of an abelian group `G` with scalars in `R` has one
object for each element of `G`, and its morphisms are scalars.

* `TensorCat.Pointed.fiber b`: the functor to `R`-modules that sends every object to `R` and a
  morphism to the multiplication by its scalar.
* `TensorCat.Pointed.whiskerRight_comp_eq_of_deg`, `TensorCat.Pointed.fiber_map_comp_eq_of_deg`:
  a family of morphisms out of the objects `L ⊗ L∨` that depends only on the degree of `L` does
  not see whether a morphism acts on the first factor or, transposed, on the second.
* `TensorCat.trivialBicharacter G R`: the bicharacter that is constantly `1`.
-/

universe u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The trivial bicharacter: the pairing that is constantly `1`. -/
def trivialBicharacter (G R : Type u) [AddCommGroup G] [CommRing R] : Bicharacter G R where
  toFun _ _ := 1
  map_add_left _ _ _ := (one_mul 1).symm
  map_add_right _ _ _ := (one_mul 1).symm

namespace Pointed

variable {G R : Type u} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

attribute [local instance] Pointed.rigidCategory

/-- The transpose of a morphism, for the left duals, has the same scalar. -/
theorem scalar_leftAdjointMate {x y : Pointed b} (f : x ⟶ y) : scalar (ᘁf) = scalar f := by
  simp [leftAdjointMate]

variable (b) in
/-- The functor from the pointed category to `R`-modules that sends every object to `R` and
a morphism to the multiplication by its scalar. -/
def fiber : Pointed b ⥤ ModuleCat.{u} R where
  obj _ := ModuleCat.of R R
  map f := ModuleCat.ofHom (scalar f • LinearMap.id)
  map_id x := by
    rw [scalar_id, one_smul]
    rfl
  map_comp f g := by
    rw [scalar_comp, ← ModuleCat.ofHom_comp]
    congr 1
    ext
    simp [mul_comm]

/-- In the pointed category a family of morphisms `g_L : L ⊗ L∨ ⟶ Z` whose scalar depends only
on the degree of `L` satisfies `g_B ∘ (f ⊗ B∨) = g_A ∘ (A ⊗ f^t)` for every `f : A ⟶ B`. -/
theorem whiskerRight_comp_eq_of_deg {Z : Pointed b}
    (g : ∀ L : Pointed b, L ⊗ (ᘁL : Pointed b) ⟶ Z)
    (hg : ∀ A B : Pointed b, A.deg = B.deg → scalar (g A) = scalar (g B)) {A B : Pointed b}
    (f : A ⟶ B) : f ▷ (ᘁB : Pointed b) ≫ g B = A ◁ (ᘁf) ≫ g A := by
  apply hom_ext
  rw [scalar_comp, scalar_comp, scalar_whiskerRight, scalar_whiskerLeft, scalar_leftAdjointMate]
  by_cases h : A.deg = B.deg
  · rw [hg A B h]
  · rw [scalar_eq_zero f h, zero_mul, zero_mul]

/-- After the functor to `R`-modules, a family of linear maps `g_L : R ⟶ Z` that depends only
on the degree of `L` satisfies `g_B ∘ (f ⊗ B∨) = g_A ∘ (A ⊗ f^t)` for every `f : A ⟶ B`. -/
theorem fiber_map_comp_eq_of_deg {Z : ModuleCat.{u} R}
    (g : ∀ L : Pointed b, (fiber b).obj (L ⊗ (ᘁL : Pointed b)) ⟶ Z)
    (hg : ∀ A B : Pointed b, A.deg = B.deg → g A = g B) {A B : Pointed b} (f : A ⟶ B) :
    (fiber b).map (f ▷ (ᘁB : Pointed b)) ≫ g B = (fiber b).map (A ◁ (ᘁf)) ≫ g A := by
  change ModuleCat.ofHom (scalar (f ▷ (ᘁB : Pointed b)) • LinearMap.id) ≫ g B =
    ModuleCat.ofHom (scalar (A ◁ (ᘁf)) • LinearMap.id) ≫ g A
  rw [scalar_whiskerRight, scalar_whiskerLeft, scalar_leftAdjointMate]
  by_cases h : A.deg = B.deg
  · rw [hg A B h]
  · rw [scalar_eq_zero f h, zero_smul]
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    exact (map_zero (g B).hom).trans (map_zero (g A).hom).symm

end Pointed

end TensorCat
