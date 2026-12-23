import Canon.Lemmas.LanglandsSatake.Fibre.SumHom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationPoints

/-!
# Sums of windows in families

A family over `Spec R` of matrices from the slots of two levels to those of a third gives the
family of direct sums of lattices: the sum in the coordinates of the two levels followed by the
change of coordinates of the family.  At a rational point it is the sum at that point.

## Main definitions

* `LanglandsSatake.familySumAmbient`: `(V, V', s) ↦ ((V ⊕ V') P_s, s)`.

## Main results

* `LanglandsSatake.isPointOf_familySumAmbient`: the values.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a b c : ℕ} {R : Type u} [CommRing R] [Algebra k R]
  (P : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R)
  (hP : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R, P j * D = 1)

/-- The sum in one factor, in the coordinates of the two levels. -/
def sumFactor (a c : ℕ) (j : Fin ρ.count) :
    ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶
      latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j c) :=
  prod.map (latticeProj ρ a j) (latticeProj ρ c j) ≫
    splitHom (1 : Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j a ⊕ ρ.Slots j c) k)
      ⟨1, one_mul 1, one_mul 1⟩

/-- **The family of direct sums of lattices.** -/
def familySumAmbient :
    (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶
      ρ.latticeAmbient b k ⨯ baseOver k R :=
  prod.lift (Pi.lift fun j => prod.map (sumFactor ρ a c j) (𝟙 _) ≫
    matrixImageHom (squareRows (P j)) (exists_rightInverse_squareRows (hP j)) ≫ prod.fst) prod.snd

/-- The parameter is kept. -/
theorem familySumAmbient_snd : familySumAmbient ρ P hP ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

/-- The factors. -/
theorem familySumAmbient_factor (j : Fin ρ.count) :
    familySumAmbient ρ P hP ≫ prod.fst ≫ latticeProj ρ b j =
      prod.map (sumFactor ρ a c j) (𝟙 _) ≫
        matrixImageHom (squareRows (P j)) (exists_rightInverse_squareRows (hP j)) ≫ prod.fst := by
  unfold familySumAmbient
  exact (prod.lift_fst_assoc _ _ _).trans (Pi.lift_π _ _)

/-- The values: the sum in the coordinates of the family. -/
theorem isPointOf_familySumAmbient (j : Fin ρ.count) {A : Type u} [CommRing A] [Algebra k A]
    [Algebra R A] [IsScalarTower k R A] {X : Over (Spec (CommRingCat.of k))}
    {g : X ⟶ (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R}
    {x : Spec (CommRingCat.of A) ⟶ X.left}
    (hs : x ≫ (g ≫ prod.snd).left = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    {N₁ : Submodule A (ρ.Slots j a → A)} {N₂ : Submodule A (ρ.Slots j c → A)}
    (h₁ : IsPointOf (x ≫ (g ≫ prod.fst ≫ prod.fst ≫ latticeProj ρ a j).left) N₁)
    (h₂ : IsPointOf (x ≫ (g ≫ prod.fst ≫ prod.snd ≫ latticeProj ρ c j).left) N₂) :
    IsPointOf (x ≫ (g ≫ familySumAmbient ρ P hP ≫ prod.fst ≫ latticeProj ρ b j).left)
      (splitEquations ((P j).map (algebraMap R A)) N₁ N₂) := by
  rw [familySumAmbient_factor, ← Category.assoc, ← point_comp]
  have hsum : IsPointOf (x ≫ (g ≫ prod.fst ≫ sumFactor ρ a c j).left) (sumEquations N₁ N₂) := by
    have h : IsPointOf ((x ≫ (g ≫ prod.fst ≫
        prod.map (latticeProj ρ a j) (latticeProj ρ c j)).left) ≫
        (splitHom (1 : Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j a ⊕ ρ.Slots j c) k)
          ⟨1, one_mul 1, one_mul 1⟩).left) _ :=
      isPointOf_splitHom _ _ (by rw [point_comp]; simpa using h₁)
          (by rw [point_comp]; simpa using h₂)
    rw [point_comp, Matrix.map_one _ (map_zero _) (map_one _), splitEquations,
      Matrix.mulVecLin_one, Submodule.comap_id] at h
    simpa only [sumFactor, Category.assoc] using h
  have h := isPointOf_matrixImageHom (k := k) (squareRows (P j))
    (exists_rightInverse_squareRows (hP j)) (x := x ≫ (g ≫ prod.map (sumFactor ρ a c j) (𝟙 _)).left)
    (by rw [point_comp, Category.assoc, prod.map_snd, Category.comp_id]; exact hs)
    (by rw [point_comp, Category.assoc, prod.map_fst]; exact hsum)
  rwa [squareRows_map, matrixImage_squareRows] at h

end SatakePackage.LanglandsSatake

end
