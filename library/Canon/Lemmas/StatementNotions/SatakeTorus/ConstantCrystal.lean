import Canon.Lemmas.StatementNotions.SatakeTorus.CrystalDescent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Constant crystals

On every functor of points the free modules on a fixed index type form a crystal, the maps acting
on the coefficients.

## Main definitions

* `StatementNotions.SatakeTorus.constantCrystal`: the constant crystal of rank `ι`.
-/

noncomputable section

universe u w

open CategoryTheory Opposite

namespace StatementNotions.SatakeTorus

variable {k : Type u} [CommRing k] (F : CommAlgCat.{u} k ⥤ Type w) (ι : Type u)

/-- A map of rings applied to the coefficients, as a semilinear map of free modules. -/
def coefficientMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (ι →₀ R) →ₛₗ[f] ι →₀ S where
  toFun := Finsupp.mapRange f (map_zero f)
  map_add' := Finsupp.mapRange_add (map_add f)
  map_smul' r v := Finsupp.ext fun i => by simp

/-- A semilinear map out of a free module factors uniquely through the map of coefficients. -/
theorem existsUnique_coefficientMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Type u) [AddCommGroup P] [Module S P] (g : (ι →₀ R) →ₛₗ[f] P) :
    ∃! L : (ι →₀ S) →ₗ[S] P, ∀ x, L (coefficientMap ι f x) = g x := by
  refine ⟨Finsupp.linearCombination S fun i => g (Finsupp.single i 1), fun x => ?_,
    fun L hL => Finsupp.lhom_ext fun i s => ?_⟩
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i r =>
      have h := g.map_smulₛₗ r (Finsupp.single i 1)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h
      rw [h]
      simp [coefficientMap]
  · have h := hL (Finsupp.single i 1)
    simp only [coefficientMap, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_single,
      map_one] at h
    rw [Finsupp.linearCombination_single, ← h, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]

/-- The free modules on `ι` at all de Rham points. -/
def constantModules : PointModules F where
  obj X := (ModuleCat.of ((pointAlgebra F).obj X) (ι →₀ (pointAlgebra F).obj X) :)
  map {X Y} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((pointAlgebra F).map f).hom).obj
      (ModuleCat.of ((pointAlgebra F).obj Y) (ι →₀ (pointAlgebra F).obj Y)))
    { toFun := coefficientMap ι ((pointAlgebra F).map f).hom
      map_add' := map_add _
      map_smul' := (coefficientMap ι ((pointAlgebra F).map f).hom).map_smulₛₗ }
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun v => Finsupp.ext fun i =>
    congrArg (fun φ : (pointAlgebra F).obj X ⟶ (pointAlgebra F).obj X =>
      φ.hom ((v : ι →₀ (pointAlgebra F).obj X) i)) ((pointAlgebra F).map_id X)
  map_comp {X Y Z} f g := ModuleCat.hom_ext <| LinearMap.ext fun v => Finsupp.ext fun i =>
    congrArg (fun φ : (pointAlgebra F).obj X ⟶ (pointAlgebra F).obj Z =>
      φ.hom ((v : ι →₀ (pointAlgebra F).obj X) i)) ((pointAlgebra F).map_comp f g)

/-- **The constant crystal of rank `ι`.** -/
def constantCrystal : Crystal F :=
  ⟨constantModules F ι, isCartesian_of_existsUnique _ fun _ _ f P _ _ g =>
    existsUnique_coefficientMap ι ((pointAlgebra F).map f).hom P g⟩

/-- The value of the constant crystal at a point is free on `ι`. -/
theorem constantCrystal_value (R : CommAlgCat.{u} k)
    (y : F.obj ((CommAlgCat.nilradicalReduction k).obj R)) :
    Nonempty ((constantCrystal F ι).value R y ≃ₗ[R] ι →₀ R) :=
  ⟨LinearEquiv.refl R (ι →₀ R)⟩

end StatementNotions.SatakeTorus

end
