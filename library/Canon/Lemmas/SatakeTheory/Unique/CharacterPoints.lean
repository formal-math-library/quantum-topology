import Canon.DerivedGeometry.ClassifyingMap
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The values of points of a diagonalisable group at characters

A point of the diagonalisable group with characters `X` has a unit as value at every character.  For
a product of cyclic groups a point is the same as units of the given orders, its values at the
generators.

## Main definitions

* `SatakeTheory.characterValue`: the value at a character.
* `SatakeTheory.characterHom`: the values at all characters, a homomorphism.

## Main results

* `SatakeTheory.characterHom_injective`, `SatakeTheory.characterHom_surjective`: points are the same as
  homomorphisms from the characters to the units.
* `SatakeTheory.hom_ext_piZMod`, `SatakeTheory.exists_hom_piZMod`: homomorphisms from a product of
  cyclic groups are the same as elements of the given orders.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry WithConv

namespace SatakeTheory

variable {k : Type u} [CommRing k] {X : Type} [AddCommGroup X]

/-- The value of a point at a character, a unit. -/
def characterValue (χ : X) (R : CommAlgCat.{u} k) :
    (affineGroupFunctor k (AddMonoidAlgebra k X)).obj R →* Rˣ :=
  Units.map
    { toFun := fun f : WithConv (AddMonoidAlgebra k X →ₐ[k] R) =>
        f.ofConv (AddMonoidAlgebra.single χ 1)
      map_one' := by simp
      map_mul' := fun f g => by simp [AlgHom.convMul_apply] }

/-- The values are natural. -/
theorem characterValue_map (χ : X) {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (affineGroupFunctor k (AddMonoidAlgebra k X)).obj R) :
    characterValue χ S ((affineGroupFunctor k (AddMonoidAlgebra k X)).map f g) =
      Units.map f.hom.toRingHom.toMonoidHom (characterValue χ R g) :=
  Units.ext rfl

/-- The value at the image of a character. -/
theorem characterValue_pointsPrecomp {Y : Type} [AddCommGroup Y] (φ : Y →+ X) (χ : Y)
    (R : CommAlgCat.{u} k) (g : (affineGroupFunctor k (AddMonoidAlgebra k X)).obj R) :
    characterValue χ R (pointsPrecomp (AddMonoidAlgebra.mapDomainBialgHom k φ) R g) =
      characterValue (φ χ) R g :=
  Units.ext (congrArg g.1.ofConv
    (AddMonoidAlgebra.mapDomain_single (f := φ) (a := χ) (r := (1 : k))))

/-- The values of a point multiply like the characters. -/
def characterHom {R : CommAlgCat.{u} k}
    (g : (affineGroupFunctor k (AddMonoidAlgebra k X)).obj R) : X →+ Additive Rˣ where
  toFun χ := .ofMul (characterValue χ R g)
  map_zero' := Units.ext (map_one g.1.ofConv)
  map_add' χ ψ := Units.ext ((congrArg g.1.ofConv
    ((AddMonoidAlgebra.single_mul_single χ ψ (1 : k) 1).trans (by rw [mul_one])).symm).trans
      (map_mul g.1.ofConv _ _))

/-- Points with the same values are equal. -/
theorem characterHom_injective {R : CommAlgCat.{u} k} :
    Function.Injective (characterHom (k := k) (X := X) (R := R)) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext
    (fun χ => congrArg Units.val (congrArg Additive.toMul (DFunLike.congr_fun h χ))) (by ext)))

/-- Every homomorphism from the characters to the units is the values of a point. -/
theorem characterHom_surjective {R : CommAlgCat.{u} k} :
    Function.Surjective (characterHom (k := k) (X := X) (R := R)) := fun f => by
  let pt : (X →+ Additive Rˣ) → WithConv (AddMonoidAlgebra k X →ₐ[k] R) := fun f =>
    toConv (AddMonoidAlgebra.lift k R X
      ((Units.coeHom R).comp (AddMonoidHom.toMultiplicativeLeft f)))
  have hpt : ∀ f χ, (pt f).ofConv (AddMonoidAlgebra.single χ 1) = ((f χ).toMul : R) := fun f χ =>
    (AddMonoidAlgebra.lift_single _ χ (1 : k)).trans (one_smul k _)
  have hext : ∀ {a b : WithConv (AddMonoidAlgebra k X →ₐ[k] R)},
      (∀ χ, a.ofConv (AddMonoidAlgebra.single χ 1) = b.ofConv (AddMonoidAlgebra.single χ 1)) →
        a = b := fun h => WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext h (by ext))
  refine ⟨⟨pt f, pt (-f), hext fun χ => ?_, hext fun χ => ?_⟩, AddMonoidHom.ext fun χ =>
    Units.ext (hpt f χ)⟩
  · simp [AlgHom.convMul_apply, hpt]
  · simp [AlgHom.convMul_apply, hpt]

section Cyclic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {A : Type u} [AddCommGroup A]

/-- Homomorphisms from a product of cyclic groups are determined by the generators. -/
theorem hom_ext_piZMod {f g : (∀ i, ZMod (n i)) →+ A}
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
  have e : f.comp (AddMonoidHom.single _ i) = g.comp (AddMonoidHom.single _ i) := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
    have : (m : ZMod (n i)) = m • (1 : ZMod (n i)) := by simp
    rw [this, map_zsmul, map_zsmul]
    exact congrArg (m • ·) (h i)
  exact DFunLike.congr_fun e x

/-- Elements of the given orders are the values at the generators of a homomorphism. -/
theorem exists_hom_piZMod {v : ι → A} (hv : ∀ i, n i • v i = 0) :
    ∃ f : (∀ i, ZMod (n i)) →+ A, ∀ i, f (Pi.single i 1) = v i := by
  refine ⟨∑ i, (ZMod.lift (n i) ⟨zmultiplesHom A (v i), by simpa using hv i⟩).comp
    (Pi.evalAddMonoidHom _ i), fun i => ?_⟩
  rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_single i]
  · have h := ZMod.lift_coe (n i) ⟨zmultiplesHom A (v i), by simpa using hv i⟩ 1
    simpa using h
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

end Cyclic

end SatakeTheory

end
