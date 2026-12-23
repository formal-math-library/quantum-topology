import Canon.DerivedGeometry.ClassifyingMap
import Canon.MainEquivalence.ParabolicComodules

/-!
# Contractions of affine groups

Let `P` be the attractor of a one-parameter group `l` of an affine group and `M` the subgroup of the
fixed points. The affine line acts on `P`, and its units act by conjugation with `l`. The parameter
`0` is the projection to `M`, which forgets the action, so `l` is central in `M`.

## Main definitions

* `SatakeTheory.MainEquivalence.GroupContraction`: contractions of a group onto a subgroup.
* `SatakeTheory.MainEquivalence.leviCocharacter`: the one-parameter group `l` in `M`.
* `SatakeTheory.MainEquivalence.parabolicContraction`: the contraction of `P` onto `M`.

## Main results

* `SatakeTheory.MainEquivalence.contract_coordinate`: units act by conjugation.
* `SatakeTheory.MainEquivalence.isCentralCocharacter_leviCocharacter`: `l` is central in `M`.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra DerivedGeometry SatakeTheory.Parabolic
  MainEquivalence

namespace SatakeTheory.MainEquivalence

section General

variable {k : Type u} [CommRing k]

/-- The coordinate of a point of the multiplicative group. -/
abbrev coordinate {R : Type u} [CommRing R] [Algebra k R] (u : Points k (AddMonoidAlgebra k ℤ) R) :
    R :=
  u.1.ofConv (AddMonoidAlgebra.single 1 1)

theorem coordinate_one {R : Type u} [CommRing R] [Algebra k R] :
    coordinate (1 : Points k (AddMonoidAlgebra k ℤ) R) = 1 := by
  refine (AlgHom.convOne_apply _).trans ?_
  rw [AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one]

theorem coordinate_mul {R : Type u} [CommRing R] [Algebra k R]
    (u v : Points k (AddMonoidAlgebra k ℤ) R) :
    coordinate (u * v) = coordinate u * coordinate v := by
  refine (AlgHom.convMul_apply _ _ _).trans ?_
  rw [AddMonoidAlgebra.comul_single]
  simp
  rfl

variable {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]

/-- A one-parameter group of an affine group is central. -/
def IsCentralCocharacter (z : C →ₐc[k] AddMonoidAlgebra k ℤ) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (u : Points k (AddMonoidAlgebra k ℤ) R) (m : Points k C R),
    Commute (pointsPrecomp z R u) m

/-- The product of an element with a value of a one-parameter group. -/
def twistElement (z : C →ₐc[k] AddMonoidAlgebra k ℤ) {R : CommAlgCat.{u} k}
    (u : Points k (AddMonoidAlgebra k ℤ) R) (m : Points k C R) : Points k C R :=
  pointsPrecomp z R u * m

theorem IsCentralCocharacter.twistElement_mul {z : C →ₐc[k] AddMonoidAlgebra k ℤ}
    (hz : IsCentralCocharacter z) {R : CommAlgCat.{u} k} (u v : Points k (AddMonoidAlgebra k ℤ) R)
    (m n : Points k C R) :
    twistElement z (v * u) (n * m) = twistElement z v n * twistElement z u m := by
  rw [twistElement, twistElement, twistElement, map_mul, mul_assoc, mul_assoc, ← mul_assoc _ n m,
    (hz R u n).eq, mul_assoc]

theorem pointsMap_twistElement (z : C →ₐc[k] AddMonoidAlgebra k ℤ) {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) (u : Points k (AddMonoidAlgebra k ℤ) R) (m : Points k C R) :
    pointsMap k _ f.hom (twistElement z u m) =
      twistElement z (pointsMap k _ f.hom u) (pointsMap k _ f.hom m) :=
  map_mul (pointsMap k _ f.hom) _ _

/-- A *contraction* of the group `P = Spec B` onto its subgroup `M = Spec C`, with inclusion `ι` and
projection `π` on functions, is an action of the affine line on `P`, whose units act by conjugation
with a central one-parameter group `z` of `M`. The data are the products of the values of `z` and of
the action. -/
structure GroupContraction (ι : B →ₐc[k] C) (π : C →ₐc[k] B)
    (z : C →ₐc[k] AddMonoidAlgebra k ℤ) where
  /-- The action of a parameter, followed by the product with a value of `z`. -/
  elem {R : CommAlgCat.{u} k} (s : R) (u : Points k (AddMonoidAlgebra k ℤ) R) (p : Points k B R) :
    Points k B R
  elem_mul {R : CommAlgCat.{u} k} (s : R) (u v : Points k (AddMonoidAlgebra k ℤ) R)
    (p q : Points k B R) : elem s (v * u) (q * p) = elem (coordinate u * s) v q * elem s u p
  pointsMap_elem {R S : CommAlgCat.{u} k} (f : R ⟶ S) (s : R)
    (u : Points k (AddMonoidAlgebra k ℤ) R) (p : Points k B R) : pointsMap k _ f.hom (elem s u p) =
      elem (f.hom s) (pointsMap k _ f.hom u) (pointsMap k _ f.hom p)
  elem_one {R : CommAlgCat.{u} k} (p : Points k B R) : elem (1 : R) 1 p = p
  elem_zero {R : CommAlgCat.{u} k} (p : Points k B R) :
    elem (0 : R) 1 p = pointsPrecomp ι R (pointsPrecomp π R p)
  pointsPrecomp_elem {R : CommAlgCat.{u} k} (s : R) (u : Points k (AddMonoidAlgebra k ℤ) R)
    (p : Points k B R) : pointsPrecomp π R (elem s u p) = twistElement z u (pointsPrecomp π R p)
  central : IsCentralCocharacter z

/-- The trivial elements act trivially. -/
theorem GroupContraction.elem_one_one {ι : B →ₐc[k] C} {π : C →ₐc[k] B}
    {z : C →ₐc[k] AddMonoidAlgebra k ℤ} (c : GroupContraction ι π z) {R : CommAlgCat.{u} k}
    (s : R) : c.elem s 1 1 = 1 := by
  have h := c.elem_mul s 1 1 1 1
  rw [mul_one, mul_one, coordinate_one, one_mul] at h
  exact left_eq_mul.1 h

end General

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ)

/-- **Units act on an attractor by conjugation.** -/
theorem contract_coordinate {R : CommAlgCat.{u} k} (u : Points k (AddMonoidAlgebra k ℤ) R)
    (g : Points k (ParabolicFunctions φ l) R) :
    contract (innerAction φ) l (coordinate u) g =
      pointsPrecomp (parabolicCocharacter φ l) R u * g *
        (pointsPrecomp (parabolicCocharacter φ l) R u)⁻¹ := by
  refine attractorPoint_ext (innerAction φ) l fun x hx a ha => ?_
  let t : Multiplicative X →* R := (pointHom u : AddMonoidAlgebra k ℤ →* R).comp
    ((AddMonoidAlgebra.of k ℤ).comp l.toMultiplicative)
  have ht : subgroupPoints (attractorIdeal (innerAction φ) l)
      (pointsPrecomp (parabolicCocharacter φ l) R u) =
        torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t := by
    have e : (pointHom u).comp (AddMonoidAlgebra.mapDomainBialgHom k l : _ →ₐ[k] _) =
        AddMonoidAlgebra.lift k R X t :=
      algHom_ext_single fun x => by
        rw [AddMonoidAlgebra.lift_single, one_smul]
        exact congrArg (pointHom u) (AddMonoidAlgebra.mapDomainBialgHom_single l x 1)
    exact Units.ext (WithConv.ext (congrArg (AlgHom.comp · (φ : H →ₐ[k] AddMonoidAlgebra k X)) e))
  have h : subgroupPoints (attractorIdeal (innerAction φ) l)
      (pointsPrecomp (parabolicCocharacter φ l) R u * g *
        (pointsPrecomp (parabolicCocharacter φ l) R u)⁻¹) =
          (innerAction φ).act t (subgroupPoints (attractorIdeal (innerAction φ) l) g) := by
    rw [map_mul, map_mul, map_inv, ht]
    rfl
  have hc : t (.ofAdd x) = coordinate u ^ (l x).toNat := by
    rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one,
      Int.toNat_of_nonneg hx]
    rfl
  rw [pointHom_contract_of_mem (innerAction φ) l _ g ha hx]
  refine Eq.trans ?_ (congrArg (pointHom · a) h).symm
  rw [(innerAction φ).pointHom_act_apply, (innerAction φ).mem_grading.1 ha,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [map_zero, zero_mul]), hc,
    mul_comm]
  rfl

/-- The one-parameter group `l`, in the group of its fixed points. -/
def leviCocharacter : H ⧸ fixedIdeal (innerAction φ) l →ₐc[k] AddMonoidAlgebra k ℤ :=
  (AddMonoidAlgebra.mapDomainBialgHom k l).comp (leviTorus φ l)

/-- The projection to the group of fixed points forgets the action of parameters. -/
theorem pointsPrecomp_leviHom_contract {R : CommAlgCat.{u} k} (s : R)
    (p : Points k (ParabolicFunctions φ l) R) :
    pointsPrecomp (leviHom (innerAction φ) l) R (contract (innerAction φ) l s p) =
      pointsPrecomp (leviHom (innerAction φ) l) R p := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun b => ?_))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h := pointHom_leviAlgHom (innerAction φ) l (contract (innerAction φ) l s p) a
  rw [contract_contract, zero_mul, ← pointHom_leviAlgHom] at h
  exact h

/-- The projection to the group of fixed points keeps the one-parameter group `l`. -/
theorem pointsPrecomp_leviHom_parabolicCocharacter {R : CommAlgCat.{u} k}
    (u : Points k (AddMonoidAlgebra k ℤ) R) :
    pointsPrecomp (leviHom (innerAction φ) l) R (pointsPrecomp (parabolicCocharacter φ l) R u) =
      pointsPrecomp (leviCocharacter φ l) R u :=
  Units.ext (WithConv.ext (AlgHom.ext fun b => congrArg
    (fun b => pointHom u (leviCocharacter φ l b)) (inclusionHom_leviHom (innerAction φ) l b)))

/-- **The one-parameter group `l` is central** in the group of its fixed points. -/
theorem isCentralCocharacter_leviCocharacter : IsCentralCocharacter (leviCocharacter φ l) := by
  intro R u m
  let L := pointsPrecomp (leviHom (innerAction φ) l) R
  let p := pointsPrecomp
    (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l)) R m
  have hp : L p = m := Units.ext (WithConv.ext (AlgHom.ext fun b =>
    congrArg (pointHom m) (inclusionHom_leviHom (innerAction φ) l b)))
  have h := pointsPrecomp_leviHom_contract φ l (coordinate u) p
  rw [contract_coordinate, map_mul, map_mul, map_inv, pointsPrecomp_leviHom_parabolicCocharacter,
    hp, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- **The contraction of an attractor** onto the group of fixed points. -/
def parabolicContraction : GroupContraction
    (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
    (leviHom (innerAction φ) l) (leviCocharacter φ l) where
  elem {R} s u p :=
    pointsPrecomp (parabolicCocharacter φ l) R u * contract (innerAction φ) l s p
  elem_mul s u v p q := by
    rw [map_mul, contract_mul, ← contract_contract, contract_coordinate]
    group
  pointsMap_elem f s u p := by
    rw [map_mul, pointsMap_contract]
    rfl
  elem_one p := by rw [map_one, one_mul, contract_one_left]
  elem_zero p := by
    rw [map_one, one_mul]
    refine Units.ext (WithConv.ext (AlgHom.ext fun b => ?_))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (pointHom_leviAlgHom (innerAction φ) l p a).symm
  pointsPrecomp_elem s u p := by
    rw [map_mul, pointsPrecomp_leviHom_parabolicCocharacter, pointsPrecomp_leviHom_contract,
      twistElement]
  central := isCentralCocharacter_leviCocharacter φ l

end SatakeTheory.MainEquivalence

end
