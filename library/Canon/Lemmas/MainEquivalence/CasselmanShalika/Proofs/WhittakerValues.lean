import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitOrigin
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GroundCrystals

/-!
# The values of Whittaker crystals

The exponential of the character on the orbit of `t ^ ν` is the unit at `t ^ ν`, the origin of the
orbit.

## Main results

* `SatakeTheory.MainEquivalence.groundPoint_comp_ofLoop`: the family of a loop at a rational point.
* `SatakeTheory.MainEquivalence.IsWhittakerCrystal.nonempty_loopValue_iso`: the value at `t ^ ν`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra
  SatakeTheory.OneLabel LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (pullbackClass)
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A : CommAlgCat.{u} k}
  (f : A ⟶ .of k k)

/-- A point of an affine scheme over the ground field. -/
@[reducible] def groundPoint : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (ofFunctor (coyoneda.obj (op A))).toBasedCategory :=
  (toGround k).comp (ofFunctorMap (coyoneda.map f.op))

/-- The value of a function at a point. -/
theorem groundPoint_comp_functionMap (a : A) : (groundPoint f).comp (functionMap a) =
    (toGround k).comp (functionMap (A := .of k k) (f.hom a)) :=
  congrArg (fun β => (toGround k).comp (ofFunctorMap β))
    (coyonedaEquiv_symm_map (F := forget (CommAlgCat.{u} k)) f a).symm

/-- **The family of a loop over an algebra at a point.** -/
theorem groundPoint_comp_ofLoop (g : LoopGroup k H A) :
    (groundPoint f).comp (LoopFamily.ofLoop g).point =
      (LoopFamily.ofGround (pointsMap k H (mapCoeffAlgHom f.hom) g)).point := by
  have key (R : CommAlgCat.{u} k) :
      (DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k R)) 1).loops H
          (pointsMap k H (mapCoeffAlgHom f.hom) g) =
        (DiscChange.ofUnit (f ≫ CommAlgCat.ofHom (Algebra.ofId k R)) 1).loops H g := by
    rw [DiscChange.ofUnit_comp_one, ← DiscChange.loops_ofUnit_one]
    rfl
  have h : LoopFamily.ofGround (pointsMap k H (mapCoeffAlgHom f.hom) g) =
      (⟨fun R => (LoopFamily.ofLoop g).loop ((groundPoint f).obj R),
        fun φ => (LoopFamily.ofLoop g).loops_loop ((groundPoint f).map φ)⟩ :
          LoopFamily H (ClassicalPrestack.base k)) := by
    unfold LoopFamily.ofGround
    congr
    exact funext key
  rw [h]
  rfl

end

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}
  {m : ι → ℤ} {e : sheafColours (affineLine k).deRham} {ν : Y}
  {W : sheafColours (framedChains k H 1).deRham}

/-- **The value of a Whittaker crystal at the translation** of its orbit is the unit. -/
theorem IsWhittakerCrystal.nonempty_loopValue_iso (he : IsCharacterSheaf e)
    (hW : IsWhittakerCrystal D b m e ν W) :
    Nonempty (loopValue W (D.tpow (ofAdd ν)) ≅ 𝟙_ _) := by
  obtain ⟨i⟩ := hW.nonempty_iso
  obtain ⟨j⟩ := he.zero (.of k k)
  let f : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) k) ⟶ .of k k :=
    CommAlgCat.ofHom (MvPolynomial.aeval 0)
  have h₁ : (groundPoint f).comp (orbitPoint D b m ν) =
      (LoopFamily.ofGround (D.tpow (ofAdd ν))).point := by
    have h : pointsMap k H (mapCoeffAlgHom f.hom)
        (constantLoop k H (.of k _) (D.tpow (ofAdd ν))) = D.tpow (ofAdd ν) :=
      (map_constantLoop k H f _).trans (constantLoop_self k H _)
    refine (groundPoint_comp_ofLoop f _).trans
      (congrArg (fun g => (LoopFamily.ofGround g).point) ?_)
    rw [map_mul, h]
    exact (congrArg (· * _) (D.map_orbitLoop_zero b m ν)).trans (one_mul _)
  have h₂ : f.hom (D.orbitCharacter b m ν k) = 0 := D.aeval_zero_orbitCharacter b m ν
  have h := congrArg (pullbackClass (deRhamMap (groundPoint f)))
    (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩)
  have h' := congrArg (pullbackClass (deRhamMap (toGround k)))
    (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨j⟩)
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
    ← OneLabel.pullbackClass_deRhamMap_comp, ← OneLabel.pullbackClass_deRhamMap_comp, h₁,
    groundPoint_comp_functionMap, h₂] at h
  rw [Tori.toSkeleton_colourPullback, ← OneLabel.pullbackClass_deRhamMap_comp, ← h] at h'
  refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
  rw [loopValue, Tori.toSkeleton_colourPullback, h']
  exact map_one _

end SatakeTheory.MainEquivalence

end
