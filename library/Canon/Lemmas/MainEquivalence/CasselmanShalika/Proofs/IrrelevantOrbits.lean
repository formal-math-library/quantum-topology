import Canon.Lemmas.CategoryTheory.RepresentableSquare
import Canon.Lemmas.MainEquivalence.CasselmanShalika.CellLoops
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.EquivariantCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusTransform
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.VanishingProducts

/-!
# Orbits without equivariant crystals

A crystal on the affine Grassmannian that is equivariant against a character of the group `J` of
loops vanishes on the orbits where the character is not trivial on stabilisers.

## Main results

* `SatakeTheory.MainEquivalence.IsCharacterSheaf.isZero_of_tensor_iso`: only the zero complex of
  vector spaces is unchanged by the exponential.
* `SatakeTheory.MainEquivalence.IsEquivariantCrystal.isZero_loopValue`: an equivariant crystal is zero
  at `t ^ ν` if `ν` is not dominant.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (pullbackClass point toPoint SheafClasses exists_sheafClass_eq
  pullbackClass_pullbackClass)
open InfinityCat.Operators (isEquivalence_underlyingToColours)
open SSet (hoObj)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

section Line

variable {k : Type u} [Field k] [CharZero k]

/-- A crystal over the ground field that is not zero has an invertible retract. -/
theorem exists_isUnit_retract_base {M : sheafColours (ClassicalPrestack.base k).deRham}
    (hM : ¬IsZero M) : ∃ S S' : sheafColours (ClassicalPrestack.base k).deRham,
      Nonempty (S ⊗ S' ≅ 𝟙_ _) ∧ Nonempty (Retract S M) := by
  have := Tori.isIso_toPoint_base (k := k)
  let K := toSheafColours (point k)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  let p := toPoint (ClassicalPrestack.base k).deRham
  obtain ⟨E, hE⟩ := exists_sheafClass_eq (toSkeleton ((colourPullback (inv p)).obj M))
  have hE' : pullbackClass p (toSkeleton (K.obj (hoObj E))) = toSkeleton M := by
    refine (congrArg _ hE).trans ?_
    rw [Tori.toSkeleton_colourPullback, pullbackClass_pullbackClass, IsIso.hom_inv_id]
    exact RankOne.DerivedPoint.pullbackClass_id_apply _
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    ((Tori.toSkeleton_colourPullback p _).trans hE')
  obtain ⟨S, ⟨c, hc⟩, ⟨r⟩⟩ := exists_isUnit_retract (k := k) (E := E) fun h =>
    hM ((Tori.isZero_colourPullback p (IsZero.of_full_of_faithful_of_isZero K.inv _
      (h.of_iso (K.asEquivalence.unitIso.app _).symm))).of_iso j.symm)
  obtain ⟨S', hS'⟩ := exists_sheafClass_eq (c⁻¹ : (SheafClasses (point k))ˣ).1
  refine ⟨(colourPullback p).obj (K.obj (hoObj S)), (colourPullback p).obj (K.obj (hoObj S')),
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_,
    ⟨(r.map (K ⋙ colourPullback p)).trans (.ofIso j)⟩⟩
  rw [Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback, ← map_mul]
  exact (congrArg _ ((congrArg₂ (· * ·) hc.symm hS').trans c.mul_inv)).trans (map_one _)

attribute [local instance] additiveColours

/-- **A complex of vector spaces that the exponential does not change** is zero. -/
theorem IsCharacterSheaf.isZero_of_tensor_iso {e : sheafColours (affineLine k).deRham}
    (he : IsCharacterSheaf e) {M : sheafColours (ClassicalPrestack.base k).deRham}
    (i : e ⊗ (colourPullback (deRhamMap (ClassicalPrestack.toFinal _))).obj M ≅
      (colourPullback (deRhamMap (ClassicalPrestack.toFinal _))).obj M) : IsZero M := by
  by_contra hM
  obtain ⟨S, S', ⟨j⟩, ⟨r⟩⟩ := exists_isUnit_retract_base hM
  let P := colourPullback (deRhamMap (ClassicalPrestack.toFinal (affineLine k)))
  have := monoidalPreadditive_colours (affineLine k).deRham
  let t : P.obj S ⊗ P.obj S' ≅ 𝟙_ _ := Functor.Monoidal.μIso P _ _ ≪≫ P.mapIso j ≪≫
    (Functor.Monoidal.εIso P).symm
  have := Functor.RepresentableBy.isEquivalence_tensorRight_of_iso (β_ _ _ ≪≫ t) t
  let a : (e ⊗ P.obj S) ⊗ P.obj S' ≅ e := α_ _ _ _ ≪≫ whiskerLeftIso e t ≪≫ ρ_ e
  have h (N) : Subsingleton (e ⊗ P.obj S ⟶ P.obj N) := ⟨fun f g =>
    (tensorRight (P.obj S')).map_injective <| (Iso.homCongr a
      (Functor.Monoidal.μIso P _ _)).injective ((he.subsingleton _).elim _ _)⟩
  have h₀ : IsZero (e ⊗ P.obj S) := (IsZero.iff_id_eq_zero _).2 <| by
    have h₁ : e ◁ P.map r.i = 0 := (cancel_mono i.hom).1 ((h M).elim _ _)
    rw [← MonoidalCategory.whiskerLeft_id, ← P.map_id, ← r.retract, P.map_comp,
      MonoidalCategory.whiskerLeft_comp, h₁, zero_comp]
  have he₀ : IsZero e := ((tensorRight (P.obj S')).map_isZero h₀).of_iso a.symm
  have hP : IsZero (P.obj M) := ((tensorRight (P.obj M)).map_isZero he₀).of_iso i.symm
  let s : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory :=
    ClassicalPrestack.toFunctor (W := ClassicalPrestack.base k) (F := forget (CommAlgCat.{u} k))
      (fun R : CommAlgCat.{u} k => (0 : R)) fun {R R' : CommAlgCat.{u} k} (f : R ⟶ R') =>
        map_zero f.hom
  have h₂ : deRhamMap s ≫ deRhamMap (ClassicalPrestack.toFinal (affineLine k)) = 𝟙 _ :=
    hom_deRham_base_ext _ _
  obtain ⟨l⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    (show toSkeleton ((colourPullback (deRhamMap s)).obj (P.obj M)) = toSkeleton M by
      rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
        pullbackClass_pullbackClass, h₂]
      exact RankOne.DerivedPoint.pullbackClass_id_apply _)
  exact hM ((Tori.isZero_colourPullback (deRhamMap s) hP).of_iso l.symm)

end Line

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}
  {e : sheafColours (affineLine k).deRham} {W : sheafColours (framedChains k H 1).deRham}

/-- **Equivariant crystals vanish on the orbits where the character is not trivial on
stabilisers.** -/
theorem IsEquivariantCrystal.isZero_loopValue (he : IsCharacterSheaf e)
    (hW : IsEquivariantCrystal D b b.height e W) {ν : Y} (hν : ¬b.IsDominantCoweight ν) :
    IsZero (loopValue W (D.tpow (ofAdd ν))) := by
  simp only [RootPairing.Base.IsDominantCoweight, not_forall, not_le] at hν
  obtain ⟨i, hi, hν⟩ := hν
  let A : CommAlgCat.{u} k := CommAlgCat.of k (Polynomial k)
  let g : LoopGroup k H A := constantLoop k H A (D.tpow (ofAdd ν))
  have h := hW.pullbackClass_eq (i := i) (n := -1) (A := A) (a := Polynomial.X) (g := g) (g' := g)
    (Or.inr ⟨by rw [b.height_one_of_mem_support hi]; rfl, b.isPos_of_mem_support hi⟩) (by
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (show 0 ≤ -1 - D.P.root' i ν by linarith [Int.add_one_le_iff.2 hν])
      have h := D.tpow_mul_x ν i (-1 - D.P.root' i ν) (Polynomial.X : Polynomial k)
      rw [sub_add_cancel, hn] at h
      rw [inv_mul_eq_iff_eq_mul.2 h.symm]
      refine ⟨D.x i (PowerSeries.X ^ n * PowerSeries.C Polynomial.X),
        (D.map_x _ i _).trans (congrArg _ ((map_mul _ _ _).trans ?_))⟩
      refine (congrArg₂ (· * ·) (HahnSeries.ofPowerSeries_X_pow (Γ := ℤ) n)
        (HahnSeries.ofPowerSeries_C (Γ := ℤ) Polynomial.X)).trans ?_
      exact (HahnSeries.single_mul_single).trans (by simp))
  rw [if_pos ⟨hi, by rw [b.height_one_of_mem_support hi]; rfl⟩, point_constantLoop,
    Tori.pullbackClass_deRhamMap_comp] at h
  let t : (affineLine k).toBasedCategory ⥤ᵇ
      (ofFunctor (coyoneda.obj (op A))).toBasedCategory :=
    ClassicalPrestack.toFunctor (W := affineLine k) (F := coyoneda.obj (op A))
      (fun z => CommAlgCat.ofHom (Polynomial.aeval z.2)) fun {z z'} f => CommAlgCat.hom_ext
        (Polynomial.algHom_ext ((congrArg ((affineLine k).p.map f).hom
          (Polynomial.aeval_X z.2)).trans (f.2.trans (Polynomial.aeval_X z'.2).symm)))
  have h₁ : t.comp (functionMap (A := A) Polynomial.X) = .id _ :=
    ClassicalPrestack.ext_of_valueAt (W := affineLine k) (F := forget (CommAlgCat.{u} k)) fun z =>
      congrArg _ (Polynomial.aeval_X z.2)
  have h₂ := congrArg (pullbackClass (deRhamMap t)) h
  rw [map_mul, ← Tori.pullbackClass_deRhamMap_comp, ← Tori.pullbackClass_deRhamMap_comp] at h₂
  rw [← Tori.pullbackClass_deRhamMap_comp, h₁] at h₂
  refine he.isZero_of_tensor_iso (CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_).some
  rw [Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback, loopValue,
    Tori.toSkeleton_colourPullback, ← Tori.pullbackClass_deRhamMap_comp]
  refine Eq.trans ?_ h₂.symm
  exact congrArg (· * _) (RankOne.DerivedPoint.pullbackClass_id_apply _).symm

end SatakeTheory.MainEquivalence

end
