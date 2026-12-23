import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.InfinityCat.Stable.SuspensionCorners
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Contraction
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.FlatMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.LineInvariance
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TowerPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalMapSpaces
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Spaces of maps from the structure sheaf of a smooth affine scheme

Let a crystal on a smooth affine scheme live in non-negative cohomological degrees and vanish where
a function with derivative `1` along a vector field is invertible, or live in positive degrees.  It
has no maps from the structure sheaf, nor have its loop objects, so the space of these maps is
contractible.

## Main results

* `SatakeTheory.trivialFibrations_toUnit_mapSpace_of_smooth`
* `SatakeTheory.trivialFibrations_toUnit_mapSpace_of_pos`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open LanglandsTheory
open LanglandsTheory.CrystalPoint
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)

attribute [local instance 10000] instHasWeakSheafifyOfHasSheafify

namespace SatakeTheory

section General

variable {C : SSet.{u}}

/-- A space of maps is contractible when spheres of arrows fill. -/
theorem trivialFibrations_toUnit_mapSpace_of_arrowsFill {v y : C _⦋0⦌}
    (h : ∀ n, ArrowsFill v y n) : SSet.trivialFibrations (toUnit (C.mapSpace v y)) := by
  refine (trivialFibrations_toUnit_iff_boundary _).2 fun n σ => ?_
  obtain ⟨F, h₀, h₁, hF⟩ := h n ((β_ (∂Δ[n] : SSet.{u}) Δ[1]).hom ≫ homSpaceCylinder σ)
    (by rw [ι₀, lift_braiding_hom_assoc]; exact lift_const_zero_homSpaceCylinder σ)
    (by rw [ι₁, lift_braiding_hom_assoc]; exact lift_const_one_homSpaceCylinder σ)
  rw [ι₀] at h₀
  rw [ι₁] at h₁
  obtain ⟨τ, hτ⟩ := exists_homSpaceCylinder_eq (x := v) (y := y) ((β_ Δ[1] Δ[n]).hom ≫ F)
    (by rw [lift_braiding_hom_assoc, h₀]) (by rw [lift_braiding_hom_assoc, h₁])
  refine ⟨τ, homSpaceCylinder_injective ((homSpaceCylinder_comp _ _).trans ?_)⟩
  rw [hτ, BraidedCategory.braiding_naturality_right_assoc, hF, SymmetricCategory.symmetry_assoc]

/-- An object of a stable category with a zero suspension is zero. -/
theorem isZero_hoObj_of_isSuspension (hC : IsStableCategory C) {x y : C _⦋0⦌}
    (h : InfinityCat.IsSuspension C x y) (hy : IsZero (hoObj y)) : IsZero (hoObj x) := by
  have := hC.quasicategory
  obtain ⟨o, ho⟩ := hC.exists_zero
  obtain ⟨o', h'⟩ := exists_isSuspension hC o
  obtain ⟨e⟩ := (nonempty_iso_iff_of_isSuspension hC h h').2
    ⟨hy.iso (isZero_hoObj (isZeroVertex_of_isSuspension ho h'))⟩
  exact (isZero_hoObj ho).of_iso e

end General

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback keeps suspensions. -/
theorem isSuspension_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y)
    {a b : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : InfinityCat.IsSuspension _ a b) :
    InfinityCat.IsSuspension _ ((underlyingPullback f).app _ a)
      ((underlyingPullback f).app _ b) := by
  have hX := isStableCategory_qcoh X
  have := hX.quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  have hf := preservesSmallColimits_underlyingPullback_field f
  exact isSuspension_map (fun d v hv => (InfinityCat.preservesSmallColimits_iff _).1 hf
    (Λ[2, 0] : SSet.{u + 1}) (fun n => inferInstance) d v hv)
    (fun v hv => isZeroVertex_app_of_preservesSmallColimits hf hX.exists_zero hv) h

/-- The affine scheme of an algebra. -/
abbrev specOver (B : CommAlgCat.{u} k) : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op B)

/-- The map of de Rham prestacks of a map of algebras. -/
abbrev specDeRhamMap {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    schemeDeRham (specOver B) ⟶ schemeDeRham (specOver A) :=
  schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map f.op)

/-- The space of maps from the structure sheaf to a crystal is contractible if the crystal and its
loop objects have no maps from it. -/
theorem trivialFibrations_toUnit_mapSpace_of_loops {X : Prestack k}
    {N : Set ((QCoh X : SSet.{u + 1}) _⦋0⦌)}
    (hN : ∀ y ∈ N, ∀ w, InfinityCat.IsSuspension _ w y → w ∈ N)
    (h : ∀ y ∈ N, Subsingleton (hoObj (structureSheaf X) ⟶ hoObj y))
    {a b : (QCoh X : SSet.{u + 1}) _⦋0⦌} (ha : hoObj a ≅ hoObj (structureSheaf X)) (hb : b ∈ N) :
    SSet.trivialFibrations (toUnit ((QCoh X : SSet.{u + 1}).mapSpace a b)) :=
  trivialFibrations_toUnit_mapSpace_of_arrowsFill (arrowsFill_of_orthogonal
    (isStableCategory_qcoh X) hN (exists_isSuspension_to (isStableCategory_qcoh X)) (fun y hy =>
      (ha.homCongr (Iso.refl (hoObj y))).subsingleton_congr.2 (h y hy)) hb)

/-- **Spaces of maps from the structure sheaf of a smooth affine scheme** to a crystal in
non-negative degrees supported on a smooth divisor. -/
theorem trivialFibrations_toUnit_mapSpace_of_smooth {B : CommAlgCat.{u} k} [Algebra.Smooth k B]
    {D : Derivation k B B} {τ : B} (hD : D τ = 1)
    {a b : (QCoh (schemeDeRham (specOver B)) : SSet.{u + 1}) _⦋0⦌}
    (ha : hoObj a ≅ hoObj (structureSheaf _))
    (hb : ∀ n : ℤ, 0 < n → ChartsVanish (X := specOver B) b n)
    (hτ : IsZero (hoObj ((underlyingPullback (specDeRhamMap (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k B (Localization.Away τ))))).app _ b))) :
    SSet.trivialFibrations (toUnit
      ((QCoh (schemeDeRham (specOver B)) : SSet.{u + 1}).mapSpace a b)) := by
  refine trivialFibrations_toUnit_mapSpace_of_loops (N := {b |
    (∀ n : ℤ, 0 < n → ChartsVanish (X := specOver B) b n) ∧
      IsZero (hoObj ((underlyingPullback (specDeRhamMap (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k B (Localization.Away τ))))).app _ b))}) (fun y hy w hw =>
    ⟨fun n hn => ?_, isZero_hoObj_of_isSuspension (isStableCategory_qcoh _)
      (isSuspension_underlyingPullback _ hw) hy.2⟩) (fun y hy =>
    subsingleton_hom_structureSheaf_of_isZero B D τ hD y hy.1 hy.2) ha ⟨hb, hτ⟩
  have h := (chartsVanish_iff_of_isSuspension (X := specOver B) hw (n + 1)).1 (hy.1 _ (by omega))
  rwa [add_sub_cancel_right] at h

/-- The structure sheaf of a smooth affine scheme has no maps to crystals in positive degrees. -/
theorem subsingleton_hom_structureSheaf_of_pos (B : CommAlgCat.{u} k) [Algebra.Smooth k B]
    (G : (QCoh (schemeDeRham (specOver B)) : SSet.{u + 1}) _⦋0⦌)
    (hG : ∀ n : ℤ, 0 ≤ n → ChartsVanish (X := specOver B) G n) :
    Subsingleton (hoObj (structureSheaf (schemeDeRham (specOver B))) ⟶ hoObj G) := by
  let φ : CommRingCat.of k ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap k B)
  let X : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨specOver B, HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map φ)), inferInstanceAs (QuasiCompact (Spec.map φ))⟩
  let := HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_isCrystalComparison_unit X
  have := hE.isEquivalence
  let M := E.objPreimage (hoObj G)
  let j : E.obj M ≅ hoObj G := E.objObjPreimageIso (hoObj G)
  have hM : M.IsGE 1 := (DerivedCategory.isGE_iff _ _).2 fun i hi => by
    have h := (hE.chartsVanish_iff j (-i)).1 (hG _ (by omega))
    rwa [neg_neg] at h
  have h₀ (f : (DerivedCategory.singleFunctor (DModule X.obj) 0).obj
      (DModule.structureSheaf X.obj) ⟶ M) : f = 0 :=
    DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f 0 1 one_pos inferInstance hM
  have : Subsingleton ((DerivedCategory.singleFunctor (DModule X.obj) 0).obj
      (DModule.structureSheaf X.obj) ⟶ M) := ⟨fun f g => (h₀ f).trans (h₀ g).symm⟩
  exact ((e.homCongr j).symm.trans
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm).subsingleton

/-- **Spaces of maps from the structure sheaf of a smooth affine scheme** to a crystal in positive
degrees. -/
theorem trivialFibrations_toUnit_mapSpace_of_pos {B : CommAlgCat.{u} k} [Algebra.Smooth k B]
    {a b : (QCoh (schemeDeRham (specOver B)) : SSet.{u + 1}) _⦋0⦌}
    (ha : hoObj a ≅ hoObj (structureSheaf _))
    (hb : ∀ n : ℤ, 0 ≤ n → ChartsVanish (X := specOver B) b n) :
    SSet.trivialFibrations (toUnit
      ((QCoh (schemeDeRham (specOver B)) : SSet.{u + 1}).mapSpace a b)) := by
  refine trivialFibrations_toUnit_mapSpace_of_loops (N := {b |
    ∀ n : ℤ, 0 ≤ n → ChartsVanish (X := specOver B) b n}) (fun y hy w hw n hn => ?_)
    (subsingleton_hom_structureSheaf_of_pos B) ha hb
  have h := (chartsVanish_iff_of_isSuspension (X := specOver B) hw (n + 1)).1 (hy _ (by omega))
  rwa [add_sub_cancel_right] at h

end SatakeTheory

end
