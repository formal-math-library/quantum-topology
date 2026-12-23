import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearShifts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SheafMultiples
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.Proofs.StructureEndomorphisms
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureUnits
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BeilinsonDrinfeld.PowerCurve

/-!
# Maps from the structure sheaf to a diagonal

On a power of a curve, the maps from the structure sheaf to a crystal on a diagonal that is its
second shift there form a line.

## Main results

* `SatakeTheory.MainEquivalence.exists_eq_comp_sectionScalar`: two such maps differ by a scalar.
-/

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  LanglandsTheory AlgebraicGeometry
open AlgebraicGeometry.BeilinsonDrinfeld (power coord smooth_and_connectedSpace_power)
open LanglandsTheory.CrystalPoint (schemePrestack)
open Kashiwara (CutOut zeroCrystals)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

/-- Endomorphisms of a shift of the structure sheaf of a smooth connected scheme are scalars. -/
theorem exists_eq_sectionScalar_of_isShift {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : (smoothSeparatedFiniteType k).FullSubcategory) [ConnectedSpace X.obj.left] {n : ℤ}
    {A : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    (hA : IsShift (QCoh (schemePrestack X.obj).deRham) n (structureSheaf _) A.as.as) (f : A ⟶ A) :
    ∃ c : k, f = sectionScalar A c := by
  let hst := isStableCategory_qcoh (schemePrestack X.obj).deRham
  let S : StableHomotopy hst := hoObj (structureSheaf _)
  obtain ⟨w⟩ : Nonempty (S⟦n⟧ ≅ A) :=
    letI := suspensionHasShift hst
    (isShift_iff (suspensionShiftIso hst) hst n _ _).1 hA
  obtain ⟨g, hg⟩ := (shiftFunctor (StableHomotopy hst) n).map_surjective (w.hom ≫ f ≫ w.inv)
  obtain ⟨c, hc⟩ := exists_eq_sectionScalar_of_iso X (Iso.refl _) g
  refine ⟨c, .trans ?_ (sectionScalar_eq_smul_id A c).symm⟩
  rw [← cancel_epi w.hom, ← cancel_mono w.inv, Category.assoc, ← hg,
    hc.trans (sectionScalar_eq_smul_id S c), Functor.map_smul]
  simp

/-- **Maps from the structure sheaf of a power of a curve** to a crystal on a diagonal that is its
second shift there differ by scalars. -/
theorem exists_eq_comp_sectionScalar {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Finite I]
    {i j : I} (hij : i ≠ j) {O : Set (schemePrestack (power X I)).obj}
    (hO : CutOut (schemePrestack (power X I)) {z | coord z.2 i = coord z.2 j} O)
    {E T : StableHomotopy (isStableCategory_qcoh (schemePrestack (power X I)).deRham)}
    (hE : Nonempty (E ≅ hoObj (structureSheaf (schemePrestack (power X I)).deRham)))
    (hT : T.as.as ∈ zeroCrystals (schemePrestack (power X I)) O)
    (hT' : IsShift (QCoh (schemePrestack (power X {l // l ≠ j})).deRham) 2 (structureSheaf _)
      ((hoPullback (diagonalPoints hij)).obj T).as.as) {a : E ⟶ T} (ha : a ≠ 0) (b : E ⟶ T) :
    ∃ c : k, b = a ≫ sectionScalar T c := by
  obtain ⟨e⟩ := hE
  obtain ⟨T₀, τ, hT₀, hs, hτ⟩ := exists_diagonalArrow (X := X) hij hO
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := (smooth_and_connectedSpace_power (X := X) (I := {l // l ≠ j})).2
  let r := hoPullback (diagonalPoints (X := X) hij)
  obtain ⟨w⟩ : Nonempty (r.obj T₀ ≅ r.obj T) :=
    IsShift.nonempty_iso (isStableCategory_qcoh _) (Iso.refl _) hs hT'
  have hr : Function.Bijective (r.map : (T₀ ⟶ T) → _) :=
    (coversLocus_diagonalPoints hij).bijective_hoPullback_map
      (fun a b _ => bijective_map_diagonalPoints hij a b) hO hT₀
  obtain ⟨v, hv⟩ := hr.2 w.hom
  let m : E ⟶ T := e.hom ≫ τ ≫ v
  have key (f : E ⟶ T) : ∃ c : k, f = m ≫ sectionScalar T c := by
    obtain ⟨g, hg⟩ := hτ T hT (e.inv ≫ f)
    obtain ⟨c, hc⟩ := exists_eq_sectionScalar_of_isShift (smoothPower X _) hT' (w.inv ≫ r.map g)
    have h : g = v ≫ sectionScalar T c := hr.1 (((Iso.inv_comp_eq w).1 hc).trans (congrArg₂ (· ≫ ·)
      hv.symm (map_underlyingPullback_sectionScalar _ T c).symm |>.trans (r.map_comp _ _).symm))
    refine ⟨c, (e.hom_inv_id_assoc f).symm.trans ((congrArg (e.hom ≫ ·) (hg.symm.trans
      ((congrArg (τ ≫ ·) h).trans (Category.assoc τ v _).symm))).trans (Category.assoc _ _ _).symm)⟩
  obtain ⟨c, rfl⟩ := key a
  obtain ⟨d, rfl⟩ := key b
  have hc : c ≠ 0 := fun h => ha (by
    rw [h, sectionScalar_eq_smul_id, zero_smul, Limits.comp_zero])
  exact ⟨c⁻¹ * d, (congrArg (m ≫ ·) ((congrArg _ (mul_inv_cancel_left₀ hc d).symm).trans
    (sectionScalar_mul T c _).symm)).trans (Category.assoc _ _ _).symm⟩

end SatakeTheory.MainEquivalence

end
