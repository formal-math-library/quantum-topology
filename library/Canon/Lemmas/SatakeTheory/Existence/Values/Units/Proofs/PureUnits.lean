import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelLoci
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.GrassmannianLabels
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PowerTuples
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureTransfer
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.Proofs.PureArrow
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.UnitPullback

/-!
# Joins of units are pure along the diagonals

A negated crystal on the Grassmannian that is supported on the unit locus and pulls back to the
structure sheaf of the tuples of points is pure along the locus where two of the points agree: on
the power of the curve the structure sheaf has all its maps to crystals on a diagonal through one
map to a crystal that is its second shift there.

## Main results

* `SatakeTheory.isPure_unit`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands hiding schemePrestack
open AlgebraicGeometry.BeilinsonDrinfeld (power coord property_power_hom)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsStatement.FactorisationOperation (labelMap labelMap_id)

noncomputable section

namespace SatakeTheory

/-- The power of a curve, as a smooth separated scheme of finite type. -/
@[reducible] def smoothPower {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (I : Type u) [Finite I] :
    (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨power X I,
    have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
    ⟨property_power_hom @Smooth (SmoothOfRelativeDimension.smooth (n := 1) X.hom) I,
      property_power_hom @IsSeparated inferInstance I,
      property_power_hom @QuasiCompact inferInstance I⟩⟩

open Kashiwara (CutOut zeroCrystals)

/-- **The structure sheaf of a power of a curve along a diagonal**: all its maps to crystals on the
diagonal come from one map, to a crystal that is its second shift there. -/
theorem exists_diagonalArrow {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Finite I]
    {i j : I} (hij : i ≠ j) {O : Set (schemePrestack (power X I)).obj}
    (hO : CutOut (schemePrestack (power X I)) {z | coord z.2 i = coord z.2 j} O) :
    ∃ (T : HoCrystals (schemePrestack (power X I)))
      (τ : hoObj (structureSheaf (schemePrestack (power X I)).deRham) ⟶ T),
      T.as.as ∈ zeroCrystals (schemePrestack (power X I)) O ∧
      IsShift (QCoh (schemePrestack (power X {l // l ≠ j})).deRham) 2 (structureSheaf _)
        ((hoPullback (diagonalPoints hij)).obj T).as.as ∧
      ∀ N : HoCrystals (schemePrestack (power X I)), N.as.as ∈ zeroCrystals _ O →
        Function.Surjective fun φ : T ⟶ N => τ ≫ φ := by
  let g : smoothPower X {l // l ≠ j} ⟶ smoothPower X I := ObjectProperty.homMk (powerDiagonal X hij)
  have : IsClosedImmersion g.hom.left := isClosedImmersion_powerDiagonal hij
  obtain ⟨T, τ, hT, hTs, hτ⟩ := exists_pureArrow g (c := 1) dimensionLocus_power
    (dimensionLocus_power_eq_top j)
  have hcut := cutOut_range (smoothPower X I)
    ⟨(Set.range g.hom.left)ᶜ, g.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  refine ⟨hoObj T, τ, mem_zeroCrystals_of_cutOut hcut hO (fun a ha hr => ?_) hT, hTs, fun N hN =>
    (hτ N.as.as (mem_zeroCrystals_of_cutOut hO hcut (fun a _ h => ?_) hN)).2⟩
  · have : AlgebraicGeometry.IsReduced (testScheme a.1).left :=
      have : _root_.IsReduced a.1 := ha
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of a.1)))
    obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (powerDiagonal X hij)
      (show testScheme a.1 ⟶ power X I from a.2) (hr.trans (compl_compl _).le)
    exact (congrArg (coord · i) ht).symm.trans ((coord_comp_powerDiagonal hij t).trans
      (congrArg (coord · j) ht))
  · have h' := congrArg (fun f => Set.range f.left) (comp_powerMap_comp_powerDiagonal hij h)
    exact h'.ge.trans ((Set.range_comp_subset_range _ (powerDiagonal X hij).left).trans
      (compl_compl _).ge)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

/-- The labelled points of a unit are those of its tuple. -/
theorem point_unitSection (z : (pointsStack X (ULift.{u} (Fin (n + 1)))).obj)
    (i : (FactorisationColour.whole.{u + 1} n true).Label) :
    (grassmannianLabels k H X n).point i ((UnitSection.unitSection hH).obj z) = z.2 ⟨i⟩ := by
  have h := labelMap_id (ρ := UnitSection.wholeIdentity.{u} n) i
  rw [← eqToHom_refl (UnitSection.wholeIdentity.{u} n) rfl] at h
  exact congrArg (fun l => z.2 ⟨l⟩) h

/-- **Joins of units are pure along the diagonals.** -/
theorem isPure_unit {i j : (FactorisationColour.whole.{u + 1} n true).Label} (hij : i ≠ j)
    {R : (QCoh (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hR₁ : R ∈ Kashiwara.zeroCrystals _ (Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n)))
    (hR₂ : Nonempty ((hoPullback (UnitSection.unitSection (X := X) (n := n) hH)).obj (hoObj R) ≅
      hoObj (structureSheaf (pointsStack X (ULift.{u} (Fin (n + 1)))).deRham)))
    (hR₃ : negatedCrystals ((grassmannianGerbe k H X n).hoCentre (grassmannianSign k H X n))
      (hoObj R)) :
    IsPure (negatedCrystalsOff ((grassmannianGerbe k H X n).hoCentre (grassmannianSign k H X n))
        {A | (grassmannianLabels k H X n).IsDisjoint i j A})
      (fun G G' => IsShift (QCoh (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) 2 G.as.as
        G'.as.as) (hoObj R) := by
  have hij' : ULift.up.{u} i ≠ ULift.up j := fun h => hij (congrArg ULift.down h)
  let L := grassmannianLabels k H X n
  let p := powerTuples X (ULift.{u} (Fin (n + 1)))
  let s := p.comp (UnitSection.unitSection (X := X) (n := n) hH)
  have := isEquivalence_hoPullback_powerTuples X (ULift.{u} (Fin (n + 1)))
  have hs : hoPullback s = hoPullback (UnitSection.unitSection hH) ⋙ hoPullback p :=
    (hoPullback_comp _ _).symm
  have hcut := L.cutOut i j
  have hS : s.obj ⁻¹' {A | L.point i A = L.point j A} =
      {z | coord z.2 (ULift.up.{u} i) = coord z.2 (ULift.up j)} := by
    ext z
    have h (l) : L.point l (s.obj z) = coord z.2 (ULift.up.{u} l) := point_unitSection hH _ l
    show L.point i (s.obj z) = L.point j (s.obj z) ↔ _
    rw [h, h]
    rfl
  obtain ⟨e⟩ := hR₂
  obtain ⟨e'⟩ : Nonempty ((hoPullback s).obj (hoObj R) ≅ hoObj (structureSheaf _)) :=
    ⟨eqToIso (CategoryTheory.Functor.congr_obj hs _) ≪≫ (hoPullback p).mapIso e ≪≫
      eqToIso (congrArg hoObj (underlyingPullback_structureSheaf (ClassicalPrestack.deRhamMap p)))⟩
  obtain ⟨T, τ, hT, hTs, hτ⟩ := exists_diagonalArrow (X := X) hij' (hS ▸ hcut.preimage s)
  have hd : CoversLocus (diagonalPoints (X := X) hij')
      (s.obj ⁻¹' {A | L.point i A = L.point j A}) := hS ▸ coversLocus_diagonalPoints hij'
  have hsb {M N : HoCrystals (grassmannianGerbe k H X n)}
      (hM₀ : M.as.as ∈ zeroCrystals _ (Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n)))
      (hM : negatedCrystals ((grassmannianGerbe k H X n).hoCentre (grassmannianSign k H X n)) M)
      (hN : negatedCrystals ((grassmannianGerbe k H X n).hoCentre (grassmannianSign k H X n)) N) :
      Function.Bijective ((hoPullback s).map : (M ⟶ N) → _) :=
    bijective_map_of_eq_comp hs (bijective_hoPullback_unitSection hH hM₀ hM hN)
  have hT' : T.as.as ∈ zeroCrystals _ (s.obj ⁻¹' {A | L.IsDisjoint i j A}) := hT
  have hTn : IsShift (QCoh (schemePrestack (power X {l // l ≠ ULift.up.{u} j})).deRham) 2
      ((hoPullback (diagonalPoints hij')).obj ((hoPullback s).obj (hoObj R))).as.as
      ((hoPullback (diagonalPoints hij')).obj T).as.as :=
    hTs.of_iso (isStableCategory_qcoh _) (((hoPullback (diagonalPoints hij')).mapIso e' ≪≫
      eqToIso (congrArg hoObj (underlyingPullback_structureSheaf
        (ClassicalPrestack.deRhamMap (diagonalPoints hij'))))).symm) (Iso.refl _)
  refine isPure_of_hoPullback hcut (V := Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n))
    (fun f ha c g => ha c (f ≫ g)) (grassmannianSign_mul_self n) s hsb (diagonalPoints hij') hd
    (fun a b _ => bijective_map_diagonalPoints hij' a b) (J := hoObj R) hR₁ hR₃ (n := 2)
    (T := T) (e'.hom ≫ τ) hT' hTn fun N hN f => ?_
  obtain ⟨g, hg⟩ := hτ N hN (e'.inv ≫ f)
  exact ⟨g, (Category.assoc _ _ _).trans
    ((congrArg (e'.hom ≫ ·) hg).trans (e'.hom_inv_id_assoc f))⟩

end SatakeTheory

end
