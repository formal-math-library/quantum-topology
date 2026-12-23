import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerCurve
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.StratumCrystals
import Canon.Lemmas.MainEquivalence.Local.Proofs.PairCrystals
import Canon.Lemmas.MainEquivalence.Local.UniversalArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.Proofs.StructureEndomorphisms
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureUnits
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DiagonalMorphisms
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.UnitColours

/-!
# Pairs of points of a curve along the diagonal

On pairs of points of a curve, the maps from the structure sheaf to crystals on the diagonal go
through one map, uniquely.  Each nonzero map to a crystal whose maps are seen on the diagonal, and
that is there the second shift of the structure sheaf, is isomorphic to it.

## Main results

* `SatakeTheory.MainEquivalence.exists_pureArrow_joinTwo`: the map on the square of a curve.
* `SatakeTheory.MainEquivalence.exists_universalArrow_joinTwo`: the map on pairs of points.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement SSet LanglandsTheory InfinityCat
  Simplicial
open AlgebraicGeometry.BeilinsonDrinfeld (power powerMap coord coord_comp_powerMap
  smooth_and_connectedSpace_power)
open DerivedGeometry hiding unitObject
open DerivedGeometry.Prestack (isEquivalence_sheafPullback_of_isIso isStableCategory_qcoh
  schemeDeRham)
open LanglandsTheory.Kashiwara (avoiding)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor (hoPull hoPullComp hoPull_obj_unitObject sectionScalar_eq_smul_id
  unitObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The map that joins two labels. -/
@[reducible] def joinTwo : Labels.{u} 1 → Labels.{u} 0 := fun _ => ⟨0⟩

/-- Two labels can be joined. -/
theorem surjective_joinTwo : Function.Surjective joinTwo.{u} := fun _ =>
  ⟨⟨0⟩, Subsingleton.elim (α := ULift (Fin 1)) _ _⟩

/-- The shifts of an object are those of the triangulated category. -/
theorem isShift_iff_nonempty_iso {C : SSet.{u}} (hC : IsStableCategory C) {n : ℤ}
    {x y : C _⦋0⦌} :
    IsShift C n x y ↔ Nonempty ((shiftFunctor (StableHomotopy hC) n).obj (hoObj x) ≅ hoObj y) :=
  let := suspensionHasShift hC
  isShift_iff (suspensionShiftIso hC) hC n x y

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback is exact. -/
theorem isExactFunctor_hoPull {Y Z : Prestack k} (f : Y ⟶ Z) : IsExactFunctor (hoPull f) :=
  StableHomotopy.isExactFunctor_map.{u, u + 1}
    (Prestack.preservesSmallColimits_underlyingPullback_field f)

/-- Crystals on tuples of points are crystals on a power. -/
theorem isEquivalence_hoPull_tuplesToPower (X : Over (Spec (CommRingCat.of k))) (ι : Type u)
    [Finite ι] : (hoPull (tuplesToPower X ι)).IsEquivalence := by
  let f := tuplesToPower X ι
  have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f) := isIso_points_tuplesToPower X _
  have : IsIso f := isIso_of_reflects_iso f (ObjectProperty.ι _ ⋙ Over.forget _)
  exact isEquivalence_sheafPullback_of_isIso f

variable {X : Over (Spec (CommRingCat.of k))}

/-- A crystal on the square that is the second shift of the structure sheaf on the diagonal, on
pairs of points. -/
theorem nonempty_iso_diagonal
    {T : StableHomotopy (isStableCategory_qcoh ((schemeDeRham k).obj (power X (Labels.{u} 1))))}
    (e : (hoPull ((schemeDeRham k).map (powerMap X joinTwo))).obj T ≅ (unitObject _)⟦(2 : ℤ)⟧) :
    Nonempty ((hoPull (tuplesDiagonal X joinTwo)).obj ((hoPull (tuplesToPower X _)).obj T) ≅
      (unitObject _)⟦(2 : ℤ)⟧) := by
  have h := tuplesToPower_naturality X joinTwo.{u}
  obtain ⟨s⟩ := nonempty_hoPull_unitObject_shift (tuplesToPower X (Labels.{u} 0)) 2
  have i := (hoPullComp h).app T ≪≫ (hoPullComp rfl).symm.app T
  exact ⟨i ≪≫ (hoPull (tuplesToPower X (Labels.{u} 0))).mapIso e ≪≫ s⟩

variable [IsSmoothProjectiveCurve X.hom]

/-- Maps out of a crystal supported on the diagonal are seen there. -/
theorem bijective_map_tuplesDiagonal
    {T : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 1)))}
    (hT : Tori.AcyclicOver (tuplesToPower X _)
      (avoiding _ (Tori.constantOn X (Setoid.ker joinTwo))) T)
    (G : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 1)))) :
    Function.Bijective ((hoPull (tuplesDiagonal X joinTwo)).map : (T ⟶ G) → _) := by
  have sq : IsPullback (tuplesDiagonal X joinTwo.{u}).hom.left (𝟙 _) (𝟙 _)
      (tuplesDiagonal X joinTwo).hom.left := IsPullback.id_vert _
  have hc : 𝟙 _ ≫ tuplesToPower X (Labels.{u} 1) = tuplesToPower X _ := Category.id_comp _
  rw [← hc] at hT
  exact hT.bijective_map_sheafPullback (f := 𝟙 _) surjective_joinTwo sq G

variable [IsAlgClosed k]

/-- Nonzero endomorphisms of the structure sheaf on tuples of points are invertible. -/
theorem isIso_unitObject {ι : Type u} [Finite ι] {f : unitObject (tuplesDeRham X ι) ⟶ unitObject _}
    (hf : f ≠ 0) : IsIso f := by
  have := isEquivalence_hoPull_tuplesToPower X ι
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : ConnectedSpace (power X ι).left := (smooth_and_connectedSpace_power (X := X) (I := ι)).2
  refine isIso_of_iso_obj (E := hoPull (tuplesToPower X ι)) (fun g hg => ?_)
    (eqToIso (hoPull_obj_unitObject _).symm) hf
  obtain ⟨c, hc⟩ := exists_eq_sectionScalar_of_iso (smoothPower X ι) (Iso.refl _) g
  have hc' : g = c • 𝟙 (unitObject ((schemeDeRham k).obj (power X ι))) :=
    hc.trans (sectionScalar_eq_smul_id _ c)
  have hc₀ : c ≠ 0 := fun h => hg (by rw [hc', h, zero_smul])
  exact ⟨c⁻¹ • 𝟙 _, by simp [hc', hc₀], by simp [hc', hc₀]⟩

/-- **The universal arrow from the structure sheaf to the crystals on the diagonal** of the square
of a curve. -/
theorem exists_pureArrow_joinTwo :
    ∃ (T : StableHomotopy (isStableCategory_qcoh ((schemeDeRham k).obj (power X (Labels.{u} 1)))))
      (τ : unitObject _ ⟶ T),
      Tori.AcyclicOver (𝟙 _) (avoiding _ (Tori.constantOn X (Setoid.ker joinTwo))) T ∧
      Nonempty ((hoPull ((schemeDeRham k).map (powerMap X joinTwo))).obj T ≅
        (unitObject _)⟦(2 : ℤ)⟧) ∧ (Function.Bijective fun f : T ⟶ T => τ ≫ f) ∧
      Function.Surjective fun g : T ⟶ T⟦(-1 : ℤ)⟧ => τ ≫ g := by
  let g : smoothPower X (Labels.{u} 0) ⟶ smoothPower X (Labels.{u} 1) :=
    ObjectProperty.homMk (powerMap X joinTwo)
  have hi : IsClosedImmersion (powerMap X joinTwo.{u}).left :=
    isClosedImmersion_powerMap X surjective_joinTwo
  have : IsClosedImmersion g.hom.left := hi
  have hd (n : ℕ) : ClassicalLanglands.dimensionLocus (power X (Labels.{u} n)) (n + 1) = ⊤ := by
    have h := dimensionLocus_power (X := X) (I := Labels.{u} n)
    rwa [show Nat.card (Labels.{u} n) = n + 1 by simp [Labels]] at h
  obtain ⟨T, τ, hT, hTs, hτ⟩ := exists_pureArrow g (c := 1) (d := 1) (hd 0) (hd 1)
  have hcut := cutOut_range (smoothPower X (Labels.{u} 1))
    ⟨(Set.range g.hom.left)ᶜ, g.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hT' := mem_zeroCrystals_of_cutOut hcut (Tori.cutOut_constantOn (X := X) (Setoid.ker joinTwo))
    (fun a ha hr i j hij => by
      have : AlgebraicGeometry.IsReduced (testScheme a.1).left :=
        have : _root_.IsReduced a.1 := ha
        inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of a.1)))
      obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (powerMap X joinTwo)
        (show testScheme a.1 ⟶ power X (Labels.{u} 1) from a.2) (hr.trans (compl_compl _).le)
      exact (congrArg (coord · i) ht).symm.trans ((coord_comp_powerMap joinTwo t i).trans
        ((coord_comp_powerMap joinTwo t j).symm.trans (congrArg (coord · j) ht)))) hT
  obtain ⟨e⟩ := (isShift_iff_nonempty_iso (isStableCategory_qcoh _)).1 hTs
  exact ⟨hoObj T, τ, fun y hy n => homologyVanishes_of_mem_zeroCrystals hT' hy n, ⟨e.symm⟩,
    hτ T hT, (hτ _ (mem_zeroCrystals_of_isShift ((isShift_iff_nonempty_iso (n := -1)
      (isStableCategory_qcoh _)).2 ⟨Iso.refl _⟩) hT)).2⟩

/-- **The universal arrow to the crystals on the diagonal**, on pairs of points: each nonzero map
to a crystal whose maps are seen on the diagonal, and that is there the second shift of the
structure sheaf, is isomorphic to it. -/
theorem exists_universalArrow_joinTwo :
    ∃ (T : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 1))))
      (τ : unitObject _ ⟶ T),
      Tori.AcyclicOver (tuplesToPower X _) (avoiding _ (Tori.constantOn X (Setoid.ker joinTwo))) T ∧
      Nonempty ((hoPull (tuplesDiagonal X joinTwo)).obj T ≅ (unitObject _)⟦(2 : ℤ)⟧) ∧
      (∀ f : T ⟶ T, τ ≫ f = 0 → f = 0) ∧ (Function.Surjective fun f : T ⟶ T⟦(-1 : ℤ)⟧ => τ ≫ f) ∧
      ∀ {T'} {τ' : unitObject _ ⟶ T'} (_ : ∀ G, Function.Bijective
        ((hoPull (tuplesDiagonal X joinTwo)).map : (T' ⟶ G) → _))
        (_ : (hoPull (tuplesDiagonal X joinTwo)).obj T' ≅ (unitObject _)⟦(2 : ℤ)⟧) (_ : τ' ≠ 0),
          ∃ w : T ≅ T', τ ≫ w.hom = τ' := by
  obtain ⟨T, τ, hT, ⟨e⟩, hτ, hτ'⟩ := exists_pureArrow_joinTwo (X := X)
  have hc : tuplesToPower X (Labels.{u} 1) ≫ 𝟙 _ = tuplesToPower X _ := Category.comp_id _
  have hET : Tori.AcyclicOver (tuplesToPower X _) (avoiding _ (Tori.constantOn X (Setoid.ker
    joinTwo))) ((hoPull (tuplesToPower X _)).obj T) := hc ▸ hT.sheafPullback_obj _
  obtain ⟨i⟩ := nonempty_iso_diagonal e
  have := isEquivalence_hoPull_tuplesToPower X (Labels.{u} 1)
  obtain ⟨s⟩ := (isExactFunctor_hoPull (tuplesToPower X (Labels.{u} 1))).nonempty_negShiftIso T
  have o := eqToIso (hoPull_obj_unitObject (tuplesToPower X (Labels.{u} 1))).symm
  generalize hoPull (tuplesToPower X (Labels.{u} 1)) = E at *
  have hs {N} (hN : Function.Surjective fun f : T ⟶ N => τ ≫ f) {N'} (j : E.obj N ≅ N') :
      Function.Surjective fun f : E.obj T ⟶ N' => (o.hom ≫ E.map τ) ≫ f := fun g => by
    obtain ⟨g', hg'⟩ := E.map_surjective (o.inv ≫ g ≫ j.inv)
    obtain ⟨f, rfl⟩ := hN g'
    have h : E.map τ ≫ E.map f = o.inv ≫ g ≫ j.inv := (E.map_comp τ f).symm.trans hg'
    exact ⟨E.map f ≫ j.hom, by simp [reassoc_of% h]⟩
  refine ⟨E.obj T, o.hom ≫ E.map τ, hET, ⟨i⟩, fun f hf => ?_, hs hτ' s, fun hT' e' h => ?_⟩
  · obtain ⟨f, rfl⟩ := E.map_surjective f
    have h : E.map (τ ≫ f) = 0 := by
      rw [← cancel_epi o.hom, E.map_comp, ← Category.assoc, hf, comp_zero]
    rw [hτ.1 ((E.map_injective (h.trans (E.map_zero _ _).symm)).trans comp_zero.symm), E.map_zero]
  · exact exists_iso_comp_eq (bijective_map_tuplesDiagonal hET) hT' (i ≪≫ e'.symm)
      (fun f hf => isIso_of_iso_obj (E := shiftFunctor _ (2 : ℤ)) (fun _ => isIso_unitObject) i hf)
        (hs hτ.2 (Iso.refl _)) h

end SatakeTheory.MainEquivalence
