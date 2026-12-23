import Canon.Lemmas.MainEquivalence.Local.Proofs.GysinColours
import Canon.Lemmas.MainEquivalence.Local.Proofs.SpreadCrystals
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialCoaisle
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PowerTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.StackTuples
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeUnits

/-!
# The Gysin arrow of the unit

Crystals on tuples of points of a curve pull back to the spread prestack, and so to the objects of
the spectral family over one Hecke colour.  A Satake functor does not kill the map from the
structure sheaf to a Gysin value at the unit: at the trivial chains its values at crystals on pairs
of points are these crystals.

## Main results

* `SatakeTheory.MainEquivalence.hoColours_map_hoSpread_ne_zero`: the Gysin arrow.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet
  LanglandsTheory InfinityCat Simplicial
open DerivedGeometry hiding unitObject
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh isEquivalence_sheafPullback_of_isIso
  pullbackClass pullbackClass_sheafClass sheafClass sheafClass_eq_iff underlyingPullback)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor (hoPull hoPullComp unitObject)
open SatakeTheory.LocalHecke

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Crystals on tuples of points** are crystals on the tuples of one cluster. -/
theorem isEquivalence_hoPull_ofColourTuples {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) (n : ℕ) :
    (hoPull (deRhamMap (ofColourTuples X n) ≫ stackTuples X (Labels.{u} n))).IsEquivalence := by
  have h₁ : (hoPull (stackTuples X (Labels.{u} n))).IsEquivalence := by
    let f := stackTuples X (Labels.{u} n)
    have : IsIso f := isIso_stackTuples X (Labels.{u} n)
    exact isEquivalence_sheafPullback_of_isIso f
  have h₂ : (hoPull (deRhamMap (ofColourTuples X n))).IsEquivalence := by
    let α : colourTuples X (heckeColour.{u} n) ⟶
        (algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X (Labels.{u} n) :=
      { app _ := ↾fun x i => x.1 i.down
        naturality _ _ _ := rfl }
    have : IsIso α := (NatTrans.isIso_iff_isIso_app _).2 fun _ => (isIso_iff_bijective _).2
      ⟨fun _ _ h => Subtype.ext (funext fun i => congrFun h ⟨i⟩),
        fun x => ⟨⟨fun i => x ⟨i⟩, fun _ _ h => (h trivial).elim⟩, rfl⟩⟩
    exact isEquivalence_hoPullback_ofFunctorMap (asIso α)
  exact Functor.isEquivalence_of_iso (hoPullComp rfl)

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {BG : Prestack k} [InnerFibration (representationFamily.proj X BG)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {A : Type u} [CommRing A] [HopfAlgebra k A]
  {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)} {η : classifyingPoints k A ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The Gysin arrow is not killed by a Satake functor.** -/
theorem hoColours_map_hoSpread_ne_zero (hH : HopfAlgebra.IsReductive k H)
    (hS : IsSatakeMap P Pd η S)
    (hΦ : PreservesValuesAndColimits (representationFamily.proj X BG)
      (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (S ≫ (automorphicFamily k H X).ι))
    {T : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 1)))}
    (hT : ∀ G, Function.Bijective ((hoPull (tuplesDiagonal X joinTwo)).map : (T ⟶ G) → _))
    (e : (hoPull (tuplesDiagonal X joinTwo)).obj T ≅ (unitObject _)⟦(2 : ℤ)⟧)
    {τ : unitObject _ ⟶ T} (hτ : τ ≠ 0) :
    (hoColours hΦ _).map ((hoSpread X BG 1).map ((hoPull (spreadProj X BG _)).map τ)) ≠ 0 := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have := isEquivalence_hoPull_ofColourTuples X 1
  have : InnerFibration (automorphicFamily.proj k H X) := (isCoCartesianFibration_fullSubfamily
    (isCoCartesianFibration_localHeckeSheaves hH) (isPushforwardClosed_isHalfTwisted hH)).1
  have ht := isExactFunctor_trivialCrystalHo hL hH (wholeObj.{u} 1) (0 : Fin 1)
  have hc : IsExactFunctor (hoColours hΦ (wholeObj.{u} 1)) :=
    StableHomotopy.isExactFunctor_map.{u, u + 1} (hΦ.choose_spec.2 _)
  have hx := (((isExactFunctor_hoPull (spreadProj X BG (Labels.{u} 1))).comp
    (isExactFunctor_hoSpread 1)).comp hc).comp ht
  obtain ⟨T₀, τ₀, -, -, h₀, h₁, hw⟩ := exists_universalArrow_joinTwo (X := X)
  obtain ⟨w, rfl⟩ := hw hT e hτ
  have he M := sheafClass_eq_iff.1 ((sheafClass_trivialCrystal_spread hL hH hS (n := 1) M
    (x := (fibreMap _ hΦ.choose _).app _ ((fromSpreadSheaves X BG 1).app _
      ((underlyingPullback (spreadProj X BG (Labels.{u} 1))).app _ M))) rfl).trans
        (pullbackClass_sheafClass _ M))
  refine fun h => map_ne_zero_of_universal (E := hoPull (deRhamMap (ofColourTuples X 1) ≫
    stackTuples X (Labels.{u} 1))) hx (fun M => he M.as.as)
      (fun h => hτ (by rw [h.eq_zero_of_tgt τ₀, zero_comp])) h₀ h₁ ?_
  have hz := (congrArg (trivialCrystalHo hL hH (wholeObj.{u} 1) (0 : Fin 1)).map h).trans
    (ht.map_zero _ _)
  exact (cancel_mono (CategoryTheory.Functor.map _ w.hom)).1
    (((CategoryTheory.Functor.map_comp _ τ₀ w.hom).symm.trans hz).trans zero_comp.symm)

end SatakeTheory.MainEquivalence
