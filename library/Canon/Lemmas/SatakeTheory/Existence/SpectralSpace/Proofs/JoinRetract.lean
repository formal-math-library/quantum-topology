import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.JoinClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourObjects

/-!
# Sheaves given at the labels as retracts of joins

A representation of `Gⁿ⁺¹` gives an object of the family of sheaves on the spaces of tuples with a
point of `pt/G` for each class of labels, over the colour with `n + 1` labels in one cluster.  The
representation is a retract of an exterior product of representations of `G`, so the object is a
retract of the join of the objects over one label that these representations give.

## Main results

* `SatakeTheory.nonempty_iso_of_isGivenAtLabels`: a representation gives one object.
* `SatakeTheory.exists_retract_join`: the object is a retract of a join.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  LanglandsTheory AlgebraicGeometry SatakeTheory.RepValue LanglandsSpectral.LineBundleMaps
open LanglandsTheory.Sections (positionOperation)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

section Colours

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)] (hV : leftFibrations (lift ω a))
  {Y : FactorisationOperad.{u + 1}}

/-- **Objects whose sheaves at the colours are retracts** are retracts. -/
theorem nonempty_retract_of_colourSheaf
    {x y : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ i, Nonempty (Retract (hoObj ((colourSheaf hV Y i).app _ x))
      (hoObj ((colourSheaf hV Y i).app _ y)))) : Nonempty (Retract (hoObj x) (hoObj y)) := by
  let F := Functor.pi' fun i => (hoFunctor.map (colourSheaf hV Y i)).toFunctor
  have hF : F.IsEquivalence := isEquivalence_pi'_colourSheaf hV Y
  let r := fun i => (h i).some
  let s : F.obj (hoObj x) ⟶ F.obj (hoObj y) := fun i => (r i).i
  let t : F.obj (hoObj y) ⟶ F.obj (hoObj x) := fun i => (r i).r
  have hst : s ≫ t = 𝟙 _ := funext fun i => (r i).retract
  exact ⟨⟨F.preimage s, F.preimage t, F.map_injective (by simpa using hst)⟩⟩

end Colours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (hV : leftFibrations (lift (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)))

/-- The inverse image of an exterior product along the points at the labels. -/
theorem pullbackClass_wholeEval_prod {n : ℕ} (u : Fin (n + 1) → SheafClasses W) :
    pullbackClass (wholeEval X W n hV)
        (∏ i, pullbackClass (ObjectProperty.homMk (powerEval W (n + 1) i)) (u i)) =
      ∏ i : Fin (n + 1), classAtLabel hV (ρ := wholePosition n) rfl i (u i) := by
  refine (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [pullbackClass_pullbackClass, wholeEval_powerEval]
  exact (classAtLabel_eq hV rfl (isLabelAt_positionLabel X W n i) (u i)).symm

section Given

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k H ⟶ W.obj}

/-- The class at one label of the sheaf of a representation. -/
theorem colourClass_eq_stepClass (hη : IsClassifyingStack k H η) {V : FDComod.{u, u} k H}
    {O : (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) _⦋0⦌}
    (hO : IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O) {c : SheafClasses W}
    (hc : IsRepresentationClass η (degreeZero V) c)
    (h : O ∈ (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W)) (nerveEquiv.symm (steps 1)) : Subcomplex _).obj (op ⦋0⦌)) :
    colourClass hV ⟨O, h⟩ (0 : Fin 1) = stepClass hV (0 : Fin 1) c := by
  obtain ⟨h', E, hE, e⟩ := hO
  obtain ⟨s, x, hs, rfl, hx⟩ := hc
  have hEx : sheafClass E = pullbackClass (ObjectProperty.homMk (powerEval W 1 0)) (sheafClass x) :=
    (sheafClass_eq_of_sectionMap (areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf hη
      hE (isRepresentationSheaf_powerEval hs V hx))).trans (pullbackClass_sheafClass _ _).symm
  refine (colourClass_eq_pullbackClass hV h' e h).trans ((congrArg _ hEx).trans ?_)
  have hp := pullbackClass_wholeEval_prod (X := X) hV fun _ : Fin (0 + 1) => sheafClass x
  rw [Fin.prod_univ_one, Fin.prod_univ_one] at hp
  exact hp

/-- **Objects given at the labels by one representation** are isomorphic. -/
theorem nonempty_iso_of_isGivenAtLabels (hη : IsClassifyingStack k H η) {n : ℕ}
    {V : PowerRepresentation k H (n + 1)}
    {O O' : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (FactorisationOperad.single (FactorisationColour.whole n true))) :
        SSet.{u + 1}) _⦋0⦌} (hO : IsGivenAtLabels X η n V O.1)
    (hO' : IsGivenAtLabels X η n V O'.1) : Nonempty (hoObj O ≅ hoObj O') := by
  have hV := leftFibrations_lift_spectralSpace (X := X) W
  obtain ⟨h, E, hE, e⟩ := hO
  obtain ⟨h', E', hE', e'⟩ := hO'
  refine nonempty_iso_of_colourClass hV fun i => ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (colourClass_eq_pullbackClass hV h e O.2).trans
    (Eq.trans (congrArg _ ?_) (colourClass_eq_pullbackClass hV h' e' O'.2).symm)
  exact sheafClass_eq_of_sectionMap
    (areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf hη hE hE')

/-- **Sheaves given at the labels are retracts of joins** of sheaves over one label. -/
theorem exists_retract_join [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    {R : FDComod.{u, u} k H →
      (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) _⦋0⦌}
    (hR : ∀ U, IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule U) (R U)) {n : ℕ}
    {V : PowerRepresentation k H (n + 1)}
    {O : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
      (nerveEquiv.symm (FactorisationOperad.single (FactorisationColour.whole n true))) :
        SSet.{u + 1}) _⦋0⦌} (hO : IsGivenAtLabels X η n V O.1) (o : Equiv.Perm (Fin (n + 1))) :
    ∃ (U : Fin (n + 1) → FDComod.{u, u} k H) (x : (sheafFamily (spectralSpace.toOperation X W)
        (spectralSpace.toAlgebras X W)) _⦋0⦌)
      (J : (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
        (nerveEquiv.symm (FactorisationOperad.single (FactorisationColour.whole n true))) :
          SSet.{u + 1}) _⦋0⦌) (m : ∀ i, hoObj x ⟶ hoObj (R (U i))) (j : hoObj x ⟶ hoObj J.1),
      (∀ i, (indexFunctor (sheafFamily.proj _ _)).IsStronglyCocartesian (singleStep i) (m i)) ∧
        (indexFunctor (sheafFamily.proj _ _)).IsStronglyCocartesian (joinSteps n o) j ∧
          Nonempty (Retract (hoObj O) (hoObj J)) := by
  have hV := leftFibrations_lift_spectralSpace (X := X) W
  have hq := isCoCartesianFibration_spectralSheaves X W
  obtain ⟨h, E, hE, e⟩ := hO
  obtain ⟨U, c, J, hc, hJ, ⟨r⟩⟩ := exists_retract_exteriorClass hH hη hE
  obtain ⟨x, hx⟩ := exists_colourClass hV (Y := steps (n + 1)) fun i => stepClass hV i (c i)
  let Y := FactorisationOperad.single.{u + 1} (FactorisationColour.whole n true)
  obtain ⟨y, hy⟩ := exists_colourClass hV (Y := Y) (Fin.cons
    (α := fun i : Fin (0 + 1) => SheafClasses (colourPrestack hV Y i))
      (pullbackClass (wholeEval X W n hV) (sheafClass J)) finZeroElim)
  have hU : ∀ i, R (U i) ∈ (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W)) (nerveEquiv.symm (steps 1)) : Subcomplex _).obj (op ⦋0⦌) :=
    fun i => (vertex_mem_fibre_iff _ _ _).2 (hR (U i)).choose
  choose m hm using fun i => exists_isStronglyCocartesian_singleStep hV hq hx i
    (y := ⟨R (U i), hU i⟩) (colourClass_eq_stepClass hV hη (hR (U i)) (hc i) (hU i))
  obtain ⟨j, hj⟩ := exists_isStronglyCocartesian_joinSteps hV hq o hx (y := y)
    ((hy (0 : Fin 1)).trans ((congrArg _ hJ).trans (pullbackClass_wholeEval_prod hV c)))
  refine ⟨U, x.1, y, m, j, hm, hj, nonempty_retract_of_colourSheaf hV fun i => ?_⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have h₁ := (colourClass_eq_pullbackClass hV h e O.2).trans (pullbackClass_sheafClass _ _)
  have h₂ := (hy (0 : Fin 1)).trans (pullbackClass_sheafClass _ _)
  exact ⟨(Retract.ofIso (sheafClass_eq_iff.1 h₁).some).trans ((r.map (hoFunctor.map
    (underlyingPullback (wholeEval X W n hV))).toFunctor).trans
      (.ofIso (sheafClass_eq_iff.1 h₂).some.symm))⟩

end Given

end SatakeTheory
