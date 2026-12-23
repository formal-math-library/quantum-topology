/-
Satellites of the round circle and cabling in Khovanov homology along a tube of the unknot.
-/
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Satellites
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.Homology
import Canon.Lemmas.FurtherNotions.Models.Discs.UnknotDots
import Canon.Lemmas.FurtherNotions.UnknotHomology
import Canon.Models.FurtherNotions.ColouredUnique.Change

/-!
# The satellites of the unknot, in diagrams and in space

In space a framed link has its cabling functor by the maps of surfaces: annuli between neighbouring
parallels of a tube, and handles.  For an unknot of framing zero it is the polynomial
representation, and so is the homology of the satellites of a round circle, whose annuli have their
maps by movies of diagrams.  So the two functors agree.

## Main results

* `RefinedNotions.nonempty_iso_unknotFunctor_of_isSatelliteFunctor`: the satellites of a round circle.
* `RefinedNotions.nonempty_iso_khovanovCabling_unknot`: **the satellites of the unknot**.
-/

open CategoryTheory BarNatan FoamCat FoamCat.KirbyColour
open scoped Manifold

noncomputable section

namespace RefinedNotions

variable {k : Type} [Field k] [CharZero k] {T : FramedTangle 1 [] []}
  {ν : Option (ℤ → ℤ × ℤ)} {Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}

/-- The cables of a round circle have the writhe zero, so that their towers are the same in all
normalisations that take nothing off at zero. -/
theorem colourTower_eq_of_circle (M : TangleMarking T)
    (hT : T.layers = [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])])
    (hν : ∀ f, ν = some f → f 0 = 0) (t : Fin 1 → ℤ) (m : Fin 1 → ℕ) :
    M.colourTower t m ν = M.colourTower t m := by
  have hw : cableWrithe T.layers m = 0 := by rw [hT]; rfl
  obtain ⟨-, h⟩ := M.isHeadShift_colourTower ν none t hw
  have hd : degreeGap ν none 0 = 0 := by
    cases ν with
    | none => simp [degreeGap]
    | some f => simp [degreeGap, hν f rfl]
  rw [h, hd]
  cases M.colourTower t m ν <;> simp [TowerStage.addShift]

/-- **The homology of the satellites of a round circle** is the polynomial representation, in all
normalisations that take nothing off at the writhe zero. -/
theorem nonempty_iso_unknotFunctor_of_isSatelliteFunctor
    (hT : T.layers = [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])])
    (hν : ∀ f, ν = some f → f 0 = 0) (hΦ : IsSatelliteFunctor T Φ ν) :
    Nonempty (Φ ⋙ tautologicalHomology k ≅ (unknotFunctor (k := k)).toFunctor) := by
  obtain ⟨hl, M, hM, e, H⟩ := hΦ
  have key : ∀ (S : (Fin 1 → ℤ) → (Fin 1 → ℕ) → List TowerStage),
      (S = fun t m => M.colourTower t m) → ∀ (hS : ∀ t m, towerAfter 0 (S t m) = 0)
        (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ towerObj k 0 (S t m) (hS t m)),
      (∀ (t : Fin 1 → ℤ) (m : Fin 1 → ℕ) (a b : ℕ) (hn : a + DottedTLGen.dot.dom + b = m 0), ∃ f,
        IsDotMap (M.markedStrand m 0 a) (junctionPosition (M.point 0).1) (S t m)
            (S (Function.update t 0 (t 0 - DottedTLGen.dot.degree))
              (Function.update m 0 (a + DottedTLGen.dot.cod + b))) (hS t m) (hS _ _) f ∧
          Φ.map (tupleGen .dot t m 0 a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv) →
        Nonempty (Φ ⋙ tautologicalHomology k ≅ (unknotFunctor (k := k)).toFunctor) := by
    rintro _ rfl hS e H
    exact FoamCat.nonempty_iso_unknotFunctor M hT hS e H hl
  refine key (fun t m => M.colourTower t m ν) (funext fun t => funext fun m =>
    colourTower_eq_of_circle M hT hν t m) hM e fun t m a b hn => ?_
  obtain ⟨f, hf, p⟩ := H .dot t m 0 a b hn
  exact ⟨f, hf, by rw [← Category.assoc, Iso.eq_comp_inv, p]⟩

section Space

variable {n : ℕ} {A : Lasagna.Theory.{0} k 2}
  {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {Θ : Knot.Tube K} {Θ' : Knot.Tube K'}
  {F : MultilinearFunctor k n}

/-- Cabling in Khovanov homology is the same along tubes of isotopic links whose components have the
same linking numbers with their parallels. -/
theorem isKhovanovCablingFunctor_of_linkingNumber_eq (h : K.IsotopicB K')
    (hΘ : ∀ i, (Θ.corePair i).linkingNumber 0 1 = (Θ'.corePair i).linkingNumber 0 1)
    (hF : IsKhovanovCablingFunctor A Θ F) : IsKhovanovCablingFunctor A Θ' F := by
  have key : ∀ {K} (U : Knot.Tube K) {D D' : (Fin n → ℤ) → (Fin n → ℕ) → ℤ × ℤ → ℤ × ℤ}, D = D' →
      (∃ η : ∀ t m p, F.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable U m) (D t m p),
        IsCableIso A U F η) →
      ∃ η : ∀ t m p, F.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable U m) (D' t m p),
        IsCableIso A U F η := by
    rintro _ _ _ _ rfl h
    exact h
  have hD : (fun t (_ : Fin n → ℕ) p => shiftedDegree t p) = fun t m p => cableDegree t m p :=
    funext fun t => funext fun m => funext fun p => by simp [cableDegree]
  have hF' : IsCablingFunctor A Θ F := ⟨key Θ hD hF.exists_cableIso⟩
  exact ⟨hF.isFoamKhRAlgebra, key Θ' hD.symm (hF'.of_linkingNumber_eq h hΘ).exists_cableIso⟩

end Space

variable {A : Lasagna.Theory.{0} k 2} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {Θ : Knot.Tube K} {F : MultilinearFunctor k 1}

/-- **The satellites of the unknot, in diagrams and in space**: the homology of every satellite
functor of a round circle is isomorphic to every cabling functor of `gl₂` homology along a tube of
framing zero about an unknot, with the cups, the caps and the dots. -/
theorem nonempty_iso_khovanovCabling_unknot (hA : A.IsKhRTwo) (hK : K.IsotopicB Knot.unknot)
    (hΘ : (Θ.corePair 0).linkingNumber 0 1 = 0) (hF : IsKhovanovCablingFunctor A Θ F)
    (hT : T.layers = [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])])
    (hν : ∀ f, ν = some f → f 0 = 0) (hΦ : IsSatelliteFunctor T Φ ν) :
    Nonempty (Φ ⋙ tautologicalHomology k ≅ F.toFunctor) := by
  have hr := FurtherNotions.KirbyColour.hasUnknotRanks_of_isKhovanovCablingFunctor hA hK hΘ hF
  have hF' : IsKhovanovCablingFunctor A HandledUnknot.unknotTube F :=
    isKhovanovCablingFunctor_of_linkingNumber_eq hK (fun i => by
      rw [FurtherNotions.KirbyColour.linkingNumber_corePair_unknotTube, Subsingleton.elim i 0, hΘ]) hF
  obtain ⟨e⟩ := nonempty_iso_unknotFunctor_of_isSatelliteFunctor hT hν hΦ
  obtain ⟨e'⟩ := FurtherNotions.KirbyColour.nonempty_iso_unknotFunctor hr
    fun _ _ _ v hd => FurtherNotions.eq_zero_of_dotAt hA hF' hr hd.ne v
  exact ⟨e ≪≫ e'.symm⟩

end RefinedNotions

end
