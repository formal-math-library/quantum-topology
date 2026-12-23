import Canon.Lemmas.DerivedGeometry.IndProper.SubprestackAdjointable
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Gluing.PartFibres
import Canon.Lemmas.SatakeTheory.OneLabel.FibreEquivalence

/-!
# Maps of prestacks that are equivalences on some fibres

## Main definitions and results

* `SatakeTheory.IsEquivalenceOnFibres`: maps over a prestack that are weak equivalences on the fibres
  over a set of its points.
* `SatakeTheory.IsEquivalenceOnFibres.part`: restriction to parts.
* `SatakeTheory.IsEquivalenceOnFibres.isEquivalence`: if no other points occur, sheaves agree.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {P Q Z : Prestack k} {D : Set (Z.points _⦋0⦌)} {q : P ⟶ Q}
  {t : Q ⟶ Z}

variable (D q t) in
/-- A map over a prestack is an equivalence on the fibres over a set of points. -/
structure IsEquivalenceOnFibres : Prop where
  leftFibrations : leftFibrations (Hom.points t)
  leftFibrations_comp : SSet.leftFibrations (Hom.points (q ≫ t))
  isWeakEquivalence (s : Z.points _⦋0⦌) (hs : s ∈ D) : HigherCat.IsWeakEquivalence
    (pullbackFibreMap (Hom.points q) (p := Hom.points (q ≫ t)) (p' := Hom.points t) rfl
      (SSet.const (X := Δ[0]) s))

namespace IsEquivalenceOnFibres

variable (h : IsEquivalenceOnFibres D q t)

include h

/-- Its restrictions to the parts over a set are equivalences on the same fibres. -/
theorem part {S : Set (Z.points _⦋0⦌)} (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S) :
    IsEquivalenceOnFibres D (subprestack.change hS t q)
      (subprestackMap _ (subprestack.preimage_closed hS t) ≫ t) where
  leftFibrations := leftHornInclusions.rlp.comp_mem _ _
    (InfinityCat.leftFibrations_fullSubcomplex_ι _ (subprestack.preimage_closed hS t))
      h.leftFibrations
  leftFibrations_comp := by
    rw [← Category.assoc, subprestack.change_ι, Category.assoc]
    exact leftHornInclusions.rlp.comp_mem _ _ (InfinityCat.leftFibrations_fullSubcomplex_ι _
      (subprestack.preimage_closed hS (q ≫ t))) h.leftFibrations_comp
  isWeakEquivalence s hs := isWeakEquivalence_fibre_fullSubcomplex (f := Hom.points q) rfl
    (f' := Hom.points (subprestack.change hS t q))
    (InfinityCat.fullMap_ι (Hom.points q) fun _ hx => hx) (h.isWeakEquivalence s hs)

/-- If all points lie over the set, the map is an equivalence. -/
theorem isPointwiseEquivalence (hD : ∀ y, (Hom.points t).app _ y ∈ D) :
    IsPointwiseEquivalence q := fun A =>
  OneLabel.isWeakEquivalence_fibre_comp h.leftFibrations_comp h.leftFibrations rfl (fun s => by
    by_cases hs : s ∈ D
    · exact h.isWeakEquivalence s hs
    · exact @HigherCat.isWeakEquivalence_of_isIso _ _ _
        (isIso_fibre_of_forall_ne (f := Hom.points q) (q := Hom.points t) rfl
          fun y e => hs (e ▸ hD y)))
    (Hom.points_proj (q ≫ t)).symm (Hom.points_proj t).symm (Hom.points_proj q) A

end IsEquivalenceOnFibres

end SatakeTheory

end
