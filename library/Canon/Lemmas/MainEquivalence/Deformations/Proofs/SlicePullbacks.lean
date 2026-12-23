import Canon.Lemmas.MainEquivalence.Deformations.Proofs.HomotopicPullbacks
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.IdentifiedPullbacks

/-!
# Inverse images along maps of slices

## Main results

* `SatakeTheory.MainEquivalence.exists_pullback_iso_of_pointSlice`: inverse images from a slice to a
  slice of another slice, along two ways that an edge joins.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : Prestack k} {x y σ : Y.points _⦋0⦌}

/-- **Inverse images along two maps to a point** of a slice are isomorphic, by the identity on
sheaves from the base. -/
theorem exists_pullback_iso_of_pointSlice {ε : SSet.Edge y σ} {b : (pointSlice Y x).points _⦋0⦌}
    {q : pointSlice Y x ⟶ pointSlice Y y} (hq : q ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _)
    (ρ : SSet.Edge (X := (pointSlice Y y).points) (altSlice.edgeVertex _ ε)
      ((Hom.points q).app _ b))
    (hρ : (Hom.points (pointSlice.toBase Y y)).app _ ρ.edge = Y.points.σ 0 σ)
    {w : pointSlice Y σ ⟶ pointSlice (pointSlice Y y) (altSlice.edgeVertex _ ε)}
    (hw : w ≫ pointSlice.toBase _ _ ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _)
    (hw' : (Hom.points w).app _ (pointSlice.identityPoint _ _) = pointSlice.identityPoint _ _)
    {u : pointSlice (pointSlice Y x) b ⟶ pointSlice Y σ}
    (hu : u ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _ ≫ pointSlice.toBase _ _)
    (hu' : (Hom.points u).app _ (pointSlice.identityPoint _ _) = pointSlice.identityPoint _ _) :
    ∃ i : (pullbackColourMap hm (pointSlice.toBase _ _) ⋙ pullbackColourMap hm w) ⋙
        pullbackColourMap hm u ≅
          pullbackColourMap hm q ⋙ pullbackColourMap hm (pointSlice.toBase _ b),
      NatTrans.IsMonoidal i.hom ∧ ∀ M, ∃ e,
        i.hom.app ((pullbackColourMap hm (pointSlice.toBase Y y)).obj M) = eqToHom e := by
  have := pointSlice.quasicategory_base (pointSlice Y x)
  let p := pointSlice.toBase (pointSlice Y y) (altSlice.edgeVertex _ ε)
  have h₁ : (Hom.points (u ≫ w ≫ p)).app _ (pointSlice.identityPoint _ b) =
      altSlice.edgeVertex _ ε := (congrArg (fun z => (Hom.points p).app _
        ((Hom.points w).app _ z)) hu').trans ((congrArg ((Hom.points p).app _) hw').trans
          (pointSlice.toBase_identityPoint _ _))
  have h₂ : (Hom.points (pointSlice.toBase _ b ≫ q)).app _ (pointSlice.identityPoint _ b) =
      (Hom.points q).app _ b :=
    congrArg ((Hom.points q).app _) (pointSlice.toBase_identityPoint _ _)
  obtain ⟨i, _, hi⟩ := exists_pullback_iso_of_edge hm (p := pointSlice.toBase Y y)
    (a := u ≫ w ≫ p) (b := pointSlice.toBase _ b ≫ q) (pointSlice.leftFibrations_points Y y)
    (by simp only [Category.assoc, hw, hq, hu, p]) (HomInitial.isStronglyInitial_identity b)
    (SSet.Edge.mk ρ.edge (ρ.src_eq.trans h₁.symm) (ρ.tgt_eq.trans h₂.symm)) (hρ.trans
      (congrArg (Y.points.σ 0) ((SSet.yonedaEquiv_const σ).symm.trans
        (congrArg ((Hom.points (pointSlice.toBase Y y)).app _) h₁.symm))))
  obtain ⟨a, _, ha⟩ : AreIdentified ((pullbackColourMap hm p ⋙ pullbackColourMap hm w) ⋙
      pullbackColourMap hm u) (pullbackColourMap hm (u ≫ w ≫ p)) :=
    (AreIdentified.assoc _ _ _).trans (areIdentified_colourPullback₃ rfl)
  obtain ⟨b, _, hb⟩ : AreIdentified (pullbackColourMap hm (pointSlice.toBase _ b ≫ q))
      (pullbackColourMap hm q ⋙ pullbackColourMap hm (pointSlice.toBase _ b)) :=
    (areIdentified_colourPullback rfl).symm
  refine ⟨a ≪≫ i ≪≫ b, by rw [Iso.trans_hom, Iso.trans_hom]; infer_instance, fun M => ?_⟩
  obtain ⟨h₁, h₁'⟩ := ha ((pullbackColourMap hm (pointSlice.toBase Y y)).obj M)
  obtain ⟨h₂, h₂'⟩ := hi M
  obtain ⟨h₃, h₃'⟩ := hb ((pullbackColourMap hm (pointSlice.toBase Y y)).obj M)
  exact ⟨h₁.trans (h₂.trans h₃), by simp [h₁', h₂', h₃']⟩

end SatakeTheory.MainEquivalence
