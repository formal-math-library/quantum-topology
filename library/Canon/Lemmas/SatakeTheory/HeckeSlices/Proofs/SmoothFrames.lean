import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.SmoothLoops
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedSlice

/-!
# Bundles have frames on the disc at a moving point, smooth locally

The functions on the total space of a bundle on the disc are smooth over those on the disc.  Their
fibre at the point is a smooth covering of the parameters, over which there is a frame at the point;
it extends to the disc.  Over an algebraically closed field the covering has a section.

## Main results

* `SatakeTheory.HeckeSlices.exists_smooth_frame`, `SatakeTheory.HeckeSlices.exists_smooth_discFrame`
* `SatakeTheory.HeckeSlices.exists_frame`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands LanglandsStatement SatakeTheory.OneLabel

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : CommAlgCat.{u} k}

/-- **A bundle on a scheme has frames along a disc, smooth locally on the parameters.** -/
theorem exists_smooth_frame [Algebra.Smooth k H] {Y : Over (Spec (CommRingCat.of k))}
    (i : discOver k R ⟶ Y) (P : SchemeTorsor (hopfGroup k H) Y) :
    ∃ (W : CommAlgCat.{u} k) (ι : R ⟶ W), ι.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap ι.hom.toRingHom) ∧
        ∃ σ : discOver k W ⟶ P.tot, σ ≫ P.proj = discOverMap ι ≫ i := by
  obtain ⟨T, _, _, _, _, ρ, hρ, e, he⟩ := SchemeTorsor.exists_isModel (k := k) (H := H)
    (S := PowerSeries R) (P.pullback i)
  have := he.isTorsor.smooth
  have := he.isTorsor.faithfullyFlat
  obtain ⟨W, _, _, p, hW, hW', hp⟩ :=
    exists_smooth_point (T := T) (PowerSeries.constantCoeff : PowerSeries R →+* R)
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp p hp
  let : Algebra k W := ((algebraMap R W).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R W := .of_algebraMap_eq fun _ ↦ rfl
  let ι : R ⟶ CommAlgCat.of k W := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R W)
  let q' : T →ₐ[k] PowerSeries W := { q with
    commutes' := fun c ↦ by
      change q (algebraMap k T c) = _
      rw [IsScalarTower.algebraMap_apply k (PowerSeries R) T, hq]
      exact (PowerSeries.mapAlgHom ι.hom).commutes c }
  have key {A B C D E F : Over (Spec (.of k))} (a : A ⟶ B) (b : B ⟶ C) {c : C ⟶ D} {p : D ⟶ E}
      {q : C ⟶ F} {d : F ⟶ E} {f : A ⟶ F} (h : c ≫ p = q ≫ d) (hf : a ≫ b ≫ q = f) :
      (a ≫ b ≫ c) ≫ p = f ≫ d := by
    simp only [← hf, Category.assoc, h]
  exact ⟨CommAlgCat.of k W, ι, RingHom.smooth_algebraMap.2 hW',
    PrimeSpectrum.comap_surjective_of_faithfullyFlat, _, key (algHomEquivSpec q') e.inv
      (P.isPullback_pullbackFst _).w ((congrArg (algHomEquivSpec q' ≫ ·) he.inv_proj).trans
        ((algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext hq))))⟩

/-- **Over an algebraically closed field a bundle has a frame along every disc.** -/
theorem exists_frame [Algebra.Smooth k H] (hR : IsField R)
    (hR' : letI := hR.toField; IsAlgClosed R) {Y : Over (Spec (CommRingCat.of k))}
    (i : discOver k R ⟶ Y) (P : SchemeTorsor (hopfGroup k H) Y) :
    ∃ σ : discOver k R ⟶ P.tot, σ ≫ P.proj = i := by
  obtain ⟨W, ι, hι, hι', σ, hσ⟩ := exists_smooth_frame i P
  let _ := hR.toField
  obtain ⟨p, -⟩ := hι' (default : PrimeSpectrum R)
  have : Nontrivial W := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨p⟩
  let _ : Algebra R W := ι.hom.toRingHom.toAlgebra
  have : Algebra.FinitePresentation R W := hι.finitePresentation
  obtain ⟨e⟩ : Nonempty (W →ₐ[R] R) := by
    by_contra he
    exact not_isNilpotent_one (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := R) (S := W) R
      (c := 1) fun φ => (he ⟨φ⟩).elim)
  let e' : W ⟶ R := CommAlgCat.ofHom { (e : W →+* R) with
    commutes' := fun c => by
      change e (algebraMap k W c) = _
      rw [← ι.hom.commutes c]
      exact e.commutes _ }
  have he : ι ≫ e' = 𝟙 R := by
    ext c
    exact e.commutes c
  exact ⟨discOverMap e' ≫ σ, by
    rw [Category.assoc, hσ, ← Category.assoc, ← discOverMap_comp, he, discOverMap_id,
      Category.id_comp]⟩

/-- **Frames on the disc exist smooth locally.** -/
theorem exists_smooth_discFrame [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
    {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) {x : specOver R ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)) :
    ∃ (W : CommAlgCat.{u} k) (ι : R ⟶ W), ι.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap ι.hom.toRingHom) ∧
        ∃ σ : discOver k W ⟶ P.tot, σ ≫ P.proj = discOverMap ι ≫ seriesDisc hV hs hx :=
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  exists_smooth_frame (seriesDisc hV hs hx) P

end SatakeTheory.HeckeSlices

end
