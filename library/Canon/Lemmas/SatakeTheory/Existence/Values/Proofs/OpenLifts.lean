import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.Lemmas.SatakeTheory.Values.QuasiFiniteLifts

/-!
# Points over domains lie in open parts generically

A point of a prestack in groupoids over a domain that does not lie in a cut-out locus lies in the
open complement over a localisation.  So after an extension of the domain it comes from this part.

## Main results

* `SatakeTheory.exists_hom_isUnit`: localisations of points.
* `SatakeTheory.exists_lift_restrictPoints`: lifts to the complement of a cut-out locus.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open LanglandsTheory.Kashiwara (CutOut)

namespace SatakeTheory

variable {k : Type u} [Field k] {P : ClassicalPrestack k} {a : P.obj} (hdom : IsDomain (P.p.obj a))

include hdom

/-- **Points over a domain have localisations** at the elements that are not zero. -/
theorem exists_hom_isUnit {f : P.p.obj a} (hf : f ≠ 0) :
    ∃ (b : P.obj) (m : a ⟶ b), IsUnit ((P.p.map m).hom f) ∧ IsDomain (P.p.obj b) ∧
      (P.p.map m).hom.toRingHom.FiniteType ∧ Function.Injective (P.p.map m).hom := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hf
  obtain ⟨L, g, hu, hL, hfin, hinj⟩ : ∃ (L : CommAlgCat.{u} k) (g : P.p.obj a ⟶ L),
      IsUnit (g.hom f) ∧ IsDomain L ∧ g.hom.toRingHom.FiniteType ∧ Function.Injective g.hom :=
    ⟨CommAlgCat.of k (Localization.Away f), CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k (P.p.obj a) (Localization.Away f)),
      IsLocalization.Away.algebraMap_isUnit f, IsLocalization.isDomain_localization hle,
      (RingHom.finiteType_algebraMap (A := P.p.obj a) (B := Localization.Away f)).2
        (IsLocalization.finiteType_of_monoid_fg (.powers f) _), IsLocalization.injective _ hle⟩
  obtain ⟨b, m, hm⟩ := P.exists_lift a g
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ _ m hm
  obtain rfl : g = P.p.map m := @IsHomLift.eq_of_isHomLift _ _ _ _ P.p _ _ g m hm
  exact ⟨b, m, hu, hL, hfin, hinj⟩

/-- **Points over a domain off a cut-out locus** come from its complement after an extension. -/
theorem exists_lift_restrictPoints {S O : Set P.obj} (h : CutOut P S O)
    (hO : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ O → b ∈ O) (hft : Algebra.FiniteType k (P.p.obj a))
    (hfin : HasFiniteRationalFibres P a) (ha : a ∉ S) :
    ∃ (a' : (restrictPoints P (· ∈ O) hO).obj)
      (m : a ⟶ (restrictPointsι P (· ∈ O) hO).obj a'),
      IsDomain ((restrictPoints P (· ∈ O) hO).p.obj a') ∧
      Algebra.FiniteType k ((restrictPoints P (· ∈ O) hO).p.obj a') ∧
      HasFiniteRationalFibres (restrictPoints P (· ∈ O) hO) a' ∧
      ringKrullDim ((restrictPoints P (· ∈ O) hO).p.obj a') = ringKrullDim (P.p.obj a) ∧
      Function.Injective (P.p.map m).hom := by
  obtain ⟨t, ht⟩ := h a inferInstance
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ t, f ≠ 0 := by
    by_contra! h0
    exact ha ((ht a (𝟙 a) inferInstance).1.2 fun x hx => by rw [h0 x hx, map_zero])
  obtain ⟨b, m, hu, hb, hm, hinj⟩ := exists_hom_isUnit hdom hf0
  have hbO : b ∈ O := (ht b m inferInstance).2.2 (Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span ⟨f, hf, rfl⟩) hu)
  exact exists_quasiFinite_lift (restrictPointsι P (· ∈ O) hO) hdom hft hfin (b := ⟨b, hbO⟩) m hm
    (q := (⊥ : PrimeSpectrum (P.p.obj b))) ((RingHom.injective_iff_ker_eq_bot _).1 hinj)

end SatakeTheory
