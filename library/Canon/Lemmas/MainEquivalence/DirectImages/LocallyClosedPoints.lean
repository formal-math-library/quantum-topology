import Canon.Lemmas.MainEquivalence.DirectImages.SupportCharts

/-!
# Points of locally closed subsets

A point of a locally closed subset of a scheme of finite type, with values in a field, comes from a
reduced algebra of finite type.

## Main result

* `SatakeTheory.MainEquivalence.exists_locallyClosedPoint`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open LanglandsStatement (testScheme testHom)
open LanglandsTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {T : Over (Spec (CommRingCat.of k))} {S O : Set T.left}
  {K : CommAlgCat.{u} k} {v : testScheme K ⟶ T}

/-- Algebras of open parts of schemes of finite type. -/
theorem finiteType_of_isOpenImmersion [LocallyOfFiniteType T.hom] {P : CommAlgCat.{u} k}
    (j : testScheme P ⟶ T) [IsOpenImmersion j.left] : Algebra.FiniteType k P := by
  have h : LocallyOfFiniteType (testScheme P).hom := by
    rw [← Over.w j]
    infer_instance
  exact RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h)

/-- **Points of locally closed subsets** over fields come from reduced algebras of finite type. -/
theorem exists_locallyClosedPoint [LocallyOfFiniteType T.hom] (hS : IsClosed S) (hO : IsOpen O)
    (hK : IsField K) (hv : Set.range v.left ⊆ S ∩ O) :
    ∃ (B : CommAlgCat.{u} k) (a : testScheme B ⟶ T) (t : B ⟶ K), testHom t ≫ a = v ∧
      _root_.IsReduced B ∧ Algebra.FiniteType k B ∧ Set.range a.left ⊆ S ∩ O := by
  let := hK.toField
  let p : (testScheme K).left := (default : PrimeSpectrum K)
  obtain ⟨U, hU, hp, hUO⟩ := exists_isAffineOpen_mem_and_subset (X := T.left) (U := ⟨O, hO⟩)
    (hv ⟨p, rfl⟩).2
  obtain ⟨P, j, hj, hr⟩ := Scheme.exists_algSpec_range_eq (S := T) hU
  have : AlgebraicGeometry.IsReduced (testScheme K).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of K)))
  obtain ⟨v', rfl⟩ := exists_lift_over_of_range_subset j v (by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) q p]
    exact hr.ge hp)
  have : IsAffine (testScheme P).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of P)))
  have : IsDomain K := hK.isDomain
  have : IsClosedImmersion (𝟙 (testScheme P) : testScheme P ⟶ testScheme P).left := by
    rw [Over.id_left]
    infer_instance
  obtain ⟨P', B, q, j', m, t, hj', hq, hqj, ht, -, hB, hm⟩ := exists_reducedChart
    (i := 𝟙 (testScheme P)) (hS.preimage j.left.continuous) (v := v') (by
      rintro _ ⟨q, rfl⟩
      exact (hv ⟨q, rfl⟩).1)
  have : IsOpenImmersion (j' ≫ j).left := by
    rw [Over.comp_left]
    infer_instance
  have := finiteType_of_isOpenImmersion (j' ≫ j)
  refine ⟨B, m ≫ j, t, by rw [reassoc_of% ht], hB, .of_surjective q.hom hq, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact ⟨hm ⟨b, rfl⟩, hUO (hr.le ⟨m.left b, rfl⟩)⟩

end SatakeTheory.MainEquivalence

end
