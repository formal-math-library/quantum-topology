import Canon.Lemmas.MainEquivalence.CurveClasses.Degrees
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreesAlong
import Canon.Lemmas.MainEquivalence.DeepBundles.BorelDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.LineOrders
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothBundle
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree
import Canon.MainEquivalence.LocalSystemType

/-!
# Degrees of a bundle with a reduction to a Borel subgroup

The degrees of a reduction of a bundle on a curve to a Borel subgroup, those of its lines for the
torus, are degrees of the bundle.

## Main results

* `MainEquivalence.exists_familyAlong_of_torsorMapAlong`: a reduction on two charts of the curve.
* `MainEquivalence.HasBorelDegree.isDegree`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  HopfAlgebra.BorelTorus LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement Opposite
  SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **A reduction of a bundle on two charts** of the curve, up to an isomorphism of the bundle. -/
theorem exists_familyAlong_of_torsorMapAlong {L : Type u} [CommRing L] [HopfAlgebra k L]
    [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L] (C : TwoChartCover X.hom)
    {r : L →ₐc[k] H} {E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    {T : SchemeTorsor (hopfGroup k L) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (w : TorsorMapAlong r E T) :
    ∃ (T' : SchemeTorsor (hopfGroup k L) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (_ : MapOver (𝟙 _) T' T), Nonempty (FamilyAlong (R := k) r
        (restriction C (⟨.of k k, T'⟩ : BunPoint X (hopfGroup k L))).family
          (restriction C (⟨.of k k, E⟩ : BunPoint X (hopfGroup k H))).family) := by
  have : IsAffineHom (hopfGroup k L).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := SatakeTheory.Tori.flat_hopfGroup k L
  have := SatakeTheory.Tori.locallyOfFinitePresentation_hopfGroup k L
  exact ⟨inducedAlong (groupMap r) E, mapAlong ⟨toInducedAlong _ _, toInducedAlong_proj _ _,
    act_toInducedAlong _ _⟩ w (.idMap E rfl),
      nonempty_familyAlong_inducedFunctor (b := ⟨.of k k, E⟩) _ _⟩

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}

/-- **A bundle with a Borel reduction of degrees `d`** has the degree `d`. -/
theorem HasBorelDegree.isDegree (hH : IsReductive k H) (hD : IsCellDatumOf P D b)
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} {d : Λ →+ ℤ}
    (h : HasBorelDegree P ⟨.of k k, T⟩ d) : IsDegree b T d := by
  classical
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  obtain ⟨B, F, j, t, hj, ht, hF⟩ := h
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  have ht' := (inducesTorusTorsor_iff hinj hρ).1 ht
  have : Algebra.FiniteType k (AddMonoidAlgebra k Λ) :=
    .of_surjective (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) P.torus_surjective
  have := Algebra.FinitePresentation.of_finiteType.1 this
  have : Algebra.FiniteType k (H ⧸ P.borel) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have := Algebra.FinitePresentation.of_finiteType.1 this
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨T', m, ⟨u⟩⟩ := exists_familyAlong_of_torsorMapAlong C
    (r := Bialgebra.Quotient.mkBialgHom (R := k) P.borel) (E := B) (T := T)
      ⟨j, hj.comp_proj.trans (Category.comp_id _), hj.equivariant⟩
  obtain ⟨F', n, ⟨v⟩⟩ := exists_familyAlong_of_torsorMapAlong C (r := ρ) (E := B) (T := F)
    ⟨t, ht'.1.trans (Category.comp_id _), ht'.2⟩
  obtain ⟨w, β, p, hβ, hw⟩ := CellDatum.hasDegrees_of_borel (D := D) (b := b)
    (isFunctionField_ofOverlap C) hH hH hD.torus_eq hD.positiveRoots_eq (φ := .id k H)
    (fun _ => rfl) (fun _ h => h) hρ u v (d := d) fun s t ht hs χ =>
      finsum_ord_eq_of_hasFibreDegree (V := ⟨.of k k, F'⟩) (f := AlgHom.id k k)
        (isFunctionField_ofOverlap C) (.id _) (hasFibreDegree_of_mapOver (s := 𝟙 _)
          (by rwa [MonoidalCategory.whiskerLeft_id]) (hF χ)) ht hs
  exact IsDegree.of_mapOver ((isDegree_iff (restriction C ⟨_, T'⟩)).2
    ⟨w, β, hβ, fun x => (hw x).1 ▸ (hw x).2⟩) m

end MainEquivalence

end
