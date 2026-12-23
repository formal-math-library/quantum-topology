import Canon.Lemmas.Supplements.WebsterWilliamson.GeneratedComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.NormalisedSystems

/-!
# Generated complexes and normalised complexes

The triangulated category that the constructible `ℓ`-adic sheaves without torsion generate consists
of the normalised bounded complexes of flat modules over the rings `ℤ / ℓ ^ m` whose cohomology
sheaves are constructible.

## Main result

* `Supplements.ModuleSystem.triangEnvelope_iff`
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace Supplements.ModuleSystem

open Supplements.WebsterWilliamson

section Abelian

variable {A : Type*} [Category* A] [Abelian A]

instance : IsClosedUnderExact (IsZero : ObjectProperty A) where
  prop_of_exact _ h _ _ h₂ h₄ _ := h.isZero_of_both_zeros (h₂.eq_of_src _ _) (h₄.eq_of_tgt _ _)

variable [HasDerivedCategory A]

instance : (TStructure.t.minus.inverseImage (Plus.ι (C := A))).IsStableUnderRetracts where
  of_retract r := fun ⟨n, hn⟩ ↦ ⟨n, (isLE_iff _ n).2 fun i hi ↦
    ObjectProperty.prop_of_retract IsZero ((r.map Plus.ι).map (homologyFunctor A i))
      ((isLE_iff _ n).1 hn i hi)⟩

theorem isLE_Q_obj (P : CochainComplex.Plus A) {n : ℤ} (hn : P.obj.IsStrictlyLE n) :
    (Plus.Q.obj P).IsLE n :=
  ((Plus.Q.obj P).isLE_ι_obj_iff n).1 (inferInstanceAs ((Q.obj P.obj).IsLE n))

end Abelian

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The complexes that the constructible `ℓ`-adic sheaves without torsion generate have no maps to
the complexes whose cohomology is zero in the sense of Artin and Rees. -/
theorem leftOrthogonal_of_triangEnvelope {K : Plus (Adic.ModuleSystem S F E)}
    (hK : ((torsionFreeSheaf S F E).map (Plus.singleFunctor _ 0)).triangEnvelope K) :
    (nullComplex S F E).leftOrthogonal K := by
  have : (nullComplex S F E).leftOrthogonal.IsStableUnderRetracts := ⟨fun r h N f hN ↦ by
    rw [← Category.id_comp f, ← r.retract, Category.assoc, h (r.r ≫ f) hN, comp_zero]⟩
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_ K hK
  rintro K ⟨V, hV, ⟨e⟩⟩
  exact (nullComplex S F E).leftOrthogonal.prop_of_iso e (leftOrthogonal_of_torsionFreeSheaf hV)

/-- The complexes that the constructible `ℓ`-adic sheaves without torsion generate are bounded. -/
theorem exists_isLE_of_triangEnvelope {K : Plus (Adic.ModuleSystem S F E)}
    (hK : ((torsionFreeSheaf S F E).map (Plus.singleFunctor _ 0)).triangEnvelope K) :
    ∃ b, K.IsLE b := by
  have h : ((torsionFreeSheaf S F E).map (Plus.singleFunctor _ 0)).triangEnvelope ≤
      TStructure.t.minus.inverseImage Plus.ι :=
    (ObjectProperty.triangEnvelope_le_iff _).2 (by
      rintro _ ⟨V, -, ⟨e⟩⟩
      exact ObjectProperty.prop_of_iso _ e
        ⟨0, inferInstanceAs (((singleFunctor _ 0).obj V).IsLE 0)⟩)
  obtain ⟨b, hb⟩ := h _ hK
  exact ⟨b, ⟨hb.le⟩⟩

variable [FiniteDimensional ℚ_[ℓ] E] [S.IsAlgebraic]

/-- The constructible `ℓ`-adic sheaves without torsion generate the normalised bounded complexes of
flat modules with constructible cohomology sheaves. -/
theorem triangEnvelope_iff {K : Plus (Adic.ModuleSystem S F E)} :
    ((torsionFreeSheaf S F E).map (Plus.singleFunctor _ 0)).triangEnvelope K ↔
      cohomologyProperty (constructibleModule S F E) K ∧
        ∃ P : CochainComplex.Plus (Adic.ModuleSystem S F E), (∃ n, P.obj.IsStrictlyLE n) ∧
          (∀ i, flatModule S F E (P.obj.X i)) ∧ IsNormalised P.obj ∧ Nonempty (Plus.Q.obj P ≅ K) := by
  refine ⟨fun hK ↦ ?_, fun ⟨hc, P, ⟨n, hn⟩, hP, hP', ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := exists_isLE_of_triangEnvelope hK
    exact ⟨prop_homologyFunctor_obj (P := constructibleModule S F E) (Q := torsionFreeSheaf S F E)
      (fun V hV ↦ (isConstructible_iff.1 hV.1).1) hK,
        exists_isNormalised (leftOrthogonal_of_triangEnvelope hK) hb⟩
  · exact ObjectProperty.prop_of_iso _ e (triangEnvelope_of_leftOrthogonal
      (leftOrthogonal_of_isNormalised hn hP hP') (ObjectProperty.prop_of_iso _ e.symm hc)
        (isLE_Q_obj P hn))

end Supplements.ModuleSystem
