import Canon.Lemmas.GeometricCanonicalBasis.IdempotentComplete
import Canon.Lemmas.Supplements.WebsterWilliamson.OrthogonalDirectImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.NullSystems
import Canon.Lemmas.WebsterWilliamson.TorsionSheaves.AdicKernels
import Canon.Lemmas.WebsterWilliamson.TorsionSheaves.Localisation

/-!
# Constructible `ℓ`-adic sheaves with torsion as constructible complexes

Up to complexes whose cohomology is zero in the sense of Artin and Rees, every constructible
`ℓ`-adic sheaf is a constructible complex, with or without torsion. So the constructible complexes
are the triangulated subcategory that all constructible `ℓ`-adic sheaves generate in a localisation
where these complexes are inverted.

## Main results

* `WebsterWilliamson.Adic.exists_constructibleComplex_trW`
* `WebsterWilliamson.Adic.map_constructibleComplex`
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated WebsterWilliamson
open Supplements.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The kernel of an epimorphism from a constructible `ℓ`-adic sheaf to one without torsion is
constructible. -/
theorem isConstructible_of_shortExact {X Y Z : ModuleSystem S F E} {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact)
    (hY : Weil.IsConstructible ℓ Y.obj.obj.a) (hZ : torsionFreeSheaf S F E Z) :
    Weil.IsConstructible ℓ X.obj.obj.a := by
  have h' := h.map_of_exact (IsModule ℓ).ι
  have hY' := isConstructible_iff.1 hY
  have hZ' := isConstructible_iff.1 hZ.1
  have h₁ : constructibleMembers S F _ X.obj :=
    prop_of_mono (P := constructibleMembers S F _) h'.exact h'.mono_f hY'.1 hZ'.1
  have h₂ : IsAdicSystem ℓ X.obj.obj.a := isAdicSystem_of_shortExact
    (h'.map_of_exact (forgetSystem S F _)) hY'.2 hZ'.2 (flatModule_of_isTorsionFree hZ'.2 hZ.2)
  exact isConstructible_iff.2 ⟨h₁, h₂⟩

omit [FiniteDimensional ℚ_[ℓ] E] in
instance : HasProductsOfShape ℕ (ModuleSystem S F E) := by
  have : (IsModule ℓ : ObjectProperty (WeilSystem S F (IntegerRing E))).IsClosedUnderLimitsOfShape
    (Discrete ℕ) := isClosedUnderLimitsOfShape_of_smul (fun _ ↦ Iff.rfl) _
  infer_instance

variable [S.IsAlgebraic] [NeZero (ℓ : k)]

/-- A constructible `ℓ`-adic sheaf is an extension of a complex whose cohomology is zero in the
sense of Artin and Rees by a constructible complex. -/
theorem extensionProduct_of_isConstructible {V : ModuleSystem S F E}
    (hV : Weil.IsConstructible ℓ V.obj.obj.a) :
    (constructibleComplex S F E).extensionProduct (nullComplex S F E)
      ((Plus.singleFunctor _ 0).obj V) := by
  let H := (constructibleComplex S F E).extensionProduct (nullComplex S F E)
  have : H.IsTriangulated := ObjectProperty.isTriangulated_extensionProduct
    fun _ ↦ leftOrthogonal_of_constructibleComplex
  have h {V : ModuleSystem S F E} (hV : torsionFreeSheaf S F E V) :
      H ((Plus.singleFunctor _ 0).obj V) :=
    ObjectProperty.le_extensionProduct_left _ _
      (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hV))
  have h' {V : ModuleSystem S F E} (hV : nullModule S F E V) : H ((Plus.singleFunctor _ 0).obj V) :=
    ObjectProperty.le_extensionProduct_right _ _ (prop_homologyFunctor_obj le_rfl
      (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hV)))
  obtain ⟨N, T, X, _, _, _, hT, hX, hN⟩ := exists_torsion_subobject hV
  obtain ⟨W, V', I, V, _, _, _, _, _, _, h₁, h₂, hW, hV', hV⟩ :=
    exists_torsion_resolution (isConstructible_of_shortExact hT hV hX) hN
  obtain ⟨_, _, _, hT⟩ := exists_distinguished_of_shortExact hT
  obtain ⟨_, _, _, h₁⟩ := exists_distinguished_of_shortExact h₁
  obtain ⟨_, _, _, h₂⟩ := exists_distinguished_of_shortExact h₂
  exact H.ext_of_isTriangulatedClosed₂ _ hT (H.ext_of_isTriangulatedClosed₃ _ h₂
    (H.ext_of_isTriangulatedClosed₃ _ h₁ (h' hW) (h hV')) (h hV)) (h hX)

/-- A constructible `ℓ`-adic sheaf, with or without torsion, is the target of a map from a
constructible complex, whose cone has cohomology that is zero in the sense of Artin and Rees. -/
theorem exists_constructibleComplex_trW {V : ModuleSystem S F E}
    (hV : Weil.IsConstructible ℓ V.obj.obj.a) :
    ∃ (K : Plus (ModuleSystem S F E)) (f : K ⟶ (Plus.singleFunctor _ 0).obj V),
      constructibleComplex S F E K ∧ (nullComplex S F E).trW f := by
  obtain ⟨K, Z, f, g, d, hT, hK, hZ⟩ := extensionProduct_of_isConstructible hV
  exact ⟨K, f, hK, .mk _ hT hZ⟩

/-- In a localisation where the complexes whose cohomology is zero in the sense of Artin and Rees
are inverted, the constructible complexes are the triangulated subcategory that the constructible
`ℓ`-adic sheaves generate, with or without torsion. -/
theorem map_constructibleComplex {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (Q : Plus (ModuleSystem S F E) ⥤ D) [Q.CommShift ℤ] [Q.IsTriangulated]
    [Q.IsLocalization (nullComplex S F E).trW] :
    (constructibleComplex S F E).map Q = ((ObjectProperty.map (fun V : ModuleSystem S F E ↦
      Weil.IsConstructible ℓ V.obj.obj.a) (Plus.singleFunctor _ 0)).map Q).triangEnvelope := by
  have : (ObjectProperty.map (fun V : ModuleSystem S F E ↦
      Weil.IsConstructible ℓ V.obj.obj.a) (Plus.singleFunctor _ 0)).Nonempty := by
    obtain ⟨V, -, hV⟩ := (torsionFreeSheaf S F E).exists_prop_of_containsZero
    exact ObjectProperty.nonempty_of_prop (ObjectProperty.prop_map_obj _ _ hV.1)
  have : (constructibleComplex S F E).IsStableUnderRetracts :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsStableUnderRetracts
  refine ObjectProperty.map_eq_triangEnvelope (fun _ ↦ leftOrthogonal_of_constructibleComplex)
    (ObjectProperty.monotone_triangEnvelope ?_) ?_ Q
  · rintro K ⟨V, hV, ⟨e⟩⟩
    exact ⟨V, hV.1, ⟨e⟩⟩
  · rintro K ⟨V, hV, ⟨e⟩⟩
    exact ObjectProperty.prop_of_iso _ e (extensionProduct_of_isConstructible hV)

end WebsterWilliamson.Adic
