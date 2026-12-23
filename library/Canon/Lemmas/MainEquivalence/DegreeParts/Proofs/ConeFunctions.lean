import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ConeDegrees
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.EvaluatedDegrees

/-!
# The functions of a cone on local systems have degrees

Over the classifying stack of `G × 𝔾ₘ`, let `Z` be the cone of highest weight vectors of `G`.  The
functions on the `Z`-local systems on a curve, over the local systems of `G × 𝔾ₘ`, have degrees, the
weights of `𝔾ₘ`: they receive jointly universal invariant arrows from the functions of degree `m`
near tuples of `m` points.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.exists_functionDegrees_localSystems`: the functions by degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite SSet DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence HopfAlgebra SatakeTheory.Parabolic
  AlgebraicGeometry ClassicalLanglands
open scoped TensorProduct

namespace MainEquivalence

section Functions

variable {k : Type u} [Field k] [CharZero k] {Y W : Prestack k} {g : Y ⟶ W}

/-- Affine maps have direct images of the functions. -/
theorem exists_functions_of_isAffineMorphism (hg : IsAffineMorphism (Hom.points g)) :
    ∃ (b : qcohHo.obj (op W)) (β : (sheafPullback g).obj b ⟶ Tori.unitSheaf Y),
      ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback g).map x ≫ β := by
  have := isLeftAdjoint_of_hasPerfectFibres (hasPerfectFibres_of_isAffineMorphism hg)
  let a := Adjunction.ofIsLeftAdjoint (sheafPullback g)
  exact ⟨_, a.counit.app _, fun N => (congrArg Function.Bijective
    (funext fun x => a.homEquiv_counit ..)).mp (a.homEquiv N (Tori.unitSheaf Y)).symm.bijective⟩

/-- The direct image of the functions is unique up to isomorphism. -/
theorem toSkeleton_functions_eq {b : qcohHo.obj (op W)}
    {β : (sheafPullback g).obj b ⟶ Tori.unitSheaf Y}
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback g).map x ≫ β)
    {M : sheafColours W} {α : (colourPullback g).obj M ⟶ 𝟙_ _} (hα : IsDirectImage g α) :
    toSkeleton ((toSheafColours _).obj b) = toSkeleton M := by
  obtain ⟨s⟩ : Nonempty ((toSheafColours Y).obj (Tori.unitSheaf _) ≅ 𝟙_ _) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (sheafClass_structureSheaf _)
  obtain ⟨j, -⟩ := (((isDirectImage_toSheafColours_iff g β).2 hβ).comp_iso s).exists_iso hα
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨j⟩

end Functions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {BG BL Z : Prestack k}
  {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {η : classifyingPoints k H ⟶ BG.obj} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {d : H} {g : GroupLike k (ParabolicFunctions T.torus l)}
  {μ : Λ} {c : (SheafClasses BL)ˣ} {ζ' : (ClassicalPrestack.quotient (affineAction
    (invariantCoaction (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ prod BG BL} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

variable (hH : IsReductive k H) (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k _ ηL)
  (hl : T.IsDominant l) (hl₀ : ∃ α ∈ T.roots, l α ≠ 0) (hd : IsCellFunction T.torus l d g)
  (hμ : T.torus d = AddMonoidAlgebra.single μ 1)
  (hlμ : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
  (hc : IsRepresentationClass ηL (degreeZero (characterComodule
    (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
      (c : SheafClasses BL))

include hH hη hηL hl hl₀ hd hμ hlμ hf hc

/-- **The functions of the cone on local systems** by degrees, with their arrows to the functions.
-/
theorem exists_functionDegrees_localSystems {A : qcohHo.obj (op (localSystems X (prod BG BL)))}
    {α : (sheafPullback (localSystemsMap X f)).obj A ⟶ Tori.unitSheaf (localSystems X Z)}
    (hα : ∀ N, Function.Bijective fun x : N ⟶ A =>
      (sheafPullback (localSystemsMap X f)).map x ≫ α) :
    ∃ (b : qcohHo.obj (op (ranSpread X (prod BG BL))))
      (β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X Z))
      (D : FunctionDegrees c β) (t : ∀ i, (D.atTuples i).obj ⟶
        (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin i))))).obj A),
      (∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback (ranSpreadMap X f)).map x ≫ β) ∧
        IsUniversalInvariant (fun i => (D.atTuples i).onArrows) t ∧
          ∀ m, (sheafPullback (prod.map (localSystemsMap X f) (𝟙 _))).map (t (m + 1)) ≫
            pullFunctions (prod.map_fst _ _).symm α =
              pullFunctions (restrictToTuple_spreadMap X f _) (D.function m) := by
  obtain ⟨hΓ, hΓ'⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have := hH.1
  have := hΓ.1
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  have hη₂ := isClassifyingStack_productClassifyingMap hη hηL
  have ha := hf.isAffineMorphism hη₂
  have hf' := hf.leftFibrations_points
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have hP := isPerfectArtinStack_of_isClassifyingStack hηL
  have hw := hasWeights_of_isRepresentationClass hηL hc
  obtain ⟨b, β, hβ⟩ :=
    exists_functions_of_isAffineMorphism (isAffineMorphism_ranSpreadMap X hf' ha)
  obtain ⟨D⟩ := nonempty_functionDegrees hf.isUniversalMapTo.2.1 hηL.2.1 hP hf' ha hw hβ hη₂ hΓ
    (isPerfectArtinStack_localSystems hΓ hη₂) hη hH (isPerfectArtinStack_localSystems hH hη)
    (bijective_cone_constants hH hη hηL hl hf)
  obtain ⟨t, ht, -, ht'⟩ := D.exists_functions_localSystems hf.isUniversalMapTo.2.1 hηL.2.1 hP hf'
    ha hw hβ hη.2.1 (fun _ hn => subsingleton_cone_functions hH hη hηL hl hl₀ hd hμ hlμ hf hc hn) hα
  exact ⟨b, β, D, t, hβ, ht, ht'⟩

/-- **The functions of the cone on local systems** by degrees. -/
theorem exists_functionDegrees_cone {M : sheafColours (localSystems X (prod BG BL))}
    {α : (colourPullback (localSystemsMap X f)).obj M ⟶ 𝟙_ _}
    (hα : IsDirectImage (localSystemsMap X f) α) :
    ∃ (b : qcohHo.obj (op (ranSpread X (prod BG BL))))
      (β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X Z))
      (D : FunctionDegrees c β) (A : qcohHo.obj (op (localSystems X (prod BG BL))))
      (t : ∀ i, (D.atTuples i).obj ⟶
        (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin i))))).obj A),
      (∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback (ranSpreadMap X f)).map x ≫ β) ∧
        toSkeleton ((toSheafColours _).obj A) = toSkeleton M ∧
          IsUniversalInvariant (fun i => (D.atTuples i).onArrows) t := by
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  obtain ⟨A, α₀, hα₀⟩ := exists_functions_of_isAffineMorphism (isAffineMorphism_localSystemsMap
    (X := X) hf.leftFibrations_points
      (hf.isAffineMorphism (isClassifyingStack_productClassifyingMap hη hηL)))
  obtain ⟨b, β, D, t, hβ, ht, -⟩ :=
    exists_functionDegrees_localSystems hH hη hηL hl hl₀ hd hμ hlμ hf hc hα₀
  exact ⟨b, β, D, A, t, hβ, toSkeleton_functions_eq hα₀ hα, ht⟩

end MainEquivalence

end
