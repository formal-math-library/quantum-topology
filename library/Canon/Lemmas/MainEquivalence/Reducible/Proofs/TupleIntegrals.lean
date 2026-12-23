import Canon.Lemmas.MainEquivalence.Action.GeneratorReduction
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ColourGenerators
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedModel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalParts

/-!
# Homology along tuples of points

The homology of sheaves along the tuples of points of a proper curve preserves colimits and commutes
with pullback.  So the colours of crystals on the tuples are built from those of compact crystals.

## Main results

* `SatakeTheory.MainEquivalence.exists_integral`: homology along tuples of points.
* `SatakeTheory.MainEquivalence.exists_colourFunctor`: colours as a functor of the crystal.
* `SatakeTheory.MainEquivalence.nonempty_integral_iso`: pullbacks.
* `SatakeTheory.MainEquivalence.IsWeightColour.prop_of_compact`: colours of one weight are built from
  compact ones.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.Tori

open LanglandsTheory.RanTuples (Labels)

open Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Localizing subcategories pull back along functors that preserve colimits. -/
theorem isLocalizing_inverseImage_map {Y Z : Prestack k}
    {Φ : (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})} (hΦ : SSet.PreservesSmallColimits.{u} Φ)
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh Z))) [𝒢.IsLocalizing.{u}] :
    (𝒢.inverseImage (StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_qcoh Z)
      Φ)).IsLocalizing.{u} := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh Z) hΦ
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh Y)
    (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh Y) (hD := isStableCategory_qcoh Z) (isCocomplete_qcoh _) hΦ
  exact 𝒢.isLocalizing_inverseImage _

/-- **Homology along tuples of points** preserves colimits. -/
theorem exists_integral (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (T : Prestack k)
    (κ : Type u) [Fintype κ] :
    ∃ Φ : (QCoh (prod T (tuplesDeRham X κ)) : SSet.{u + 1}) ⟶ (QCoh T : SSet.{u + 1}),
      SSet.PreservesSmallColimits.{u} Φ ∧ Nonempty
        (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) Φ ⊣
          inverseImage (prod.fst T (tuplesDeRham X κ))) := by
  obtain ⟨l, ⟨adj⟩⟩ := (isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := T) X
    κ).exists_adjunction_underlyingPullback (isStableCategory_qcoh _).quasicategory
      (isStableCategory_qcoh _).quasicategory
  exact ⟨l.hom, fun _ _ _ _ hc => adj.mapsToColimit hc, ⟨adj.homotopyCategoryAdjunction⟩⟩

/-- **Colours as a functor** of the crystal on the tuples: localizing subcategories pull back. -/
theorem exists_colourFunctor {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {T B : Prestack k} {κ : Type u} [Fintype κ] (σ : prod T (schemeDeRham X) ⟶ B)
    (v : κ → SheafClasses B) :
    ∃ F : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X κ)) ⥤
        StableHomotopy (isStableCategory_qcoh T), (∀ N, IsColour σ v N (F.obj N)) ∧
      ∀ (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒢.IsLocalizing.{u}],
        (𝒢.inverseImage F).IsLocalizing.{u} := by
  obtain ⟨Φ, hΦ, ⟨adj⟩⟩ := exists_integral X T κ
  obtain ⟨U, hU, eU⟩ := exists_tensorClass_eq_map (valuesClass σ v)
  let F := inverseImage (prod.snd T (tuplesDeRham X κ))
  let Θ := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) U
  let Φ' := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) Φ
  refine ⟨F ⋙ Θ ⋙ Φ', fun N => ?_, fun 𝒢 _ => ?_⟩
  · have e : valuesFunctor σ v = F ⋙ Θ := congrArg (F ⋙ ·) eU
    have h := adj.isUniversalArrowTo_unit (Θ.obj (F.obj N))
    exact ⟨_, (Functor.IsUniversalArrowTo.precomp_iff (eqToHom (congrArg (·.obj N) e)) _).2 h⟩
  · have := isLocalizing_inverseImage_map hΦ 𝒢
    have := isLocalizing_inverseImage_map hU (𝒢.inverseImage Φ')
    exact isLocalizing_inverseImage_map (preservesSmallColimits_underlyingPullback_field
      (prod.snd T (tuplesDeRham X κ))) ((𝒢.inverseImage Φ').inverseImage Θ)

/-- Homology along tuples of points commutes with pullback. -/
theorem nonempty_integral_iso {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {T T' : Prestack k} {κ : Type u} [Fintype κ] (q : T' ⟶ T)
    {A : qcohHo.obj (op (prod T (tuplesDeRham X κ)))} {E : qcohHo.obj (op T)}
    {τ : A ⟶ (sheafPullback (prod.fst T (tuplesDeRham X κ))).obj E}
    (hτ : (sheafPullback (prod.fst T (tuplesDeRham X κ))).IsUniversalArrowTo τ)
    {A' : qcohHo.obj (op (prod T' (tuplesDeRham X κ)))} {E' : qcohHo.obj (op T')}
    {τ' : A' ⟶ (sheafPullback (prod.fst T' (tuplesDeRham X κ))).obj E'}
    (hτ' : (sheafPullback (prod.fst T' (tuplesDeRham X κ))).IsUniversalArrowTo τ')
    (i : A' ≅ (sheafPullback (prod.map q (𝟙 (tuplesDeRham X κ)))).obj A) :
    Nonempty (E' ≅ (sheafPullback q).obj E) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact nonempty_iso_of_isUniversalArrowTo i hτ'
    (((isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := T) X κ).isLeftAdjointableAt_field
      (𝟙 T)).isKeptUniversal_of_isPullback (leftFibrations_points_prodFst T _)
        (isPullback_prodMap_fst q _) (Prestack.prod.map_fst q (𝟙 (tuplesDeRham X κ))) hτ)

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {B : Type u} [CommRing B]
  [HopfAlgebra k B] [ConnectedSpace (PrimeSpectrum B)] {BM : Prestack k}
  {ηM : classifyingPoints k B ⟶ BM.obj} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- A localizing subcategory with the compact colours of one weight contains all colours of this
weight. -/
theorem IsWeightColour.prop_of_compact (hB : HopfAlgebra.IsReductive k B)
    (hηM : IsClassifyingStack k B ηM) {d : ℤ}
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X BM))}
    (h : IsWeightColour X ηM ζ d E)
    (𝒬 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BM))))
    [𝒬.IsLocalizing.{u}]
    (h𝒬 : ∀ E, IsWeightColour X ηM ζ d E → factorsFiniteSums.{u} _ E → 𝒬 E) : 𝒬 E := by
  have : Algebra.Smooth k B := hB.1
  have hL := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hB hηM
  obtain ⟨m, V, w, v, N, hV, hd, ξ, hξ⟩ := h
  obtain ⟨J, C, hC, hC₀⟩ := exists_crystalGenerators X m
  obtain ⟨_, hp⟩ := exists_isPresentable_qcoh_tuplesDeRham X (Labels.{u} m)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh
    (tuplesDeRham X (Labels.{u} m)))) := locallySmall_hoFunctor hp.2.1
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m))) (isCocomplete_qcoh _)
  obtain ⟨F, hF, hF'⟩ := exists_colourFunctor (Tori.universalMap X BM) v
  have := hF' 𝒬
  have key := Triangulated.CompactLocalizing.prop_of_compact_generators
    (𝒬.inverseImage F) C
    (fun j n => Triangulated.CompactLocalizing.finitelySupported_of_factorsFiniteSums
      (ObjectProperty.le_shift _ n _ (hC j)))
    (fun j => h𝒬 _ ⟨m, V, w, v, C j, hV, hd, hF _⟩ ((hF (C j)).factorsFiniteSums X hηM hB hL
      (fun i => mem_dualisableClasses_of_isRepresentationClass hηM (hV i).2.2) (hC j)))
    (fun M hM => hC₀ M fun j => ⟨fun f g => (cancel_epi ((shiftFunctorZero _ ℤ).hom.app (C j))).1
      ((hM j 0 _).trans (hM j 0 _).symm)⟩) N
  obtain ⟨ξ', hξ'⟩ := hF N
  obtain ⟨i⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) hξ' hξ
  exact 𝒬.prop_of_iso i key

end SatakeTheory.MainEquivalence

end
