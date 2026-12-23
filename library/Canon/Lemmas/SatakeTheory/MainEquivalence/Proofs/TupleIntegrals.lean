import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exactness.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers

/-!
# Sheaves on local systems as integrals over tuples of points

Consider the local systems on a curve for a connected reductive group.  A colour is a sheaf on the
bundles near tuples of points of the curve.  It restricts to the local systems with a tuple of
points, and from there it may be integrated over the tuples.  The integrals of the products of
compact crystals with dualisable sheaves generate the sheaves on the local systems.  So every
compact sheaf is built from them by shifts, cones and direct summands.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_restrictToTuple`: sheaves are detected on tuples of points.
* `SatakeTheory.MainEquivalence.prop_of_tupleIntegrals`: compact sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums prop_of_factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {B : Prestack k} {η : classifyingPoints k H ⟶ B.obj}
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)

include hH hη

/-- **Sheaves on local systems are detected on tuples of points**: a sheaf is zero if there are only
zero maps from restrictions of colours to its pullbacks. -/
theorem isZero_of_restrictToTuple {M : StableHomotopy (isStableCategory_qcoh (localSystems X B))}
    (hM : ∀ (m : ℕ) N, Subsingleton ((hoPull (restrictToTuple X B (Labels.{u} m))).obj N ⟶
      (hoPull (forgetTuple X B (Labels.{u} m))).obj M)) : IsZero M := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have hL := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨j, hje, hj'⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X B)
  have hj := hj'
  rw [← fromSheaves_eq] at hj
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (localSystems X B))
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint X
  obtain ⟨Y, hff, hV⟩ := exists_structureSheafOrbit x₀ hη hL hO hj
  have hr := isCoCartesianFibration_representationFamily X B
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X B
  have := hr.1
  have : InnerFibration (plainProj (spectralFamily.proj X B)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  have : InnerFibration (pullback.snd (representationFamily.proj X B)
      (nerveMap LabelledOperator.colours.{u + 1})) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero
    (C := StableHomotopy (isStableCategory_qcoh (localSystems X B)))
  let g : M ⟶ Z := 0
  obtain ⟨M, rfl⟩ : ∃ M', hoObj M' = M := ⟨M.as.as, rfl⟩
  obtain ⟨Z, rfl⟩ : ∃ Z', hoObj Z' = Z := ⟨Z.as.as, rfl⟩
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq g
  suffices h : IsInvertibleEdge f from
    have := (isInvertibleEdge_iff_isIso_class f).1 h
    hZ.of_iso (@asIso (StableHomotopy (isStableCategory_qcoh (localSystems X B))) _ _ _ _ this)
  refine hje.isInvertibleEdge_of_map f (Y.isInvertibleEdge_of_parts hr (hff _)
    Tori.newLabels_surjective (ι := fun _ => Unit) (fun _ _ => 𝟙 _) (fun _ _ _ f hf => hf ())
      (f.map j) fun m _ => ?_)
  obtain ⟨V, hV₁, hV'⟩ := exists_newColours_of_spreadSheaves X B (Fin.elim0 : Fin 0 → Fin (m + 1))
  obtain ⟨R, ⟨a⟩, hR⟩ := Y.exists_adjoint_fibreValue (Tori.newLabels m) hV₁
  obtain ⟨D, hD, hD', hD₀⟩ := exists_relabelled_moduleSheaves (isEquivalence_fromTupleSheaves X B)
    hB (Tori.carries_fromTupleSheaves X B) Y.toColourEmbedding hj' ⟨m, Fin.elim0⟩
  have := hD.2.1
  have := hV₁.2.1
  obtain ⟨a'⟩ := nonempty_adjunction_of_isEquivalence hD (hV _ hV' hD') a
  -- the sections of colours of both ends are zero
  let E : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X B (Labels.{u} m))) ⥤
    StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} m))) :=
      StableHomotopy.map _ _ (D ≫ R)
  let b : hoPull (restrictToTuple X B (Labels.{u} m)) ⊣ E := a'
  have hE {W} (hW : ∀ N, Subsingleton ((hoPull (restrictToTuple X B (Labels.{u} m))).obj N ⟶ W)) :
      IsZero (E.obj W) := by
    have := hW (E.obj W)
    exact (IsZero.iff_id_eq_zero _).2 ((b.homEquiv _ _).symm.injective (Subsingleton.elim _ _))
  have h₁ := hD₀.comp_right (R ≫ V)
  have h₂ := hR.comp_left j
  simp only [Category.assoc] at h₁ h₂
  refine (isInvertibleEdge_map_iff_of_areNaturallyEquivalent (h₁.symm.trans h₂) f).1 ?_
  have h₃ := hE (hM m)
  have h₄ := hE fun N => ⟨fun x y =>
    ((hoPull (forgetTuple X B (Labels.{u} m))).map_isZero hZ).eq_of_tgt x y⟩
  have h₅ (x : E.obj ((hoPull _).obj (hoObj M)) ⟶ E.obj ((hoPull _).obj (hoObj Z))) : IsIso x :=
    h₃.eq_of_src (h₃.iso h₄).hom x ▸ (h₃.iso h₄).isIso_hom
  have h₆ : IsInvertibleEdge
      (f.map (underlyingPullback (forgetTuple X B (Labels.{u} m)) ≫ D ≫ R)) :=
    (isInvertibleEdge_iff_isIso_class _).2 (h₅ _)
  exact IsInvertibleEdge.map h₆ V

/-- **Products of compact crystals with dualisable sheaves generate** the sheaves on the spread
prestack. -/
theorem exists_crystalGenerators (J : Type u) [Fintype J] [Nonempty J] :
    ∃ (I : Type u) (O : I → (QCoh (spreadPrestack X B J) : SSet.{u + 1}) _⦋0⦌),
      (∀ i, sheafClass (O i) ∈ crystalClasses X B J) ∧
        ∀ M : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J)),
          (∀ i, Subsingleton (hoObj (O i) ⟶ M)) → IsZero M := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have : Algebra.Smooth k H := hH.1
  have hL := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X J
  obtain ⟨I, G, -, hdet, hG⟩ := exists_generators_spread (hm := hm) hη hH hL hq
  choose O hO using fun i => exists_hoToColours_eq (G i)
  refine ⟨I, O, fun i => ?_, fun M hM => ?_⟩
  · obtain ⟨-, P, P', N, θ, V, ⟨_⟩, hθ, hV, h⟩ := hG i
    obtain ⟨N, rfl⟩ := exists_hoToColours_eq N
    exact ⟨N, _, isCardinalCompact_inducedSheaf hq P P' hθ, fun j => ⟨V j, (hV j).choose,
      (hV j).choose_spec, rfl⟩, (congrArg toSkeleton (hO i)).trans (h.trans
        (congrArg (· * _) (toSkeleton_colourPullback _ _)))⟩
  · refine (hdet ((toColours hm _).obj M) fun i f => ?_).of_full_of_faithful_of_isZero _ M
    have h : Subsingleton ((toColours hm _).obj (hoObj (O i)) ⟶ (toColours hm _).obj M) :=
      @Function.Surjective.subsingleton _ _ _ (hM i) (toColours hm _).map_surjective
    rw [hO i] at h
    exact Subsingleton.elim _ _

/-- **Sections of colours**: pullback along the restriction to tuples has a right adjoint that
preserves coproducts. -/
theorem exists_cocontinuous_sections (J : Type u) [Finite J] [Nonempty J] :
    ∃ R : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X B J)) ⥤
        StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J)),
      Nonempty (hoPull (restrictToTuple X B J) ⊣ R) ∧
        ∀ I : Type u, PreservesColimitsOfShape (Discrete I) R := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have := quasicategory_dgAlgebra k
  have hL := isPerfectArtinStack_localSystems (X := X) hH hη
  have hs (Z : Prestack k) := isStableCategory_qcoh Z
  obtain ⟨R, ⟨b⟩, hR⟩ := exists_cocontinuous_pushforward_of_perfect_fibres
    (restrictToTuple X B J) (hasPerfectFibres_restrictToTuple X hη hL J)
      (hs _).quasicategory (hs _).quasicategory
  exact ⟨StableHomotopy.map _ _ R.hom, ⟨b.homotopyCategoryAdjunction⟩, fun I =>
    FurtherTheory.StableHomotopy.preservesCoproducts.{u} (hC := hs _) (hD := hs _)
      (isCocomplete_qcoh _) hR I⟩

/-- **Compact sheaves on local systems** are built from integrals over the tuples of points of
restrictions of colours. -/
theorem prop_of_tupleIntegrals
    (Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X B))))
    [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    (hQ : ∀ (m : ℕ) (P : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X B
        (Labels.{u} m))) ⥤ StableHomotopy (isStableCategory_qcoh (localSystems X B))),
      (P ⊣ hoPull (forgetTuple X B (Labels.{u} m))) → ∀ O,
        sheafClass O ∈ crystalClasses X B (Labels.{u} m) →
          Q (P.obj ((hoPull (restrictToTuple X B (Labels.{u} m))).obj (hoObj O))))
    {K : StableHomotopy (isStableCategory_qcoh (localSystems X B))}
    (hK : factorsFiniteSums.{u} _ K) : Q K := by
  have : Algebra.Smooth k H := hH.1
  have hL := isPerfectArtinStack_localSystems (X := X) hH hη
  have := quasicategory_qcoh (localSystems X B)
  have hs (Z : Prestack k) := isStableCategory_qcoh Z
  have (Z : Prestack k) := FurtherTheory.StableHomotopy.hasCoproducts.{u} (hC := hs Z)
    (isCocomplete_qcoh _)
  choose I O hO hdet using fun m : ℕ => exists_crystalGenerators (X := X) hH hη (Labels.{u} m)
  choose P hP using fun m : ℕ =>
    (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := localSystems X B) X
      (Labels.{u} m)).exists_adjunction_underlyingPullback (hs _).quasicategory (hs _).quasicategory
  let P' (m : ℕ) : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X B
      (Labels.{u} m))) ⥤ StableHomotopy (isStableCategory_qcoh (localSystems X B)) :=
    StableHomotopy.map _ _ (P m).hom
  let a (m : ℕ) : P' m ⊣ hoPull (forgetTuple X B (Labels.{u} m)) :=
    (hP m).some.homotopyCategoryAdjunction
  choose R hR hR' using fun m : ℕ => exists_cocontinuous_sections (X := X) hH hη (Labels.{u} m)
  let b (m : ℕ) := (hR m).some
  have (m : ℕ) : (R m).Additive := (b m).right_adjoint_additive
  have (m : ℕ) (I : Type u) := FurtherTheory.StableHomotopy.preservesCoproducts.{u} (hC := hs _)
    (hD := hs _) (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field (forgetTuple X B (Labels.{u} m))) I
  have : LocallySmall.{u} (StableHomotopy (hs (localSystems X B))) :=
    locallySmall_hoFunctor hL.2.1.isPresentable.2.1
  refine prop_of_factorsFiniteSums (fun i : Σ m : ULift.{u} ℕ, I m.down =>
      (P' i.1.down).obj ((hoPull (restrictToTuple X B (Labels.{u} i.1.down))).obj
        (hoObj (O i.1.down i.2))))
    Q (fun i => Triangulated.factorsFiniteSums_obj (a _) (Triangulated.factorsFiniteSums_obj (b _)
      (factorsFiniteSums_of_mem_crystalClasses hη hH hL (hO _ _))))
    (fun i => hQ _ _ (a _) _ (hO _ _)) (fun M hM => ?_) hK
  refine isZero_of_restrictToTuple hH hη fun m N => ?_
  have h : IsZero ((R m).obj ((hoPull (forgetTuple X B (Labels.{u} m))).obj M)) := by
    refine hdet m _ fun i => ?_
    have h₀ : Subsingleton ((P' m).obj ((hoPull (restrictToTuple X B (Labels.{u} m))).obj
        (hoObj (O m i))) ⟶ M) := by
      let e := (shiftFunctorZero (StableHomotopy (hs (localSystems X B))) ℤ).app
        ((P' m).obj ((hoPull (restrictToTuple X B (Labels.{u} m))).obj (hoObj (O m i))))
      exact ⟨fun f g => (cancel_epi e.hom).1
        ((hM ⟨⟨m⟩, i⟩ 0 (e.hom ≫ f)).trans (hM ⟨⟨m⟩, i⟩ 0 (e.hom ≫ g)).symm)⟩
    exact (((a m).homEquiv _ _).trans ((b m).homEquiv _ _)).symm.subsingleton
  exact ⟨fun f g => ((b m).homEquiv _ _).injective (h.eq_of_tgt _ _)⟩

end SatakeTheory.MainEquivalence
