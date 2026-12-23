import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.DualPair
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.OrthonormalTwists
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantSections
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.RepresentationPoints
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.Unique.Values.ComoduleDuals

/-!
# Sheaves of irreducible representations are orthonormal

Finite-dimensional representations of an affine group give sheaves on its classifying stack, and the
sheaf of the dual of a representation is dual to its sheaf.  Let the group be connected reductive,
and let `V i` be irreducible representations without repetition.  By Schur's lemma the complex of
global sections of the sheaf of `V i ⊗ (V i)^*` is the ground field, and that of `V j ⊗ (V i)^*` is
zero for `i ≠ j`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Proposition 3.21.

## Main results

* `SatakeTheory.CoarseFunctor.exists_exactPairing_of_isRepresentationClass`: the sheaf of the dual.
* `SatakeTheory.CoarseFunctor.exists_orthonormal_duals`: Schur's lemma.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors DerivedGeometry.ComoduleTuple
  DerivedGeometry.ComoduleComplex LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The complex of matrix data in degree zero is the comodule of the matrix. -/
theorem ofMatrixData_eq_degreeZero {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {d : ℕ} {e : Fin d → ℤ} {c : Fin d → Fin d → H} {D : Matrix (Fin d) (Fin d) k}
    (h : IsMatrixData e c D) (he : ∀ i, e i = 0) :
    ofMatrixData h = degreeZero (FDComod.ofMatrix c h.comatrix) := by
  obtain rfl : e = fun _ => 0 := funext he
  obtain rfl : D = 0 := by
    ext i j
    by_contra hD
    simpa using h.diff_degree i j hD
  have h₁ : familyDegree k (fun _ : Fin d => (0 : ℤ)) = zeroGrading (k := k) (Fin d → k) := by
    ext n x
    by_cases hn : n = 0
    · simp [zeroGrading, mem_familyDegree, hn]
    · simp [zeroGrading, mem_familyDegree, hn, Ne.symm hn, funext_iff]
  have key {M : Comod k H} {g g' : ℤ → Submodule k M.carrier} {f f' : M ⟶ M} {i i' a a' m m' s s'}
      (hg : g = g') (hf : f = f') :
      (⟨M, g, i, a, f, m, s⟩ : ComoduleComplex k H) = ⟨M, g', i', a', f', m', s'⟩ := by
    subst hg hf
    rfl
  exact key h₁ (Comod.hom_ext (map_zero Matrix.toLin'))

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- Isomorphic representations have isomorphic sheaves. -/
theorem nonempty_iso_of_isRepresentationClass (hη : IsClassifyingStack k H η)
    {V W : FDComod.{u, u} k H} (e : V ≅ W) {x x' : sheafColours Z}
    (hx : IsRepresentationClass η (degreeZero V) (toSkeleton x))
    (hx' : IsRepresentationClass η (degreeZero W) (toSkeleton x')) : Nonempty (x ≅ x') := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, -, hGR⟩ := exists_sectionsInverse hη hs
  have hc := isRepresentationClass_complexSheaf hs hG.1 hGR
  obtain ⟨i⟩ := nonempty_iso_representationSheaf (hm := hm) hG V
  obtain ⟨i'⟩ := nonempty_iso_representationSheaf (hm := hm) hG W
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hx.unique hη (hc _))
  obtain ⟨j'⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hx'.unique hη (hc _))
  exact ⟨j ≪≫ i.symm ≪≫ (representationSheaf hG).mapIso ((toComod k H).mapIso e) ≪≫ i' ≪≫ j'.symm⟩

/-- **Duals**: the sheaf of the dual of a representation is dual to its sheaf. -/
theorem exists_exactPairing_of_isRepresentationClass (hη : IsClassifyingStack k H η)
    (V : FDComod.{u, u} k H) :
    ∃ V' : FDComod.{u, u} k H, Nonempty (ExactPairing V V') ∧ ∀ {x x' : sheafColours Z},
      IsRepresentationClass η (degreeZero V) (toSkeleton x) →
        IsRepresentationClass η (degreeZero V') (toSkeleton x') → Nonempty (ExactPairing x x') := by
  have := quasicategory_dgAlgebra k
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, -, hGR⟩ := exists_sectionsInverse hη hs
  have hc := isRepresentationClass_complexSheaf hs hG.1 hGR
  let b := Module.finBasis k V
  have hb := FDComod.isComatrix_coeff V b
  have h : IsMatrixData (k := k) (fun _ => 0) (FDComod.coeff V b) 0 :=
    { comatrix := hb
      coeff_degree := fun _ _ _ => rfl
      diff_degree := fun _ _ h => absurd rfl h
      diff_sq := mul_zero _
      diff_comm := fun _ _ => by simp }
  let V₀ := FDComod.ofMatrix _ hb
  let V' := FDComod.ofMatrix _ hb.transpose_antipode
  let p : ExactPairing V₀ V' := FDComod.exactPairingOfMatrix _ _ hb hb.transpose_antipode
    hb.sum_mul_antipode hb.sum_antipode_mul
  refine ⟨V', ⟨exactPairingCongrLeft (FDComod.isoOfMatrix V b)⟩, fun {x x'} hx hx' => ?_⟩
  have hpair := isDualPair_of_comoduleTuple C.isSymmetricMonoidal
    (isSymMonFunctor_toSections_comp hG) h.isDualPair
  rw [ofMatrixData_eq_degreeZero h fun _ => rfl,
    ofMatrixData_eq_degreeZero h.dual fun _ => rfl] at hpair
  let y (W : FDComod.{u, u} k H) : sheafColours Z :=
    objColour (C := C) (complexSheaf hG.1 (degreeZero W))
  obtain ⟨q⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C)
    (y V₀) (y V') hpair
  obtain ⟨i⟩ := nonempty_iso_of_isRepresentationClass hη (FDComod.isoOfMatrix V b) (x' := y V₀) hx
    (hc _)
  obtain ⟨j⟩ := nonempty_iso_of_isRepresentationClass hη (Iso.refl V') (x' := y V') hx' (hc _)
  have : ExactPairing x (y V') := exactPairingCongrLeft i
  exact ⟨exactPairingCongrRight j⟩

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
  {R₀ : sheafColours Z ⥤ sheafColours (point k)} (adj₀ : colourPullback (toPoint Z) ⊣ R₀)

include hH hη adj₀

/-- Representations without invariants have no global sections. -/
theorem isZero_sections {U : FDComod.{u, u} k H} (hU : ∀ f : 𝟙_ (FDComod k H) ⟶ U, f = 0)
    {x : sheafColours Z} (hx : IsRepresentationClass η (degreeZero U) (toSkeleton x)) :
    IsZero (R₀.obj x) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨v, ⟨e⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm Z) x
  have := injective_comod hH U.toComod
  have : Algebra.Smooth k H := hH.1
  exact (isZero_sections_of_isRepresentationClass (isPerfectArtinStack_of_isClassifyingStack hη) hη
    hU (x := v) (by rwa [← CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩] at hx)
      adj₀).of_iso (R₀.mapIso e.symm)

/-- A representation all of whose invariants are multiples of one that spans a direct summand has
the ground field as complex of global sections. -/
theorem nonempty_iso_sections {U : FDComod.{u, u} k H} (t : 𝟙_ (FDComod k H) ⟶ U) [IsSplitMono t]
    (ht : ∀ g : 𝟙_ (FDComod k H) ⟶ U, ∃ s, g = s ≫ t) {x : sheafColours Z}
    (hx : IsRepresentationClass η (degreeZero U) (toSkeleton x)) :
    Nonempty (𝟙_ (sheafColours (point k)) ≅ R₀.obj x) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k H := hH.1
  have hZ := isPerfectArtinStack_of_isClassifyingStack hη
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  have hc := isRepresentationClass_complexSheaf hs hG.1 hGR
  -- global sections of sheaves of representations keep sums
  obtain ⟨S, a, hS⟩ := exists_pushforward_toPoint hm Z hZ.2.1 hZ.2.2
  have hR : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R₀ :=
    preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hm (point k))
      (D := qcohMonoidal hm Z) (isSymMonFunctor_pullback hm (toPoint Z)) (isCocomplete_qcoh Z) a hS
      adj₀
  obtain ⟨Φ, hΦ, ⟨φ⟩⟩ := exists_derived_sections_equivalence k H
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm Z).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  let L : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Z)) ⥤ ColoursQCoh hm Z :=
    underlyingToColours (qcohMonoidal hm Z)
  have : L.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Z)
  let T : FDComod.{u, u} k H ⥤ ColoursQCoh hm (point k) :=
    toComod k H ⋙ representationClass k H (InfinityCat.underlyingMap G hG.1) ⋙ L ⋙ R₀
  have hT : PreservesFiniteCoproducts T := by
    have (n : ℕ) : PreservesColimitsOfShape (Discrete (ULift.{u} (Fin n))) T := by
      have := preservesColimitsOfShape_representationClass φ hg (ULift.{u} (Fin n))
      have := hR (ULift.{u} (Fin n))
      have : (toComod k H).Additive := { }
      have : PreservesColimitsOfShape (Discrete (ULift.{u} (Fin n))) (toComod k H) := inferInstance
      infer_instance
    exact ⟨fun n => preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) T⟩
  have hi (U : FDComod.{u, u} k H) : Nonempty (T.obj U ≅ R₀.obj (objColour (C := qcohMonoidal hm Z)
      (complexSheaf hG.1 (degreeZero U)))) :=
    (nonempty_iso_representationSheaf (hm := hm) hG U).map R₀.mapIso
  have := isIso_map_of_forall_eq_comp T t ht fun K hK =>
    (isZero_sections hH hη adj₀ hK (hc _)).of_iso (hi K).some
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hx.unique hη (hc _))
  obtain ⟨j₀⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (sheafClass_unit_eq_one hη (hc _))
  have h := isIso_unit_sections (hm := hm) hη (injective_comod hH) adj₀
  exact ⟨@asIso _ _ _ _ _ h ≪≫ R₀.mapIso ((Functor.Monoidal.εIso
    (colourPullback (toPoint Z))).symm ≪≫ j₀.symm) ≪≫ (hi _).some.symm ≪≫ asIso (T.map t) ≪≫
      (hi U).some ≪≫ R₀.mapIso j.symm⟩

/-- **Schur's lemma** for the sheaves of irreducible representations without repetition: they have
duals for which they are orthonormal, and these are the sheaves of irreducible representations. -/
theorem exists_orthonormal_duals {Λ : Type*} (V : Λ → FDComod.{u, u} k H) [∀ l, Simple (V l)]
    (hV : ∀ i j, Nonempty (V i ≅ V j) → i = j) {x : Λ → sheafColours Z}
    (hx : ∀ l, IsRepresentationClass η (degreeZero (V l)) (toSkeleton (x l))) :
    ∃ y : Λ → sheafColours Z, (∀ l, Nonempty (ExactPairing (x l) (y l))) ∧
      (∀ l, Nonempty (𝟙_ (sheafColours (point k)) ≅ R₀.obj (x l ⊗ y l))) ∧
      (∀ {i j}, i ≠ j → IsZero (R₀.obj (x j ⊗ y i))) ∧ ∀ l, ∃ V' : FDComod.{u, u} k H,
        Simple V' ∧ IsRepresentationClass η (degreeZero V') (toSkeleton (y l)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c, hc, -, hmul⟩ := exists_isRepresentationClass hη
  choose V' p hp using fun l => exists_exactPairing_of_isRepresentationClass hη (V l)
  obtain ⟨y, hy⟩ := exists_toSkeleton_eq fun l => c (degreeZero (V' l))
  have hy' (l) : IsRepresentationClass η (degreeZero (V' l)) (toSkeleton (y l)) := hy l ▸ hc _
  have hxy (i j) : IsRepresentationClass η (degreeZero (V j ⊗ V' i)) (toSkeleton (x j ⊗ y i)) := by
    rw [Skeleton.toSkeleton_tensorObj, hy, (hx j).unique hη (hc _),
      ← hmul _ _ (degreeZero (V j ⊗ V' i))
        (nonempty_tensorPoint_iso rfl rfl rfl (LinearEquiv.refl k _) fun x y => rfl)]
    exact hc _
  refine ⟨y, fun l => hp l (hx l) (hy' l), fun l => ?_, fun {i j} hij => ?_, fun l =>
    ⟨V' l, ?_, hy' l⟩⟩
  · let _ : HasRightDual (V l) := { rightDual := V' l, exact := (p l).some }
    obtain ⟨t, r, h⟩ := exists_unit_retract hH.isSemisimple_comod (V := V l)
    have : IsSplitMono t := ⟨⟨r, h⟩⟩
    refine nonempty_iso_sections hH hη adj₀ t (fun g => exists_eq_comp_of_simple_comod t g ?_)
      (hxy l l)
    rintro rfl
    exact id_nonzero (𝟙_ (FDComod k H)) (h.symm.trans zero_comp)
  · refine isZero_sections hH hη adj₀ (fun f => ?_) (hxy i j)
    have := (p i).some
    have h : Subsingleton (𝟙_ (FDComod k H) ⟶ V j ⊗ V' i) := by
      refine (tensorRightHomEquiv (𝟙_ _) (V i) (V' i) (V j)).subsingleton_congr.1 ?_
      refine (λ_ (V i)).symm.homFromEquiv.subsingleton_congr.1 ⟨fun f g => ?_⟩
      have key (f : V i ⟶ V j) : f = 0 := by
        by_contra hf
        have := isIso_of_hom_simple hf
        exact hij (hV i j ⟨asIso f⟩)
      rw [key f, key g]
    exact h.elim f 0
  · let _ : HasRightDual (V l) := { rightDual := V' l, exact := (p l).some }
    exact simple_rightDual hH.isSemisimple_comod (V := V l)

end SatakeTheory.CoarseFunctor

end
