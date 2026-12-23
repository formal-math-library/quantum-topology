import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.OneLabel.FibreEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EntryCover
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LabelledValues

/-!
# Over tuples of distinct points the spread prestack is a power

Over the tuples of distinct points a map to a derived stack `W` out of the graphs of the tuple is
the family of its values at the points, so that the part of `W_{X^ι}` over them is the product of
the power of `W` with the tuples.

## Main results

* `SatakeTheory.Tori.isPointwiseEquivalence_distinctSpread`

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {J : Type u}

/-- The incidence at an entry lies over the tuple. -/
theorem incidence_entrySection (t : (tuplesDeRham X J).points _⦋0⦌) (j : J) :
    (incidenceDeRham X J).hom.app _ ((entrySection X j).app _ t) = t :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (entrySection_hom X j) _) t

/-- **Maps out of the triples over a tuple of distinct points** are families of values at the
constant triples of the entries. -/
theorem isWeakEquivalence_precomp_markedTriples [Algebra ℚ k] [Finite J] [IsSeparated X.hom]
    {W : Prestack k} (hW : IsDerivedStack W.obj) {t : (tuplesDeRham X J).points _⦋0⦌}
    (ht : t ∈ distinctPoints X J) {f} (hf : markedTriples (incidence_entrySection t) ≫
      arrowTriples.hom (SSet.const t : Δ[0] ⟶ (tuplesDeRham X J).points) _ ≫
        (tuplesDeRham X J).proj = f) :
    HigherCat.IsWeakEquivalence
      (mapOver.precomp (markedTriples (incidence_entrySection t)) hf W.proj) := by
  let q : (Δ[0] : SSet.{u + 1}) ⟶ (tuplesDeRham X J).points := SSet.const t
  refine isWeakEquivalence_precomp_entries
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hW
    (IsPullback.of_hasPullback (pullback.snd q (source _) ≫ target _)
      (incidenceDeRham X J).hom).flip
    (leftFibrations_sliceEnd t) (fun y => distinctPoints_closed t _ (sliceEdge y) ht)
    (x := SSet.yonedaEquiv (constPair q)) (by rw [const_yonedaEquiv]; exact leftAnodyne_constPair q)
    (markedTriples (incidence_entrySection t)) (fun i => ?_) (fun i => ?_)
    (p := arrowTriples.hom q (incidenceDeRham X J).hom ≫ (tuplesDeRham X J).proj) ?_ hf
  · rw [labelVertices_app_zero, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, markedTriple_end,
      SSet.yonedaEquiv_const]
    refine congrArg ((entrySection X i.down).app (op ⦋0⦌)) ?_
    exact ((congrArg SSet.yonedaEquiv (constPair_hom q)).trans (SSet.yonedaEquiv_const t)).symm
  · rw [labelVertices_app_zero, ← SSet.yonedaEquiv_comp, markedTriple_arrow]
  · rw [← Category.assoc, pullback.condition]

/-- **The fibre over a tuple of distinct points** of the spread prestack is that of the power. -/
theorem isWeakEquivalence_fibre_distinctSpread [Algebra ℚ k] [Finite J] [IsSeparated X.hom]
    {W B : Prestack k} (hW : IsDerivedStack W.obj) {p : J → (B ⟶ W)} (hB : IsLimit (Fan.mk B p))
    {b : distinctSpread X W J ⟶ B}
    (hb : ∀ i, b ≫ p i = distinctSpreadInclusion X W J ≫ entryValue X W i)
    (m : (distinctTuples X J).points _⦋0⦌) :
    HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap
      (Prestack.Hom.points (Prestack.prod.lift b (distinctSpreadProj X W J)))
      (pullback.lift_snd _ _ _ : _ = Prestack.Hom.points (distinctSpreadProj X W J))
      (SSet.const (X := Δ[0]) m)) := by
  let N := incidenceDeRham X J
  let W' := targetOverTuples X W J
  let t : (tuplesDeRham X J).points _⦋0⦌ :=
    (Prestack.Hom.points (distinctInclusion X J)).app _ m
  have ht : t ∈ distinctPoints X J := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 m.2
  let A := (distinctTuples X J).proj.app _ m
  have hP : IsPullback (Prestack.Hom.points (distinctSpreadInclusion X W J))
      (Prestack.Hom.points (distinctSpreadProj X W J)) (mappingFibration N W').hom
      (Prestack.Hom.points (distinctInclusion X J)) :=
    (Prestack.subprestack.isPullback_map distinctPoints_closed (spreadProj X W J)).flip
  have h := (IsPullback.of_hasPullback (Prestack.Hom.points (distinctSpreadProj X W J))
    (SSet.const (X := (Δ[0] : SSet.{u + 1})) m)).paste_horiz hP
  have h' := (IsPullback.of_hasPullback (pullback.snd B.proj (distinctTuples X J).proj)
    (SSet.const (X := (Δ[0] : SSet.{u + 1})) m)).paste_horiz
      (IsPullback.of_hasPullback B.proj (distinctTuples X J).proj)
  rw [SSet.const_comp] at h h'
  have hf : markedTriples (incidence_entrySection t) ≫ arrowTriples.hom (SSet.const t : Δ[0] ⟶ _)
      N.hom ≫ (tuplesDeRham X J).proj = SSet.const A := by
    rw [← Category.assoc, markedTriples_hom, SSet.const_comp]
    rfl
  have := isIso_fibreFamily hB A
  let F : pullback (mappingFibration N W').hom (SSet.const (X := Δ[0]) t) ⟶
      mapOver (SSet.const A : labelSpace J ⟶ _) W.proj :=
    ((mapOver.pointIso (mappingFibration N W').hom t).inv ≫
      mappingFibration.curriedMap (Over.mk (SSet.const t : Δ[0] ⟶ _)) N W') ≫
      (mapOverIsoOfIsPullback (IsPullback.of_hasPullback W.proj (tuplesDeRham X J).proj) _).hom ≫
        mapOver.precomp (markedTriples (incidence_entrySection t)) hf W.proj
  have hF : HigherCat.IsWeakEquivalence F :=
    ((HigherCat.isWeakEquivalence_of_isIso _).comp (HigherCat.isWeakEquivalence_of_isIso _)).comp
      ((HigherCat.isWeakEquivalence_of_isIso _).comp
        (isWeakEquivalence_precomp_markedTriples hW ht hf))
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (h'.isoPullback.hom ≫ fibreFamily p A)) ?_
  refine (congrArg HigherCat.IsWeakEquivalence (mapOver_labelSpace_ext fun j => ?_)).mpr
    ((HigherCat.isWeakEquivalence_of_isIso h.isoPullback.hom).comp hF)
  have hL : SSet.pullbackFibreMap
      (Prestack.Hom.points (Prestack.prod.lift b (distinctSpreadProj X W J)))
      (pullback.lift_snd _ _ _ : _ = Prestack.Hom.points (distinctSpreadProj X W J))
      (SSet.const (X := Δ[0]) m) ≫ (h'.isoPullback.hom ≫ fibreFamily p A) ≫
        atLabel _ j ≫ mapOver.ev _ W.proj =
      pullback.fst _ _ ≫ Prestack.Hom.points (distinctSpreadInclusion X W J) ≫
        Prestack.Hom.points (entryValue X W j) := by
    refine (congrArg (_ ≫ ·) (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (fibreFamily_ev p A j))).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        h'.isoPullback_hom_fst).trans (Category.assoc _ _ _))))).trans ?_
    refine (SSet.pullbackFibreMap_fst_assoc _ _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) ?_)
    exact (pullback.lift_fst_assoc _ _ _ _).trans (congrArg Prestack.Hom.points (hb j))
  have hR : F ≫ atLabel _ j ≫ mapOver.ev _ W.proj =
      OneLabel.evalFibre (incidence_entrySection t j) ≫ pullback.fst _ _ ≫ pullback.fst _ _ := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (labelled_baseChange_ev (IsPullback.of_hasPullback W.proj (tuplesDeRham X J).proj) _ hf
        j))).trans ?_)
    have e := congrArg (· ≫ pullback.fst W.proj (tuplesDeRham X J).proj)
      (markedTriples_ev (W := W') (incidence_entrySection t) j)
    refine Eq.trans ?_ (e.trans (Category.assoc _ _ _))
    simp only [Category.assoc]
    rfl
  refine (Category.assoc _ _ _).trans (hL.trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (congrArg (h.isoPullback.hom ≫ ·) hR).symm
  have hE : h.isoPullback.hom ≫ OneLabel.fibrePair (N := N) (W := W') (incidence_entrySection t j) =
      (pullback.fst _ _ ≫ Prestack.Hom.points (distinctSpreadInclusion X W J)) ≫
        entryPair X W j := by
    refine pullback.hom_ext ?_ ?_
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        h.isoPullback_hom_fst)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (pullback.lift_fst _ _ _)).trans (Category.comp_id _))).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (SSet.comp_const _ _))).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm)).symm)
      exact ((congrArg (· ≫ entrySection X j) (h.w.trans (SSet.comp_const _ _))).trans
        (SSet.const_comp _ _)).symm
  refine Eq.trans ?_ (congrArg (h.isoPullback.hom ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans
    (Category.assoc _ _ _))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hE).symm
  exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm

/-- **Over the tuples of distinct points the spread prestack is the product** of the power of `W`
with the tuples: the map to it by the values at the entries and the tuple is an equivalence on
points. -/
theorem isPointwiseEquivalence_distinctSpread [Algebra ℚ k] [Finite J] [IsSeparated X.hom]
    {W B : Prestack k} (hW : IsDerivedStack W.obj) {p : J → (B ⟶ W)} (hB : IsLimit (Fan.mk B p)) :
    Prestack.IsPointwiseEquivalence (Prestack.prod.lift
      (hB.lift (Fan.mk _ fun i => distinctSpreadInclusion X W J ≫ entryValue X W i))
      (distinctSpreadProj X W J)) := fun A => by
  let φ := Prestack.prod.lift
    (hB.lift (Fan.mk _ fun i => distinctSpreadInclusion X W J ≫ entryValue X W i))
    (distinctSpreadProj X W J)
  have hP := (Prestack.subprestack.isPullback_map distinctPoints_closed (spreadProj X W J)).flip
  refine OneLabel.isWeakEquivalence_fibre_comp (r := (distinctTuples X J).proj)
    (f := Prestack.Hom.points φ)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hP ?_)
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u + 1}.rlp) B.proj
      (distinctTuples X J).proj B.property) (pullback.lift_snd _ _ _)
    (isWeakEquivalence_fibre_distinctSpread hW hB fun i => hB.fac _ ⟨i⟩)
    (Prestack.Hom.points_proj (distinctSpreadProj X W J)).symm rfl (Prestack.Hom.points_proj φ) A
  exact mappingFibration.leftFibrations_hom (MorphismProperty.pullback_snd
    (P := SSet.leftHornInclusions.{u + 1}.rlp) W.proj (tuplesDeRham X J).proj W.property)

end SatakeTheory.Tori

end
