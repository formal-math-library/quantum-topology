import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.OrbitValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.DiagonalCrystals
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedTensors
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewLabelledCrystals
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.UndoneColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.DiagonalEdges

/-!
# Universal colours of half-twisted crystals along maps of labels

Let the family over the sources of a Satake map be embedded in the sections of colours by the orbit
of a module without labels.  Then the universal colours keep coCartesian edges along maps that
identify new labels of a module: what is supported on a diagonal acts with values supported there.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_orbit_tensorClass`: the values.
* `SatakeTheory.CoarseFunctor.isCoCartesianEdge_adjoint_of_labels`: the universal colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The pullback of a sheaf tensored with a class, by its own class. -/
theorem nonempty_tensorClass_iso {k : Type u} [Field k] [CharZero k] {Y D : Prestack k}
    (p : Y ⟶ D) (c : SheafClasses Y) {N : (QCoh D : SSet.{u + 1}) _⦋0⦌}
    {Z : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hZ : sheafClass Z = pullbackClass p (sheafClass N) * c) :
    Nonempty ((sheafPullback p ⋙ Tori.tensorClass c).obj (hoObj N) ≅ hoObj Z) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨O, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq Y)
  obtain ⟨j⟩ := nonempty_twist_iso_tensorClass hq hT O
  obtain ⟨i⟩ := sheafClass_eq_iff.1 ((sheafClass_twistedPullback p hT O N).trans hZ.symm)
  have e : (twist T O).obj ((sheafPullback p).obj (hoObj N)) =
    hoObj ((twistedPullback hq p T O).hom.app _ N) := rfl
  exact ⟨(j.app ((sheafPullback p).obj (hoObj N))).symm ≪≫ eqToIso e ≪≫ i⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {y : (fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) y)

include hS hI hL hA in
/-- **Values of a crystal on the tuples tensored with a colour** are half-twisted crystals tensored
with that crystal. -/
theorem exists_orbit_tensorClass {s m : ℕ} {l : Fin s → Fin (m + 1)}
    {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι)
    (C : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
    (c : SheafClasses (spreadPrestack X BG (Labels.{u} m))) :
    ∃ (G : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌) (d : _),
      sheafClass G.1 =
        pullbackClass (Tori.tuplePart (squareRootGerbe L) _) (sheafClass C) * d ∧
      Nonempty ((mapHo (V ≫ fibreMap Y.orbit Y.orbit_comp _)).obj
        ((sheafPullback (spreadProj X BG _) ⋙ Tori.tensorClass c).obj (hoObj C)) ≅
          (mapHo M).obj (hoObj G)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨O, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m)))
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (rootedTuples L (m + 1)).deRham)
  -- the object acted on
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke.{u + 1}))
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) (ComposableArrows.ext₀ rfl)
  have hy : (e.hom.app _ y).1 =
      (pullback.fst _ (nerveMap PlainOperator.toHecke.{u + 1})).app _ y.1 :=
    congrArg (fun f : (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) ⟶ _ => f.app _ y) he
  obtain ⟨m₁, hm₁⟩ := exists_carries hA (relabelModule _ Fin.elim0)
    ((SSet.const (e.hom.app _ y) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ forgetSource hχ S _)
  -- the value of the colour
  obtain ⟨v, hv⟩ := exists_isAction hG hL hA id
    (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _) m₁
  obtain ⟨N, hN⟩ := exists_crystal hG v
  replace hv := hv.of_areNaturallyEquivalent hA
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
    (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _) hN
  -- its tensor products with crystals
  obtain ⟨E, hE⟩ : ∃ E : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶
        (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}),
      E ≫ (halfTwistedProd L _).ι = (twistedPullback hq (actingTuple L id) T' N.1).hom :=
    ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun V => (vertex_mem_fullSubcomplex_iff _).1
      (mem_halfTwistedProd_tuplePart N.2 V ((sheafClass_twistedPullback _ hT' _ _).trans (by
        rw [mul_comm, actingTuple_eq_tuplePart])))), Subcomplex.lift_ι _ _⟩
  have h := areNaturallyEquivalent_orbit_twisted hS hI hG hL hA hy Y hV hM hT hm₁ hv hT' hE
  refine ⟨E.app _ C, sheafClass N.1, ?_, ?_⟩
  · refine (congrArg (fun f : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶ _ =>
      sheafClass (f.app _ C)) hE).trans ((sheafClass_twistedPullback _ hT' _ _).trans ?_)
    rw [actingTuple_eq_tuplePart]
  · let p := pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap LabelledOperator.relabel.{u + 1})
    have hp : IsCoCartesianFibration p := .of_isPullback (.of_hasPullback _ _)
      (.of_isPullback (.of_hasPullback _ _) (isCoCartesianFibration_satakeFamily hχ hS hG hL hA))
    have := hp.1
    have := quasicategory_fibre p (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)
    obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h C
    obtain ⟨a⟩ := nonempty_tensorClass_iso (spreadProj X BG (Labels.{u} m)) (sheafClass O)
      (sheafClass_twistedPullback _ hT O C)
    exact ⟨(mapHo (V ≫ fibreMap Y.orbit Y.orbit_comp _)).mapIso a ≪≫ j⟩

include hS hI hG hL hA in
/-- **Universal colours keep coCartesian edges that identify new labels.** -/
theorem isCoCartesianEdge_adjoint_of_labels {s t m n : ℕ} {a : Fin s → Fin (m + 1)}
    {b : Fin t → Fin (n + 1)}
    (f : (⟨PlainOperator.moduleObject s, m, a⟩ : LabelledOperator.{u + 1}) ⟶
      ⟨PlainOperator.moduleObject t, n, b⟩)
    {e} (he : IsCoCartesianEdge (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap LabelledOperator.relabel)) e)
    (hef : (pullback.snd _ (nerveMap LabelledOperator.relabel)).app _ e =
      ComposableArrows.mk₁ f) :
    IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  obtain ⟨V, hV, hVs⟩ := exists_newColours_of_spreadSheaves X BG a
  obtain ⟨V', hV', hVs'⟩ := exists_newColours_of_spreadSheaves X BG b
  -- half-twisted crystals as modules
  have hD (m : ℕ) := exists_isEquivalence_comp_eq (isIso_fibreMap_of_card_eq_zero (hχ := hχ)
    (S := S) hS.choose (Y := HeckeActionOperad.moduleObject.{u + 1} (m + 1)) rfl)
      (isEquivalence_crystalsToFibre hG (m + 1))
  choose D hD hD' using hD
  obtain ⟨M, hM, hMD⟩ := exists_relabelled
    (⟨PlainOperator.moduleObject s, m, a⟩ : LabelledOperator.{u + 1}) (hD m)
  obtain ⟨M', hM', hMD'⟩ := exists_relabelled
    (⟨PlainOperator.moduleObject t, n, b⟩ : LabelledOperator.{u + 1}) (hD n)
  have hMc : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι :=
    (congrArg (· ≫ pullback.fst _ S) hMD).trans ((Category.assoc _ _ _).trans
      (((congrArg (D m ≫ ·) (forgetSource_ι _)).symm.trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ _) (hD' m))))
  let φ : Labels.{u} m → Labels.{u} n := fun i => ⟨LabelledOperator.Hom.label f i.down⟩
  have hφ : Function.Surjective φ := fun ⟨j⟩ =>
    have ⟨i, hi⟩ := LabelledOperator.Hom.surjective f j
    ⟨⟨i⟩, congrArg ULift.up hi⟩
  -- the structure sheaf of the diagonal
  obtain ⟨o, ho⟩ := exists_sheafClass_eq (1 : SheafClasses (tuplesDeRham X (Labels.{u} n)))
  obtain ⟨C, hC, ⟨iC⟩⟩ := exists_acyclicOver_sheafPullback_iso hφ
    (p := 𝟙 (tuplesDeRham X _)) (f := 𝟙 _) (b := tuplesDiagonal X φ)
    (IsPullback.id_vert _) (hoObj o)
  replace hC := (congrArg (AcyclicOver · _ C)
    (Category.id_comp (tuplesToPower X (Labels.{u} m)))).mp hC
  obtain ⟨C, rfl⟩ := HomotopyCategory.mk_surjective C
  have hC₁ : pullbackClass (tuplesDiagonal X φ) (sheafClass C) = 1 :=
    (pullbackClass_sheafClass _ _).trans ((sheafClass_eq_iff.2 ⟨iC⟩).trans ho)
  -- transport of half-twisted crystals
  have hc : Carries (satakeFamily.proj hχ S)
      (PlainOperator.toHecke.map (LabelledOperator.relabel.map f)) (D m)
        (labelPullback L (LabelledOperator.Hom.label f) ≫ D n) :=
    carries_of_forgetSource hS hG hL hA rfl ((congrArg₂ (Carries _ _)
      ((Category.id_comp _).trans (hD' m).symm)
        ((congrArg (_ ≫ ·) (hD' n).symm).trans (Category.assoc _ _ _).symm)).mp
          (carries_crystalsToFibre hG hA
            (PlainOperator.toHecke.map (LabelledOperator.relabel.map f))
              ((congrArg₂ AreNaturallyEquivalent (Category.id_comp _)
                (labelPullback_ι L (LabelledOperator.Hom.label f))).mpr
                  (areNaturallyEquivalent_refl _))))
  choose G d hG₁ hG₂ using exists_orbit_tensorClass hS hI hG hL hA Y hVs hMc C
  refine isCoCartesianEdge_rightAdjoint_of_carries Y.isOver
    (.of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_representationFamily X BG))
    (.of_isPullback (IsPullback.of_hasPullback _ _)
      (.of_isPullback (IsPullback.of_hasPullback _ _) hQ)) hV hV' (carries_newLabels f hVs hVs')
    hM hM' (s := labelPullback L (LabelledOperator.Hom.label f)) (.relabelled hQ hMD ?_ hc)
    (z := fun c => (sheafPullback (spreadProj X BG _) ⋙ Tori.tensorClass c).obj (hoObj C))
    (w := fun c => hoObj (G c)) hG₂ (fun c v => ?_) (fun c v => ?_) (fun t ht => ?_) he hef
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hMD').trans (Category.assoc _ _ _).symm)
  · exact (acyclicOver_twist (p := spreadProj X BG _) (cutOut_constantOn _) c
      hC).bijective_map_sheafPullback hφ (isPullback_spreadDiagonal X BG hφ) v
  · obtain ⟨i⟩ := nonempty_tensorClass_iso (Tori.tuplePart (squareRootGerbe L) _) (d c) (hG₁ c)
    exact bijective_map_labelPullback L hφ (acyclicOver_of_iso (cutOut_constantOn _) i
      (acyclicOver_twist (cutOut_constantOn _) (d c) hC)) v
  · refine (isIso_iff_yoneda_map_bijective t).2 fun K => ?_
    obtain ⟨K, rfl⟩ := HomotopyCategory.mk_surjective K
    obtain ⟨N, -, ⟨i⟩⟩ := exists_acyclicOver_sheafPullback_iso hφ
      (isPullback_spreadDiagonal X BG hφ) (hoObj K)
    obtain ⟨N, rfl⟩ := HomotopyCategory.mk_surjective N
    obtain ⟨Z, hZ⟩ := exists_sheafClass_eq
      (pullbackClass (spreadProj X BG _) (sheafClass C) * sheafClass N)
    obtain ⟨j⟩ := nonempty_tensorClass_iso _ _ hZ
    have w : spreadDiagonal X BG φ ≫ spreadProj X BG _ = spreadProj X BG _ ≫ tuplesDiagonal X φ :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_spreadDiagonal X BG hφ).w)
    have hK : pullbackClass (spreadDiagonal X BG φ) (sheafClass N) = sheafClass K :=
      (pullbackClass_sheafClass _ _).trans (sheafClass_eq_iff.2 ⟨i⟩)
    have hr : sheafClass ((underlyingPullback (spreadDiagonal X BG φ)).app _ Z) = sheafClass K := by
      rw [← pullbackClass_sheafClass, hZ, map_mul, hK, pullbackClass_pullbackClass, w,
        ← pullbackClass_pullbackClass, hC₁, map_one, one_mul]
    obtain ⟨i'⟩ := sheafClass_eq_iff.1 hr
    exact bijective_comp_of_iso
      ((mapHo (underlyingPullback (spreadDiagonal X BG φ))).mapIso j ≪≫ i') t (ht (sheafClass N))

end SatakeTheory.CoarseFunctor

end
