import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.LinesDetect
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.ClassifyingStackWeights

/-!
# Powers of the generating line bundle detect sheaves on `pt/𝔾ₘ`

Sheaves on a classifying stack of `𝔾ₘ` are representations, and the weight lines are the powers
of a generating line bundle.  So a sheaf is zero as soon as it receives only zero maps from the
tensor products of sheaves on the point with the powers of that bundle.

## Main results

* `LanglandsSpectral.RK1.exists_zpow_of_isLineBundle`: line bundles are powers of a generator.
* `LanglandsSpectral.RK1.isZero_of_forall_pullback_mul_zpow`: detection.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat SatakeTheory.RankOne.InfinityCat
  InfinityCat.Operators
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Koszul
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

/-- The class of a line bundle is an integral power of that of a generating one. -/
theorem exists_zpow_of_isLineBundle {L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : IsGeneratingLineBundle Z L₁) {g : (SheafClasses Z)ˣ}
    (hg : Units.val g = sheafClass L₁) {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hM : IsLineBundle Z M) : ∃ d : ℤ, sheafClass M = Units.val (g ^ d) := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(QCohTensor Z : SSet.{u + 1}), qcohProj Z, isSymmetricMonoidal_qcoh Z⟩
  obtain ⟨n, t, ht, hMt⟩ := hL.2 M hM
  have ht' : sheafClass t = Units.val g ^ n := by
    obtain ⟨i⟩ := nonempty_iso_linePower_of_isTensorOf (C := C) ht
      (underlyingColour (C := C) L₁).2 (underlyingColour (C := C) t).2
    exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩).trans
      ((Operators.toSkeleton_linePower _ n).trans (congrArg (· ^ n) hg.symm))
  rcases hMt with hi | hu
  · exact ⟨n, (sheafClass_eq_iff.2 hi).trans (by rw [zpow_natCast, Units.val_pow_eq_pow_val, ht'])⟩
  · refine ⟨-n, (Units.eq_inv_of_mul_eq_one_right (u := g ^ n) ?_).trans
      (by rw [zpow_neg, zpow_natCast])⟩
    rw [Units.val_pow_eq_pow_val, ← ht']
    exact sheafClass_mul_eq_one_iff.2 ((hasUnitTensor_iff (isSymmetricMonoidal_qcoh Z)).1 hu)

variable {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **The powers of a generating line bundle detect**: a sheaf on a classifying stack of `𝔾ₘ` is
zero when every map to it from a sheaf on the point tensored with such a power is zero. -/
theorem isZero_of_forall_pullback_mul_zpow
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    {L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L₁)
    {g : (SheafClasses Z)ˣ} (hg : Units.val g = sheafClass L₁)
    (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (hx : ∀ (d : ℤ) (s : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (c : (QCoh Z : SSet.{u + 1}) _⦋0⦌),
      sheafClass c = pullbackClass (toPoint Z) (sheafClass s) * Units.val (g ^ d) →
        Subsingleton (hoObj c ⟶ hoObj x)) :
    IsZero (hoObj x) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hT' := isEquivalence_toAnimated (k := k)
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) hT' η
  obtain ⟨-, ⟨L, p, l, hp, hl, h⟩, ⟨L₀, p₀, l₀, hp₀, hl₀, h₀⟩, H⟩ :=
    qcoh_classifyingStack_equiv_representations_proved k (AddMonoidAlgebra k ℤ)
  obtain ⟨F, Φ, T, J, ⟨hΦ, hlΦ⟩, ⟨hT, hlT⟩, ⟨hJ, hJe, hlJ⟩, hF, -, hFΦ, F₁, hF₁, hF₁e, -⟩ :=
    H Z η π hη hπ L p l L₀ p₀ l₀ hp hl h hp₀ hl₀ h₀
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨L, p, hp⟩
  let CZ : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(QCohTensor Z : SSet.{u + 1}), qcohProj Z, isSymmetricMonoidal_qcoh Z⟩
  obtain rfl : F₁ = InfinityCat.underlyingMap F hF.1.1 := by
    rw [← cancel_mono (underlying p).ι, hF₁]
    rfl
  obtain ⟨f, hf⟩ := exists_skeletonEquiv (C := CZ) (D := C) hF.1 hF₁e
  obtain ⟨w, -, hw⟩ := IsDerivedRepresentationCategory.exists_weightClass (C := C) h hl
  have := isEquivalence_underlyingToColours (C := C)
  have := isEquivalence_hoFunctor_map hF₁e
  let G := (hoFunctor.map (InfinityCat.underlyingMap F hF.1.1)).toFunctor
  have hclass : ∀ {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
      {z : (underlying p : SSet.{u + 1}) _⦋0⦌},
      (hoObj ((InfinityCat.underlyingMap F hF.1.1).app (op ⦋0⦌) M) ≅ hoObj z) →
        f (sheafClass M) = toSkeleton (underlyingColour (C := C) z) := fun i =>
    (hf _).trans (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(underlyingToColours C).mapIso i⟩)
  have hsurj : ∀ z : (underlying p : SSet.{u + 1}) _⦋0⦌, ∃ M : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      Nonempty (hoObj ((InfinityCat.underlyingMap F hF.1.1).app (op ⦋0⦌) M) ≅ hoObj z) :=
          fun z => by
    obtain ⟨M, hM⟩ := Truncated.HomotopyCategory.mk_surjective (G.objPreimage (hoObj z))
    exact ⟨M, ⟨eqToIso (congrArg G.obj hM) ≪≫ G.objObjPreimageIso (hoObj z)⟩⟩
  refine IsZero.of_full_of_faithful_of_isZero G _
    (isZero_of_forall_tensor_weightLine h hl _ ?_)
  intro M₀ N χ hN a b c ha hb hc
  -- the weight line is a power of the generator
  obtain ⟨m, hm, -⟩ := id h
  let o : ComoduleComplex k (AddMonoidAlgebra k ℤ) → (underlying p : SSet.{u + 1}) _⦋0⦌ := fun K =>
    m.app (op ⦋0⦌) (ComoduleTuple.objectVertex K)
  have ho : ∀ K, (o K).1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex K).1 := fun K =>
    congrArg (fun φ : (underlying (ComoduleTuple.proj k _) : SSet.{u + 1}) ⟶ L =>
      φ.app (op ⦋0⦌) (ComoduleTuple.objectVertex K)) hm
  have hline : ∀ (μ : ℤ) (K : ComoduleComplex k (AddMonoidAlgebra k ℤ)), K.IsWeightLine μ →
      ∀ M : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
        Nonempty (hoObj ((InfinityCat.underlyingMap F hF.1.1).app (op ⦋0⦌) M) ≅ hoObj (o K)) →
          IsConnectiveSheaf Z M ∧ f (sheafClass M) = w (Multiplicative.ofAdd μ) :=
    fun μ K hK M ⟨i⟩ => ⟨(LanglandsStatement.mem_connectiveRepresentations_iff_of_equivalence hT'
      hη hπ h h₀ hΦ.1 hlΦ hlJ hF.1.1 hFΦ M).1 ⟨K, ⟨h, o K, ho K, ⟨i⟩⟩, fun n hn v hv => by
        obtain rfl : v = 0 := (Submodule.mem_bot k).1 ((hK.deg_eq_bot hn.ne).le hv.1)
        exact zero_mem _⟩, (hclass i).trans (hw μ K hK _ (ho K))⟩
  obtain ⟨Y, hY⟩ := hsurj (o N)
  obtain ⟨N', hN'⟩ := ComoduleComplex.exists_isWeightLine (k := k) (-χ)
  obtain ⟨Y', hY'⟩ := hsurj (o N')
  have hYc := hline χ N hN Y hY
  have hY'c := hline (-χ) N' hN' Y' hY'
  obtain ⟨d, hd⟩ := exists_zpow_of_isLineBundle hL hg (isLineBundle_iff_sheafClass.2
    ⟨hYc.1, Y', hY'c.1, f.injective (by
      rw [map_mul, map_one, hYc.2, hY'c.2, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
        map_one])⟩ : IsLineBundle Z Y)
  have hbY : toSkeleton (underlyingColour (C := C) b) = f (sheafClass Y) :=
    (hw χ N hN b hb).trans hYc.2.symm
  -- the trivial representation comes from the point
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : (underlying p₀ : SSet.{u + 1}) _⦋0⦌,
      e₀.1 = l₀.app (op ⦋0⦌) (ComoduleTuple.objectVertex M₀).1 := by
    obtain ⟨m₀, hm₀, -⟩ := id h₀
    exact ⟨m₀.app (op ⦋0⦌) (ComoduleTuple.objectVertex M₀),
      congrArg (fun φ : (underlying (ComoduleTuple.proj k _) : SSet.{u + 1}) ⟶ L₀ =>
        φ.app (op ⦋0⦌) (ComoduleTuple.objectVertex M₀)) hm₀⟩
  have hJ₁ := isEquivalence_underlyingMap_of_isEquivalence
      (isSymmetricMonoidal_modProj (groundSemifree k)) hp₀
    hJ.1 hJe
  have hev := isEquivalence_underlyingEvaluation_of_isStronglyInitial (Prestack.point k)
    (y := groundPoint k) ((isStronglyInitial_dgPoint_iff (Prestack.point k) trivialFibrations_point
      (groundPoint k)).1 (isStronglyInitial_groundSemifree k))
  let E := (hoFunctor.map (underlyingEvaluation (Prestack.point k) (groundPoint k))).toFunctor ⋙
    (hoFunctor.map (InfinityCat.underlyingMap J hJ.1)).toFunctor
  have : E.EssSurj := @Functor.essSurj_comp _ _ _ _ _ _ _ _
    (isEquivalence_hoFunctor_map hev).essSurj (isEquivalence_hoFunctor_map hJ₁).essSurj
  obtain ⟨s, hs⟩ := Truncated.HomotopyCategory.mk_surjective (E.objPreimage (hoObj e₀))
  let e : E.obj (hoObj s) ≅ hoObj e₀ := eqToIso (congrArg E.obj hs) ≪≫ E.objObjPreimageIso _
  let y := (underlyingPullback (toPoint Z)).app (op ⦋0⦌) s
  obtain ⟨v, hv, ⟨j⟩⟩ := hF.2.exists_iso_hoObj s.1
    ((InfinityCat.underlyingMap F hF.1.1).app (op ⦋0⦌) y) rfl
  obtain ⟨v', hv', ⟨j'⟩⟩ := hlT.exists_iso_hoObj (ComoduleTuple.objectVertex M₀).1
    ((InfinityCat.underlyingMap T hT.1).app (op ⦋0⦌) e₀) (congrArg (T.app (op ⦋0⦌)) he₀)
  have hres : (nerveMap (ComoduleTuple.restrict (Bialgebra.unitBialgHom k _))).app (op ⦋0⦌)
      (ComoduleTuple.objectVertex M₀).1 = (ComoduleTuple.objectVertex
        (ComoduleComplex.restrict (Bialgebra.unitBialgHom k (AddMonoidAlgebra k ℤ)) M₀)).1 :=
    ComposableArrows.ext₀ rfl
  obtain rfl : a = v' := (Subtype.ext (hv'.trans ((NatTrans.comp_app_apply _ l _ _).trans
    ((congrArg (l.app (op ⦋0⦌)) hres).trans ha.symm)))).symm
  let T₁ := (hoFunctor.map (InfinityCat.underlyingMap T hT.1)).toFunctor
  have hv₂ : v = (InfinityCat.underlyingMap T hT.1).app (op ⦋0⦌)
      ((InfinityCat.underlyingMap J hJ.1).app (op ⦋0⦌)
        ((underlyingEvaluation (Prestack.point k) (groundPoint k)).app (op ⦋0⦌) s)) :=
        Subtype.ext hv
  have hay : f (sheafClass y) = toSkeleton (underlyingColour (C := C) a) :=
    hclass (j ≪≫ eqToIso (congrArg hoObj hv₂) ≪≫ T₁.mapIso e ≪≫ j')
  -- so the tensor product comes from a power on the stack
  obtain ⟨c', hc'⟩ := exists_sheafClass_eq
    (pullbackClass (toPoint Z) (sheafClass s) * Units.val (g ^ d))
  have hsub := hx d s c' hc'
  obtain ⟨i⟩ := (isTensorOf_pair_iff (C := C)).1 hc
  have hcc : f (sheafClass c') = toSkeleton (underlyingColour (C := C) c) := by
    rw [hc', ← hd, map_mul]
    refine (congrArg₂ (· * ·) ((congrArg f (pullbackClass_sheafClass _ s)).trans hay)
        hbY.symm).trans
      ((Skeleton.toSkeleton_tensorObj _ _).symm.trans ?_)
    exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.symm⟩
  obtain ⟨e'⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ((hf c').symm.trans hcc)
  let e'' : G.obj (hoObj c') ≅ hoObj c := (underlyingToColours C).preimageIso e'
  exact ((e''.homCongr (Iso.refl (G.obj (hoObj x)))).subsingleton_congr.1
    (((Functor.FullyFaithful.ofFullyFaithful G).homEquiv).subsingleton_congr.1 hsub))

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
