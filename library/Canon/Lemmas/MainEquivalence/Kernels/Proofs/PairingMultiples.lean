import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TranslatedKernels
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ValueDegrees
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedIntegrals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Pairings with multiples of a crystal

Let the convolution with a crystal on pairs of points of the affine Grassmannian take a crystal `W`
to the product of a crystal `W'` with a crystal `N` on the point.  Then the pairing of `W` with the
transposed convolutions is that of `W'`, multiplied with `N`.  If `N` is the unit in the degree `n`,
this multiplication is the shift by `-n`.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.comp_tensorLeft`: multiples of a kernel.
* `SatakeTheory.MainEquivalence.IsUnitIn.nonempty_tensorLeft_iso`: the unit in one degree.
* `SatakeTheory.MainEquivalence.nonempty_pairing_shift_iso`: pairings.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsTheory LanglandsSpectral
  SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap toFinal)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable isStableCategory_qcoh pullbackClass)

/-- The kernel of a functor multiplied with an object. -/
theorem CategoryTheory.KernelFunctor.exists_comp_tensorLeft {X Y H : Type*} [Category* X]
    [Category* Y] [Category* H] [MonoidalCategory Y] [MonoidalCategory H] [BraidedCategory H]
    {a : X ⥤ H} {b : Y ⥤ H} [b.Monoidal] {K : H} {Φ : X ⥤ Y} {N : Y}
    {η : a ⋙ tensorRight K ⟶ Φ ⋙ b}
    (hη : ∀ A, b.IsUniversalArrowTo (b.obj N ◁ η.app A ≫ Functor.LaxMonoidal.μ b N (Φ.obj A))) :
    ∃ η' : a ⋙ tensorRight (K ⊗ b.obj N) ⟶ (Φ ⋙ tensorLeft N) ⋙ b,
      ∀ A, b.IsUniversalArrowTo (η'.app A) := by
  let e : a ⋙ tensorRight (K ⊗ b.obj N) ≅ (a ⋙ tensorRight K) ⋙ tensorLeft (b.obj N) :=
    Functor.isoWhiskerLeft a (tensorRightTensor K (b.obj N) ≪≫
      Functor.isoWhiskerLeft (tensorRight K) (BraidedCategory.tensorLeftIsoTensorRight _).symm)
  exact ⟨e.hom ≫ Functor.whiskerRight η (tensorLeft (b.obj N)) ≫
    Functor.whiskerLeft Φ (Functor.Monoidal.commTensorLeft b N).hom, fun A =>
      (Functor.IsUniversalArrowTo.precomp_iff (e.hom.app A) _).2 (hη A)⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Products of a kernel with a sheaf on the target** multiply the values. -/
theorem HasKernel.comp_tensorLeft {X Y H : Prestack k} {a : H ⟶ X} {b : H ⟶ Y} {K : sheafColours H}
    {Φ : sheafColours X ⥤ sheafColours Y} (h : HasKernel a b K Φ)
    (hb : IsUniversallyLeftAdjointable b) (N : sheafColours Y) :
    HasKernel a b (K ⊗ (colourPullback b).obj N) (Φ ⋙ tensorLeft N) := by
  obtain ⟨η, hη⟩ := h
  exact KernelFunctor.exists_comp_tensorLeft fun A => isUniversalArrowTo_whiskerLeft hb (hη A) N

/-- **Tensor products with the unit in one degree** of the ground field are shifts. -/
theorem IsUnitIn.nonempty_tensorLeft_iso {n : ℤ}
    {N : sheafColours (ClassicalPrestack.base k).deRham} (h : IsUnitIn n N)
    (Z : ClassicalPrestack k) : Nonempty (toSheafColours Z.deRham ⋙
        tensorLeft ((colourPullback (deRhamMap (toFinal Z))).obj N) ≅
      shiftFunctor (StableHomotopy (isStableCategory_qcoh Z.deRham)) (-n) ⋙
        toSheafColours Z.deRham) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨M, ⟨i⟩, ⟨j⟩⟩ := h
  obtain ⟨u, hu⟩ := exists_shift_iso_tensorClass k (-n)
  have hN : toSkeleton N = pullbackClass (Prestack.toPoint _) u := by
    obtain ⟨V, hV⟩ := Quotient.exists_rep (pullbackClass (Prestack.toPoint _) u)
    obtain ⟨s⟩ := hu (ClassicalPrestack.base k).deRham
    obtain ⟨t⟩ := nonempty_tensorClass_comp_toColours_iso (hm := hm) V hV
    refine Eq.trans (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨?_⟩) hV
    exact i.symm ≪≫ (toSheafColours _).mapIso
      (((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app M).symm ≪≫ s.app _) ≪≫ t.app _ ≪≫
        whiskerLeftIso V j ≪≫ ρ_ V
  have hZ : toSkeleton ((colourPullback (deRhamMap (toFinal Z))).obj N) =
      pullbackClass (Prestack.toPoint _) u := by
    refine (Tori.toSkeleton_colourPullback _ N).trans ?_
    rw [hN, Prestack.pullbackClass_pullbackClass]
    rfl
  obtain ⟨s⟩ := hu Z.deRham
  obtain ⟨t⟩ := nonempty_tensorClass_comp_toColours_iso (hm := hm) _ hZ
  exact ⟨t.symm ≪≫ Functor.isoWhiskerRight s.symm _⟩

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H) {Z : ClassicalPrestack k}
  {S : sheafColours (framedChains k H 2).deRham} {W W' : sheafColours (framedChains k H 1).deRham}
  {N : sheafColours (ClassicalPrestack.base k).deRham}
  {Φ₀ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
  (hΦ₀ : HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
    (deRhamMap (framedRestrict k H ![(0 : Fin 2)])) S Φ₀)
  (i : Φ₀.obj W ≅ W' ⊗ (colourPullback (deRhamMap (toFinal _))).obj N)
  {Φ : sheafColours ((framedChains k H 1).prod Z).deRham ⥤
    sheafColours ((framedChains k H 1).prod Z).deRham}
  (hΦ : HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) Z))
    (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z))
    ((colourPullback (deRhamMap (prodFst _ Z))).obj S) Φ)
  {Ψ Ψ' : sheafColours ((framedChains k H 1).prod Z).deRham ⥤ sheafColours Z.deRham}
  (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Z))
    ((colourPullback (deRhamMap (prodFst _ Z))).obj W) Ψ)
  (hΨ' : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Z))
    ((colourPullback (deRhamMap (prodFst _ Z))).obj W') Ψ')

include hH hΦ₀ i hΦ hΨ hΨ'

/-- **Pairings of convolutions with a crystal** that the transposed convolution takes to a multiple
of another crystal. -/
theorem nonempty_pairing_multiple_iso : Nonempty (Φ ⋙ Ψ ≅
    Ψ' ⋙ tensorLeft ((colourPullback (deRhamMap (toFinal Z))).obj N)) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨η, hη⟩ := hΦ₀
  have h : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Z))
      ((colourPullback (deRhamMap (prodFst _ Z))).obj (Φ₀.obj W)) (Φ ⋙ Ψ) :=
    HasKernel.pairing (κ := (β_ _ _).hom ≫ η.app W)
      (isUniversallyLeftAdjointable_framedRestrict hH _ (finSuccEquiv'_symm_comp_some 1) 0)
      (leftFibrations_framedRestrict _ (finSuccEquiv'_symm_comp_some 1))
      (isUniversallyLeftAdjointable_framedRestrict hH _ (finSuccEquiv'_symm_comp_some 0) 0)
      (leftFibrations_framedRestrict _ (finSuccEquiv'_symm_comp_some 0)) Z
      ((Functor.IsUniversalArrowTo.precomp_iff (β_ _ _).hom _).2 (hη W)) hΦ hΨ
  have w : deRhamMap (prodFst (framedChains k H 1) Z) ≫ deRhamMap (toFinal _) =
      deRhamMap (prodSnd (framedChains k H 1) Z) ≫ deRhamMap (toFinal Z) := hom_deRham_base_ext _ _
  obtain ⟨j, -, -⟩ := exists_colourPullback_square w
  exact h.nonempty_iso ((colourPullback (deRhamMap (prodFst _ Z))).mapIso i ≪≫
    (Functor.Monoidal.μIso (colourPullback (deRhamMap (prodFst _ Z))) _ _).symm ≪≫
      whiskerLeftIso _ (j.app N))
        (hΨ'.comp_tensorLeft (isUniversallyLeftAdjointable_framedSnd hH Z) _)

/-- **Pairings of convolutions with a crystal** that the transposed convolution takes to a translate
of another crystal, for functors of crystals. -/
theorem nonempty_pairing_shift_iso {n : ℤ} (hN : IsUnitIn n N) {C : Type*} [Category* C] {T : C ⥤ C}
    {Θ : C ⥤ StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod Z).deRham)}
    (hT : Nonempty (T ⋙ Θ ⋙ toSheafColours _ ≅ Θ ⋙ toSheafColours _ ⋙ Φ))
    {G G' : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod Z).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh Z.deRham)}
    (hG : Nonempty (G ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ Ψ))
    (hG' : Nonempty (G' ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ Ψ')) :
    Nonempty (T ⋙ Θ ⋙ G ≅ Θ ⋙ G' ⋙ shiftFunctor _ (-n)) := by
  obtain ⟨t⟩ := hT
  obtain ⟨g⟩ := hG
  obtain ⟨g'⟩ := hG'
  obtain ⟨j⟩ := nonempty_pairing_multiple_iso hH hΦ₀ i hΦ hΨ hΨ'
  obtain ⟨s⟩ := hN.nonempty_tensorLeft_iso Z
  let c : StableHomotopy (isStableCategory_qcoh Z.deRham) ⥤ sheafColours Z.deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  let e : (T ⋙ Θ ⋙ G) ⋙ c ≅ (Θ ⋙ G' ⋙ shiftFunctor _ (-n)) ⋙ c :=
    Functor.isoWhiskerLeft (T ⋙ Θ) g ≪≫ Functor.isoWhiskerRight t Ψ ≪≫
      Functor.isoWhiskerLeft (Θ ⋙ toSheafColours _) j ≪≫
      Functor.isoWhiskerLeft Θ (Functor.isoWhiskerRight g'.symm (tensorLeft _)) ≪≫
      Functor.isoWhiskerLeft (Θ ⋙ G') s
  exact ⟨Functor.fullyFaithfulCancelRight c e⟩

end SatakeTheory.MainEquivalence

end
