import Canon.Lemmas.MainEquivalence.TStructure.Proofs.DualSheaf
import Canon.Lemmas.MainEquivalence.TStructure.StableDegrees
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses

/-!
# Sheaves on local systems bounded above at a point

Let `M` be a quasi-coherent sheaf on the local systems on a curve for a connected reductive group.
If for each compact sheaf there is one bound for its maps to the shifts of the products of `M` with
the values at a point of all representations, then `M` is bounded above.  For then the dual sheaf of
`M` is bounded below at the point.

## Main results

* `SatakeTheory.MainEquivalence.exists_le_of_evaluations`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement SatakeTheory.Tori
  SatakeTheory.CoarseFunctor Triangulated MonoidalCategory InfinityCat.Operators
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.MainEquivalence

section Dual

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours commShiftLeftColours
  commShiftRightColours

/-- Maps from a shifted dualisable sheaf to a dual sheaf. -/
theorem subsingleton_shift_hom_iff {M M' : ColoursQCoh hm Y}
    (h : ∀ E, Subsingleton (E ⟶ M') ↔ Subsingleton (𝟙_ _ ⟶ E ⊗ M)) (K K' V V' : ColoursQCoh hm Y)
    [ExactPairing K K'] [ExactPairing V V'] (i : ℤ) :
    Subsingleton (K⟦i⟧ ⟶ M' ⊗ V) ↔ Subsingleton (K'⟦-i⟧ ⟶ M ⊗ V') := by
  let _ := BraidedCategory.exactPairing_swap V V'
  refine ((tensorRightAdjunction V' V).homEquiv _ _).symm.subsingleton_congr.trans
    ((h _).trans (Equiv.subsingleton_congr ?_))
  let e : (K⟦i⟧ ⊗ V') ⊗ M ≅ K ⊗ (M ⊗ V')⟦i⟧ := α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ _ _) ≪≫
    ((tensorRight (M ⊗ V')).commShiftIso i).app K ≪≫
      (((tensorLeft K).commShiftIso i).app (M ⊗ V')).symm
  exact e.homToEquiv.trans (((tensorLeftAdjunction K K').homEquiv (𝟙_ _) _).symm.trans
    ((ρ_ K').homFromEquiv.trans ((shiftEquiv _ i).symm.toAdjunction.homEquiv _ _).symm))

end Dual

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Sheaves on local systems** are bounded above if the maps from each compact sheaf to the shifts
of their products with the values at a point of all representations have one bound. -/
theorem exists_le_of_evaluations (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hM : ∀ (x : Prestack.point k ⟶ schemeDeRham X)
      (K : StableHomotopy (isStableCategory_qcoh (localSystems X BG))),
      factorsFiniteSums.{u} _ K → ∃ b : ℤ, ∀ (V : FDComod.{u, u} k H) (c : SheafClasses BG),
        IsRepresentationClass η (degreeZero V) c → ∀ i > b,
          Subsingleton (K⟦-i⟧ ⟶ (tensorClass (pullbackClass (evaluationAt x BG) c)).obj M)) :
    ∃ n : ℤ, T.le n M := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let Y := localSystems X BG
  let hC := isStableCategory_qcoh Y
  have hY : IsPerfectArtinStack Y := isPerfectArtinStack_localSystems hG hη
  let E : StableHomotopy hC ⥤ ColoursQCoh hm Y := hoToColours hm Y
  have : E.IsEquivalence := isEquivalence_underlyingToColours _
  let F := Functor.FullyFaithful.ofFullyFaithful E
  let := preadditiveColours hm Y
  let := hasShiftColours hm Y
  let : E.CommShift ℤ := (chosenColours hm Y).commShift
  obtain ⟨N, hN⟩ := exists_subsingleton_hom_iff hY (E.obj M)
  let M' : StableHomotopy hC := E.objPreimage N
  let j : E.obj M' ≅ N := E.objObjPreimageIso N
  have h (A) : Subsingleton (A ⟶ E.obj M') ↔ Subsingleton (𝟙_ _ ⟶ A ⊗ E.obj M) :=
    j.homToEquiv.subsingleton_congr.trans (hN A)
  have key : IsEventuallyCoconnective (connectiveSheaves Y) M'.as.as := by
    refine isEventuallyCoconnective_of_evaluations hG hη (M := M') fun x K hK => ?_
    obtain ⟨P, ⟨_⟩⟩ : ∃ P, Nonempty (ExactPairing (E.obj K) P) :=
      (isDualisable_iff_exactPairing (C := qcohMonoidal hm Y)).1
        ((hY.2.2 _).1 ((StableHomotopy.isCardinalCompact_iff hY.2.1.2.1 K.as.as).2 hK))
    let K' : StableHomotopy hC := E.objPreimage P
    let p : E.obj K' ≅ P := E.objObjPreimageIso P
    have : ExactPairing (E.obj K) (E.obj K') := exactPairingCongrRight p
    have hK' : factorsFiniteSums.{u} _ K' := by
      have := BraidedCategory.exactPairing_swap (E.obj K) (E.obj K')
      exact (StableHomotopy.isCardinalCompact_iff hY.2.1.2.1 K'.as.as).1 ((hY.2.2 _).2
        ((isDualisable_iff_exactPairing (C := qcohMonoidal hm Y)).2 ⟨E.obj K, ⟨this⟩⟩))
    obtain ⟨b, hb⟩ := hM x K' hK'
    refine ⟨b, fun V c hc i hi => ?_⟩
    obtain ⟨V', -, hV'⟩ := exists_exactPairing_of_isRepresentationClass hη V
    obtain ⟨χ, hχ, -⟩ := exists_representationClass hη
    obtain ⟨o, rfl⟩ : ∃ o : sheafColours BG, toSkeleton o = c := Quotient.exists_rep c
    obtain ⟨o', ho'⟩ : ∃ o' : sheafColours BG, toSkeleton o' = χ V' := Quotient.exists_rep _
    obtain ⟨_⟩ := hV' (x := o) (x' := o') hc (ho' ▸ hχ V')
    let e := LanglandsSpectral.colourPullback (evaluationAt x BG)
    let _ := Functor.Monoidal.mapExactPairing e o o'
    have hK (i : ℤ) (A B : StableHomotopy hC) (w : sheafColours BG) :
        Subsingleton (A⟦i⟧ ⟶ (tensorClass (pullbackClass (evaluationAt x BG) (toSkeleton w))).obj
          B) ↔ Subsingleton ((E.obj A)⟦i⟧ ⟶ E.obj B ⊗ e.obj w) := by
      obtain ⟨t⟩ := nonempty_toSheafColours_comp_tensorRight_iso (e.obj w)
      rw [toSkeleton_colourPullback] at t
      exact (F.homEquiv.trans (((E.commShiftIso i).app A).homCongr
        (t.app B).symm)).subsingleton_congr
    exact (hK i K M' o).2 ((subsingleton_shift_hom_iff h _ (E.obj K') _ (e.obj o') i).2
      ((hK (-i) K' M o').1 (hb V' _ (ho' ▸ hχ V') i hi)))
  obtain ⟨n, hn⟩ := exists_mem_connectiveFrom_of_dual hY.1 (M := M.as.as) (M' := M'.as.as) h key
  exact ⟨-n, (mem_connectiveFrom_iff hT).1 (by rwa [neg_neg])⟩

end SatakeTheory.MainEquivalence

end
