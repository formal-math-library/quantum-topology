import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.DualisableDetecting
import Canon.Lemmas.DerivedGeometry.PerfectStacks.QuotientCompactObjects
import Canon.Lemmas.DerivedGeometry.PerfectStacks.QuotientTwists
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.QuotientDetection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.QuotientInputs

/-!
# Quotient stacks of perfect atlases are perfect

Let a quotient stack `X/G` have affine diagonal and let the trivial torsor be affine over
`pt/G`.  If `X` is perfect and pullbacks of objects with duals generate its sheaves, then `X/G`
is perfect: representations of `G` twist these objects into compact generators with duals, and a
sheaf with perfect pullback is compact.

See more: BFN, Proposition 3.21 and Corollary 3.22.

## Main results

* `DerivedGeometry.IsQuotientStack.isPerfectStack`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open CategoryTheory.CartesianMonoidalCategory (lift)
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open scoped Cardinal

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open _root_.DerivedGeometry.PerfectStacks

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X Z : Prestack k}

section Atlas

variable [HasShift (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X))) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)))]
  [Preadditive (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)))]
  [∀ n : ℤ, (shiftFunctor
    (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X))) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X))) ℤ]
  [HasZeroObject (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))]
  [∀ n : ℤ, (shiftFunctor
    (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X))) n).Additive]
  [Pretriangulated (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))]
  (LX : hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)) ⥤
    Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))
  [LX.CommShift ℤ] [LX.IsTriangulated] (hLX : LX = underlyingToColours (Prestack.qcohMonoidal hm X))
  (hX : Prestack.IsPerfectStack X)

include hLX hX in
/-- On a perfect stack an object with a dual is compact in the monoidal homotopy category. -/
theorem Prestack.IsPerfectStack.factorsFiniteSums_of_exactPairing
    [HasCoproducts.{u} (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))]
    (N N' : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))
    [ExactPairing N N'] : factorsFiniteSums.{u} _ N := by
  have := (Prestack.isStableCategory_qcoh X).quasicategory
  have : LX.IsEquivalence := hLX ▸ isEquivalence_underlyingToColours _
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (Prestack.isCocomplete_qcoh X)
  let adjL : LX ⊣ LX.inv := LX.asEquivalence.toAdjunction
  have : LX.inv.Additive := adjL.right_adjoint_additive
  let : Preadditive
      ((truncation 2).obj (underlyingSSet (Prestack.qcohMonoidal hm X))).HomotopyCategory :=
    ‹Preadditive (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)))›
  have : HasZeroObject
      ((truncation 2).obj (underlyingSSet (Prestack.qcohMonoidal hm X))).HomotopyCategory :=
    ‹HasZeroObject (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)))›
  obtain ⟨v, hv⟩ := exists_fibreObj_eq (Prestack.qcohMonoidal hm X) N.1 N.2
  obtain rfl : N = (underlyingToColours _).obj (hoObj v) := Subtype.ext hv.symm
  have hv' : InfinityCat.IsDualisable (Prestack.qcohProj X) v :=
    (isDualisable_iff_exactPairing (C := Prestack.qcohMonoidal hm X)).2 ⟨N', ⟨inferInstance⟩⟩
  rw [← hLX]
  exact factorsFiniteSums_of_fullyFaithful (F := LX.inv)
    ((factorsFiniteSums.{u} _).prop_of_iso (LX.asEquivalence.unitIso.app (hoObj v))
      (StableGeneration.factorsFiniteSums_of_isCardinalCompact
        (C := underlyingSSet (Prestack.qcohMonoidal hm X)) (Prestack.isCocomplete_qcoh X)
        ((hX.2.2.1 v).2 hv')))

omit [Quasicategory (DGAlgebra k)] in
include hX in
/-- A sheaf with perfect values pulls back to a dualisable one on a perfect atlas. -/
theorem Prestack.IsPerfectStack.isDualisable_pullback (q : X ⟶ Z)
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hx : Prestack.IsPerfectObject Z x) :
    InfinityCat.IsDualisable (Prestack.qcohProj X) ((Prestack.underlyingPullback q).app _ x) := by
  refine (hX.2.2.2 _).2 fun y => ?_
  have h := congrArg
    (fun F : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ moduleFamily k => F.app (op ⦋0⦌) x.1)
    (Prestack.pullback_evaluation_ι q y)
  have hy := hx ((Prestack.dgPointsMap q).app _ y)
  rw [← h] at hy
  exact hy

variable [∀ M : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)),
    (MonoidalCategory.tensorRight M).CommShift ℤ] {q : X ⟶ Z}
  [HasShift (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z))) ℤ]
  [Preadditive (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z)))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))) ℤ]
  [HasZeroObject (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))]
  [∀ n : ℤ, (shiftFunctor
    (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))) n).Additive]
  [Pretriangulated (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))]
  [MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))]
  [∀ M : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)),
    (tensorLeft M).CommShift ℤ]
  [∀ M : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)),
    (tensorLeft M).IsTriangulated]
  (LZ : hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z)) ⥤
    Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))
  [LZ.CommShift ℤ] [LZ.Additive] (hLZ : LZ = underlyingToColours (Prestack.qcohMonoidal hm Z))
  [(Prestack.pullbackColourMap hm q).CommShift ℤ] [(Prestack.pullbackColourMap hm q).Additive]
  (φ : SuspensionIso (underlyingSSet (Prestack.qcohMonoidal hm Z))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z))) (1 : ℤ)))
  {Γ : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)) ⥤
    Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))}
  (adj : Prestack.pullbackColourMap hm q ⊣ Γ)
  {A : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))}
  [(MonoidalCategory.tensorRight A).CommShift ℤ] (proj : Prestack.pullbackColourMap hm q ⋙ Γ ≅
    MonoidalCategory.tensorRight A)

include hLX hX hLZ adj proj φ in
/-- **A sheaf on the quotient with dualisable pullback is compact.** -/
theorem Prestack.isCardinalCompact_of_isDualisable_pullback
    (hone : ObjectProperty.triangEnvelope (fun I => ∃ W, Nonempty (I ≅ W ⊗ A))
      (𝟙_ (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))))
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : InfinityCat.IsDualisable (Prestack.qcohProj X)
      ((Prestack.underlyingPullback q).app _ x)) :
    SSet.IsCardinalCompact.{u} ℵ₀ x := by
  let DX := Prestack.qcohMonoidal hm X
  let DZ := Prestack.qcohMonoidal hm Z
  have hstZ : IsStableCategory (underlyingSSet DZ) := Prestack.isStableCategory_qcoh Z
  have hcoZ : SSet.IsCocomplete.{u} (underlyingSSet DZ) := Prestack.isCocomplete_qcoh Z
  have := hstZ.quasicategory
  have := (Prestack.isStableCategory_qcoh X).quasicategory
  have : LX.IsEquivalence := hLX ▸ isEquivalence_underlyingToColours DX
  have : LZ.IsEquivalence := hLZ ▸ isEquivalence_underlyingToColours DZ
  let adjX : LX ⊣ LX.inv := LX.asEquivalence.toAdjunction
  let _ : LX.inv.CommShift ℤ := adjX.rightAdjointCommShift ℤ
  have : LX.inv.Additive := adjX.right_adjoint_additive
  obtain ⟨T, hT⟩ := exists_tensorProduct DZ
  obtain ⟨d, ⟨pd⟩⟩ := (isDualisable_iff_exactPairing (C := DX)).1 hx
  let f₀ := (hoFunctor.map (Prestack.underlyingPullback q)).toFunctor
  let e₀ : LZ ⋙ Prestack.pullbackColourMap hm q ≅ f₀ ⋙ LX :=
    Functor.isoWhiskerRight (eqToIso hLZ) _ ≪≫
      underlyingToColoursIso (C := DZ) (D := DX) (Prestack.isSymMonFunctor_pullback hm q) ≪≫
      Functor.isoWhiskerLeft _ (eqToIso hLX.symm)
  let adj' : LX.inv ⊣ LX := LX.asEquivalence.symm.toAdjunction
  refine isCardinalCompact_aleph0_of_pullback (C := underlyingSSet DZ)
    (D := underlyingSSet DX) φ hstZ (hasColimitsOfShape_of_isCocomplete hcoZ fun _ =>
      inferInstance) (U := LZ)
    (fun K hK _ => (preservesSmallColimits_iff _).1
      (Prestack.preservesSmallColimits_underlyingPullback_field q) K hK)
    (q := Prestack.pullbackColourMap hm q ⋙ LX.inv)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₀ LX.inv ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft f₀ LX.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)
    (adj.comp adj')
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight LX.asEquivalence.counitIso Γ ≪≫ Functor.leftUnitor _) ≪≫ proj)
    hone (fun W => ?_) fun n z hz => ?_
  · obtain ⟨b, hb⟩ := exists_fibreObj_eq DZ W.1 W.2
    obtain rfl : W = objColour b := Subtype.ext hb.symm
    obtain ⟨i⟩ := nonempty_tensorRight_iso hT b
    exact ⟨lift (𝟙 (underlyingSSet DZ)) (SSet.const b) ≫ T, fun K hK _ =>
      (preservesSmallColimits_iff _).1
        ((Prestack.preservesColimitsInEachVariable_qcoh_of_field hm Z hT).1 b) K hK,
      ⟨hLZ ▸ i⟩⟩
  · obtain ⟨e⟩ := hz
    let w := (underlyingToColours DX).obj (hoObj ((Prestack.underlyingPullback q).app _ x))
    have : ExactPairing w d := pd
    obtain ⟨d', ⟨_⟩⟩ := InfinityCat.Operators.exists_exactPairing_shift (W := w) (W' := d) n
    refine (hX.2.2.1 z).2 ((isDualisable_iff_exactPairing (C := DX)).2 ⟨d', ⟨?_⟩⟩)
    exact exactPairingCongrLeft ((eqToIso hLX.symm).app (hoObj z) ≪≫
      LX.mapIso e ≪≫ (LX.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso ((eqToIso hLX).app (f₀.obj (hoObj x)) ≪≫
        (Iso.refl w : _ ≅ w)))

end Atlas

section Assembly

variable [HasShift (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X))) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)))]
  [Preadditive (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)))]
  [∀ n : ℤ, (shiftFunctor
    (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X))) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X))) ℤ]
  [HasZeroObject (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))]
  [∀ n : ℤ, (shiftFunctor
    (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X))) n).Additive]
  [Pretriangulated (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))]
  (LX : hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X)) ⥤
    Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))
  [LX.CommShift ℤ] [LX.IsTriangulated] (hLX : LX = underlyingToColours (Prestack.qcohMonoidal hm X))
  (hX : Prestack.IsPerfectStack X)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {q : X ⟶ Z}
  (φX : SuspensionIso (underlyingSSet (Prestack.qcohMonoidal hm X))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X))) (1 : ℤ)))
  (hdX : ∀ T : Triangle (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm X))),
    T ∈ distTriang _ ↔ IsCofiberTriangle φX T)
  [HasCoproducts.{u} (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))]
  [∀ M : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)),
    (MonoidalCategory.tensorRight M).CommShift ℤ]
  [LocallySmall.{u} (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)))]

include hLX hX hdX in
/-- **A quotient stack of a perfect atlas is perfect**, if pullbacks of objects with duals
generate the sheaves on the atlas. -/
theorem IsQuotientStack.isPerfectStack (hq : IsQuotientStack k H q)
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      IsAffineMorphism (altSlice.forget
        (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)))
    (hdiag : HasAffineDiagonal Z.proj) {κ : Type u}
    (G : κ → Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))
    (hG : ∀ a, ∃ d, Nonempty (ExactPairing (G a) d))
    (hgen : ∀ N, (∀ a (n : ℤ) (f : ((Prestack.pullbackColourMap hm q).obj (G a))⟦n⟧ ⟶ N), f = 0) →
      IsZero N) :
    Prestack.IsPerfectStack Z := by
  let DX := Prestack.qcohMonoidal hm X
  let DZ := Prestack.qcohMonoidal hm Z
  have hstX : IsStableCategory (underlyingSSet DX) := Prestack.isStableCategory_qcoh X
  have hstZ : IsStableCategory (underlyingSSet DZ) := Prestack.isStableCategory_qcoh Z
  have hcoZ : SSet.IsCocomplete.{u} (underlyingSSet DZ) := Prestack.isCocomplete_qcoh Z
  have := hstX.quasicategory
  have := hstZ.quasicategory
  have hTZ : ∀ T, DZ.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T :=
    fun _ hT => Prestack.preservesColimitsInEachVariable_qcoh_of_field hm Z hT
  obtain ⟨_, _, _, _, _, φ, htriho, hd⟩ :=
    exists_isTriangulated_hoFunctor (underlyingSSet DZ) hstZ
  obtain ⟨_, _, _, _, _, _, _, LZ, _, hLZ, hLt, hXt, hcop, hJ, htri⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoZ hTZ hstZ.exists_zero φ hd
  have := htri htriho
  have := hLt
  have := hXt
  have := hcop
  have := hJ
  have : LX.IsEquivalence := hLX ▸ isEquivalence_underlyingToColours DX
  have : LZ.IsEquivalence := hLZ ▸ isEquivalence_underlyingToColours DZ
  let CZ := Colours (isOperatorCategory_homotopyIndex DZ)
  let _ : ∀ M : CZ, (tensorLeft M).CommShift ℤ := fun M =>
    Functor.CommShift.ofIso (BraidedCategory.tensorLeftIsoTensorRight M).symm ℤ
  have : ∀ M : CZ, (tensorLeft M).IsTriangulated := fun M =>
    have := Functor.CommShift.ofIso_compatibility
      (BraidedCategory.tensorLeftIsoTensorRight M).symm ℤ
    Functor.isTriangulated_of_iso (BraidedCategory.tensorLeftIsoTensorRight M).symm
  have : ∀ (M : CZ) (J : Type u), Limits.PreservesColimitsOfShape (Discrete J) (tensorLeft M) :=
    fun M J =>
      preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M).symm
  obtain ⟨Γ, adj, ⟨proj⟩⟩ := hq.exists_iso_tensorRight hm hBG
  obtain ⟨_, _, _⟩ := exists_isTriangulated_colourMap (C := DZ) (D := DX) LZ hLZ LX hLX
    (Prestack.isSymMonFunctor_pullback hm q) φ hd φX hdX hstZ.exists_zero hstX.exists_zero hcoZ
    (Prestack.preservesSmallColimits_underlyingPullback_field q)
  obtain ⟨hone, ι, V, Vd, _, hV, hA⟩ :=
    hq.exists_quotient_inputs hm LZ hLZ φ hd hBG adj
  obtain ⟨σ, T, hT, hTdet⟩ := exists_dualisable_twists adj proj hone
    (hq.isZero_of_isZero_pullback hm) exists_exactPairing_shift_unit
    (fun N N' _ => hX.factorsFiniteSums_of_exactPairing hm LX hLX N N') G hG hgen V Vd hV hA
  have hcpt : ∀ x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌,
      InfinityCat.IsDualisable (Prestack.qcohProj X) ((Prestack.underlyingPullback q).app _ x) →
        SSet.IsCardinalCompact.{u} ℵ₀ x := fun x hx =>
    Prestack.isCardinalCompact_of_isDualisable_pullback hm LX hLX hX LZ hLZ φ adj proj hone hx
  obtain ⟨hcg, hcd⟩ := compactlyGenerated_of_dualisable_detecting (C := DZ) hstZ hcoZ hTZ
    (fun z hz => hcpt z (isDualisable_map (C := DZ) (D := DX)
      (Prestack.isSymMonFunctor_pullback hm q) (isDualisable_iff_exactPairing.2 ⟨𝟙_ _, by
        obtain ⟨j⟩ := nonempty_objColour_iso_unit hz
        exact ⟨exactPairingCongrLeft j⟩⟩)))
    T hT (fun s M => small_hom_of_envelope adj proj hone (T s) M) hTdet
  exact ⟨hdiag, hcg, hcd, fun x => ⟨Prestack.isPerfectObject_of_isDualisable Z,
    fun hx => (hcd x).1 (hcpt x (hX.isDualisable_pullback q hx))⟩⟩

end Assembly

end SatakeTheory.RankOne.DerivedGeometry

end
