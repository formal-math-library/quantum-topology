import Canon.Lemmas.InfinityCat.Proofs.IndCompletionGenerators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.GysinOperators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SingleLabel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantFunctions
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.SchemeDetermined
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.RegularSection

/-!
# Maps of sheaves of representations for one label

Let `B` be the classifying stack of a connected reductive group, and `K` a prestack with constant
functions, as the de Rham stack of a curve.  The trivial representation is a direct summand of the
regular one, and maps to the sheaf of the latter are maps to the unit on the trivial torsor.  So the
maps from a sheaf of representations to the unit are the same on `B` and on `B × K`.  With duals,
this holds for all maps between sheaves of representations.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Proposition 3.21.

## Main results

* `SatakeTheory.MainEquivalence.bijective_colourPullback`: maps on the product.
* `SatakeTheory.MainEquivalence.exists_map_whiskerRight_eq`: maps for one label.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement SatakeTheory.Tori
  SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

section Shift

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback commShiftRightColours
  commShiftToColours

/-- Products with a constant shift of the unit are an equivalence. -/
theorem isEquivalence_tensorRight_constantColour {k : Type u} [Field k] [CharZero k]
    (Y : Prestack k) {ℓ : sheafColours (point k)} {n : ℤ}
    (i : ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦n⟧)) :
    (tensorRight ((constantColour Y).obj ℓ)).IsEquivalence := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm (point k)
  let T := CoarseFunctor.toColours hm (point k)
  let F := pullbackColourMap hm (toPoint Y)
  let L : ColoursQCoh hm (point k) := ℓ
  let j : L ≅ T.obj ((unitObject (point k))⟦n⟧) := i
  let e : F.obj L ≅ (𝟙_ (ColoursQCoh hm Y))⟦n⟧ :=
    F.mapIso (j ≪≫ (T.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso u) ≪≫
      (F.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso F).symm
  have := isEquivalence_tensorRight_shift_unit (C := ColoursQCoh hm Y) n
  exact Functor.isEquivalence_of_iso ((curriedTensor (ColoursQCoh hm Y)).flip.mapIso e.symm)

end Shift

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {B K Y : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (hH : HopfAlgebra.IsReductive k H)
  (hη : IsClassifyingStack k H η)

include hH hη

section Product

variable {q : Y ⟶ B} {p : Y ⟶ K} (h : IsPointwiseEquivalence (prod.lift q p))
  (hK : HasConstantFunctions K) {U U' : FDComod.{u, u} k H} {A A' : sheafColours B}
  (hA : IsRepresentationClass η (degreeZero U) (toSkeleton A))

include h hK hA

/-- Maps from a sheaf of representations to the unit. -/
theorem bijective_colourPullback_to_unit :
    Function.Bijective ((colourPullback q).map : (A ⟶ 𝟙_ _) → _) := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs⟩ := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated k) η
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm B).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := h.isEquivalence_qcohHo_map
  have hg := (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  -- maps to the regular representation
  obtain ⟨α, hα⟩ := exists_universal_regular hG hπ hs hGR hg
  have e : prod.lift (prod.fst B K) (prod.snd B K) = 𝟙 _ := prod.hom_ext
    ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
    ((prod.lift_snd _ _).trans (Category.id_comp _).symm)
  obtain ⟨-, hv⟩ := exists_universal_section hα hη hπ (s := prod.lift (toPoint K ≫ π) (𝟙 K))
    (v := prod.fst B K) (t := prod.snd B K) (by rw [e, sheafPullback_id]; infer_instance)
    (eqToIso (by rw [e, sheafPullback_id, Functor.id_comp]))
  have hq : sheafPullback q = sheafPullback (prod.fst B K) ⋙ sheafPullback (prod.lift q p) := by
    rw [← sheafPullback_comp, prod.lift_fst]
  have hB := Operators.isEquivalence_underlyingToColours (qcohMonoidal hm B)
  have hY := Operators.isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  have hsq := @Functor.bijective_map_iff_of_square _ _ _ _ _ _ _ _ _ _ _ _ hB.full hB.faithful
    hY.full hY.faithful (toSheafColoursIso q)
  let Ψ : Comod.{u, u, u} k H ⥤ sheafColours B := representationSheaf (hm := hm) hG
  have key (V : Comod.{u, u, u} k H) : Function.Bijective ((colourPullback q).map :
      (Ψ.obj V ⟶ Ψ.obj ((Comod.cofree k H).obj (ModuleCat.of k k))) → _) := by
    refine (hsq _ _).1 ?_
    change Function.Bijective ((sheafPullback q).map : (_ ⟶ _) → _)
    rw [hq]
    exact (Functor.FullyFaithful.ofFullyFaithful
      (sheafPullback (prod.lift q p))).homEquiv.bijective.comp (hv _
        (bijective_pullback_value hG hπ hs hGR hg (hK _ (isLineBundle_structureSheaf _).1) V))
  -- the trivial representation is a direct summand
  obtain ⟨V, ⟨e⟩, ⟨j⟩⟩ := exists_iso_unit_representationColours (D := qcohMonoidal hm B)
    (isSymMonFunctor_toSections_comp hG)
  have := injective_comod hH V
  let r : Retract V ((Comod.cofree k _).obj (ModuleCat.of k k)) :=
    { i := Comod.coactHom k _ V ≫ (Comod.cofree k _).map e.hom
      r := (Comod.cofree k _).map e.inv ≫ Injective.factorThru (𝟙 V) (Comod.coactHom k _ V)
      retract := by rw [Category.assoc, Iso.map_hom_inv_id_assoc, Injective.comp_factorThru] }
  obtain ⟨i⟩ := nonempty_iso_representationSheaf (hm := hm) hG U
  obtain ⟨i'⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    (hA.unique hη (isRepresentationClass_complexSheaf hs hG.1 hGR _))
  exact InfinityCat.bijective_map_of_retract _ (.ofIso (i' ≪≫ i.symm))
    ((Retract.ofIso (j.symm ≪≫ (representationColoursIso hG).symm.app V)).trans (r.map Ψ)) (key _)

/-- **Maps between sheaves of representations** are the same on a product with a prestack with
constant functions. -/
theorem bijective_colourPullback
    (hA' : IsRepresentationClass η (degreeZero U') (toSkeleton A')) :
    Function.Bijective ((colourPullback q).map : (A ⟶ A') → _) := by
  obtain ⟨W, -, hW⟩ := exists_exactPairing_of_isRepresentationClass hη U'
  obtain ⟨c, hc, -, hmul⟩ := exists_isRepresentationClass hη
  obtain ⟨y, hy⟩ := exists_toSkeleton_eq fun _ : Unit => c (degreeZero W)
  have := (hW hA' (x' := y ()) (hy () ▸ hc _)).some
  refine Canon.bijective_map_of_exactPairing (colourPullback q) A A' (y ())
    (bijective_colourPullback_to_unit hH hη h hK (U := W ⊗ U) ?_)
  rw [Skeleton.toSkeleton_tensorObj, hy, hA.unique hη (hc _), ← hmul _ _ (degreeZero (W ⊗ U))
    (nonempty_tensorPoint_iso rfl rfl rfl (LinearEquiv.refl k _) fun x y => rfl)]
  exact hc _

end Product

/-- **The sheaves of representations for one label have no other maps** than those of the
representations, and this is so after a twist by a shift of the unit. -/
theorem exists_map_whiskerRight_eq {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {V : FDComod.{u, u} k H ⥤ sheafColours B} [V.Full]
    (hV : ∀ U, IsRepresentationClass η (degreeZero U) (toSkeleton (V.obj U)))
    {ℓ : sheafColours (point k)} {n : ℤ}
    (i : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦n⟧))) {M N : FDComod.{u, u} k H}
    (x : (labelValues X V).obj M ⊗ (constantColour _).obj ℓ ⟶
      (labelValues X V).obj N ⊗ (constantColour _).obj ℓ) :
    ∃ w : M ⟶ N, (labelValues X V).map w ▷ (constantColour _).obj ℓ = x := by
  obtain ⟨i⟩ := i
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  obtain ⟨z⟩ := nonempty_tuplePoint X (Labels.{u} 0)
  let : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  have := isEquivalence_tensorRight_constantColour (spreadPrestack X B (Labels.{u} 0)) i
  obtain ⟨y, rfl⟩ := (tensorRight ((constantColour (spreadPrestack X B (Labels.{u} 0))).obj
    ℓ)).map_surjective x
  obtain ⟨g, rfl⟩ := (bijective_colourPullback hH hη
    (isPointwiseEquivalence_entryValue X hη.2.1 (κ := Labels.{u} 0))
    (.of_isDeterminedAt (isDeterminedAt_tuplesDeRham z)) (hV M) (hV N)).2 y
  obtain ⟨w, rfl⟩ := V.map_surjective g
  exact ⟨w, rfl⟩

end SatakeTheory.MainEquivalence

end
