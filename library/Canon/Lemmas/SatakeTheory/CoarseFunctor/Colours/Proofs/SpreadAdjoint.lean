import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.Cocontinuous
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveProjection

/-!
# Functors of sheaves on the spread prestack with cocontinuous right adjoints

Let `B` be the classifying stack of a connected reductive group and let `p` be the projection of the
spread prestack `B_{X^J}` to the tuples of points.  The sheaves on `B_{X^J}` have compact
generators, the pullbacks along `p` of compact crystals on the tuples, tensored with values of
dualisable sheaves on `B` at the entries.  So the right adjoint of a functor of sheaves on `B_{X^J}`
preserves small colimits, as soon as the functor takes pullbacks of compact crystals to compact
objects, and tensor products with values of dualisable sheaves at one entry keep the objects with
compact image.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.prop_of_spreadClass`: induction over the entries.
* `SatakeTheory.CoarseFunctor.exists_pushforward_spread`: pushforward to the tuples of points.
* `SatakeTheory.CoarseFunctor.exists_generators_spread`,
  `SatakeTheory.CoarseFunctor.isZero_of_isCardinalCompact_spread`: compact generators.
* `SatakeTheory.CoarseFunctor.preservesCoproducts_of_spread`,
  `SatakeTheory.CoarseFunctor.preservesSmallColimits_of_spread`: the right adjoints.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory LanglandsStatement AlgebraicGeometry
  CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick SatakeTheory.Tori
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Induction

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {J : Type u} [Fintype J]

/-- **Induction over the entries**: a property of sheaves on the spread prestack that is kept by
tensor products with values of dualisable sheaves at one entry is kept by those with families of
such values. -/
theorem prop_of_spreadClass {P : ObjectProperty (sheafColours (spreadPrestack X B J))}
    [P.IsClosedUnderIsomorphisms] (hP : ∀ (Z : sheafColours (spreadPrestack X B J)) (j : J)
      (V : sheafColours B), (∃ A, Nonempty (ExactPairing V A)) → P Z →
        P (Z ⊗ (LanglandsSpectral.colourPullback (entryValue X B j)).obj V))
    {V : J → sheafColours B} (hV : ∀ j, ∃ A, Nonempty (ExactPairing (V j) A))
    {Z Z' : sheafColours (spreadPrestack X B J)} (hZ : P Z)
    (h : toSkeleton Z' = toSkeleton Z * spreadClass X fun j => toSkeleton (V j)) : P Z' := by
  classical
  suffices key : ∀ (s : Finset J) Z', toSkeleton Z' =
      toSkeleton Z * ∏ j ∈ s, pullbackClass (entryValue X B j) (toSkeleton (V j)) → P Z' from
    key _ Z' h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Z' h
    obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (h.trans (mul_one _))
    exact P.prop_of_iso e.symm hZ
  | insert j s hj ih =>
    intro Z' h
    obtain ⟨x, hx⟩ := exists_toSkeleton_eq fun _ : Unit =>
      toSkeleton Z * ∏ j ∈ s, pullbackClass (entryValue X B j) (toSkeleton (V j))
    obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (h.trans (show _ = toSkeleton
        (x () ⊗ (LanglandsSpectral.colourPullback (entryValue X B j)).obj (V j)) by
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, hx, Finset.prod_insert hj,
        mul_assoc, mul_comm (pullbackClass _ _)]))
    exact P.prop_of_iso e.symm (hP _ j _ (hV j) (ih _ (hx ())))

end Induction

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Every object of the monoidal homotopy category is a sheaf. -/
theorem exists_hoToColours_eq {T : Prestack k} (N : ColoursQCoh hm T) :
    ∃ b : (QCoh T : SSet.{u + 1}) _⦋0⦌, (hoToColours hm T).obj (hoObj b) = N :=
  let ⟨b, hb⟩ := exists_fibreObj_eq (qcohMonoidal hm T) N.1 N.2
  ⟨b, Subtype.ext hb⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B)) {J : Type u} [Fintype J] [Nonempty J]

include hη hH hL

/-- **Pushforward to the tuples of points** preserves coproducts. -/
theorem exists_pushforward_spread :
    ∃ S : ColoursQCoh hm (spreadPrestack X B J) ⥤ ColoursQCoh hm (tuplesDeRham X J),
      Nonempty (pullbackColourMap hm (spreadProj X B J) ⊣ S) ∧
        ∀ I : Type u, PreservesColimitsOfShape (Discrete I) S := by
  obtain ⟨G, adj, hG, -⟩ := exists_cocontinuous_pushforward_reductive (X := X) (J := J) hη hH hL hm
  obtain ⟨R, ⟨adjR⟩, -⟩ := exists_adjunction_homotopyColours
    (C := qcohMonoidal hm (tuplesDeRham X J)) (D := qcohMonoidal hm (spreadPrestack X B J))
    (isSymMonFunctor_pullback hm (spreadProj X B J)) adj
  exact ⟨R, ⟨adjR⟩, fun I => preservesCoproducts_colourRightAdjoint
    (C := qcohMonoidal hm (tuplesDeRham X J)) (D := qcohMonoidal hm (spreadPrestack X B J))
    (isSymMonFunctor_pullback hm (spreadProj X B J)) (isCocomplete_qcoh _) adj hG adjR I⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftRightColours
  commShiftPullback isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  preservesCoproducts_tensorRight Tori.preservesCoproducts_pullbackColourMap

variable {Y : Prestack k} {q : Y ⟶ tuplesDeRham X J} (hq : IsPerfectCover q)

include hq

/-- **Compact generators of the sheaves on the spread prestack**: the pullbacks of compact crystals
on the tuples, tensored with values of dualisable sheaves at the entries. -/
theorem exists_generators_spread :
    ∃ (I : Type u) (G : I → ColoursQCoh hm (spreadPrestack X B J)),
      (∀ i (n : ℤ), ∃ j, Nonempty (G j ≅ (G i)⟦n⟧)) ∧
      (∀ M, (∀ (i : I) (f : G i ⟶ M), f = 0) → IsZero M) ∧
      ∀ i, factorsFiniteSums.{u} _ (G i) ∧ ∃ (P P' : ColoursQCoh hm Y)
        (N : ColoursQCoh hm (tuplesDeRham X J)) (θ : P ⟶ (pullbackColourMap hm q).obj N)
        (V : J → sheafColours B), Nonempty (ExactPairing P P') ∧
          (pullbackColourMap hm q).IsUniversalArrowTo θ ∧
          (∀ j, ∃ A, Nonempty (ExactPairing (V j) A)) ∧
          toSkeleton (G i) = toSkeleton ((pullbackColourMap hm (spreadProj X B J)).obj N) *
            spreadClass X fun j => toSkeleton (V j) := by
  have : Algebra.Smooth k H := hH.1
  have hB := isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨L, x, l₀, h₀, hx, hdet⟩ := exists_dualisable_family hB
  obtain ⟨L', z, hz, hzdet⟩ := exists_dualisable_generators hm hq.isPerfectArtinStack
  let Q := pullbackColourMap hm q
  have : Q.IsRightAdjoint := isRightAdjoint_colourPullback hm hq.isUniversallyLeftAdjointable
  let adjQ := Adjunction.ofIsRightAdjoint Q
  let := adjQ.leftAdjointCommShift ℤ
  let p := pullbackColourMap hm (spreadProj X B J)
  obtain ⟨S, ⟨adjS⟩, hS⟩ := exists_pushforward_spread (hm := hm) (X := X) (J := J) hη hH hL
  -- the classes of dualisable sheaves at the entries
  obtain ⟨O, hO⟩ : ∃ O : (J → L) → ColoursQCoh hm (spreadPrestack X B J), ∀ l, toSkeleton (O l) =
    spreadClass X fun i => toSkeleton (x (l i)) := exists_toSkeleton_eq _
  have hd (l) : ∃ A, Nonempty (ExactPairing (O l) A) := by
    let P : ObjectProperty (sheafColours (spreadPrestack X B J)) := fun Z =>
      ∃ A, Nonempty (ExactPairing Z A)
    have : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨A, ⟨_⟩⟩ => ⟨A, ⟨exactPairingCongrLeft e.symm⟩⟩⟩
    refine prop_of_spreadClass X (P := P) (fun Z j V ⟨A, ⟨_⟩⟩ ⟨Z', ⟨_⟩⟩ => ?_) (fun j => hx (l j))
      (Z := 𝟙_ _) ⟨𝟙_ _, ⟨exactPairingUnit⟩⟩ ((hO l).trans (one_mul _).symm)
    let E := LanglandsSpectral.colourPullback (entryValue X B j)
    let _ := Functor.Monoidal.mapExactPairing E V A
    exact ⟨E.obj A ⊗ Z', ⟨ExactPairing.tensor⟩⟩
  choose O' hO' using hd
  have hO' (l) := (hO' l).some
  let F (l : J → L) := Q.leftAdjoint ⋙ p ⋙ tensorRight (O l)
  let T (l : J → L) := tensorRight (O' l) ⋙ S
  let a₀ (l : J → L) : p ⋙ tensorRight (O l) ⊣ T l :=
    adjS.comp (tensorRightAdjunction (O l) (O' l))
  let a (l : J → L) : F l ⊣ T l ⋙ Q := adjQ.comp (a₀ l)
  have hT (l) (I : Type u) : PreservesColimitsOfShape (Discrete I) (T l) :=
    comp_preservesColimitsOfShape _ _
  have hTQ (l) (I : Type u) : PreservesColimitsOfShape (Discrete I) (T l ⋙ Q) :=
    comp_preservesColimitsOfShape _ _
  have : S.Additive := adjS.right_adjoint_additive
  have hT' (l) : (T l).Additive := (a₀ l).right_adjoint_additive
  refine ⟨(J → L) × L' × ℤ, fun i => (F i.1).obj ((z i.2.1)⟦i.2.2⟧), fun i n =>
      ⟨⟨i.1, i.2.1, i.2.2 + n⟩, ⟨(F i.1).mapIso ((shiftFunctorAdd _ i.2.2 n).app (z i.2.1)) ≪≫
        ((F i.1).commShiftIso n).app _⟩⟩, fun M hM => ?_, fun i => ?_⟩
  · let K := hoToColours hm (spreadPrestack X B J)
    have : K.IsEquivalence := isEquivalence_underlyingToColours _
    have hG (l) : IsZero ((T l).obj M) := by
      refine hq.isZero hm (hzdet _ fun i n f => ?_)
      obtain ⟨g, rfl⟩ := ((a l).homEquiv _ _).surjective f
      rw [hM ⟨l, i, n⟩ g, (a l).homEquiv_unit, (T l ⋙ Q).map_zero, comp_zero]
    refine (isZero_obj_of_isEquivalence K (isZero_of_spreadFunctor X hB hη.2.1 hx hdet h₀
      (Z := K.objPreimage M) fun l N => ⟨fun f g => K.map_injective ?_⟩)).of_iso
        (K.objObjPreimageIso M).symm
    obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso (O l)
    rw [hO] at i
    let e : (p ⋙ tensorRight (O l)).obj ((hoToColours hm _).obj N) ≅
        K.obj ((spreadFunctor X fun i => toSkeleton (x (l i))).obj N) :=
      whiskerRightIso ((Tori.hoToColoursSquare hm (spreadProj X B J)).app N).symm (O l) ≪≫ i.app _
    exact (cancel_epi e.hom).1 ((cancel_mono (K.objObjPreimageIso M).hom).1
      (((a₀ l).homEquiv _ _).injective ((hG l).eq_of_tgt _ _)))
  · obtain ⟨P, ⟨e⟩⟩ := hz i.2.1 i.2.2
    exact ⟨factorsFiniteSums_obj (a i.1) (factorsFiniteSums_of_exactPairing
      hq.isPerfectArtinStack _ P), _, P, _, adjQ.unit.app _, fun j => x (i.1 j), ⟨e⟩,
        adjQ.isUniversalArrowTo_unit _, fun j => hx (i.1 j),
        (Skeleton.toSkeleton_tensorObj _ _).trans (congrArg (_ * ·) (hO i.1))⟩

omit [Quasicategory (DGAlgebra k)] in
/-- **Compact sheaves detect zero** on the spread prestack. -/
theorem isZero_of_isCardinalCompact_spread {M : qcohHo.obj (op (spreadPrestack X B J))}
    (hM : ∀ x : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} Cardinal.aleph0 x → Subsingleton (hoObj x ⟶ M)) : IsZero M := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨I, G, -, hdet, hG⟩ := exists_generators_spread (hm := hm) hη hH hL hq
  let K := hoToColours hm (spreadPrestack X B J)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  have key {N : ColoursQCoh hm (spreadPrestack X B J)} (hN : factorsFiniteSums.{u} _ N) :
      Subsingleton (N ⟶ K.obj M) := by
    obtain ⟨b, rfl⟩ := exists_hoToColours_eq N
    have := hM b (isCardinalCompact_of_factorsFiniteSums hN)
    exact (K.map_surjective.subsingleton : Subsingleton (K.obj (hoObj b) ⟶ K.obj M))
  refine (hdet (K.obj M) fun i f => ?_).of_full_of_faithful_of_isZero K M
  have := key (hG i).1
  exact Subsingleton.elim _ _

/-- **Right adjoints of functors of sheaves on the spread prestack preserve coproducts** if the
functors take enough objects to compact ones. -/
theorem preservesCoproducts_of_spread {D : Type*} [Category* D] [Preadditive D]
    [HasCoproducts.{u} D] {Φ : ColoursQCoh hm (spreadPrestack X B J) ⥤ D}
    {R : D ⥤ ColoursQCoh hm (spreadPrestack X B J)} (adj : Φ ⊣ R)
    (h₁ : ∀ (P P' : ColoursQCoh hm Y) [ExactPairing P P'] (N : ColoursQCoh hm (tuplesDeRham X J))
      (θ : P ⟶ (pullbackColourMap hm q).obj N), (pullbackColourMap hm q).IsUniversalArrowTo θ →
        factorsFiniteSums.{u} D (Φ.obj ((pullbackColourMap hm (spreadProj X B J)).obj N)))
    (h₂ : ∀ (Z : ColoursQCoh hm (spreadPrestack X B J)) (j : J) (V : ColoursQCoh hm B),
      (∃ A, Nonempty (ExactPairing V A)) → factorsFiniteSums.{u} D (Φ.obj Z) →
        factorsFiniteSums.{u} D (Φ.obj (Z ⊗ (pullbackColourMap hm (entryValue X B j)).obj V)))
    (I : Type u) : PreservesColimitsOfShape (Discrete I) R := by
  obtain ⟨ι, G, hshift, hdet, hG⟩ := exists_generators_spread (hm := hm) hη hH hL hq
  have : R.Additive := by
    have := hasFiniteCoproducts_of_hasCoproducts.{u} D
    have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := D)
    have := adj.rightAdjoint_preservesLimits
    have : R.IsRightAdjoint := adj.isRightAdjoint
    exact Functor.additive_of_preserves_binary_products R
  refine preservesCoproducts_of_compact.{u} adj G hshift hdet (fun i => (hG i).1) (fun i => ?_) I
  obtain ⟨-, P, P', N, θ, V, ⟨_⟩, hθ, hV, h⟩ := hG i
  exact prop_of_spreadClass X (P := (factorsFiniteSums.{u} D).inverseImage Φ) h₂ hV
    (h₁ P P' N θ hθ) h

/-- **Right adjoints of functors of sheaves on the spread prestack preserve small colimits** if the
functors take enough objects to compact ones. -/
theorem preservesSmallColimits_of_spread {C D : SSet.QCat.{u + 1}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (hD : IsStableCategory D.obj)
    (hDc : SSet.IsCocomplete.{u} D.obj)
    {E : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) ⟶ C.obj} (hE : IsEquivalence E)
    (h₁ : ∀ (P P' : ColoursQCoh hm Y) [ExactPairing P P']
      (N : (QCoh (tuplesDeRham X J) : SSet.{u + 1}) _⦋0⦌)
      (θ : P ⟶ (pullbackColourMap hm q).obj ((hoToColours hm _).obj (hoObj N))),
      (pullbackColourMap hm q).IsUniversalArrowTo θ → SSet.IsCardinalCompact.{u} Cardinal.aleph0
        ((underlyingPullback (spreadProj X B J) ≫ E ≫ F.hom).app _ N))
    (h₂ : ∀ (Z Z' : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) _⦋0⦌) (j : J)
      (V : ColoursQCoh hm B), (∃ A, Nonempty (ExactPairing V A)) →
        sheafClass Z' = sheafClass Z * pullbackClass (entryValue X B j) (toSkeleton V) →
          SSet.IsCardinalCompact.{u} Cardinal.aleph0 ((E ≫ F.hom).app _ Z) →
            SSet.IsCardinalCompact.{u} Cardinal.aleph0 ((E ≫ F.hom).app _ Z')) :
    SSet.PreservesSmallColimits.{u} G.hom := by
  have := D.property
  have := C.property
  have : Quasicategory (QCoh (spreadPrestack X B J) : SSet.{u + 1}) := quasicategory_qcoh _
  refine preservesSmallColimits_of_hoFunctor adj
    (isStableCategory_of_isEquivalence hE (isStableCategory_qcoh _)) hD
    (FurtherTheory.hasSmallColimits_of_isEquivalence hE (isCocomplete_qcoh _)) hDc fun I => ?_
  obtain ⟨_, _, _, _, _, -, -⟩ := exists_isTriangulated_hoFunctor _ hD
  have : HasCoproducts.{u} (hoFunctor.obj D.obj) := DiscreteDiagram.hasCoproducts.{u, u + 1} hDc
  let K := hoToColours hm (spreadPrestack X B J)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  let E' : hoFunctor.obj (QCoh (spreadPrestack X B J) : SSet.{u + 1}) ⥤ hoFunctor.obj C.obj :=
    (hoFunctor.map E).toFunctor
  have : E'.IsEquivalence := isEquivalence_hoFunctor_map hE
  let F' : hoFunctor.obj C.obj ⥤ hoFunctor.obj D.obj := (hoFunctor.map F.hom).toFunctor
  let G' : hoFunctor.obj D.obj ⥤ hoFunctor.obj C.obj := (hoFunctor.map G.hom).toFunctor
  let a : F' ⊣ G' := adj.homotopyCategoryAdjunction
  let a' : K.inv ⋙ E' ⋙ F' ⊣ (G' ⋙ E'.inv) ⋙ K :=
    K.asEquivalence.symm.toAdjunction.comp (E'.asEquivalence.toAdjunction.comp a)
  have t (Z : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) _⦋0⦌) :
      (K.inv ⋙ E' ⋙ F').obj (K.obj (hoObj Z)) ≅ hoObj ((E ≫ F.hom).app _ Z) :=
    (E' ⋙ F').mapIso (K.asEquivalence.unitIso.symm.app (hoObj Z))
  have hc (Z) := isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hD hDc
    ((E ≫ F.hom).app _ Z)
  have : PreservesColimitsOfShape (Discrete I) ((G' ⋙ E'.inv) ⋙ K) := by
    refine preservesCoproducts_of_spread hη hH hL hq a' (fun P P' _ N θ hθ => ?_)
      (fun Z j V hV hZ => ?_) I
    · obtain ⟨b, rfl⟩ := exists_hoToColours_eq N
      exact (factorsFiniteSums.{u} _).prop_of_iso ((K.inv ⋙ E' ⋙ F').mapIso
        ((Tori.hoToColoursSquare hm (spreadProj X B J)).app (hoObj b)).symm ≪≫ t _).symm
          ((hc _).1 (h₁ P P' b θ hθ))
    · obtain ⟨b, rfl⟩ := exists_hoToColours_eq Z
      obtain ⟨b', hb'⟩ := exists_hoToColours_eq
        ((hoToColours hm _).obj (hoObj b) ⊗ (pullbackColourMap hm (entryValue X B j)).obj V)
      rw [← hb']
      exact (factorsFiniteSums.{u} _).prop_of_iso (t b').symm ((hc _).1 (h₂ b b' j V hV
        ((congrArg toSkeleton hb').trans ((Skeleton.toSkeleton_tensorObj _ _).trans
          (congrArg (_ * ·) (toSkeleton_colourPullback _ _))))
            ((hc _).2 ((factorsFiniteSums.{u} _).prop_of_iso (t b) hZ))))
  have := preservesColimitsOfShape_of_reflects_of_preserves (G' ⋙ E'.inv) K (J := Discrete I)
  exact preservesColimitsOfShape_of_reflects_of_preserves G' E'.inv

end SatakeTheory.CoarseFunctor
