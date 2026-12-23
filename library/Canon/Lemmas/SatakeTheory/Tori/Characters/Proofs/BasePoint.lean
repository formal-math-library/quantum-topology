import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FunctorFibre
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteFibreProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DiagonalParts

/-!
# The constant tuple at a rational point

A point of the prestack of tuples over the ground field is a tuple of rational points.  It is cut
out when the scheme is proper, so restriction of sheaves to it is restriction to a cut-out locus,
also on a prestack over the tuples.

## Main results

* `SatakeTheory.Tori.exists_rationalTuple`: points over the ground field;
* `SatakeTheory.Tori.exists_sheafPullback_eq_of_isPullback`: base changes of cut-out loci;
* `SatakeTheory.Tori.exists_cutOut_constantTuple`: the constant tuple.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry
  AlgebraicGeometry.BeilinsonDrinfeld DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k]

variable (k) in
/-- The reduced components of the initial animated algebra are the ground field. -/
theorem nonempty_reducedPiZero_ground_iso : Nonempty (baseObject (animatedAlgebras.reducedPiZero k)
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) ≅ CommAlgCat.of k k) := by
  obtain ⟨e⟩ := nonempty_reducedPiZero_ofAlgebraFunctor_iso k (CommAlgCat.of k k)
  exact ⟨e ≪≫ CommAlgCat.isoMk ((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero k)).trans
    (AlgEquiv.quotientBot k k))⟩

/-- **Points of the tuples over the ground field** are tuples of rational points. -/
theorem exists_rationalTuple {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
    (z : point k ⟶ tuplesDeRham X ι) :
    ∃ x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X), ∀ s : (animatedAlgebras k) _⦋0⦌,
      (Hom.points z).app (op ⦋0⦌) s = elementsOverVertex (animatedAlgebras.reducedPiZero k)
        (tupleFunctor X ι) s ⟨fun i => Over.mkIdTerminal.from _ ≫ x i⟩ := by
  let p := animatedAlgebras.reducedPiZero k
  let F := tupleFunctor X ι
  choose a ha using fun s : (animatedAlgebras k) _⦋0⦌ => exists_eq_elementsOverVertex p F
    (s := s) ((Hom.points z).app (op ⦋0⦌) s)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj z) (op ⦋0⦌)) s)
  let s₀ := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  obtain ⟨e⟩ := nonempty_reducedPiZero_ground_iso k
  let T := (specOver.obj (baseObject p s₀)).unop
  have hT : IsIso T.hom := by
    let f := (specOver.mapIso e).unop.inv
    have h₁ : IsIso (specOver.obj (CommAlgCat.of k k)).unop.hom :=
      inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
    exact (Over.w f) ▸ IsIso.comp_isIso' (inferInstanceAs (IsIso ((Over.forget _).map f))) h₁
  let t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ≅ T :=
    (Over.isoMk (asIso T.hom) (Category.comp_id _)).symm
  refine ⟨fun i => t.hom ≫ (a s₀).down i, fun s => (ha s).trans (congrArg _ ?_)⟩
  obtain ⟨E⟩ := (isStronglyInitial_ofAlgebraFunctor_ground k).nonempty_edge s
  have h := map_eq_of_elementsOver_edge p F E ((Hom.points z).app (op ⦋1⦌) E.edge)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj z) (op ⦋1⦌)) E.edge)
    ((vertexOf_app (Hom.points z) E.edge 0).trans ((congrArg _
      ((vertexOf_zero_one _).trans E.src_eq)).trans (ha s₀)))
    ((vertexOf_app (Hom.points z) E.edge 1).trans ((congrArg _
      ((vertexOf_edge_one _).trans E.tgt_eq)).trans (ha s)))
  rw [← h]
  refine congrArg ULift.up (funext fun i => Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ (a s₀).down i) ((Over.mkIdTerminal.ofIso t).hom_ext _ _)

/-- **Restriction along a base change** of the inclusion of a cut-out locus. -/
theorem exists_sheafPullback_eq_of_isPullback [CharZero k] {W : ClassicalPrestack k}
    {S O : Set W.obj} (h : CutOut W S O) {Y Z U V : Prestack k} {a : Y ⟶ Z} {t : Z ⟶ deRham W}
    (e : Y ≅ subprestack Z (subprestack.preimage_closed h.deRhamSet_closed t))
    (he : e.hom ≫ subprestackMap Z (subprestack.preimage_closed h.deRhamSet_closed t) = a)
    {f : V ⟶ Y} {b : V ⟶ U} {p : U ⟶ Z}
    (sq : IsPullback b.hom.left f.hom.left p.hom.left a.hom.left) :
    ∃ E : _ ⥤ qcohHo.obj (op V), E.IsEquivalence ∧
      sheafPullback b = restrictTo (p ≫ t) h ⋙ E := by
  obtain ⟨b', -, hb'⟩ := exists_isPullback_fullSubcomplex_preimage (Hom.points p)
    ((Hom.points t).app _ ⁻¹' deRhamSet W S)
  have : IsIso e.hom.hom.left :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
  have sq' : IsPullback b.hom.left (f ≫ e.hom).hom.left p.hom.left
      (subprestackMap Z (subprestack.preimage_closed h.deRhamSet_closed t)).hom.left :=
    IsPullback.of_iso sq (Iso.refl _) (Iso.refl _) (asIso e.hom.hom.left) (Iso.refl _) (by simp)
      (by simp) (by simp) (by subst he; simp)
  let i := sq'.isoIsPullback _ _ hb'
  have hi : i.hom ≫ (InfinityCat.fullSubcomplex U.points _).ι = b.hom.left :=
    sq'.isoIsPullback_hom_fst _ _ hb'
  let j : V ≅ subprestack U (subprestack.preimage_closed h.deRhamSet_closed (p ≫ t)) :=
    ObjectProperty.isoMk _ (Over.isoMk i ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ U.proj) hi).trans (Hom.points_proj b))))
  exact ⟨sheafPullback j.hom, isEquivalence_sheafPullback_of_isIso j.hom,
    (congrArg sheafPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hi.symm))).trans
      (sheafPullback_comp _ _)⟩

variable {X : Over (Spec (CommRingCat.of k))} {ι : Type u} [Finite ι]

/-- The points of a power that are a given tuple of rational points. -/
def rationalLocus (x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) :
    Set (ofFunctor (powerPoints X ι)).obj :=
  {a | ∀ i, coord (I := ι) a.2 i = Over.mkIdTerminal.from _ ≫ x i}

/-- **A tuple of rational points of a proper scheme is cut out.** -/
theorem cutOut_rationalLocus [IsProper X.hom]
    (x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) :
    CutOut (ofFunctor (powerPoints X ι)) (rationalLocus x) (avoiding _ (rationalLocus x)) := by
  obtain ⟨_, _, _⟩ := isSeparatedFiniteType_power X ι
  let i : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X ι := tuple x
  have hi : IsClosedImmersion (i.left ≫ (power X ι).hom) := by
    rw [Over.w i]
    exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  have : IsClosedImmersion i.left := IsClosedImmersion.of_comp i.left (power X ι).hom
  refine cutOut_avoiding_of_isReduced (fun {a b} φ ha i => ?_) fun a ha => ?_
  · show coord (I := ι) b.2 i = _
    rw [← φ.property]
    refine (coord_comp _ _ _).trans ((congrArg _ (ha i)).trans ?_)
    rw [← Category.assoc]
    exact congrArg (· ≫ x i) (Over.mkIdTerminal.hom_ext _ _)
  obtain ⟨t, ht⟩ := cutOut_pointRange (power X ι).hom (U := (Set.range i.left)ᶜ)
    i.left.isClosedEmbedding.isClosed_range.isOpen_compl a ha
  refine ⟨t, fun b φ hb => Iff.trans ?_ (ht b φ hb).1⟩
  rw [compl_compl]
  let y : _ ⟶ power X ι := b.2
  constructor
  · intro h
    have e : y = Over.mkIdTerminal.from _ ≫ i := power_hom_ext fun j =>
      (h j).trans (by rw [coord_comp, coord_tuple])
    rintro _ ⟨v, rfl⟩
    exact ⟨_, (congrArg (fun f : _ ⟶ power X ι => f.left v) e).symm⟩
  · intro h j
    have hred : IsReduced (((algSpec (CommRingCat.of k)).rightOp.obj b.1).unop).left :=
      have : _root_.IsReduced b.1 := hb
      inferInstanceAs (IsReduced (Spec (CommRingCat.of b.1)))
    obtain ⟨v, hv⟩ := exists_lift_over_of_range_subset i y h
    show coord y j = _
    rw [← hv, coord_comp, coord_tuple]
    exact congrArg (· ≫ x j) (Over.mkIdTerminal.hom_ext _ _)

/-- **The constant tuple at a rational point is cut out** in every diagonal, and restriction to it
is restriction to a cut-out locus. -/
theorem exists_cutOut_constantTuple [CharZero k] [IsProper X.hom] {κ : Type u} [Subsingleton κ]
    (x : point k ⟶ tuplesDeRham X κ) (φ : ι → κ) :
    ∃ (S O : Set (ofFunctor (powerPoints X ι)).obj) (h : CutOut (ofFunctor (powerPoints X ι)) S O),
      S ⊆ constantOn X ⊤ ∧
        (∃ Q : _ ⥤ qcohHo.obj (op (point k)), Q.IsEquivalence ∧
          sheafPullback (x ≫ tuplesDiagonal X φ) = restrictTo (tuplesToPower X ι) h ⋙ Q) ∧
        ∀ {U V : Prestack k} {p : U ⟶ tuplesDeRham X ι} {b : V ⟶ U} {π : V ⟶ point k},
          IsPullback b.hom.left π.hom.left p.hom.left (x ≫ tuplesDiagonal X φ).hom.left →
            ∃ Q : _ ⥤ qcohHo.obj (op V), Q.IsEquivalence ∧
              sheafPullback b = restrictTo (p ≫ tuplesToPower X ι) h ⋙ Q := by
  obtain ⟨y, hy⟩ := exists_rationalTuple x
  let p := animatedAlgebras.reducedPiZero k
  have hz : ∀ s : (animatedAlgebras k) _⦋0⦌,
      (Hom.points (x ≫ tuplesDiagonal X φ)).app (op ⦋0⦌) s =
        elementsOverVertex p (tupleFunctor X ι) s
          ⟨fun i => Over.mkIdTerminal.from _ ≫ y (φ i)⟩ := fun s =>
    (congrArg ((Hom.points (tuplesDiagonal X φ)).app (op ⦋0⦌)) (hy s)).trans
      (elementsOverMap_mk p (tupleDiagonal X φ) s _)
  obtain ⟨e, he⟩ := exists_iso_subprestack (a := x ≫ tuplesDiagonal X φ) (b := toPoint _)
    (IsDiscreteLeftFibration.of_comp (isDiscreteLeftFibration_nerveElements _ _)
      ((Hom.points_proj (x ≫ tuplesDiagonal X φ)).symm ▸ isDiscreteLeftFibration_point))
    (toPoint_ext _ _) (subprestack.preimage_closed
      (cutOut_rationalLocus fun i => y (φ i)).deRhamSet_closed (tuplesToPower X ι)) (by
        refine Set.eq_of_subset_of_subset ?_ fun v hv => ?_
        · rintro _ ⟨s, rfl⟩
          refine Set.mem_of_eq_of_mem (hz s)
            ((congrArg (· ∈ rationalLocus fun i => y (φ i)) (nerveEquiv_tuplesToPower s _)).mpr
              fun i => coord_tuple _ i)
        · obtain ⟨s, a, rfl⟩ : ∃ s a, v = elementsOverVertex p (tupleFunctor X ι) s a :=
            ⟨_, exists_eq_elementsOverVertex p (tupleFunctor X ι) v rfl⟩
          have h := (congrArg (· ∈ rationalLocus fun i => y (φ i))
            (nerveEquiv_tuplesToPower s a)).mp hv
          refine ⟨s, (hz s).trans (congrArg _ (congrArg ULift.up (funext fun i => ?_)))⟩
          exact (h i).symm.trans (coord_tuple _ i))
  exact ⟨_, _, cutOut_rationalLocus _, fun a ha i j _ => (ha i).trans
    ((congrArg (fun l => _ ≫ y l) (Subsingleton.elim _ _)).trans (ha j).symm),
      ⟨sheafPullback e.hom, isEquivalence_sheafPullback_of_isIso e.hom,
        (congrArg sheafPullback he.symm).trans (sheafPullback_comp _ _)⟩,
      fun sq => exists_sheafPullback_eq_of_isPullback _ e he sq⟩

/-- The base change of a constant tuple in a spread prestack. -/
theorem isPullback_constantTuple {B B₀ : Prestack k} {κ : Type u} [Unique κ]
    {x : point k ⟶ tuplesDeRham X κ} {β : B₀ ⟶ spreadPrestack X B κ} {π : B₀ ⟶ point k}
    (h : IsPullback β.hom.left π.hom.left (spreadProj X B κ).hom.left x.hom.left) (J : Type u)
    [Nonempty J] :
    IsPullback (β ≫ spreadDiagonal X B fun _ : J => default).hom.left π.hom.left
      (spreadProj X B J).hom.left (x ≫ tuplesDiagonal X fun _ : J => default).hom.left :=
  h.paste_horiz (isPullback_spreadDiagonal X B fun _ =>
    ⟨Classical.arbitrary J, Subsingleton.elim _ _⟩)

end SatakeTheory.Tori

end
