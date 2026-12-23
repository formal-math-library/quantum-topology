import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.SatakeTheory.Existence.AgreementLocus
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelLoci
import Canon.Lemmas.SatakeTheory.Existence.Strata.OfColours
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctPushforward

/-!
# Sheaves over loci of labelled points

Let the points of a prestack in groupoids come with labelled points of a smooth projective curve,
disjoint for labels in different classes of a partition.  Sheaves on a prestack over the de Rham
prestack extend from the locus where two labels agree by zero, and from the locus where all labels
are disjoint by a right adjoint of restriction; they vanish as soon as they do on each locus where
the labels agree along a finer partition and are disjoint otherwise.

## Main results

* `SatakeTheory.PointLabels.exists_leftAdjoint`: two labels that agree.
* `SatakeTheory.PointLabels.exists_rightAdjoint`: disjoint labels.
* `SatakeTheory.PointLabels.isZero_of_restrict`: detection.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Simplicial Opposite ClassicalLanglands
  DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {U : Prestack k}

/-- A sheaf restricts to zero on a part exactly when it has no homology at its dg points. -/
theorem isZero_restrict_iff {P : Set (U.points _⦋0⦌)} (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
    (A : qcohHo.obj (op U)) : IsZero ((sheafPullback (subprestackMap U hP)).obj A) ↔
      ∀ y ∈ dgPointsIn P, ∀ n a,
        ((valueTuple U A.as.as y).obj a).toDGModule.HomologyVanishes n := by
  refine (Tori.isZero_iff_forall_homologyVanishes _).trans ⟨fun h y hy n => ?_, fun h y n => ?_⟩
  · let y' : (InfinityCat.fullSubcomplex (dgPoints U : SSet.{u + 1}) (dgPointsIn P) :
        SSet.{u + 1}) _⦋0⦌ := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
    have hx : (dgPointsMap (subprestackMap U hP)).app _
        ((subprestack.dgPointsIso hP).inv.app _ y') = y := by
      rw [← subprestack.dgPointsIso_hom_ι hP]
      exact congrArg Subtype.val (Iso.inv_hom_id_app_apply (subprestack.dgPointsIso hP) _ y')
    have hval := valueTuple_pullback (subprestackMap U hP) A.as.as
      ((subprestack.dgPointsIso hP).inv.app _ y')
    rw [hx] at hval
    exact hval ▸ h _ n
  · refine (valueTuple_pullback (subprestackMap U hP) A.as.as y).symm ▸ h _ ?_ n
    rw [← subprestack.dgPointsIso_hom_ι hP]
    exact (vertex_mem_fullSubcomplex_iff _).1 (((subprestack.dgPointsIso hP).hom.app _ y).2)

/-- **A sheaf without homology at the points where finitely many loci are decided** has none. -/
theorem homologyVanishes_of_forall_decided (t : U ⟶ deRham W) {κ : Type*} {S O : κ → Set W.obj}
    (s : Finset κ) (h : ∀ i ∈ s, CutOut W (S i) (O i)) (F : (QCoh U : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌,
      (∀ i ∈ s, y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)) ∨
        y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i))) →
      ∀ n a, ((valueTuple U F y).obj a).toDGModule.HomologyVanishes n) :
    ∀ y n a, ((valueTuple U F y).obj a).toDGModule.HomologyVanishes n := by
  classical
  induction s using Finset.induction with
  | empty => exact fun y => hF y fun i hi => absurd hi (Finset.notMem_empty i)
  | insert i s hi ih =>
    have hs := fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ih hs fun y hy n => ?_
    refine (h i (Finset.mem_insert_self i s)).homologyVanishes_of_subset t F
      (Q := {z | ∀ j ∈ s, (Hom.points t).app _ z ∈ deRhamSet W (S j) ∨
        (Hom.points t).app _ z ∈ deRhamSet W (O j)})
      (fun a b g ha j hj => (ha j hj).imp
        ((hs j hj).deRhamSet_closed _ _ (g.map (Hom.points t)))
        ((hs j hj).deRhamSet_open_closed _ _ (g.map (Hom.points t))))
      (fun z hz hzS => hF z fun j hj => ?_) (fun z hz hzO => hF z fun j hj => ?_) hy n
    · rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [.inl hzS, hz j hj]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [.inr hzO, hz j hj]

/-- **Extension by zero from a cut-out locus** is left adjoint to restriction. -/
theorem exists_leftAdjoint_restrictTo {S O : Set W.obj} (h : CutOut W S O) (t : U ⟶ deRham W) :
    ∃ (L : qcohHo.obj (op (subprestack _ (subprestack.preimage_closed h.deRhamSet_closed t))) ⥤
        qcohHo.obj (op U)) (adj : L ⊣ Tori.restrictTo t h), IsIso adj.unit ∧
      ∀ B, Tori.AcyclicOver t O (L.obj B) := by
  have hex (B) : ∃ N : qcohHo.obj (op U), Tori.AcyclicOver t O N ∧
      Nonempty ((Tori.restrictTo t h).obj N ≅ B) := by
    obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_restriction t
    obtain ⟨N, hN, hB⟩ := exists_zeroValuesOn_pullback_iso h.deRhamSet_closed
      (isCoCartesianFibration_moduleFamilyProj k) (deRhamSet W O) t hL hff himg B
    exact ⟨N, fun y hy n => homologyVanishes_of_mem_zeroSections hN hy n, hB⟩
  choose N hN e using hex
  let E (B) (G) : (N B ⟶ G) ≃ (B ⟶ (Tori.restrictTo t h).obj G) :=
    (Equiv.ofBijective _ ((hN B).bijective_map h G)).trans (e B).some.homFromEquiv
  have hE (B) (G G') (f : G ⟶ G') (g : N B ⟶ G) :
      E B G' (g ≫ f) = E B G g ≫ (Tori.restrictTo t h).map f := by
    simp [E]
  refine ⟨Adjunction.leftAdjointOfEquiv E hE, Adjunction.adjunctionOfEquivLeft E hE, ?_, hN⟩
  have hB (B) : IsIso ((Adjunction.adjunctionOfEquivLeft E hE).unit.app B) := by
    have h₁ : (Adjunction.adjunctionOfEquivLeft E hE).unit.app B = (e B).some.inv := by
      refine (Adjunction.mkOfHomEquiv_unit_app _ _).trans ?_
      simp [E]
    rw [h₁]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
/-- The graphs of two points over a reduced algebra are disjoint exactly when the points differ
after every map to a field. -/
theorem liesOffGraphs_iff_forall_field {R : CommAlgCat.{u} k} (hR : _root_.IsReduced R)
    (p q : testScheme R ⟶ X) : LiesOffGraphs (fun _ : PUnit.{1} => p.left) (𝟙 _) q.left ↔
      ∀ (K : CommAlgCat.{u} k) (φ : R ⟶ K), IsField K → testHom φ ≫ p ≠ testHom φ ≫ q := by
  obtain ⟨t, ht⟩ := exists_finset_agree p q
  have h₁ : testHom (𝟙 R) = 𝟙 (testScheme R) := (algSpec (CommRingCat.of k)).map_id _
  have h₂ := (ht R (𝟙 R) hR).2
  rw [h₁, Category.id_comp, Category.id_comp] at h₂
  refine h₂.trans ⟨fun h K φ hK e => ?_, fun h => by_contra fun hne => ?_⟩
  · let := hK.toField
    have h₃ := (ht K φ inferInstance).1.1 e
    have h₄ : Ideal.span ((𝟙 R : R ⟶ R).hom '' (t : Set R)) ≤ RingHom.ker φ.hom.toRingHom :=
      Ideal.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact h₃ a ha)
    rw [h, top_le_iff] at h₄
    exact RingHom.ker_ne_top _ h₄
  · obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let K : CommAlgCat.{u} k := CommAlgCat.of k (R ⧸ m)
    have hK : IsField K := (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm
    let := hK.toField
    exact h K (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)) hK ((ht K _ inferInstance).1.2 fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨a, ha, rfl⟩)))

namespace PointLabels

variable {ι : Type} (x : PointLabels X W ι) {t : U ⟶ deRham W} {C : Setoid ι}

omit [CharZero k] in
/-- The loci where two labels agree and where they are disjoint are cut out. -/
theorem cutOut (i j : ι) :
    CutOut W {a | x.point i a = x.point j a} {a | x.IsDisjoint i j a} :=
  cutOut_agree (x.map_point i) (x.map_point j)

/-- The tuple of the labelled points at a point. -/
def toElements : W.obj ⥤ (tupleFunctor X (ULift.{u} ι)).Elements where
  obj a := ⟨W.p.obj a, ULift.up fun i => x.point i.down a⟩
  map φ := ⟨W.p.map φ, ULift.ext _ _ (funext fun i => x.map_point i.down φ)⟩

omit [CharZero k] in
/-- It consists of distinct points over a reduced algebra exactly when all labels are disjoint. -/
theorem isDistinctTuple_toElements {a : W.obj} (ha : _root_.IsReduced (W.p.obj a)) :
    Tori.IsDistinctTuple (x.toElements.obj a).2 ↔ a ∈ x.locus ⊥ ⊥ :=
  ⟨fun h => ⟨fun _ _ hij => congrArg (x.point · _) hij, fun i j hij =>
    (liesOffGraphs_iff_forall_field ha _ _).2 fun K φ hK e =>
      hij (congrArg ULift.down (h K φ hK (a₁ := ⟨i⟩) (a₂ := ⟨j⟩) e))⟩,
    fun h K φ hK i j e => ULift.ext _ _ (by_contra fun hij =>
      (liesOffGraphs_iff_forall_field ha _ _).1 (h.2 i.down j.down hij) K φ hK e)⟩

/-- The tuple of the labelled points at a point over a reduced quotient. -/
def toTuples : deRham W ⟶ tuplesDeRham X (ULift.{u} ι) :=
  ObjectProperty.homMk (Over.homMk (pullback.lift
    ((fibreProduct W.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
      CartesianMonoidalCategory.snd _ _) (deRhamPoints W ≫ nerveMap x.toElements)
    (isPullback_fibreProduct W.pointsProjection (animatedAlgebras.reducedPiZero k)).w.symm)
    (pullback.lift_fst _ _ _))

omit [CharZero k] in
/-- It consists of distinct points exactly when all labels are disjoint. -/
theorem toTuples_mem_distinctPoints (z : (deRham W).points _⦋0⦌) :
    (Hom.points x.toTuples).app _ z ∈ Tori.distinctPoints X (ULift.{u} ι) ↔
      z ∈ deRhamSet W (x.locus ⊥ ⊥) := by
  have hz : Hom.points x.toTuples ≫ pullback.snd (animatedAlgebras.reducedPiZero k)
      (nerveMap (CategoryOfElements.π (tupleFunctor X (ULift.{u} ι)))) =
      deRhamPoints W ≫ nerveMap x.toElements := pullback.lift_snd _ _ _
  exact (Iff.of_eq (congrArg (fun e : (nerve (tupleFunctor X (ULift.{u} ι)).Elements) _⦋0⦌ =>
    Tori.IsDistinctTuple (nerveEquiv e).2)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋0⦌)) z))).trans
    (x.isDistinctTuple_toElements (a := nerveEquiv ((deRhamPoints W).app _ z))
      (isReduced_obj_deRhamPoints z))

variable (t) in
/-- **Sheaves extend from the locus of disjoint labels**: restriction has a right adjoint, and the
extension of a sheaf restricts to it. -/
theorem exists_rightAdjoint [Finite ι] :
    ∃ (G : qcohHo.obj (op (x.part ⊥ ⊥ t)) ⥤ qcohHo.obj (op U))
      (adj : x.restrict ⊥ ⊥ t ⊣ G), IsIso adj.counit := by
  have key {P Q : Set (U.points _⦋0⦌)} (h : P = Q) (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
      (hQ : ∀ a b, SSet.Edge a b → a ∈ Q → b ∈ Q)
      (haff : IsAffineMorphism (dgPointsMap (subprestackMap U hQ))) :
      IsAffineMorphism (dgPointsMap (subprestackMap U hP)) := by
    subst h
    exact haff
  obtain ⟨G, -, adj, h, h'⟩ := exists_pushforward_subprestackMap _
    (key (Set.ext fun z => (x.toTuples_mem_distinctPoints _).symm) _ _
      (Tori.isAffineMorphism_dgPointsMap_distinct_preimage (t ≫ x.toTuples)))
  exact ⟨_, adj, @Adjunction.counit_isIso_of_R_fully_faithful _ _ _ _ _ _ adj h h'⟩

variable {x} (hC : ∀ a : W.obj, a ∈ x.locus ⊥ C)

include hC

/-- **Sheaves extend by zero from the locus where two labels agree**: restriction has a left
adjoint, and the extension of a sheaf restricts to it, and to zero where the labels are disjoint. -/
theorem exists_leftAdjoint {i j : ι} (hij : C i j) :
    ∃ (L : qcohHo.obj (op (x.part (pairSetoid i j) C t)) ⥤ qcohHo.obj (op U))
      (adj : L ⊣ x.restrict (pairSetoid i j) C t), IsIso adj.unit ∧
        ∀ {R D : Setoid ι}, ¬ D i j → ∀ B, IsZero ((x.restrict R D t).obj (L.obj B)) := by
  have hloc : x.locus (pairSetoid i j) C = {a | x.point i a = x.point j a} := by
    ext a
    refine ⟨fun h => h.1 i j (.inr ⟨.inl rfl, .inr rfl⟩), fun h => ⟨?_, (hC a).2⟩⟩
    rintro _ _ (rfl | ⟨rfl | rfl, rfl | rfl⟩)
    exacts [rfl, rfl, h, h.symm, rfl]
  obtain ⟨L, adj, hadj, hL⟩ := exists_leftAdjoint_restrictTo (hloc ▸ x.cutOut i j) t
  exact ⟨L, adj, hadj, fun {R D} hD B => (isZero_restrict_iff _ _).2 fun y hy =>
    hL B y (hy.2 i j hD)⟩

/-- **A sheaf is zero when it is so on all strata**, where the labels agree along a partition and
are disjoint otherwise. -/
theorem isZero_of_restrict [Finite ι] {A : qcohHo.obj (op U)}
    (hA : ∀ R : Setoid ι, R ≤ C → IsZero ((x.restrict R R t).obj A)) : IsZero A := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine (Tori.isZero_iff_forall_homologyVanishes A).2 (homologyVanishes_of_forall_decided t
    (Finset.univ : Finset (ι × ι)) (fun p _ => x.cutOut p.1 p.2) A.as.as fun y hy => ?_)
  let a : W.obj := nerveEquiv ((deRhamPoints W).app _ ((Hom.points t).app _ y.1.1))
  let R : Setoid ι := C ⊓ Setoid.ker fun i => x.point i a
  refine (isZero_restrict_iff _ A).1 (hA R inf_le_left) y ⟨fun i j h => h.2, fun i j h => ?_⟩
  by_cases hij : C i j
  · exact (hy (i, j) (Finset.mem_univ _)).resolve_left fun e => h ⟨hij, e⟩
  · exact (hC a).2 i j hij

end PointLabels

end SatakeTheory

end
