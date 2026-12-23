import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsTheory.RunMul.CompositeFamilies
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.MainEquivalence.Isogeny.LatticeProjection

/-!
# Relative determinants of chains with projections of adjoint sections

Let a point with a chain carry bundles of a second group at its nodes, whose adjoint sections
project onto those of the bundles of the chain with a common kernel at all nodes.  Then the
relative determinants of the runs are the same, compatibly with maps of chains and with composites.
The bundles induced along a map of groups with a constant complement are an example, and so are the
products with one bundle of another group.

## Main definitions

* `MainEquivalence.NodeBundles`: bundles of a second group at the nodes of a point with a chain.
* `MainEquivalence.SectionsRetraction`: projections of their adjoint sections onto those of the
  chain.
* `MainEquivalence.SectionsRetraction.runDet`: the isomorphism of the relative determinants.

## Main results

* `MainEquivalence.SectionsRetraction.isRunPushed_runDet_iff`,
  `MainEquivalence.SectionsRetraction.isRunComposite_runDet_iff`
-/

noncomputable section

set_option linter.unusedSectionVars false

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.RunMul FactorisationOperation ChainPoint
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (H₂) in
/-- Bundles of a second group at the nodes of a point with a chain, with their restrictions. -/
structure NodeBundles (A : ChainPoint.{u, w} X (hopfGroup k H₁)) where
  /-- The bundle at a node. -/
  torsor (n : ChainNode A.operation) : SchemeTorsor (hopfGroup k H₂)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc A.points)))
  /-- The restriction of bundles. -/
  restrict {n n' : ChainNode A.operation} (h : n ≤ n') : SchemeTorsor.MapOver
    (functionsTestHom X (ChainNode.discHom A.disjoint h)) (torsor n') (torsor n)
  restrict_refl (n : ChainNode A.operation) : (restrict (le_refl n)).hom = 𝟙 _
  restrict_trans {n n' n'' : ChainNode A.operation} (h : n ≤ n') (h' : n' ≤ n'') :
    (restrict h').hom ≫ (restrict h).hom = (restrict (h.trans h')).hom

namespace NodeBundles

variable {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : NodeBundles H₂ A) (S : NodeBundles H₂ B)

/-- The point with the chain of these bundles. -/
@[reducible] def chain : ChainPoint.{u, w} X (hopfGroup k H₂) :=
  ⟨A.operation, A.algebra, A.points, A.disjoint, T.torsor, T.restrict, T.restrict_refl,
    T.restrict_trans⟩

/-- Maps of the bundles over a map of points. -/
structure HomOver (f : ChainPoint.Hom A B) where
  /-- The map at a node. -/
  torsor (n : ChainNode B.operation) : SchemeTorsor.MapOver
    (functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n))
      (S.torsor n) (T.torsor (n.lift f.operation))
  naturality {n n' : ChainNode B.operation} (h : n ≤ n') :
    (S.restrict h).hom ≫ (torsor n).hom =
      (torsor n').hom ≫ (T.restrict (ChainNode.lift_monotone f.operation h)).hom

/-- The map of the points with the chains of these bundles. -/
@[reducible] def HomOver.hom {T : NodeBundles H₂ A} {S : NodeBundles H₂ B} {f : ChainPoint.Hom A B}
    (F : HomOver T S f) : ChainPoint.Hom T.chain S.chain where
  operation := f.operation
  map := f.map
  points_eq := f.points_eq
  torsor := F.torsor
  naturality := F.naturality

end NodeBundles

variable [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]

/-- Projections of the adjoint sections of the bundles of a second group onto those of a chain, for
which pairs agreeing off some labels lift. -/
structure SectionsRetraction {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : NodeBundles H₂ A) where
  /-- The projection at a node. -/
  map (L : Set (Label A.operation)) (n : ChainNode A.operation) :
    T.chain.SectionsOn L n →ₗ[PuncturedDiscData.functionsFunctor.obj (A.discOn L)] A.SectionsOn L n
  surjective_map (L : Set (Label A.operation)) (n : ChainNode A.operation) :
    Function.Surjective (map L n)
  sectionsRestrict_map {L L' : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (hL : L' ⊆ L) (h : n.around L ≤ n'.around L') (s : T.chain.SectionsOn L n) :
    A.sectionsRestrict hL h (map L n s) = map L' n' (T.chain.sectionsRestrict hL h s)
  mem_agreeing {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) : ∀ q ∈ T.chain.agreeing h,
      (map L n q.1, map L n' q.2) ∈ A.agreeing h
  exists_snd {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) (s : T.chain.SectionsOn L n) (t : A.SectionsOn L n')
    (e : (map L n s, t) ∈ A.agreeing h) :
    ∃ t', map L n' t' = t ∧ (s, t') ∈ T.chain.agreeing h
  exists_fst {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) (t : T.chain.SectionsOn L n') (s : A.SectionsOn L n)
    (e : (s, map L n' t) ∈ A.agreeing h) :
    ∃ s', map L n s' = s ∧ (s', t) ∈ T.chain.agreeing h

namespace SectionsRetraction

variable {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {T : NodeBundles H₂ A} {S : NodeBundles H₂ B}
  (r : SectionsRetraction T) (r' : SectionsRetraction S)

/-- The projections of the lattices at two nodes. -/
def lattice {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) : LatticeProjection (T.chain.agreeing h) (A.agreeing h) where
  fst := r.map L n
  snd := r.map L n'
  surjective_fst := r.surjective_map L n
  surjective_snd := r.surjective_map L n'
  mem := r.mem_agreeing h
  exists_snd := r.exists_snd h
  exists_fst := r.exists_fst h

/-- The sections of the bundles as a module over the algebra of the point. -/
local instance moduleSectionsOn (L : Set (Label A.operation)) (n : ChainNode A.operation) :
    Module A.algebra (T.chain.SectionsOn L n) :=
  ChainPoint.moduleSectionsOn (A := T.chain) L n

local instance isScalarTowerSectionsOn (L : Set (Label A.operation)) (n : ChainNode A.operation) :
    IsScalarTower A.algebra (PuncturedDiscData.functionsFunctor.obj (A.discOn L))
      (T.chain.SectionsOn L n) :=
  DiscSections.instIsScalarTower (D := A.discOn L)

/-- The maps of an element for the second group at the stages of one rank, as maps for the chain. -/
def family {D : RootSet A.operation} (ω : T.chain.RunDet D) :
    RankedDet.Family A.algebra (A.graphsSumIdeal D.labels) (A.agreeing D.agreesOff_before_after) :=
  (r.lattice D.agreesOff_before_after).family (R := A.algebra) (J := A.graphsSumIdeal D.labels)
    (by with_reducible exact RunDet.family ω)

end SectionsRetraction

/-- Agreeing pairs restrict to agreeing pairs around the labels of the inputs that differ. -/
theorem sectionsRestrict_mem_agreeing {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)]
    (hH₁ : IsReductive k H₁) (A : ChainPoint.{u, w} X (hopfGroup k H₁))
    {L L' : Set (Label A.operation)} (hL : L' ⊆ L) {m m' n n' : ChainNode A.operation}
    (hm : ChainNode.AgreesOff m m' L) (hn : ChainNode.AgreesOff n n' L')
    (hb : m.around L ≤ n.around L') (ha : m'.around L ≤ n'.around L')
    (hdiff : ∀ a, ¬ (a ∈ m.inputs ↔ a ∈ m'.inputs) →
      ∀ j, FactorisationOperation.Reaches A.operation a j → j ∈ L') :
    ∀ q ∈ A.agreeing hm, (A.sectionsRestrict hL hb q.1, A.sectionsRestrict hL ha q.2) ∈
      A.agreeing hn :=
  (LanglandsTheory.RunMul.isStageRestriction_sectionsRestrict hH₁ A hL hm hn hb ha hdiff).restrict_mem

namespace SectionsRetraction

attribute [local instance] moduleSectionsOn isScalarTowerSectionsOn

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {T : NodeBundles H₂ A} {S : NodeBundles H₂ B}
  (r : SectionsRetraction T) (r' : SectionsRetraction S) [IsAlgClosed k] [CharZero k]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)

include hH₁ hH₂ in
/-- The relative determinants of a run correspond through the projections. -/
theorem exists_runDet (D : RootSet A.operation) :
    ∃ E : A.RunDet D ≃ₗ[A.algebra] T.chain.RunDet D, ∀ ω, r.family (E ω) = RunDet.family ω := by
  have h := D.agreesOff_before_after
  have a₁ := eq_zero_of_mem_agreeing hH₁ A h
  have a₂ := eq_zero_of_mem_agreeing hH₂ T.chain h
  have b₁ := exists_stage_le_agreeing hH₁ A h
  have b₂ := exists_stage_le_agreeing hH₂ T.chain h
  have c₁ := exists_stage_le_lattice hH₁ A h
  have c₂ := exists_stage_le_lattice hH₂ T.chain h
  have key := (r.lattice h).exists_relativeDetLine_equiv (R := A.algebra)
    (J := A.graphsSumIdeal D.labels) (I := A.graphsUnionIdeal D.labels) a₂.1 a₂.2
    (by with_reducible exact b₂) a₁.1 a₁.2 b₁ (nonempty_stage_agreeing hH₁ A h).some
    (GraphUnion.exists_graphsUnionIdeal_pow_le A _) (by with_reducible exact c₂) c₁
  delta ChainPoint.RunDet family RunDet.family rankedFamily
  with_reducible exact key

/-- **The relative determinant of a run, as that of the bundles of the second group.** -/
def runDet (D : RootSet A.operation) : A.RunDet D ≃ₗ[A.algebra] T.chain.RunDet D :=
  (r.exists_runDet hH₁ hH₂ D).choose

theorem family_runDet {D : RootSet A.operation} (ω : A.RunDet D) :
    r.family (r.runDet hH₁ hH₂ D ω) = RunDet.family ω := by
  delta runDet
  with_reducible exact (r.exists_runDet hH₁ hH₂ D).choose_spec ω

include hH₁ hH₂ in
/-- **Pushes of relative determinants are those for the second group.** -/
theorem isRunPushed_runDet_iff {f : ChainPoint.Hom A B} (F : NodeBundles.HomOver T S f)
    (hF : ∀ {L : Set (Label A.operation)} {L' : Set (Label B.operation)} {n : ChainNode A.operation}
      {n' : ChainNode B.operation} (h : n.around L ≤ (n'.around L').lift f.operation)
      (s : T.chain.SectionsOn L n), ChainPoint.pushSections f h (r.map L n s) =
        r'.map L' n' (ChainPoint.pushSections F.hom h s)) {D : RootSet A.operation}
    {D' : RootSet B.operation} (h : RootSet.IsComap f.operation D D') {ω : A.RunDet D}
    {ω' : B.RunDet D'} :
    ChainPoint.IsRunPushed F.hom h (r.runDet hH₁ hH₂ D ω) (r'.runDet hH₁ hH₂ D' ω') ↔
      ChainPoint.IsRunPushed f h ω ω' := by
  let _ := f.map.hom.toRingHom.toAlgebra
  have h₁ := LanglandsTheory.isParamChange_pushSections hH₁ f (L := D.labels) (L' := D'.labels)
    (m := D.before) (m' := D.after) (n := D'.before) (n' := D'.after) (labels_eq_image h)
    D.agreesOff_before_after D'.agreesOff_before_after h.before_le_lift h.after_le_lift
  have h₂ := LanglandsTheory.isParamChange_pushSections hH₂ F.hom (L := D.labels) (L' := D'.labels)
    (m := D.before) (m' := D.after) (n := D'.before) (n' := D'.after) (labels_eq_image h)
    D.agreesOff_before_after D'.agreesOff_before_after h.before_le_lift h.after_le_lift
  have k₁ := isCompatible_family hH₂ T.chain (r.runDet hH₁ hH₂ D ω)
  have k₂ := isCompatible_family hH₂ S.chain (r'.runDet hH₁ hH₂ D' ω')
  have key := LatticeProjection.isPushedBy_family_iff (R := A.algebra) (R' := B.algebra)
    (J := A.graphsSumIdeal D.labels) (J' := B.graphsSumIdeal D'.labels)
    (r.lattice D.agreesOff_before_after) (r'.lattice D'.agreesOff_before_after) h₂ h₁
    (hF h.before_le_lift) (hF h.after_le_lift)
    (nonempty_stage_agreeing hH₁ A D.agreesOff_before_after).some
    (by with_reducible exact k₁) (by with_reducible exact k₂)
  have l₁ := isRunPushed_iff_family hH₁ f h ω ω'
  rw [← r.family_runDet hH₁ hH₂ ω, ← r'.family_runDet hH₁ hH₂ ω'] at l₁
  refine (isRunPushed_iff_family hH₂ F.hom h _ _).trans (Iff.trans ?_ l₁.symm)
  delta family
  with_reducible exact key.symm

include hH₁ hH₂ in
/-- Elements with a composite for the second group have a composite. -/
theorem isRunComposite_of_runDet {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {ω₁ : A.RunDet D₁} {ω₂ : A.RunDet D₂} {ω₃ : A.RunDet D₃}
    (hω : T.chain.IsRunComposite h (r.runDet hH₁ hH₂ D₁ ω₁) (r.runDet hH₁ hH₂ D₂ ω₂)
      (r.runDet hH₁ hH₂ D₃ ω₃)) : A.IsRunComposite h ω₁ ω₂ ω₃ := by
  have R₁ := sectionsRestrict_mem_agreeing hH₂ T.chain h.labels_left h.agreesOff_before_middle
    D₁.agreesOff_before_after h.before_le_left h.middle_le_left fun _ ha _ => mem_labels_left h ha
  have R₂ := sectionsRestrict_mem_agreeing hH₂ T.chain h.labels_right h.agreesOff_middle_after
    D₂.agreesOff_before_after h.middle_le_right h.after_le_right fun _ ha _ => mem_labels_right h ha
  have hω := (isRunComposite_iff_family hH₂ h).1 hω
  refine (isRunComposite_iff_family hH₁ h).2 ?_
  rw [← r.family_runDet hH₁ hH₂ ω₁, ← r.family_runDet hH₁ hH₂ ω₂, ← r.family_runDet hH₁ hH₂ ω₃]
  unfold ChainPoint.IsFamilyComposite at hω
  have key := LatticeProjection.exists_composite (R := A.algebra)
    (J := A.graphsSumIdeal D₃.labels) (JB := A.graphsSumIdeal D₁.labels)
    (JC := A.graphsSumIdeal D₂.labels) (r.lattice h.agreesOff_before_middle)
    (r.lattice h.agreesOff_middle_after) (r.lattice D₃.agreesOff_before_after)
    (r.lattice D₁.agreesOff_before_after) (r.lattice D₂.agreesOff_before_after)
    (fun s => (r.sectionsRestrict_map (n := D₃.before) (n' := D₁.before) h.labels_left
      h.before_le_left s).symm)
    (fun s => (r.sectionsRestrict_map (n := h.middle) (n' := D₁.after) h.labels_left
      h.middle_le_left s).symm)
    (fun s => (r.sectionsRestrict_map (n := h.middle) (n' := D₂.before) h.labels_right
      h.middle_le_right s).symm)
    (fun s => (r.sectionsRestrict_map (n := D₃.after) (n' := D₂.after) h.labels_right
      h.after_le_right s).symm) R₁ R₂ rfl rfl rfl (by with_reducible exact hω)
  delta ChainPoint.IsFamilyComposite family
  with_reducible exact key

include hH₁ hH₂ in
/-- **Composites of relative determinants are those for the second group.** -/
theorem isRunComposite_runDet_iff {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {ω₁ : A.RunDet D₁} {ω₂ : A.RunDet D₂} {ω₃ : A.RunDet D₃} :
    T.chain.IsRunComposite h (r.runDet hH₁ hH₂ D₁ ω₁) (r.runDet hH₁ hH₂ D₂ ω₂)
      (r.runDet hH₁ hH₂ D₃ ω₃) ↔ A.IsRunComposite h ω₁ ω₂ ω₃ := by
  refine ⟨r.isRunComposite_of_runDet hH₁ hH₂ h, fun hω => ?_⟩
  obtain ⟨c, -, hc⟩ := LanglandsTheory.RunMul.exists_bijective_runCompositeMap hH₁ A h
  obtain ⟨c', -, hc'⟩ := LanglandsTheory.RunMul.exists_bijective_runCompositeMap hH₂ T.chain h
  have e := (r.runDet hH₁ hH₂ D₃).apply_symm_apply
    (c' (r.runDet hH₁ hH₂ D₁ ω₁ ⊗ₜ r.runDet hH₁ hH₂ D₂ ω₂))
  have a := (hc' _ _ _).2 e
  obtain rfl := ((hc _ _ _).1 hω).trans ((hc _ _ _).1 (r.isRunComposite_of_runDet hH₁ hH₂ h a)).symm
  exact a

end SectionsRetraction

end MainEquivalence

end
