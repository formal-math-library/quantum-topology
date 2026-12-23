import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.HeckeSlices
import Canon.Lemmas.MainEquivalence.Isogeny.ExtendedFrames
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TupleChains
import Canon.Lemmas.MainEquivalence.Isogeny.TrivialTorsorMaps
import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# Chains with a frame at a tuple are classified by lattices

A frame trivialises the first bundle of a chain over an operation without order.  The bundles at its
cuts are then lattices in the trivial bundle on the punctured disc of the tuple: the first is the
lattice of the trivial bundle, and two agree off the labels where the cuts differ.  These families
form an ind-projective functor over the tuple, and every one comes from a chain.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `MainEquivalence.tupleConditions`: the conditions on the lattices.
* `MainEquivalence.TupleChain.family`: the lattices of a chain with a frame.

## Main results

* `MainEquivalence.exists_tupleClasses`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory LanglandsTheory.PointsDescend LanglandsTheory.Hecke SatakeTheory
open LanglandsStatement.FactorisationOperation (Label colour labelMap)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : FactorisationOperation.{u + 1}} {hρ : IsParallel ρ} {R : CommAlgCat.{u} k}

/-- The trivial bundle on the disc of a tuple. -/
def tupleBase (hρ : IsParallel ρ) (y : Label ρ → (testScheme R ⟶ X)) :
    FrameBase X H (ULift.{u} (Label ρ)) where
  disc := (fullNode hρ.isHecke (startInputs ρ) ∅).disc y
  punctured_eq := Finset.eq_empty_of_forall_notMem fun _ hq =>
    ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1
  tuple i := y i.down
  mem i := (ChainNode.mem_pointsAt _).2 ⟨i.down, Set.mem_univ _, rfl⟩
  covers q hq := by
    obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨⟨j⟩, rfl⟩
  bundle := SchemeTorsor.trivial (hopfGroup k H) _
  restriction := (exists_affineRestriction _ _).some

variable {y : Label ρ → (testScheme R ⟶ X)}

namespace TupleChain

variable (A : TupleChain H hρ y)

/-- The label of a label of the chain. -/
abbrev label (j : Label A.chain.operation) : ULift.{u} (Label ρ) :=
  ⟨labelsAt A.operation_eq.symm j⟩

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem label_labelsAt (j : Label ρ) : A.label (labelsAt A.operation_eq j) = ⟨j⟩ :=
  congrArg ULift.up (by simp)

theorem points_label (j : Label A.chain.operation) :
    A.chain.points j = testHom A.map ≫ (tupleBase (H := H) hρ y).tuple (A.label j) := by
  obtain ⟨i, rfl⟩ := (bijective_labelsAt A.operation_eq).2 j
  rw [A.label_labelsAt]
  exact A.points_eq i

/-- The first bundle of a chain with a frame is trivial. -/
def trivialisation : MapOver (functionsTestHom X ((tupleBase hρ y).toDiscAt A.map A.label
      A.points_label (fullNode A.isParallel.isHecke (startInputs _) ∅)))
    (A.chain.torsor (fullNode A.isParallel.isHecke (startInputs _) ∅)) (tupleBase hρ y).bundle :=
  (toTrivialEquiv _ _).symm A.frame

/-- The frame of a chain in the trivial bundle. -/
def toFrame : Frame (tupleBase hρ y) A.chain where
  isHecke := A.isParallel.isHecke
  map := A.map
  label := A.label
  surjective_label i := ⟨labelsAt A.operation_eq i.down, A.label_labelsAt _⟩
  points_eq := A.points_label
  top := (A.chain.restrict (le_topNode A.isParallel.isHecke
    (fullNode A.isParallel.isHecke (startInputs _) ∅) ∅)).compOver A.trivialisation
      (ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id _))

variable {A} {B : TupleChain H hρ y} (F : ChainPoint.Hom A.chain B.chain)
  (ho : F.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm))
  (hm : A.map ≫ F.map = B.map)

/-- The trivialisation of a chain on the first bundle of a part. -/
def pushTrivialisation (hm : A.map ≫ F.map = B.map) :
    MapOver (functionsTestHom X ((tupleBase hρ y).toDiscAt B.map B.label
      B.points_label (fullNode B.isParallel.isHecke (startInputs _) ∅)))
    (B.chain.torsor (fullNode B.isParallel.isHecke (startInputs _) ∅)) (tupleBase hρ y).bundle :=
  (ChainPoint.pushTorsor F (start_le_lift A.isParallel.isHecke B.isParallel.isHecke
    A.isParallel.not_precedes F.operation)).compOver A.trivialisation
      (ChainPoint.functionsTestHom_comp _ _ _ hm)

/-- Maps keep the frames when they keep the trivialisations. -/
theorem pushFirstFrame_eq_iff :
    pushFirstFrame F A.isParallel B.isParallel.isHecke A.frame = B.frame ↔
      pushTrivialisation F hm = B.trivialisation := by
  have h : toTrivialEquiv _ _ (pushTrivialisation F hm) =
      pushFirstFrame F A.isParallel B.isParallel.isHecke A.frame :=
    (toTrivialEquiv_compOver _ _ A.trivialisation).trans
      (congrArg (pullSection _) ((toTrivialEquiv _ _).apply_symm_apply A.frame))
  rw [← h]
  exact (toTrivialEquiv _ _).eq_symm_apply.symm

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Maps that keep the operation keep the labels. -/
theorem label_labelMap {o : A.chain.operation ⟶ B.chain.operation}
    (ho : o = eqToHom (A.operation_eq.trans B.operation_eq.symm)) (j : Label B.chain.operation) :
    A.label (labelMap o j) = B.label j := by
  obtain ⟨i, rfl⟩ := (bijective_labelsAt B.operation_eq).2 j
  rw [(identityMap_facts A.operation_eq B.operation_eq ho).2.2.1, label_labelsAt, label_labelsAt]

include ho in
/-- Maps keep the frames in the trivial bundle when they keep the trivialisations. -/
theorem push_toFrame_eq_iff (hl : Function.Surjective (labelMap F.operation)) :
    A.toFrame.push F hl B.isParallel.isHecke = B.toFrame ↔
      pushTrivialisation F hm = B.trivialisation := by
  let hB := B.isParallel.isHecke
  let s' := fullNode hB (startInputs _) ∅
  have hs : fullNode A.isParallel.isHecke (startInputs _) ∅ ≤ s'.lift F.operation :=
    start_le_lift A.isParallel.isHecke hB A.isParallel.not_precedes F.operation
  have h : (A.toFrame.push F hl hB).top.hom =
      (B.chain.restrict (le_topNode hB s' ∅)).hom ≫ (pushTrivialisation F hm).hom := by
    rw [Frame.push_top]
    have key : (B.chain.restrict (le_topNode hB s' ∅)).hom ≫ (F.torsor s').hom ≫
        (A.chain.restrict hs).hom = ((F.torsor (topNode hB)).hom ≫ (A.chain.restrict
          (Frame.topNode_le_lift F hl hB A.isParallel.isHecke)).hom) ≫ (A.chain.restrict
            (le_topNode A.isParallel.isHecke
              (fullNode A.isParallel.isHecke (startInputs _) ∅) ∅)).hom := by
      rw [← Category.assoc, F.naturality, Category.assoc, Category.assoc, A.chain.restrict_trans,
        A.chain.restrict_trans]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.trivialisation.hom) key.symm).trans
      (Category.assoc _ _ _))
  refine ⟨fun e => mapOver_eq_of_topNode (le_topNode hB s' ∅) rfl (h.symm.trans ?_), fun e =>
    Frame.ext' hm (funext fun j => label_labelMap ho j) (h.trans ?_)⟩
  · rw [e]
    rfl
  · rw [e]
    rfl

end TupleChain

variable {n : ℕ} (e : Fin n → Fin n → H)

variable (hρ y) in
/-- **The conditions on the lattices of a chain with a frame**: the first is that of the trivial
bundle, and two differ by powers of the ideal of the labels where they do. -/
def tupleConditions : LatticeConditions (tupleBase hρ y).affine e (ULift.{u} (InputSet ρ))
    PUnit.{u + 1} where
  fixed _ := (tupleBase hρ y).bundleLattice e
  isDiskLattice_fixed _ := ((tupleBase hρ y).isTorsorLattice_bundleLattice e).isDiskLattice
  Cond := ULift.{u} ((InputSet ρ × InputSet ρ) ⊕ Bool)
  lhs q := q.down.elim (fun p => Sum.inl ⟨p.2⟩)
    fun d => bif d then Sum.inl ⟨startInputs ρ⟩ else Sum.inr ⟨⟩
  rhs q := q.down.elim (fun p => Sum.inl ⟨p.1⟩)
    fun d => bif d then Sum.inr ⟨⟩ else Sum.inl ⟨startInputs ρ⟩
  ideal q := q.down.elim
    (fun p => (tupleBase hρ y).puncturesIdeal
      (ULift.up '' changedLabels (fullNode hρ.isHecke p.1 ∅) (fullNode hρ.isHecke p.2 ∅)))
    fun _ => ⊤

namespace TupleChain

variable {e} (hc : FDComod.IsComatrix (k := k) e) (A : TupleChain H hρ y)

include hc in
/-- The lattices of a chain satisfy the conditions. -/
theorem satisfies_toFrame : (tupleConditions hρ y e).Satisfies A.toFrame.map.hom
    fun U => A.toFrame.cutLattice e (inputsAt A.operation_eq U.down) := by
  refine ⟨fun U => (A.toFrame.isTorsorLattice_cutLattice e _).isDiskLattice, ?_⟩
  rintro ⟨⟨U, U'⟩ | d⟩
  · obtain ⟨N, hN⟩ := A.toFrame.exists_pow_smul_cutLattice_le e hc
      (inputsAt A.operation_eq U) (inputsAt A.operation_eq U') subset_rfl
    refine ⟨N, ?_⟩
    rw [changedLabels_inputsAt A.operation_eq hρ.isHecke A.toFrame.isHecke, ← Set.image_comp,
      show A.toFrame.label ∘ labelsAt A.operation_eq = ULift.up from funext A.label_labelsAt] at hN
    exact hN
  · have h : pushLattice (tupleBase hρ y).affine (AlgHom.comp_id A.toFrame.map.hom)
        ((tupleBase hρ y).bundleLattice e) =
          A.toFrame.cutLattice e (inputsAt A.operation_eq (startInputs ρ)) :=
      (A.toFrame.pushLattice_bundleLattice hc (startInputs _) A.trivialisation rfl
        (A.toFrame.isTorsorLattice_cutLattice e (startInputs _))).trans
          (congrArg (A.toFrame.cutLattice e) (inputsAt_start A.operation_eq).symm)
    refine ⟨0, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    cases d
    · exact h.le
    · exact h.ge

/-- **The lattices of a chain with a frame.** -/
def family : (tupleConditions hρ y e).Family A.chain.algebra :=
  A.toFrame.toFamily (tupleConditions hρ y e) (fun U => inputsAt A.operation_eq U.down)
    (A.satisfies_toFrame hc)

include hc in
/-- **Maps of chains with a frame carry their lattices to each other.** -/
theorem push_family {A B : TupleChain H hρ y} (f : A.Hom B) :
    (A.family hc).push hc f.hom.map.hom = B.family hc := by
  have hl := (identityMap_facts A.operation_eq B.operation_eq f.operation_eq).2.1.2
  exact A.toFrame.toFamily_push (tupleConditions hρ y e) hc f.hom hl B.isParallel.isHecke B.toFrame
    ((push_toFrame_eq_iff f.hom f.operation_eq f.map_eq hl).2
      ((pushFirstFrame_eq_iff f.hom f.map_eq).1 f.frame_eq)) _ _
    (fun U => (identityMap_facts A.operation_eq B.operation_eq f.operation_eq).2.2.2 _ _ U.down) _ _

variable (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ e p.1 p.2) = ⊤)

include htop in
/-- **A map of algebras that carries the lattices to each other is that of a map of chains.** -/
theorem exists_hom_of_push_family {A B : TupleChain H hρ y} {m : A.chain.algebra ⟶ B.chain.algebra}
    (h : (A.family hc).push hc m.hom = B.family hc) : ∃ f : A.Hom B, f.hom.map = m := by
  obtain ⟨hmap, hlat⟩ := Frame.pushLattice_of_toFamily_eq _ hc A.toFrame B.toFrame h
  let o := eqToHom (A.operation_eq.trans B.operation_eq.symm)
  obtain ⟨hT, hN⟩ := identityMap_lift (o := o) A.operation_eq B.operation_eq rfl
    A.toFrame.isHecke B.toFrame.isHecke
  obtain ⟨F, ho, rfl, hF⟩ := A.toFrame.exists_push_eq_of_cuts hc htop B.toFrame o m hmap
    (label_labelMap rfl) hT fun U' => ⟨inputsAt A.operation_eq (hN U').choose,
      (hN U').choose_spec.2, (hlat ⟨(hN U').choose⟩).trans
        (congrArg (B.toFrame.cutLattice e) (hN U').choose_spec.1)⟩
  have hl := (identityMap_facts A.operation_eq B.operation_eq ho).2.1.2
  exact ⟨⟨F, ho, (pushFirstFrame_eq_iff F hmap).2 ((push_toFrame_eq_iff F ho hmap hl).1 (hF hl)),
    hmap⟩, rfl⟩

include htop in
/-- **Every family of lattices is that of a chain with a frame.** -/
theorem exists_family_eq (hy : IsClusterDisjoint X (colour ρ) y) {S : CommAlgCat.{u} k}
    (L : (tupleConditions (H := H) hρ y e).Family S) :
    ∃ (A : TupleChain H hρ y) (h : A.chain.algebra = S),
      (A.family hc).push hc (eqToHom h).hom = L := by
  let b := tupleBase (H := H) hρ y
  let φ : R ⟶ S := CommAlgCat.ofHom L.map
  let x : Label ρ → (testScheme S ⟶ X) := fun j => testHom φ ≫ y j
  have hx : IsClusterDisjoint X (colour ρ) x := fun i j hij =>
    (hy i j hij).restrict (testHom φ).left
  have hσ : Function.Surjective (ULift.up : Label ρ → ULift.{u} (Label ρ)) :=
    fun i => ⟨i.down, rfl⟩
  have hcut : IsCutFamily (b := b) (φ := φ) (fun U => L.lattice ⟨U⟩) ULift.up hρ.isHecke e :=
    ⟨fun U => L.satisfies.1 ⟨U⟩, fun U U' => L.satisfies.2 ⟨Sum.inl (U, U')⟩⟩
  have hxy : ∀ j, x j = testHom φ ≫ b.tuple ⟨j⟩ := fun _ => rfl
  obtain ⟨T, hres, t, hT⟩ := exists_frame_cutLattice_eq (b := b) (y := x) (φ := φ)
    (σ := ULift.up) hρ.isHecke hx hσ hxy hc htop hcut
  let C : ChainPoint.{u, u + 1} X (hopfGroup k H) := T.toChain hx hres
  let f : Frame b C := ⟨hρ.isHecke, φ, ULift.up, hσ, hxy, t⟩
  have hstart : pushLattice b.affine (AlgHom.comp_id f.map.hom) (b.bundleLattice e) =
      f.cutLattice e (startInputs ρ) := by
    obtain ⟨p, hp⟩ := L.satisfies.2 ⟨Sum.inr false⟩
    obtain ⟨p', hp'⟩ := L.satisfies.2 ⟨Sum.inr true⟩
    have ht : ∀ d, (tupleConditions (H := H) hρ y e).ideal ⟨Sum.inr d⟩ = ⊤ := fun _ => rfl
    rw [ht, Ideal.map_top, Ideal.top_pow, Submodule.top_smul] at hp hp'
    exact (le_antisymm hp hp').trans (hT _).symm
  obtain ⟨m, hm⟩ := (f.pushLattice_bundleLattice_eq_iff hc (startInputs ρ) htop).1 hstart
  let A : TupleChain H hρ y := ⟨C, rfl, toTrivialEquiv _ _ m, φ, fun _ => rfl⟩
  have hA : A.toFrame = f := Frame.ext' rfl rfl ((congrArg (fun q : MapOver _ _ _ =>
    (C.restrict (le_topNode hρ.isHecke (fullNode hρ.isHecke (startInputs ρ) ∅) ∅)).hom ≫ q.hom)
      ((toTrivialEquiv _ _).symm_apply_apply m)).trans hm)
  exact ⟨A, rfl, Frame.toFamily_push_id (tupleConditions hρ y e) hc hA _ _ L rfl
    fun U => heq_of_eq (hT U.down)⟩

end TupleChain

variable (hρ) in
/-- **Chains with a frame at a tuple are classified by an ind-projective functor.** -/
theorem exists_tupleClasses [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hy : IsClusterDisjoint X (colour ρ) y) :
    ∃ (F : CommAlgCat.{u} k ⥤ Type (u + 1))
      (p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
        ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1})
      (c : ∀ A : TupleChain H hρ y, F.obj A.chain.algebra),
      IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p ∧
      (∀ A, (coyonedaIsoSchemePoints R).inv.app _ (p.app _ (c A)).down = A.map) ∧
      (∀ {A B : TupleChain H hρ y} (m : A.chain.algebra ⟶ B.chain.algebra),
        F.map m (c A) = c B ↔ ∃ f : A.Hom B, f.hom.map = m) ∧
      ∀ (S : CommAlgCat.{u} k) (z : F.obj S), ∃ (A : TupleChain H hρ y)
        (e : A.chain.algebra = S), F.map (eqToHom e) (c A) = z := by
  classical
  obtain ⟨K⟩ := hH.nonempty_matrixModel
  let D := tupleConditions (H := H) hρ y K.c
  have : Finite D.Cond := inferInstanceAs (Finite (ULift _))
  have := Fintype.ofFinite (ULift.{u} (InputSet ρ))
  refine ⟨D.families K.isComatrix ⋙ CategoryTheory.uliftFunctor.{u + 1},
    D.familiesPoints K.isComatrix, fun A => ULift.up (A.family K.isComatrix),
    D.isIndProjectiveOnAlgebras_familiesPoints K.isComatrix K.adjoin_eq_top K.isIntegral,
    fun A => (coyonedaIsoSchemePoints R).hom_inv_id_app_apply A.chain.algebra _,
    fun m => ⟨fun h => TupleChain.exists_hom_of_push_family K.isComatrix K.adjoin_eq_top
      (congrArg ULift.down h), ?_⟩, fun S z => ?_⟩
  · rintro ⟨f, rfl⟩
    exact congrArg ULift.up (TupleChain.push_family K.isComatrix f)
  · obtain ⟨A, h, hA⟩ := TupleChain.exists_family_eq K.isComatrix K.adjoin_eq_top hy z.down
    exact ⟨A, h, congrArg ULift.up hA⟩

end MainEquivalence

end
