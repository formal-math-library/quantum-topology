import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Faces
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestLoops

/-!
# Faces of test chains

A test chain read over the join of all steps between members of a sequence of places is a test
chain.

## Main definitions and results

* `SatakeTheory.testFace`: the face of test chains.
* `SatakeTheory.testFace_comp`: faces of faces are faces.
* `SatakeTheory.testFace_readTestChains`: faces are read as test chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.ChainMoves
open SatakeTheory.OneLabel
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.PlacedSteps (PlacedOperation toSteps node_lift joinReading reading alongOperation
  joinReading_comp)

namespace SatakeTheory

/-- The chain over the join of steps read from one over the join of more steps. -/
def JoinedChain.rejoin {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {n m : ℕ}
    (A : JoinedChain.{u, w} X G n) (R : StepReading.{w} n (convolveSteps.{w} m) 0) :
    JoinedChain.{u, w} X G m where
  algebra := A.algebra
  points := A.points
  disjoint := A.read_disjoint
  torsor x := A.readTorsor R x
  restrict h := A.readRestrict R h
  restrict_refl x := A.restrict_refl (R.node x)
  restrict_trans h h' := A.restrict_trans (R.node_mono h) (R.node_mono h')

/-- Maps read twice are maps read once. -/
theorem JoinedChain.readMap_readMap {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {n m p q p' q' : ℕ}
    {A B : JoinedChain.{u, w} X G n} {R : StepReading.{w} n (convolveSteps.{w} m) 0}
    {f : steps.{w} p ⟶ steps q} {r : Fin q} {f' : steps.{w} p' ⟶ steps q'} {r' : Fin q'}
    {R₁ : StepReading m f r} {R₂ : StepReading m f' r'}
    {o : stepsOperation f r ⟶ stepsOperation f' r'}
    (g : ChainPoint.Hom A.toChain B.toChain)
    (h : ∀ x, R.node (x.lift (𝟙 (joinedSteps m))) ≤ (R.node x).lift g.operation)
    (h' : ∀ x, R₁.node (x.lift o) ≤ (R₂.node x).lift (𝟙 (joinedSteps m)))
    (h'' : ∀ x, (R.comp R₁).node (x.lift o) ≤ ((R.comp R₂).node x).lift g.operation) :
    readMap (A := A.rejoin R) (B := B.rejoin R) (o := o)
        (readMap (R₁ := R) (R₂ := R) (o := 𝟙 (joinedSteps m)) g h) h' =
      readMap (R₁ := R.comp R₁) (R₂ := R.comp R₂) g h'' :=
  ChainPoint.Hom.ext' (A := A.read (R.comp R₁)) (B := B.read (R.comp R₂))
    (f := readMap (A := A.rejoin R) (B := B.rejoin R) (o := o)
        (readMap (R₁ := R) (R₂ := R) (o := 𝟙 (joinedSteps m)) g h) h') rfl rfl fun x =>
      (ChainPoint.comp_restrict_self (A := A.read (R.comp R₁)) _ _).trans
        (ChainPoint.comp_restrict (A := A.toChain) (g.torsor (R.node (R₂.node x))).hom _ _)

section Frames

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : ChainPoint.{u, w} X G}
  {x N N' : ChainNode C.operation}

/-- A frame read at a node to which its node restricts. -/
def BundleFrame.restrict (h : x ≤ N) (s : BundleFrame (C.torsor x)) : BundleFrame (C.torsor N) :=
  ⟨sectionAt h s.toTot s.toTot_proj, sectionAt_proj h _ _⟩

/-- Frames read twice are frames read once. -/
theorem BundleFrame.restrict_restrict (h : x ≤ N) (h' : N ≤ N') (s : BundleFrame (C.torsor x)) :
    (s.restrict h).restrict h' = s.restrict (h.trans h') := by
  have key : ∀ {t t' : BundleFrame (C.torsor N')}, t.toTot = t'.toTot → t = t' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  refine key (eq_sectionAt (h.trans h') s.toTot s.toTot_proj (BundleFrame.toTot_proj _) ?_)
  have h₁ := sectionAt_restrict h' (s.restrict h).toTot (s.restrict h).toTot_proj
  have h₂ := sectionAt_restrict h s.toTot s.toTot_proj
  refine (congrArg (_ ≫ ·) (C.restrict_trans h h').symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (C.restrict h).hom) h₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (discMap h' ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ s.toTot) (discMap_comp h h')))))))

end Frames

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {n m : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2))

variable {𝒜 F} in
/-- The face of a test chain. -/
def TestChain.face (A : TestChain 𝒜 F n) : TestChain 𝒜 F m where
  toJoinedChain := A.toJoinedChain.rejoin (joinReading c)
  coordinate := A.coordinate
  frame x := A.frame ((joinReading c).node x)
  outer := A.outer.restrict (C := A.toChain) (x := topNode rfl)
    (N := (joinReading c).node (topNode rfl))
    ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩
  hasSpinorChart o := by
    have h := A.hasSpinorChart ((alongOperation c).obj o)
    rw [← joinReading_comp] at h
    exact h

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
variable {𝒜 F} in
/-- Maps of test chains keep the nodes read over the join of steps. -/
theorem TestChain.node_le_lift_face {A B : TestChain 𝒜 F n} (g : A.toPoint ⟶ B.toPoint)
    (x : ChainNode (joinedSteps.{u + 1} m)) :
    (joinReading c).node (x.lift (𝟙 (joinedSteps.{u + 1} m))) ≤
      ((joinReading c).node x).lift (ChainPoint.Hom.operation g.1) := by
  rw [ChainNode.lift_id]
  exact TestChain.le_lift g _

variable {𝒜 F} in
/-- The face of a map of test chains. -/
def TestChain.faceMap {A B : TestChain 𝒜 F n} (g : A.toPoint ⟶ B.toPoint) :
    (A.face c).toPoint ⟶ (B.face c).toPoint :=
  let f : (A.face c).toChain ⟶ (B.face c).toChain := JoinedChain.readMap (A := A.toJoinedChain)
    (B := B.toJoinedChain) (R₁ := joinReading c) (R₂ := joinReading c) (o := 𝟙 _) g.1
    (TestChain.node_le_lift_face c g)
  ⟨f, IsHomLift.map (chainBase k H X ⋙ CategoryTheory.Prod.fst _ _) f⟩

/-- **The face of test chains.** -/
def testFace : (testChains hH 𝒜 F n).toBasedCategory ⥤ᵇ (testChains hH 𝒜 F m).toBasedCategory where
  toFunctor :=
    { obj := TestChain.face c
      map := fun {A B} g => InducedCategory.homMk (TestChain.faceMap (A := A) (B := B) c g.hom)
      map_id := fun A => InducedCategory.hom_ext (Functor.Fiber.hom_ext
        (JoinedChain.readMap_id (A := TestChain.toJoinedChain A) (R₁ := joinReading c)
          (TestChain.node_le_lift_face c (𝟙 (TestChain.toPoint A)))))
      map_comp := fun {A B C} f g => InducedCategory.hom_ext (Functor.Fiber.hom_ext
        (JoinedChain.readMap_comp (A := TestChain.toJoinedChain A)
          (B := TestChain.toJoinedChain B) (C := TestChain.toJoinedChain C) f.hom.1 g.hom.1
          (TestChain.node_le_lift_face c f.hom) (TestChain.node_le_lift_face c g.hom)
          (Category.comp_id _).symm _)) }
  w := rfl

/-- Functors to an induced category with equal values and equal composites to the category. -/
theorem eq_of_comp_inducedFunctor {J T C : Type*} [Category* J] [Category* C] {f : T → C}
    {F G : J ⥤ InducedCategory C f} (h₀ : ∀ j, F.obj j = G.obj j)
    (h : F ⋙ inducedFunctor f = G ⋙ inducedFunctor f) : F = G :=
  CategoryTheory.Functor.ext h₀ fun _ _ g => (inducedFunctor f).map_injective (by
    simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h g)

/-- Functors to a full subcategory are determined by their composites to the category. -/
theorem eq_of_comp_ι {J C : Type*} [Category* J] [Category* C] {P : ObjectProperty C}
    {F G : J ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G :=
  CategoryTheory.Functor.ext
    (fun j => ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.congr_obj h j))
    fun _ _ g => P.ι.map_injective (by
      simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h g)

section Readings

variable (S : ∀ o : PlacedOperation.{u + 1} (m + 1), StepReading.{u + 1} n o.hom.1 o.root)
  (hS : ∀ {o o'} (f : o ⟶ o') (x : ChainNode ((toSteps (m + 1)).obj o')),
    (S o).node (x.lift ((toSteps (m + 1)).map f)) ≤ (S o').node x)

/-- Test chains read by readings that respect the parts of operations. -/
def readAlong : (testChains hH 𝒜 F n).obj × PlacedOperation.{u + 1} (m + 1) ⥤
    ChainPoint.{u, u + 1} X (hopfGroup k H) where
  obj A := JoinedChain.read (TestChain.toJoinedChain A.1) (S A.2)
  map {A B} g := JoinedChain.readMap (A := TestChain.toJoinedChain A.1)
    (B := TestChain.toJoinedChain B.1) (R₁ := S A.2) (R₂ := S B.2) (o := (toSteps (m + 1)).map g.2)
    g.1.hom.1 fun x => (hS g.2 x).trans (TestChain.le_lift g.1.hom _)
  map_id A := JoinedChain.readMap_id (A := TestChain.toJoinedChain A.1) (R₁ := S A.2)
    fun x => (hS (𝟙 A.2) x).trans (TestChain.le_lift (𝟙 (TestChain.toPoint A.1)) _)
  map_comp {A B C} f g := JoinedChain.readMap_comp (A := TestChain.toJoinedChain A.1)
    (B := TestChain.toJoinedChain B.1) (C := TestChain.toJoinedChain C.1) f.1.hom.1 g.1.hom.1
    (fun x => (hS f.2 x).trans (TestChain.le_lift f.1.hom _))
    (fun x => (hS g.2 x).trans (TestChain.le_lift g.1.hom _)) ((toSteps (m + 1)).map_comp f.2 g.2) _

/-- **Faces are read as test chains** over the operations between the places. -/
theorem testFace_readTestChains :
    (testFace hH 𝒜 F c).toFunctor.prod (𝟭 _) ⋙ readTestChains hH 𝒜 F m =
      (𝟭 _ : (testChains hH 𝒜 F n).obj ⥤ _).prod (alongOperation c) ⋙ readTestChains hH 𝒜 F n := by
  refine eq_of_comp_ι ?_
  have h₁ : ((testFace hH 𝒜 F c).toFunctor.prod (𝟭 _) ⋙ readTestChains hH 𝒜 F m) ⋙
      ObjectProperty.ι _ = readAlong hH 𝒜 F (fun o => (joinReading c).comp (reading o))
        fun f x => (congrArg (joinReading c).node (node_lift f x)).le := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun A B g =>
      Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact JoinedChain.readMap_readMap (A := TestChain.toJoinedChain A.1)
      (B := TestChain.toJoinedChain B.1) g.1.hom.1 (TestChain.node_le_lift_face c g.1.hom) _ _
  have h₂ : ((𝟭 _ : (testChains hH 𝒜 F n).obj ⥤ _).prod (alongOperation c) ⋙
      readTestChains hH 𝒜 F n) ⋙ ObjectProperty.ι _ =
        readAlong hH 𝒜 F (fun o => reading ((alongOperation c).obj o))
          fun f x => (node_lift ((alongOperation c).map f) x).le := rfl
  rw [h₁, h₂]
  congr 1
  exact funext (joinReading_comp c)

end Readings

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Readings of the join of all steps of a sequence compose. -/
theorem joinReading_trans {l : ℕ} (d : Fin (l + 2) ↪o Fin (m + 2)) :
    (joinReading.{u + 1} c).comp (joinReading d) = joinReading (d.trans c) :=
  (joinReading_comp c (PlacedSteps.joinPlaced d)).trans (StepReading.ext rfl)

/-- Test chains read over the join of fewer steps. -/
def rejoinTestChains (R : StepReading.{u + 1} n (convolveSteps.{u + 1} m) 0) :
    (testChains hH 𝒜 F n).obj ⥤ (chainsOver k H X (joinedSteps.{u + 1} m)).obj where
  obj A := ((TestChain.toJoinedChain A).rejoin R).toPoint
  map {A B} g :=
    let f : ((TestChain.toJoinedChain A).rejoin R).toChain ⟶
        ((TestChain.toJoinedChain B).rejoin R).toChain :=
      JoinedChain.readMap (A := TestChain.toJoinedChain A) (B := TestChain.toJoinedChain B)
        (R₁ := R) (R₂ := R) (o := 𝟙 (joinedSteps m)) g.hom.1
        fun x => (congrArg R.node (ChainNode.lift_id x)).le.trans (TestChain.le_lift g.hom _)
    ⟨f, IsHomLift.map (chainBase k H X ⋙ CategoryTheory.Prod.fst _ _) f⟩
  map_id A := Functor.Fiber.hom_ext
    (JoinedChain.readMap_id (A := TestChain.toJoinedChain A) (R₁ := R) _)
  map_comp {A B C} f g := Functor.Fiber.hom_ext
    (JoinedChain.readMap_comp (A := TestChain.toJoinedChain A) (B := TestChain.toJoinedChain B)
      (C := TestChain.toJoinedChain C) f.hom.1 g.hom.1 _ _ (Category.comp_id _).symm _)

variable {𝒜 F} in
/-- A test chain read over the join of fewer steps. -/
def TestChain.rejoin (A : TestChain 𝒜 F n) (I : Set (Fin (m + 1)) → Set (Fin (n + 1)))
    {h₁ : ∀ (x : ChainNode (joinedSteps m)) a b, a < b → b ∈ I x.inputs → a ∈ I x.inputs}
    {h₂ : ∀ x x' : ChainNode (joinedSteps m), x ≤ x' → ∀ a, ¬ (a ∈ I x.inputs ↔ a ∈ I x'.inputs) →
      ∀ j, FactorisationOperation.Near (joinedSteps m) x'.support j → j ∈ x'.punctured}
    (hR : ∀ o, SatakeTheory.hasSpinorChart 𝒜 F
      (A.read ((StepReading.mk (fun x => I x.inputs) h₁ h₂).comp (reading o)))) :
    TestChain 𝒜 F m where
  toJoinedChain := A.toJoinedChain.rejoin ⟨fun x => I x.inputs, h₁, h₂⟩
  coordinate := A.coordinate
  frame x := A.frame (StepReading.node ⟨fun x => I x.inputs, h₁, h₂⟩ x)
  outer := A.outer.restrict (C := A.toChain) (x := topNode rfl)
    (N := StepReading.node ⟨fun x => I x.inputs, h₁, h₂⟩ (topNode rfl))
    ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩
  hasSpinorChart := hR

/-- The inputs made before those of a sequence of places. -/
def joinInputs (s : Set (Fin (m + 1))) : Set (Fin (n + 1)) :=
  {b | b.castSucc < c 0 ∨ ∃ a ∈ s, b.castSucc < c a.succ}

theorem joinInputs_comp {l : ℕ} (d : Fin (l + 2) ↪o Fin (m + 2)) :
    joinInputs c ∘ joinInputs d = joinInputs (d.trans c) := by
  refine funext fun s => Set.ext fun b => ?_
  change (b.castSucc < c 0 ∨ ∃ a : Fin (m + 1), (a.castSucc < d 0 ∨
    ∃ a' ∈ s, a.castSucc < d a'.succ) ∧ b.castSucc < c a.succ) ↔
      b.castSucc < c (d 0) ∨ ∃ a' ∈ s, b.castSucc < c (d a'.succ)
  simp only [PlacedSteps.lt_iff_exists_step c _ (d _)]
  grind

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
variable {𝒜 F} in
theorem TestChain.face_face {l : ℕ} (d : Fin (l + 2) ↪o Fin (m + 2)) (A : TestChain 𝒜 F n) :
    (A.face c).face d = A.face (d.trans c) := by
  have h₁ : ∀ {B : JoinedChain.{u, u + 1} X (hopfGroup k H) l} {x f s s' h h'}, s = s' →
      TestChain.mk (𝒜 := 𝒜) (F := F) B x f s h = TestChain.mk B x f s' h' := by
    rintro _ _ _ _ _ _ _ rfl
    rfl
  have h₂ : ∀ {I I' : Set (Fin (l + 1)) → Set (Fin (n + 1))} {x y h x' y' h'}, I = I' →
      A.rejoin I (h₁ := x) (h₂ := y) h = A.rejoin I' (h₁ := x') (h₂ := y') h' := by
    rintro _ _ _ _ _ _ _ _ rfl
    rfl
  let B := (A.face c).face d
  let R := (joinReading c).comp (joinReading d)
  have hs := BundleFrame.restrict_restrict (C := A.toChain) (x := topNode rfl)
    (N := (joinReading c).node (topNode rfl)) (N' := R.node (topNode rfl))
    ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩
    ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩ A.outer
  have e₁ : B = A.rejoin (joinInputs c ∘ joinInputs d) (h₁ := R.mem_of_lt) (h₂ := R.mem_punctured)
      B.hasSpinorChart :=
    h₁ (B := B.toJoinedChain) (x := B.coordinate) (f := B.frame) (s := B.outer)
      (h := B.hasSpinorChart) hs
  have e₂ : A.rejoin (joinInputs c ∘ joinInputs d) (h₁ := R.mem_of_lt) (h₂ := R.mem_punctured)
      B.hasSpinorChart = A.rejoin (joinInputs (d.trans c))
        (h₁ := (joinReading (d.trans c)).mem_of_lt) (h₂ := (joinReading (d.trans c)).mem_punctured)
        (A.face (d.trans c)).hasSpinorChart :=
    h₂ (joinInputs_comp c d)
  exact e₁.trans e₂

/-- Faces of faces are faces. -/
theorem testFace_comp {l : ℕ} (d : Fin (l + 2) ↪o Fin (m + 2)) :
    (testFace hH 𝒜 F c).comp (testFace hH 𝒜 F d) = testFace hH 𝒜 F (d.trans c) := by
  suffices h : (testFace hH 𝒜 F c).toFunctor ⋙ (testFace hH 𝒜 F d).toFunctor =
      (testFace hH 𝒜 F (d.trans c)).toFunctor by
    have key : ∀ {G G' : (testChains hH 𝒜 F n).toBasedCategory ⥤ᵇ
        (testChains hH 𝒜 F l).toBasedCategory}, G.toFunctor = G'.toFunctor → G = G' := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl
      rfl
    exact key h
  have h : ((testFace hH 𝒜 F c).toFunctor ⋙ (testFace hH 𝒜 F d).toFunctor) ⋙
      inducedFunctor TestChain.toPoint =
        rejoinTestChains hH 𝒜 F ((joinReading c).comp (joinReading d)) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun A B g =>
      Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Functor.Fiber.hom_ext (JoinedChain.readMap_readMap (A := TestChain.toJoinedChain A)
      (B := TestChain.toJoinedChain B) g.hom.1 (TestChain.node_le_lift_face c g.hom) _ _)
  exact eq_of_comp_inducedFunctor (TestChain.face_face c d)
    (h.trans (congrArg (rejoinTestChains hH 𝒜 F) (joinReading_trans c d)))

end SatakeTheory

end
