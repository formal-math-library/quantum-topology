import Canon.Lemmas.SatakeTheory.Existence.ClassValues.PartTests

/-!
# Values of sections at test points

A section of the family on correspondences has values on classes along maps of test points with
parts.  They compose, with no sign where one of the maps keeps the level, and where the level and
the algebra stay the same they are bijective at single leaves.

## Main definitions

* `SatakeTheory.testEdge`: the values of a section along maps of test points.

## Main results

* `SatakeTheory.takes_testEdge_comp_left`, `SatakeTheory.takes_testEdge_comp_right`: composites.
* `SatakeTheory.takes_testEdge_restrict`: faces of a chain.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n m : ℕ}
  {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {G : nerve (OperationTest o) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {σ : ComposableArrows O n} {c c' c'' : PartTest o σ}

/-- The point over its part of a test point with a part. -/
def testPart (c : PartTest o σ) : PartPoint ω σ c.right where
  point := (testPoints hG σ).app _ (nerveEquiv.symm c)
  fst_point := (ConcreteCategory.congr_hom (NatTrans.congr_app (testPoints_fst hG σ) (op ⦋0⦌))
    (nerveEquiv.symm c)).trans (ComposableArrows.ext₀ rfl)

/-- The path of points over parts of a map of test points. -/
def testPath (f : c ⟶ c') : SSet.Edge (testPart hG c).point (testPart hG c').point :=
  (nerve.edgeMk f).map (testPoints hG σ)

theorem fst_testPath (f : c ⟶ c') :
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ (testPath hG f).edge =
      ComposableArrows.mk₁ f.right :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (testPoints_fst hG σ) (op ⦋1⦌))
    (ComposableArrows.mk₁ f)).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm :
        (ComposableArrows.mk₁ f ⋙ Comma.snd _ _ : ComposableArrows _ 1) =
          ComposableArrows.mk₁ f.right)

/-- Maps of test points compose. -/
theorem nonempty_compStruct_testPath (f : c ⟶ c') (g : c' ⟶ c'') :
    Nonempty (SSet.Edge.CompStruct (testPath hG f) (testPath hG g) (testPath hG (f ≫ g))) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  exact ⟨t.map (testPoints hG σ)⟩

variable {k : Type u} [CommRing k] (s : partPoints ω σ ⟶ moduleFamily k)

/-- **The value of a section along a map of test points.** -/
@[reducible] def testEdge (f : c ⟶ c') :
    SSet.Edge (s.app _ (testPart hG c).point) (s.app _ (testPart hG c').point) :=
  (testPath hG f).map s

/-- The values of a face are those of the chain. -/
theorem takes_testEdge_restrict (τ : Fin (m + 1) →o Fin (n + 1))
    {c c' : PartTest o (σ.whiskerLeft τ.monotone.functor)} (f : c ⟶ c') {ξ η : ClassTuple k} :
    Takes (testEdge hG (partPoints.restrict ω σ τ ≫ s) f) ξ η ↔
      Takes (testEdge hG s ((PartTest.restrict o σ τ).map f)) ξ η := by
  refine takes_congr ?_
  refine congrArg (s.app _) ((ConcreteCategory.congr_hom (NatTrans.congr_app
    (testPoints_restrict hG σ τ) (op ⦋1⦌)) (ComposableArrows.mk₁ f)).trans
      (congrArg ((testPoints hG σ).app _) ?_))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {β : W ⟶ DGAlgebra k} {s}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {ξ η θ : ClassTuple k}

/-- The position of the operator of a position of the value at a test point. -/
def valuePosition (c : PartTest o σ) :
    Fin (vertexTuple (s.app _ (testPart hG c).point)).index.card ↪o
      Fin (π.obj (σ.obj c.right.level)).card :=
  (Fin.castOrderIso (card_section_point hs (testPart hG c)).symm).toOrderEmbedding.trans
    (c.right.leaves.orderEmbOfFin rfl)

/-- They are under the output of the part. -/
theorem valuePosition_mem (c : PartTest o σ) (p) : valuePosition hG hs c p ∈ c.right.leaves :=
  Finset.orderEmbOfFin_mem _ rfl _

/-- The positions are all those under the output of the part. -/
theorem map_valuePosition (c : PartTest o σ) :
    Finset.univ.map (valuePosition hG hs c).toEmbedding = c.right.leaves := by
  ext a
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    exact Finset.orderEmbOfFin_mem _ rfl _
  · intro ha
    obtain ⟨e, he⟩ : ∃ e, c.right.leaves.orderEmbOfFin rfl e = a := by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin]
      exact ha
    exact ⟨Fin.cast (card_section_point hs (testPart hG c)) e, he⟩

/-- Positions move as those of the operators. -/
theorem indexHom_testEdge_eq_some_iff {c c' : PartTest o σ} (f : c ⟶ c')
    {p : Fin (vertexTuple (s.app _ (testPart hG c).point)).index.card}
    {q : Fin (vertexTuple (s.app _ (testPart hG c').point)).index.card} :
    (levelEdgeMap (testEdge hG s f)).indexHom p = some q ↔
      positionMap π (σ.map (homOfLE f.right.level_le)) (valuePosition hG hs c p) =
        some (valuePosition hG hs c' q) := by
  obtain ⟨e, rfl⟩ := (leafPosition hs (testPart hG c)).surjective p
  obtain ⟨d, rfl⟩ := (leafPosition hs (testPart hG c')).surjective q
  rw [indexHom_eq_leavesMap hs (fst_testPath hG f), Option.map_eq_some_iff]
  refine Iff.trans ⟨fun ⟨d', hd, h⟩ => (leafPosition hs _).injective h ▸ hd,
    fun h => ⟨d, h, rfl⟩⟩ ?_
  exact leavesMap_eq_some_iff f.right

include hs in
/-- A map of test points that keeps the level regroups no inputs. -/
theorem crossing_testEdge_eq_zero {f : c ⟶ c'} (hl : c.right.level = c'.right.level)
    (S : Finset (Fin (vertexTuple (s.app _ (testPart hG c).point)).index.card)) (v) :
    crossing (levelEdgeMap (testEdge hG s f)).indexHom S v = 0 := by
  refine crossing_eq_zero_of_leaves hs (fst_testPath hG f) ?_ S v
  obtain ⟨z, ⟨i, l, j, hil, hlj, r⟩, g⟩ := c
  obtain ⟨z', ⟨i', l', j', hil', hlj', r'⟩, g'⟩ := c'
  obtain rfl : l = l' := hl
  exact leavesMap_monotone_levelEq f.right

include hs in
/-- After a map of test points that keeps the level a position has the inputs of one position. -/
theorem exists_fibre_testEdge_eq {f : c ⟶ c'} (hl : c.right.level = c'.right.level)
    (j : Fin (vertexTuple (s.app _ (testPart hG c').point)).index.card) :
    ∃ i, fibre (levelEdgeMap (testEdge hG s f)).indexHom j = {i} := by
  obtain ⟨d, rfl⟩ := (leafPosition hs (testPart hG c')).surjective j
  have key : ∃ e, ({e | SubOperation.leavesMap f.right e = some d} : Finset _) = {e} := by
    obtain ⟨z, ⟨i, l, j, hil, hlj, r⟩, g⟩ := c
    obtain ⟨z', ⟨i', l', j', hil', hlj', r'⟩, g'⟩ := c'
    obtain rfl : l = l' := hl
    exact exists_leaves_single f.right d
  obtain ⟨e, he⟩ := key
  exact ⟨leafPosition hs (testPart hG c) e, by
    rw [fibre_eq_leaves hs (fst_testPath hG f), he, Finset.map_singleton]; rfl⟩

/-- A position whose image is under the output of the smaller part does not get lost. -/
theorem exists_indexHom_testEdge_eq {f : c ⟶ c'}
    {p : Fin (vertexTuple (s.app _ (testPart hG c).point)).index.card}
    {b : Fin (π.obj (σ.obj c'.right.level)).card} (hb : b ∈ c'.right.leaves)
    (h : positionMap π (σ.map (homOfLE f.right.level_le)) (valuePosition hG hs c p) = some b) :
    ∃ q, (levelEdgeMap (testEdge hG s f)).indexHom p = some q := by
  rw [← map_valuePosition hG hs c', Finset.mem_map] at hb
  obtain ⟨q, -, hq⟩ := hb
  exact ⟨q, (indexHom_testEdge_eq_some_iff hG hs f).2 (h.trans (congrArg some hq.symm))⟩

include hs in
/-- A map of test points that keeps the level keeps the degrees of classes. -/
theorem degree_eq_of_takes {f : c ⟶ c'} (hl : c.right.level = c'.right.level)
    {x : ∀ i, VertexClass (s.app _ (testPart hG c).point) i} {η : ClassTuple k}
    (h : Takes (testEdge hG s f) ⟨_, x⟩ η) {d : ℤ} (hd : ∀ q, (η.cls q).1 = d) {p q}
    (hq : (levelEdgeMap (testEdge hG s f)).indexHom p = some q) : (x p).1 = d := by
  obtain ⟨_, h₁, rfl⟩ := h
  cases h₁
  obtain ⟨i, hi⟩ := exists_fibre_testEdge_eq hG hs hl q
  obtain rfl : p = i := Finset.mem_singleton.1 (hi ▸ mem_fibre.2 hq)
  exact (Finset.sum_singleton _ _).symm.trans ((congrArg (∑ c ∈ ·, (x c).1) hi.symm).trans (hd q))

variable [Algebra ℚ k]

include hs in
/-- **Composites after a map that keeps the level.** -/
theorem takes_testEdge_comp_left {f : c ⟶ c'} (g : c' ⟶ c'')
    (hl : c.right.level = c'.right.level) (hf : Takes (testEdge hG s f) ξ η)
    (hg : Takes (testEdge hG s g) η θ) : Takes (testEdge hG s (f ≫ g)) ξ θ := by
  obtain ⟨t⟩ := nonempty_compStruct_testPath hG f g
  exact hf.comp (t.map s) (fun _ _ => crossing_testEdge_eq_zero hG hs hl _ _) hg

include hs in
/-- **Composites before a map that keeps the level.** -/
theorem takes_testEdge_comp_right (f : c ⟶ c') {g : c' ⟶ c''}
    (hl : c'.right.level = c''.right.level) (hf : Takes (testEdge hG s f) ξ η)
    (hg : Takes (testEdge hG s g) η θ) : Takes (testEdge hG s (f ≫ g)) ξ θ := by
  obtain ⟨t⟩ := nonempty_compStruct_testPath hG f g
  refine hf.comp (t.map s) (fun l v => crossing_eq_zero v fun a ha b hb => ?_) hg
  rintro ⟨-, q, q', hq, hq', hlt⟩
  obtain ⟨p, hp⟩ := exists_fibre_testEdge_eq hG hs hl l
  have key : ∀ {a q}, a ∈ fibre (levelEdgeMap (testEdge hG s (f ≫ g))).indexHom l →
      (levelEdgeMap (testEdge hG s f)).indexHom a = some q → q = p := fun ha hq => by
    have := indexHom_eq_some_of_comp (levelEdgeMap_comp_indexHom (t.map s)) hq (mem_fibre.1 ha)
    exact Finset.mem_singleton.1 (hp ▸ mem_fibre.2 this)
  exact lt_irrefl _ (key ha hq ▸ key hb hq' ▸ hlt)

/-- The algebra of test points stays the same along a map. -/
def KeepsAlgebra (R : nerve T ⟶ DGAlgebra k) {z z' : T} (f : z ⟶ z') : Prop :=
  R.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
    (DGAlgebra k).σ 0 (R.app (op ⦋0⦌) (nerveEquiv.symm z))

omit [Algebra ℚ k] in
theorem keepsAlgebra_id (R : nerve T ⟶ DGAlgebra k) (z : T) : KeepsAlgebra R (𝟙 z) :=
  (congrArg (R.app _) (nerve.σ₀_mk₀_eq z).symm).trans (SSet.σ_naturality_apply R 0 _)

omit [Algebra ℚ k] in
include hs in
/-- The value of a section along a map of test points that keeps the level is coCartesian. -/
theorem isCoCartesianEdge_testEdge (f : c ⟶ c') (hl : c.right.level = c'.right.level) :
    IsCoCartesianEdge (moduleFamilyProj k) (testEdge hG s f).edge :=
  hs.2 _ ((congrArg SubOperation.IsLevelEdge (fst_testPath hG f)).mpr hl)

variable {R : nerve T ⟶ DGAlgebra k} (hR : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ R)

include hs hR

omit [Algebra ℚ k] in
/-- The algebras of the value of a section along a map of test points. -/
theorem toAlgebra_testEdge (f : c ⟶ c') : (moduleFamilyToAlgebra k).app _ (testEdge hG s f).edge =
    R.app (op ⦋1⦌) (ComposableArrows.mk₁ f.left) := by
  have key : testPoints hG σ ≫ pullback.snd _ _ ≫ β =
      nerveMap (PartTest.toOperationTest o σ ⋙ Comma.fst _ _) ≫ R := by
    rw [← Category.assoc, testPoints_snd, Category.assoc, hR]
    rfl
  refine (congrArg Prod.fst
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) (testPath hG f).edge)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋1⦌))
    (ComposableArrows.mk₁ f)).trans (congrArg (R.app _) ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Where the level and the algebra stay the same** the value is a quasi-isomorphism at a single
leaf. -/
theorem isQuasiIsoAt_testEdge {f : c ⟶ c'} (hl : c.right.level = c'.right.level)
    (hf : KeepsAlgebra R f.left)
    {i : Fin (vertexTuple (s.app _ (testPart hG c).point)).index.card}
    {j : Fin (vertexTuple (s.app _ (testPart hG c').point)).index.card}
    (hi : fibre (levelEdgeMap (testEdge hG s f)).indexHom j = {i}) :
    ((levelEdgeMap (testEdge hG s f)).maps j).IsQuasiIsoAt i := by
  have h := (toAlgebra_testEdge hG hs hR f).trans hf
  refine isQuasiIsoAt_of_coCartesian _ (isCoCartesianEdge_testEdge hG hs f hl)
    (h.trans (congrArg ((DGAlgebra k).σ 0) ?_)) hi
  refine Eq.trans ?_ (congrArg ((moduleFamilyToAlgebra k).app _) (testEdge hG s f).src_eq)
  refine Eq.trans ?_ (SSet.δ_naturality_apply (moduleFamilyToAlgebra k) 1 _).symm
  exact ((congrArg ((DGAlgebra k).δ 1) h).trans
    (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)).symm

end SatakeTheory
