/-
The resolution moduli spaces of Lipshitz and Sarkar.
-/
import Canon.Lemmas.Khovanov.LadybugBetween
import Canon.Lemmas.StatementNotions.KhovanovFlow.Source

/-!
# Resolution moduli spaces

Lipshitz and Sarkar attach a space `M(D, x, y)` to every decorated resolution configuration
`(D, x, y)`, with a map to a space of morphisms of the cube flow category, by induction on the
number of arcs.  The Khovanov flow category of a link diagram `L` is made of these spaces: the space
of morphisms from a generator `x` over the vertex `u` to a generator `y` over the vertex `v` is the
space of the configuration `D_L(v) ∖ D_L(u)` with the labels that `x` and `y` give to its circles.
This file has these spaces for the resolution configurations of a link diagram.

## Main definitions

* `StatementNotions.Precedes`: the order of labelled resolution configurations.
* `StatementNotions.DecoratedConfiguration D`: the decorated resolution configurations of a diagram.
* `StatementNotions.ResolutionSpaces D`: a space for every decorated resolution configuration, with a
  map to the cube flow category and with compositions.
* `StatementNotions.ResolutionSpaces.IsModuli M`: they are resolution moduli spaces.
* `StatementNotions.ResolutionSpaces.FlowCategory M o J`: the flow category that is made of them.
-/

open CategoryTheory Diagram KhovanovB

namespace StatementNotions

variable {D : PD}

/-- The order `≼` of labelled resolution configurations, for the generators of the Khovanov complex
of a diagram: `y ≼ x` if a chain of generators leads from `y` to `x`, in which every generator
occurs in the Khovanov differential of the one before it. -/
def Precedes : EnhancedState D → EnhancedState D → Prop :=
  Relation.ReflTransGen fun y x => differentialCoeff D x y ≠ 0

/-- A generator that occurs in the differential of another lies over a higher vertex. -/
theorem state_le_of_differentialCoeff_ne_zero {x y : EnhancedState D}
    (h : differentialCoeff D x y ≠ 0) (c : D.Crossing) : y.state c ≤ x.state c := by
  obtain ⟨c', -, e⟩ := LadybugBetween.exists_update_of_incidence_ne_zero h
  exact e ▸ le_update_self_iff.2 (Bool.le_true _) c

/-- The vertices grow along the order. -/
theorem Precedes.state_le {y x : EnhancedState D} (h : Precedes y x) (c : D.Crossing) :
    y.state c ≤ x.state c := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (state_le_of_differentialCoeff_ne_zero h c)

/-- The circles of the state `w` that pass through a crossing at which the states `v` and `u`
differ. For `w = v` they are the circles of the resolution configuration `D_L(v) ∖ D_L(u)`, that is,
the circles of `v` that are no circles of `u`. Its arcs are the crossings at which `v` and `u`
differ. -/
def CutCircle (D : PD) (v u w : D.State) : Type :=
  {Z : D.Circle w // ∃ (c : D.Crossing) (i : ZMod 4), v c ≠ u c ∧ D.dartCircle w (c, i) = Z}

/-- A circle through an arc of a configuration, as a circle through an arc of a larger one. -/
def CutCircle.ofLe {v u v' u' w : D.State} (h : ∀ c, v' c ≠ u' c → v c ≠ u c)
    (Z : CutCircle D v' u' w) : CutCircle D v u w :=
  ⟨Z.1, Z.2.imp fun c => .imp fun _ => .imp_left (h c)⟩

/-- A **decorated resolution configuration** `(D_L(v) ∖ D_L(u), x, y)` of the diagram `D`. The
labelling `y` is one of the circles of the configuration, the labelling `x` is one of the circles of
its maximal surgery `D_L(u) ∖ D_L(v)`, and `y ≼ x`: they are restrictions of two generators in this
order. -/
structure DecoratedConfiguration (D : PD) where
  /-- The state `v`. -/
  bottom : D.State
  /-- The state `u`. -/
  top : D.State
  /-- The labels of the circles of `D_L(v) ∖ D_L(u)`. -/
  y : CutCircle D bottom top bottom → Bool
  /-- The labels of the circles of `D_L(u) ∖ D_L(v)`. -/
  x : CutCircle D bottom top top → Bool
  /-- The second labelling follows the first. -/
  exists_precedes : ∃ Y X, (fun Z => Y Z.1) = y ∧ (fun Z => X Z.1) = x ∧
    Precedes ⟨bottom, Y⟩ ⟨top, X⟩

/-- The decorated resolution configuration of two generators `y ≼ x`: the labels of the circles
through the crossings at which the two states differ. -/
def Precedes.configuration {y x : EnhancedState D} (h : Precedes y x) :
    DecoratedConfiguration D where
  bottom := y.state
  top := x.state
  y Z := y.label Z.1
  x Z := x.label Z.1
  exists_precedes := ⟨y.label, x.label, rfl, rfl, h⟩

namespace DecoratedConfiguration

/-- The labelled resolution configurations `(E, z)` with `(D, y) ≼ (E, z) ≼ (s(D), x)`: the elements
of the source's partially ordered set `P(D, x, y)`. -/
structure Between (K : DecoratedConfiguration D) where
  /-- The state of `E`. -/
  state : D.State
  /-- The labels of the circles of `E`. -/
  z : CutCircle D K.bottom K.top state → Bool
  /-- The labelling lies between the two labellings of the decorated configuration. -/
  exists_precedes : ∃ Y Z X, (fun C => Y C.1) = K.y ∧ (fun C => Z C.1) = z ∧
    (fun C => X C.1) = K.x ∧ Precedes ⟨K.bottom, Y⟩ ⟨state, Z⟩ ∧ Precedes ⟨state, Z⟩ ⟨K.top, X⟩

variable {K : DecoratedConfiguration D} (E : K.Between)

theorem Between.state_le (c : D.Crossing) : K.bottom c ≤ E.state c ∧ E.state c ≤ K.top c := by
  obtain ⟨Y, Z, X, -, -, -, h₁, h₂⟩ := E.exists_precedes
  exact ⟨h₁.state_le c, h₂.state_le c⟩

/-- The arcs of `D ∖ E` are arcs of `D`. -/
theorem Between.ne_of_bottom_ne (c : D.Crossing) (h : K.bottom c ≠ E.state c) :
    K.bottom c ≠ K.top c :=
  fun e => h (le_antisymm (E.state_le c).1 (e ▸ (E.state_le c).2))

/-- The arcs of `E` are arcs of `D`. -/
theorem Between.ne_of_ne_top (c : D.Crossing) (h : E.state c ≠ K.top c) :
    K.bottom c ≠ K.top c :=
  fun e => h (le_antisymm (E.state_le c).2 (e ▸ (E.state_le c).1))

/-- The decorated resolution configuration `(D ∖ E, z|, y|)`. -/
def Between.lower : DecoratedConfiguration D where
  bottom := K.bottom
  top := E.state
  y Z := K.y (Z.ofLe E.ne_of_bottom_ne)
  x Z := E.z (Z.ofLe E.ne_of_bottom_ne)
  exists_precedes := by
    obtain ⟨Y, Z, X, h₁, h₂, -, h, -⟩ := E.exists_precedes
    exact ⟨Y, Z, funext fun C => congrFun h₁ (C.ofLe _), funext fun C => congrFun h₂ (C.ofLe _), h⟩

/-- The decorated resolution configuration `(E ∖ s(D), x|, z|)`. -/
def Between.upper : DecoratedConfiguration D where
  bottom := E.state
  top := K.top
  y Z := E.z (Z.ofLe E.ne_of_ne_top)
  x Z := K.x (Z.ofLe E.ne_of_ne_top)
  exists_precedes := by
    obtain ⟨Y, Z, X, -, h₁, h₂, -, h⟩ := E.exists_precedes
    exact ⟨Z, X, funext fun C => congrFun h₁ (C.ofLe _), funext fun C => congrFun h₂ (C.ofLe _), h⟩

end DecoratedConfiguration

/-- The labelled resolution configuration of a generator between two others. -/
def Precedes.between {y z x : EnhancedState D} (h : Precedes y z) (h' : Precedes z x) :
    (show Precedes y x from h.trans h').configuration.Between where
  state := z.state
  z Z := z.label Z.1
  exists_precedes := ⟨y.label, z.label, x.label, rfl, rfl, rfl, h, h'⟩

/-- The object of the cube flow category over a vertex. -/
abbrev cubeVertex (s : D.State) : CubeFlowCategory.{0} D.numCrossings :=
  ⟨⟨s⟩, PUnit.unit⟩

/-- A space for every decorated resolution configuration of a diagram, with a map to the cube flow
category and with associative compositions over it. A configuration without arcs, which the source
leaves out, has a space with a neutral element. The source's spaces depend on the circles and the
arcs alone; here they may also depend on the states `v` and `u` that cut them out. -/
structure ResolutionSpaces (D : PD) where
  /-- The space `M(D, x, y)`. -/
  Space : DecoratedConfiguration D → Type
  /-- Its topology. -/
  [topologicalSpace (K : DecoratedConfiguration D) : TopologicalSpace (Space K)]
  /-- The map `𝓕` from the space of a configuration to the space of morphisms between the two
  vertices in the cube flow category. -/
  toCube {K : DecoratedConfiguration D} : Space K → (cubeVertex K.top ⟶ cubeVertex K.bottom)
  /-- The composition `M(D ∖ E, z|, y|) × M(E ∖ s(D), x|, z|) ⟶ M(D, x, y)` of (RM-1). -/
  comp {K : DecoratedConfiguration D} (E : K.Between) : Space E.upper → Space E.lower → Space K
  /-- The composition lies over the composition of the cube flow category. -/
  toCube_comp {K : DecoratedConfiguration D} (E : K.Between) (f : Space E.upper)
    (g : Space E.lower) : toCube (comp E f g) = toCube f ≫ toCube g
  /-- The neutral element for a configuration without arcs. -/
  id {x : EnhancedState D} (h : Precedes x x) : Space h.configuration
  id_comp {y x : EnhancedState D} (h : Precedes y x) (h' : Precedes x x)
    (f : Space h.configuration) : comp (h.between h') (id h') f = f
  comp_id {y x : EnhancedState D} (h : Precedes y x) (h' : Precedes y y)
    (f : Space h.configuration) : comp (h'.between h) f (id h') = f
  assoc {w y z x : EnhancedState D} (h₁ : Precedes w y) (h₂ : Precedes y z) (h₃ : Precedes z x)
    (f : Space h₃.configuration) (g : Space h₂.configuration) (k : Space h₁.configuration) :
    comp (h₁.between (h₂.trans h₃)) (comp (h₂.between h₃) f g) k =
      comp (Precedes.between (h₁.trans h₂) h₃) f (comp (h₁.between h₂) g k)

namespace ResolutionSpaces

instance (M : ResolutionSpaces D) (K : DecoratedConfiguration D) : TopologicalSpace (M.Space K) :=
  M.topologicalSpace K

/-- The spaces satisfy the conditions (RM-1) to (RM-4) of Lipshitz and Sarkar, and the space of a
configuration with one arc is a point. -/
structure IsCubical (M : ResolutionSpaces D) : Prop where
  /-- The spaces are compact. -/
  compactSpace (K : DecoratedConfiguration D) : CompactSpace (M.Space K)
  /-- The composition is continuous. -/
  continuous_comp {K : DecoratedConfiguration D} (E : K.Between) :
    Continuous fun f : M.Space E.upper × M.Space E.lower => M.comp E f.1 f.2
  /-- Condition (RM-2): the faces of `M(D, x, y)` are the disjoint unions of the products
  `M(D ∖ E, z|, y|) × M(E ∖ s(D), x|, z|)`. -/
  existsUnique_comp {K : DecoratedConfiguration D} (f : M.Space K) {w : D.State}
    (g : cubeVertex K.top ⟶ cubeVertex w) (h : cubeVertex w ⟶ cubeVertex K.bottom)
    (e : g ≫ h = M.toCube f) :
    ∃! p : Σ E : K.Between, M.Space E.upper × M.Space E.lower,
      p.1.state = w ∧ M.comp p.1 p.2.1 p.2.2 = f
  /-- Conditions (RM-3) and (RM-4): the map to the cube flow category is a covering map. It is
  trivial, because the space of morphisms of the cube flow category is simply connected. -/
  isCoveringMap (K : DecoratedConfiguration D) : IsCoveringMap (M.toCube (K := K))
  /-- The space of a configuration with at most one arc is a point. -/
  card_space {K : DecoratedConfiguration D}
    (hK : {c | K.bottom c ≠ K.top c}.Subsingleton) : Nat.card (M.Space K) = 1

/-- The spaces are **resolution moduli spaces** in the sense of Lipshitz and Sarkar. -/
structure IsModuli (M : ResolutionSpaces D) : Prop extends M.IsCubical where
  /-- The space of a configuration with two arcs consists of intervals. Two composites that are the
  ends of one interval are so by the rule of the source, with the ladybug matching. -/
  isFlowInterval {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (ha : s a = false)
    (hb : s b = false) {w : D.Circle s → Bool} {l : D.Circle (Function.update s a true) → Bool}
    {l' : D.Circle (Function.update s b true) → Bool}
    {m : D.Circle (Function.update (Function.update s a true) b true) → Bool}
    (h₁ : Precedes ⟨s, w⟩ ⟨_, l⟩) (h₂ : Precedes ⟨_, l⟩ ⟨_, m⟩) (h₁' : Precedes ⟨s, w⟩ ⟨_, l'⟩)
    (h₂' : Precedes ⟨_, l'⟩ ⟨_, m⟩) (f : M.Space h₂.configuration) (g : M.Space h₁.configuration)
    (f' : M.Space h₂'.configuration) (g' : M.Space h₁'.configuration)
    (h : connectedComponent (M.comp (h₁.between h₂) f g) =
      connectedComponent (M.comp (h₁'.between h₂') f' g')) :
    Published3.IsFlowInterval D s a b w l l' ⟨_, m⟩

/-- The **Khovanov flow category** made of resolution moduli spaces, for the set `J` of quantum
gradings: its objects are the generators. -/
def FlowCategory (_ : ResolutionSpaces D) (o : D.Orientation) (J : Set ℤ) : Type :=
  KhovanovGenerator D o J

variable (M : ResolutionSpaces D) (o : D.Orientation) (J : Set ℤ)

/-- A morphism from `x` to `y` is a point of `M(D_L(v) ∖ D_L(u), x|, y|)`, and there is none unless
`y ≼ x`. -/
instance category : Category (M.FlowCategory o J) where
  Hom x y := Σ h : PLift (Precedes y.1 x.1), M.Space h.down.configuration
  id _ := ⟨⟨.refl⟩, M.id .refl⟩
  comp f g := ⟨⟨g.1.down.trans f.1.down⟩, M.comp (g.1.down.between f.1.down) f.2 g.2⟩
  id_comp _ := Sigma.ext rfl (heq_of_eq (M.id_comp _ _ _))
  comp_id _ := Sigma.ext rfl (heq_of_eq (M.comp_id _ _ _))
  assoc _ _ _ := Sigma.ext rfl (heq_of_eq (M.assoc _ _ _ _ _ _))

instance topologicalSpaceHom (x y : M.FlowCategory o J) : TopologicalSpace (x ⟶ y) :=
  inferInstanceAs (TopologicalSpace (Σ h : PLift (Precedes y.1 x.1), M.Space h.down.configuration))

/-- An endomorphism in the cube flow category is an identity. -/
theorem cubeVertex_eq_id {s : D.State} (f : cubeVertex s ⟶ cubeVertex s) : f = 𝟙 _ := by
  refine Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i => ?_))
  exact f.2.2.1 i (by rw [dropped_self]; exact Finset.notMem_empty i)

/-- The functor from the Khovanov flow category to the cube flow category. -/
def toCubeFunctor : M.FlowCategory o J ⥤ CubeFlowCategory.{0} D.numCrossings where
  obj x := cubeVertex x.1.state
  map f := M.toCube f.2
  map_id _ := cubeVertex_eq_id _
  map_comp _ _ := M.toCube_comp _ _ _

end ResolutionSpaces

end StatementNotions
