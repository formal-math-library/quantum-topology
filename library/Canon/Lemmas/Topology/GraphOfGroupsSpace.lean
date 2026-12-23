import Canon.Lemmas.Topology.ClassifyingSpacePoints
import Canon.Topology.GraphOfGroupsSpace

/-!
# Points and open sets of the space of a graph of groups

The space `BΓ` of a graph of groups is a quotient of the disjoint union of the vertex spaces and
of the cylinders of the edges.  Every point of this disjoint union has a normal form
(`GraphOfGroupsSpace.normalForm`): a point of a vertex space, or a point of a cylinder at a
height strictly between `0` and `1`; two points are glued exactly when they have the same normal
form (`GraphOfGroupsSpace.mk_eq_mk_iff`).  A map out of `BΓ` is continuous when it is continuous
on the vertex spaces and on the cylinders (`GraphOfGroupsSpace.continuous_iff`).
-/

universe u

open unitInterval

namespace GraphOfGroupsSpace

variable {V E : Type u} (t h : E → V) (G : V → Type u) [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] [∀ v, DiscreteTopology (G v)] (φ : ∀ e, G (t e) →* G (h e))

open Classical in
/-- The normal form of a point of the disjoint union of the vertex spaces and the cylinders: a
point of a cylinder at height `0` or `1` is replaced by the point of the vertex space to which
it is glued. -/
noncomputable def normalForm (a : Pieces t G) : Pieces t G :=
  Sum.elim (fun p ↦ .inl p) (fun q ↦
    if q.2.2 = 0 then .inl ⟨t q.1, q.2.1⟩
    else if q.2.2 = 1 then .inl ⟨h q.1, edgeMap t h G φ q.1 q.2.1⟩ else .inr q) a

variable {t h G φ}

/-- The normal form of a point of a vertex space is the point itself. -/
theorem normalForm_inl (p : Σ v, ClassifyingSpace (G v)) :
    normalForm t h G φ (.inl p) = .inl p :=
  rfl

/-- The normal form of the point `(x, 0)` of the cylinder of an edge `e` is the point `x` of the
vertex space of the tail of `e`. -/
theorem normalForm_inr_zero (e : E) (x : ClassifyingSpace (G (t e))) :
    normalForm t h G φ (.inr ⟨e, x, 0⟩) = .inl ⟨t e, x⟩ :=
  if_pos rfl

/-- The normal form of the point `(x, 1)` of the cylinder of an edge `e` is the point `Bφ_e x` of
the vertex space of the head of `e`. -/
theorem normalForm_inr_one (e : E) (x : ClassifyingSpace (G (t e))) :
    normalForm t h G φ (.inr ⟨e, x, 1⟩) = .inl ⟨h e, edgeMap t h G φ e x⟩ := by
  change (if (1 : I) = 0 then _ else if (1 : I) = 1 then _ else _) = _
  rw [if_neg one_ne_zero, if_pos rfl]

/-- The normal form of a point `(x, s)` of a cylinder with `s ≠ 0` and `s ≠ 1` is the point itself.
-/
theorem normalForm_inr_of_mem_Ioo (e : E) (x : ClassifyingSpace (G (t e))) {s : I}
    (h0 : s ≠ 0) (h1 : s ≠ 1) : normalForm t h G φ (.inr ⟨e, x, s⟩) = .inr ⟨e, x, s⟩ := by
  change (if s = 0 then _ else if s = 1 then _ else _) = _
  rw [if_neg h0, if_neg h1]

/-- Two points that are glued have the same normal form. -/
theorem normalForm_eq_of_rel {a b : Pieces t G} (r : Rel t h G φ a b) :
    normalForm t h G φ a = normalForm t h G φ b := by
  obtain ⟨e, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := r
  · rw [normalForm_inr_zero, normalForm_inl]
  · rw [normalForm_inr_one, normalForm_inl]

/-- In the space of the graph of groups the point `(x, 0)` of the cylinder of an edge `e` is the
point `x` of the vertex space of the tail of `e`. -/
theorem mk_inr_zero (e : E) (x : ClassifyingSpace (G (t e))) :
    mk t h G φ (.inr ⟨e, x, 0⟩) = mk t h G φ (.inl ⟨t e, x⟩) :=
  Quot.sound ⟨e, x, Or.inl ⟨rfl, rfl⟩⟩

/-- In the space of the graph of groups the point `(x, 1)` of the cylinder of an edge `e` is the
point `Bφ_e x` of the vertex space of the head of `e`. -/
theorem mk_inr_one (e : E) (x : ClassifyingSpace (G (t e))) :
    mk t h G φ (.inr ⟨e, x, 1⟩) = mk t h G φ (.inl ⟨h e, edgeMap t h G φ e x⟩) :=
  Quot.sound ⟨e, x, Or.inr ⟨rfl, rfl⟩⟩

/-- A point and its normal form have the same image in the space of the graph of groups. -/
theorem mk_normalForm (a : Pieces t G) : mk t h G φ (normalForm t h G φ a) = mk t h G φ a := by
  rcases a with p | ⟨e, x, s⟩
  · rfl
  · by_cases h0 : s = 0
    · subst h0
      rw [normalForm_inr_zero, mk_inr_zero]
    · by_cases h1 : s = 1
      · subst h1
        rw [normalForm_inr_one, mk_inr_one]
      · rw [normalForm_inr_of_mem_Ioo e x h0 h1]

/-- Two points of the disjoint union of the vertex spaces and the cylinders are glued in the
space of the graph of groups exactly when they have the same normal form. -/
theorem mk_eq_mk_iff {a b : Pieces t G} :
    mk t h G φ a = mk t h G φ b ↔ normalForm t h G φ a = normalForm t h G φ b := by
  constructor
  · intro e
    exact congrArg (Quot.lift (normalForm t h G φ) fun _ _ r ↦ normalForm_eq_of_rel r) e
  · intro e
    rw [← mk_normalForm a, e, mk_normalForm]

/-- The quotient map `mk` onto the space of the graph of groups is surjective. -/
theorem mk_surjective : Function.Surjective (mk t h G φ) :=
  Quot.mk_surjective

/-- The space of a graph of groups carries the quotient topology of the disjoint union of the
vertex spaces and the cylinders. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap (mk t h G φ) :=
  isQuotientMap_quot_mk

/-- A map out of the space of a graph of groups is continuous exactly when it is continuous on
every vertex space and on every cylinder. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] (f : GraphOfGroupsSpace t h G φ → Z) :
    Continuous f ↔ (∀ v, Continuous (f ∘ vertexMap t h G φ v)) ∧
      ∀ e, Continuous (f ∘ cylinderMap t h G φ e) := by
  rw [(isQuotientMap_mk (t := t) (h := h) (G := G) (φ := φ)).continuous_iff, continuous_sum_dom,
    continuous_sigma_iff, continuous_sigma_iff]
  rfl

/-! ### The points -/

/-- The cylinder of an edge `e` at height `0` is the vertex space of the tail of `e`: `cylinderMap e
(x, 0) = vertexMap (t e) x`. -/
theorem cylinderMap_zero (e : E) (x : ClassifyingSpace (G (t e))) :
    cylinderMap t h G φ e (x, 0) = vertexMap t h G φ (t e) x :=
  mk_inr_zero e x

/-- The cylinder of an edge `e` at height `1` is glued to the vertex space of the head of `e` along
`Bφ_e`: `cylinderMap e (x, 1) = vertexMap (h e) (Bφ_e x)`. -/
theorem cylinderMap_one (e : E) (x : ClassifyingSpace (G (t e))) :
    cylinderMap t h G φ e (x, 1) = vertexMap t h G φ (h e) (edgeMap t h G φ e x) :=
  mk_inr_one e x

/-- Points of vertex spaces are equal in the space of the graph of groups only if they are the
same point of the same vertex space. -/
theorem vertexMap_eq_vertexMap_iff {v w : V} {x : ClassifyingSpace (G v)}
    {y : ClassifyingSpace (G w)} :
    vertexMap t h G φ v x = vertexMap t h G φ w y ↔
      (⟨v, x⟩ : Σ v, ClassifyingSpace (G v)) = ⟨w, y⟩ := by
  change mk t h G φ _ = mk t h G φ _ ↔ _
  rw [mk_eq_mk_iff, normalForm_inl, normalForm_inl]
  exact Sum.inl_injective.eq_iff

/-- The inclusion of a vertex space in the space of the graph of groups is injective. -/
theorem vertexMap_injective (v : V) : Function.Injective (vertexMap t h G φ v) :=
  fun _ _ e ↦ eq_of_heq (Sigma.mk.inj (vertexMap_eq_vertexMap_iff.1 e)).2

/-- Points of cylinders at heights strictly between `0` and `1` are equal in the space of the
graph of groups only if they are the same point of the same cylinder. -/
theorem cylinderMap_eq_cylinderMap_iff {e e' : E} {x : ClassifyingSpace (G (t e))}
    {x' : ClassifyingSpace (G (t e'))} {s s' : I} (h0 : s ≠ 0) (h1 : s ≠ 1) (h0' : s' ≠ 0)
    (h1' : s' ≠ 1) :
    cylinderMap t h G φ e (x, s) = cylinderMap t h G φ e' (x', s') ↔
      (⟨e, x, s⟩ : Σ e, ClassifyingSpace (G (t e)) × I) = ⟨e', x', s'⟩ := by
  change mk t h G φ _ = mk t h G φ _ ↔ _
  rw [mk_eq_mk_iff, normalForm_inr_of_mem_Ioo e x h0 h1, normalForm_inr_of_mem_Ioo e' x' h0' h1']
  exact Sum.inr_injective.eq_iff

/-- A point of a cylinder at a height strictly between `0` and `1` lies in no vertex space. -/
theorem cylinderMap_ne_vertexMap {e : E} (x : ClassifyingSpace (G (t e))) {s : I} (h0 : s ≠ 0)
    (h1 : s ≠ 1) (v : V) (y : ClassifyingSpace (G v)) :
    cylinderMap t h G φ e (x, s) ≠ vertexMap t h G φ v y := by
  intro e'
  change mk t h G φ _ = mk t h G φ _ at e'
  rw [mk_eq_mk_iff, normalForm_inr_of_mem_Ioo e x h0 h1, normalForm_inl] at e'
  exact Sum.inr_ne_inl e'

/-- Every point of the space of a graph of groups lies in a vertex space or in a cylinder at a
height strictly between `0` and `1`. -/
theorem exists_vertexMap_or_cylinderMap_eq (p : GraphOfGroupsSpace t h G φ) :
    (∃ (v : V) (x : ClassifyingSpace (G v)), vertexMap t h G φ v x = p) ∨
      ∃ (e : E) (x : ClassifyingSpace (G (t e))) (s : I),
        s ≠ 0 ∧ s ≠ 1 ∧ cylinderMap t h G φ e (x, s) = p := by
  obtain ⟨a, rfl⟩ := mk_surjective p
  rcases a with ⟨v, x⟩ | ⟨e, x, s⟩
  · exact Or.inl ⟨v, x, rfl⟩
  · by_cases h0 : s = 0
    · subst h0
      exact Or.inl ⟨t e, x, (cylinderMap_zero e x).symm⟩
    · by_cases h1 : s = 1
      · subst h1
        exact Or.inl ⟨h e, _, (cylinderMap_one e x).symm⟩
      · exact Or.inr ⟨e, x, s, h0, h1, rfl⟩

/-! ### The topology -/

/-- A subset of the space of a graph of groups is open exactly when its traces on the vertex
spaces and on the cylinders are open. -/
theorem isOpen_iff (U : Set (GraphOfGroupsSpace t h G φ)) :
    IsOpen U ↔ (∀ v, IsOpen (vertexMap t h G φ v ⁻¹' U)) ∧
      ∀ e, IsOpen (cylinderMap t h G φ e ⁻¹' U) := by
  rw [← (isQuotientMap_mk (t := t) (h := h) (G := G) (φ := φ)).isOpen_preimage, isOpen_sum_iff,
    isOpen_sigma_iff, isOpen_sigma_iff]
  rfl

/-- A subset of the space of a graph of groups is closed exactly when its traces on the vertex
spaces and on the cylinders are closed. -/
theorem isClosed_iff (C : Set (GraphOfGroupsSpace t h G φ)) :
    IsClosed C ↔ (∀ v, IsClosed (vertexMap t h G φ v ⁻¹' C)) ∧
      ∀ e, IsClosed (cylinderMap t h G φ e ⁻¹' C) := by
  simp only [← isOpen_compl_iff, isOpen_iff, Set.preimage_compl]

/-- Every vertex space is a closed subspace of the space of the graph of groups. -/
theorem isClosedEmbedding_vertexMap (v : V) :
    Topology.IsClosedEmbedding (vertexMap t h G φ v) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (vertexMap t h G φ v).continuous (vertexMap_injective v) fun C hC ↦ ?_
  let ι : ∀ w, ClassifyingSpace (G w) → Σ w, ClassifyingSpace (G w) := fun w c ↦ ⟨w, c⟩
  have hι : ∀ w, Continuous (ι w) := fun w ↦
    @continuous_sigmaMk V (fun w ↦ ClassifyingSpace (G w)) _ w
  have hS : IsClosed (ι v '' C) :=
    @isClosedMap_sigmaMk V (fun w ↦ ClassifyingSpace (G w)) _ v C hC
  rw [isClosed_iff]
  refine ⟨fun w ↦ ?_, fun e ↦ ?_⟩
  · have e1 : vertexMap t h G φ w ⁻¹' (vertexMap t h G φ v '' C) = ι w ⁻¹' (ι v '' C) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, vertexMap_eq_vertexMap_iff, ι]
    rw [e1]
    exact hS.preimage (hι w)
  · have e1 : cylinderMap t h G φ e ⁻¹' (vertexMap t h G φ v '' C) =
        (Prod.snd ⁻¹' {0} ∩ (fun p ↦ ι (t e) p.1) ⁻¹' (ι v '' C)) ∪
          (Prod.snd ⁻¹' {1} ∩ (fun p ↦ ι (h e) (edgeMap t h G φ e p.1)) ⁻¹' (ι v '' C)) := by
      ext ⟨x, s⟩
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_union, Set.mem_inter_iff,
        Set.mem_singleton_iff, ι]
      by_cases h0 : s = 0
      · subst h0
        simp only [cylinderMap_zero, vertexMap_eq_vertexMap_iff, true_and, zero_ne_one,
          false_and, or_false]
      · by_cases h1 : s = 1
        · subst h1
          simp only [cylinderMap_one, vertexMap_eq_vertexMap_iff, true_and, one_ne_zero,
            false_and, false_or]
        · simp only [h0, h1, false_and, or_false, iff_false, not_exists, not_and]
          exact fun c _ hc ↦ cylinderMap_ne_vertexMap x h0 h1 v c hc.symm
    rw [e1]
    exact ((isClosed_singleton.preimage continuous_snd).inter
      (hS.preimage ((hι (t e)).comp continuous_fst))).union
      ((isClosed_singleton.preimage continuous_snd).inter
        (hS.preimage ((hι (h e)).comp ((edgeMap t h G φ e).continuous.comp continuous_fst))))

/-! ### Paths -/

/-- Any two points of a vertex space are joined by a path in the space of the graph of groups. -/
theorem joined_vertexMap (v : V) (x y : ClassifyingSpace (G v)) :
    Joined (vertexMap t h G φ v x) (vertexMap t h G φ v y) :=
  ⟨(ClassifyingSpace.joined x y).some.map (vertexMap t h G φ v).continuous⟩

/-- Two points `(x, s)` and `(x, s')` of a cylinder are joined by a path in the space of the graph
of groups. -/
theorem joined_cylinderMap (e : E) (x : ClassifyingSpace (G (t e))) (s s' : I) :
    Joined (cylinderMap t h G φ e (x, s)) (cylinderMap t h G φ e (x, s')) := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
  exact ⟨(PathConnectedSpace.joined s s').some.map (f := fun r ↦ cylinderMap t h G φ e (x, r))
    ((cylinderMap t h G φ e).continuous.comp (continuous_const.prodMk continuous_id))⟩

/-- The vertex spaces of the two ends of an edge are joined through its cylinder. -/
theorem joined_vertexMap_of_edge (e : E) (x : ClassifyingSpace (G (t e)))
    (y : ClassifyingSpace (G (h e))) :
    Joined (vertexMap t h G φ (t e) x) (vertexMap t h G φ (h e) y) := by
  have h1 := joined_cylinderMap (φ := φ) e x 0 1
  rw [cylinderMap_zero, cylinderMap_one] at h1
  exact h1.trans (joined_vertexMap (h e) _ y)

/-- The space of a graph of groups over a connected graph is path connected. -/
theorem pathConnectedSpace_of_connected [Nonempty V]
    (hc : ∀ v w, Relation.EqvGen (fun a b ↦ ∃ e, t e = a ∧ h e = b) v w) :
    PathConnectedSpace (GraphOfGroupsSpace t h G φ) := by
  have key : ∀ v w, Relation.EqvGen (fun a b ↦ ∃ e, t e = a ∧ h e = b) v w →
      ∀ (x : ClassifyingSpace (G v)) (y : ClassifyingSpace (G w)),
        Joined (vertexMap t h G φ v x) (vertexMap t h G φ w y) := by
    intro v w r
    induction r with
    | rel a b hab =>
      obtain ⟨e, rfl, rfl⟩ := hab
      exact fun x y ↦ joined_vertexMap_of_edge e x y
    | refl a => exact fun x y ↦ joined_vertexMap a x y
    | symm a b _ ih => exact fun x y ↦ (ih y x).symm
    | trans a b c _ _ ih1 ih2 =>
      exact fun x y ↦ (ih1 x (Classical.arbitrary _)).trans (ih2 _ y)
  have key2 : ∀ p : GraphOfGroupsSpace t h G φ,
      ∃ (v : V) (x : ClassifyingSpace (G v)), Joined (vertexMap t h G φ v x) p := by
    intro p
    rcases exists_vertexMap_or_cylinderMap_eq p with ⟨v, x, rfl⟩ | ⟨e, x, s, -, -, rfl⟩
    · exact ⟨v, x, Joined.refl _⟩
    · refine ⟨t e, x, ?_⟩
      rw [← cylinderMap_zero]
      exact joined_cylinderMap e x 0 s
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨⟨vertexMap t h G φ v₀ (Classical.arbitrary _)⟩, fun p q ↦ ?_⟩
  obtain ⟨v, x, hp⟩ := key2 p
  obtain ⟨w, y, hq⟩ := key2 q
  exact hp.symm.trans ((key v w (hc v w) x y).trans hq)

end GraphOfGroupsSpace
