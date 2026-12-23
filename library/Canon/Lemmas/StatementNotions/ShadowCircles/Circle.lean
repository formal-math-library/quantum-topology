/-
The contraction round a circle of singular edges with unpermuted sheets.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.ThreeDiscs.Contraction
import Canon.Lemmas.StatementNotions.ShadowCircles.Parts

/-!
# Circles of singular edges

Where the three sheets along a circle of singular edges come back unpermuted, the contraction round
the circle is the dimension of the multiplicity space of the three colours.

## Main definitions

* `StatementNotions.ShadowCircles.Circle`: a circle of singular edges with numbered sheets.

## Main results

* `StatementNotions.ShadowCircles.Circle.partFactor_eq_finrank`: the contraction round it.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Set

noncomputable section

namespace StatementNotions.ShadowCircles

open Geometry Geometry.SimplicialComplex FurtherTheory.ShadowFrames

universe w v u

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A circle of singular edges without true vertices, with its three sheets numbered all round:
the points of the circle in cyclic order, and for each edge the third points of its triangles. -/
structure Circle (T : SimplicialComplex ℝ E) (n : ℕ) where
  /-- The points. -/
  point : Fin (n + 3) → E
  /-- The third points of the triangles at an edge. -/
  sheet : Fin (n + 3) → Fin 3 → E
  /-- The points are distinct. -/
  injective : Function.Injective point
  /-- No point is a true vertex. -/
  ncard_branches : ∀ i, (T.branches (point i)).ncard = 2
  /-- Points that follow one another span a singular edge. -/
  isSingularEdge : ∀ i, T.IsSingularEdge (point i) (point (i + 1))
  /-- The three sheets are distinct. -/
  sheet_injective : ∀ i, Function.Injective (sheet i)
  /-- Each sheet has a triangle at each edge. -/
  isOrderedFace : ∀ i j, T.IsOrderedFace ![point i, point (i + 1), sheet i j]
  /-- The triangles of a sheet at two edges that follow one another lie in one corner. -/
  sameCorner : ∀ i j, T.SameCorner (point (i + 1)) {point (i + 1), point i, sheet i j}
    {point (i + 1), point (i + 1 + 1), sheet (i + 1) j}

namespace Circle

variable {T : SimplicialComplex ℝ E} {n : ℕ} (c : Circle T n)

/-- Two steps round the circle do not lead back. -/
theorem add_two_ne (i : Fin (n + 3)) : i + 1 + 1 ≠ i := by
  rw [add_assoc, Ne, add_eq_left]
  intro h
  have := congrArg Fin.val h
  simp [Fin.val_add, Nat.mod_eq_of_lt] at this

/-- The two neighbours of a point of the circle. -/
theorem branches_eq (i : Fin (n + 3)) :
    T.branches (c.point (i + 1)) = {c.point (i + 1 + 1), c.point i} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_ne_zero
    (by rw [c.ncard_branches]; decide))).symm
  · rintro _ (rfl | rfl)
    exacts [c.isSingularEdge _, isSingularEdge_symm (c.isSingularEdge i)]
  · rw [c.ncard_branches, Set.ncard_pair (c.injective.ne (add_two_ne i))]

/-- The points of the circle are a part of the singular graph. -/
theorem isPart : IsPart T (range c.point) := by
  rintro _ x h ⟨i, rfl⟩
  have hx : x ∈ T.branches (c.point (i - 1 + 1)) := by rwa [sub_add_cancel]
  rw [c.branches_eq] at hx
  rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩

open Classical in
/-- The listing of the sheets at a germ of the circle: as numbered in the direction of the circle,
and in the opposite order against it. -/
def side (F : T.GermFrame) (w x : E) : Fin 3 → E :=
  if h : ∃ i, c.point i = w ∧ c.point (i + 1) = x then c.sheet h.choose
  else if h : ∃ i, c.point i = x ∧ c.point (i + 1) = w then
    ![c.sheet h.choose 2, c.sheet h.choose 1, c.sheet h.choose 0]
  else F.side w x

/-- The listing at a germ in the direction of the circle. -/
theorem side_next (F : T.GermFrame) (i : Fin (n + 3)) :
    c.side F (c.point i) (c.point (i + 1)) = c.sheet i := by
  have h : ∃ j, c.point j = c.point i ∧ c.point (j + 1) = c.point (i + 1) := ⟨i, rfl, rfl⟩
  rw [side, dif_pos h, c.injective h.choose_spec.1]

/-- The listing at a germ against the direction of the circle. -/
theorem side_prev (F : T.GermFrame) (i : Fin (n + 3)) :
    c.side F (c.point (i + 1)) (c.point i) = ![c.sheet i 2, c.sheet i 1, c.sheet i 0] := by
  have h : ∃ j, c.point j = c.point i ∧ c.point (j + 1) = c.point (i + 1) := ⟨i, rfl, rfl⟩
  rw [side, dif_neg, dif_pos h, c.injective h.choose_spec.1]
  rintro ⟨j, hj, hj'⟩
  rw [c.injective.eq_iff] at hj hj'
  subst hj
  exact add_two_ne i hj'

/-- Off the circle the listings are the given ones. -/
theorem side_of_notMem (F : T.GermFrame) {w : E} (hw : w ∉ range c.point) (x : E) :
    c.side F w x = F.side w x := by
  rw [side, dif_neg, dif_neg]
  · rintro ⟨j, -, hj⟩
    exact hw ⟨_, hj⟩
  · rintro ⟨j, hj, -⟩
    exact hw ⟨_, hj⟩

/-- A singular edge at a point of the circle is one of the circle, in one of its directions. -/
theorem exists_of_isSingularEdge {w x : E} (h : T.IsSingularEdge w x) (hw : w ∈ range c.point) :
    ∃ i, w = c.point i ∧ x = c.point (i + 1) ∨ w = c.point (i + 1) ∧ x = c.point i := by
  obtain ⟨i, rfl⟩ := hw
  have hx : x ∈ T.branches (c.point (i - 1 + 1)) := by rwa [sub_add_cancel]
  rw [c.branches_eq] at hx
  rcases hx with rfl | rfl
  · exact ⟨i, .inl ⟨rfl, by rw [sub_add_cancel]⟩⟩
  · exact ⟨i - 1, .inr ⟨by rw [sub_add_cancel], rfl⟩⟩

/-- The sheets are all the triangles at an edge of the circle. -/
theorem isOrderedFace_iff (F : T.GermFrame) (i : Fin (n + 3)) (y : E) :
    T.IsOrderedFace ![c.point i, c.point (i + 1), y] ↔ y ∈ range (c.sheet i) := by
  have h := F.side_spec _ _ (c.isSingularEdge i)
  have e : ∀ {f : Fin 3 → E}, Function.Injective f → (range f).ncard = 3 := fun {f} hf => by
    rw [← image_univ, ncard_image_of_injective _ hf, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [h.2, eq_of_subset_of_ncard_le (s := range (c.sheet i)) ?_ ?_
    (finite_range (F.side (c.point i) (c.point (i + 1))))]
  · rintro _ ⟨j, rfl⟩
    exact (h.2 _).1 (c.isOrderedFace i j)
  · rw [e h.1, e (c.sheet_injective i)]

open Classical in
/-- A frame turned into one that lists the sheets of the circle as they are numbered. -/
def frame (F : T.GermFrame) : T.GermFrame where
  side := c.side F
  isFirst w x := (∃ i, c.point i = w ∧ c.point (i + 1) = x) ∨ w ∉ range c.point ∧ F.isFirst w x
  pairNumbering w := if h : ∃ i, c.point (i + 1) = w then
    ![c.point (h.choose + 1 + 1), c.point h.choose] else F.pairNumbering w
  quadNumbering := F.quadNumbering
  side_spec w x h := by
    by_cases hw : w ∈ range c.point
    · obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := c.exists_of_isSingularEdge h hw
      · rw [side_next]
        exact ⟨c.sheet_injective i, c.isOrderedFace_iff F i⟩
      · rw [side_prev]
        refine ⟨injective_revListing (c.sheet_injective i), fun y => ?_⟩
        rw [range_revListing, ← c.isOrderedFace_iff F i, isOrderedFace_triple, isOrderedFace_triple,
          Finset.insert_comm]
        exact ⟨fun ⟨a, b, c, d⟩ => ⟨a.symm, c, b, d⟩, fun ⟨a, b, c, d⟩ => ⟨a.symm, c, b, d⟩⟩
    · rw [c.side_of_notMem F hw]
      exact F.side_spec w x h
  isFirst_spec w x h := by
    by_cases hw : w ∈ range c.point
    · have hx := c.isPart _ _ h hw
      simp only [hw, hx, not_true_eq_false, false_and, or_false]
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := c.exists_of_isSingularEdge h hw
      · refine iff_of_true ⟨i, rfl, rfl⟩ ?_
        rintro ⟨j, hj, hj'⟩
        rw [c.injective.eq_iff] at hj hj'
        subst hj
        exact add_two_ne i hj'
      · refine iff_of_false ?_ (not_not.2 ⟨i, rfl, rfl⟩)
        rintro ⟨j, hj, hj'⟩
        rw [c.injective.eq_iff] at hj hj'
        subst hj
        exact add_two_ne i hj'
    · have hx : x ∉ range c.point := fun hx => hw (c.isPart _ _ (isSingularEdge_symm h) hx)
      have h₁ : ¬∃ i, c.point i = w ∧ c.point (i + 1) = x := fun ⟨i, hi, _⟩ => hw ⟨i, hi⟩
      have h₂ : ¬∃ i, c.point i = x ∧ c.point (i + 1) = w := fun ⟨i, hi, _⟩ => hx ⟨i, hi⟩
      simp only [h₁, h₂, hw, hx, not_false_eq_true, true_and, false_or]
      exact F.isFirst_spec w x h
  pair_spec w hw2 := by
    by_cases hw : ∃ i, c.point (i + 1) = w
    · have e : ∃ i, c.point (i + 1) = w ∧ (if h : ∃ i, c.point (i + 1) = w then
          ![c.point (h.choose + 1 + 1), c.point h.choose] else F.pairNumbering w) =
            ![c.point (i + 1 + 1), c.point i] := ⟨_, hw.choose_spec, dif_pos hw⟩
      obtain ⟨i, rfl, hi⟩ := e
      rw [hi, c.branches_eq]
      refine ⟨by simp [Matrix.range_cons, pair_comm], fun j => ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, side_next, side_prev]
      have h := sameCorner_symm (c.sameCorner i j)
      fin_cases j <;> exact h
    · have hw' : w ∉ range c.point := fun ⟨i, hi⟩ => hw ⟨i - 1, by rwa [sub_add_cancel]⟩
      rw [dif_neg hw]
      simp only [c.side_of_notMem F hw']
      exact F.pair_spec w hw2
  quad_spec w hw4 := by
    have hw' : w ∉ range c.point := by
      rintro ⟨i, rfl⟩
      rw [c.ncard_branches] at hw4
      omega
    simp only [c.side_of_notMem F hw']
    exact F.quad_spec w hw4

/-- The first germ at a point of the circle is the one in the direction of the circle. -/
theorem pairNumbering_frame (F : T.GermFrame) (i : Fin (n + 3)) :
    (c.frame F).pairNumbering (c.point (i + 1)) = ![c.point (i + 1 + 1), c.point i] := by
  have h : ∃ j, c.point (j + 1) = c.point (i + 1) := ⟨i, rfl⟩
  have e : h.choose = i := add_right_cancel (c.injective h.choose_spec)
  exact (dif_pos h).trans (by rw [e])

/-- The edges of the circle, each with its first end. -/
def edge (F : T.GermFrame) (i : Fin (n + 3)) : PartEdge (c.frame F) (range c.point) :=
  ⟨⟨(c.point i, c.point (i + 1)), c.isSingularEdge i, .inl ⟨i, rfl, rfl⟩⟩, i, rfl⟩

/-- The circle has no other edges. -/
theorem edge_surjective (F : T.GermFrame) : Function.Surjective (c.edge F) := by
  rintro ⟨⟨⟨w, x⟩, h, hf⟩, hw⟩
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := c.exists_of_isSingularEdge h hw
  · exact ⟨i, rfl⟩
  · refine absurd hf ((GermFrame.isFirst_spec _ _ _ (c.isSingularEdge i)).1 (.inl ⟨i, rfl, rfl⟩))

/-- The points of the circle as nodes. -/
def node (i : Fin (n + 3)) : Nodes T :=
  .inl ⟨c.point i, c.ncard_branches i⟩

/-- The circle has no other nodes. -/
theorem exists_node_eq {m : Nodes T} (h : nodePoint m ∈ range c.point) : ∃ i, c.node i = m := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, nodePoint_injective hi⟩

variable {ι : Type*} {ε : T.RegionOrientation} {col : Finset E → ι}

/-- The legs at two edges of the circle that follow one another are the same. -/
theorem germLeg_next (F : T.GermFrame) (hcol : ∀ u s t, T.SameCorner u s t → col s = col t)
    (i : Fin (n + 3)) (j : Fin 3) :
    germLeg ε col (c.point (i + 1)) (c.point (i + 1 + 1)) (c.sheet (i + 1) j) =
      germLeg ε col (c.point i) (c.point (i + 1)) (c.sheet i j) := by
  have h := germLeg_pairNumbering ε (c.frame F) hcol (c.ncard_branches (i + 1)) j
  have e : ![c.sheet i 2, c.sheet i 1, c.sheet i 0] j.rev = c.sheet i j := by fin_cases j <;> rfl
  simp only [pairNumbering_frame, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (c.frame F).side = c.side F from rfl, side_next, side_prev, e] at h
  rw [germLeg_swap ε col (c.isOrderedFace i j)] at h
  exact Prod.ext (congrArg Prod.fst h).symm (Bool.not_inj (congrArg Prod.snd h).symm)

/-- The three legs at an edge of the circle are the same all round. -/
theorem germLeg_eq (F : T.GermFrame) (hcol : ∀ u s t, T.SameCorner u s t → col s = col t)
    (i : Fin (n + 3)) (j : Fin 3) :
    germLeg ε col (c.point i) (c.point (i + 1)) (c.sheet i j) =
      germLeg ε col (c.point 0) (c.point (0 + 1)) (c.sheet 0 j) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← ih, ← Fin.coeSucc_eq_succ, c.germLeg_next F hcol]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k}

/-- The value at a point of the circle pairs the vectors of its two edges. -/
theorem nodeValue_node (F : T.GermFrame) (hcol : ∀ u s t, T.SameCorner u s t → col s = col t)
    (u : ∀ e, firstSpace V ε (c.frame F) col e) (u' : ∀ e, secondSpace V ε (c.frame F) col e)
    (i : Fin (n + 3)) :
    nodeValue k θ V ε (c.frame F) col (germVectorOf k V r ε (c.frame F) col u u') (c.node (i + 1)) =
      multiplicityPairing k θ V (u (c.edge F (i + 1)).1) (recast V (u' (c.edge F i).1)) := by
  have h := c.pairNumbering_frame F i
  refine FurtherTheory.ThreeDiscs.pairValueOf_eq u u' (c.edge F (i + 1)).1 (c.edge F i).1 rfl
    (congrFun h 0) (congrFun h 1) ?_ fun j => ?_
  · exact (c.side_prev F i).trans (by
      simp only [edge, show (c.frame F).side = c.side F from rfl, side_next])
  · simp only [edge, show (c.frame F).side = c.side F from rfl, side_next]
    exact (c.germLeg_next F hcol i j).symm

/-- **The contraction round a circle with unpermuted sheets** is the dimension of the multiplicity
space of the three colours. -/
theorem partFactor_eq_finrank [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
    (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (F : T.GermFrame) :
    partFactor k θ V r ε F col (range c.point) =
      (Module.finrank k (multiplicitySpace V
        (germLeg ε col (c.point 0) (c.point (0 + 1)) (c.sheet 0 0))
        (germLeg ε col (c.point 0) (c.point (0 + 1)) (c.sheet 0 1))
        (germLeg ε col (c.point 0) (c.point (0 + 1)) (c.sheet 0 2))) : k) := by
  classical
  rw [partFactor_eq_of_frames hθ h hr c.isPart hT hval hcol (c.frame F) F]
  have := finite_nodes hT
  have := finite_firstEnds hT (c.frame F)
  let _ := Fintype.ofFinite (Nodes T)
  let _ := Fintype.ofFinite (PartEdge (c.frame F) (range c.point))
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  set L : Fin 3 → ι × Bool := fun j =>
    germLeg ε col (c.point 0) (c.point (0 + 1)) (c.sheet 0 j) with hL
  let b := Module.finBasis k (multiplicitySpace V (L 0) (L 1) (L 2))
  obtain ⟨b', hb, hdual⟩ := exists_dual_multiplicityPairing V k θ b
  have legs : ∀ (e : PartEdge (c.frame F) (range c.point)) (j : Fin 3),
      L j = germLeg ε col e.1.1.1 e.1.1.2 ((c.frame F).side e.1.1.1 e.1.1.2 j) := fun e j => by
    obtain ⟨i, rfl⟩ := c.edge_surjective F e
    simp only [edge, show (c.frame F).side = c.side F from rfl, side_next]
    exact (c.germLeg_eq F hcol i j).symm
  rw [partFactor_eq_sum c.isPart hval (fun _ i => recast V (b i)) (fun _ i => recast V (b' i))
    fun e => FurtherTheory.ThreeDiscs.isDualPair_recast (legs e 0) (legs e 1) (legs e 2) hb]
  have value : ∀ (p : PartEdge (c.frame F) (range c.point) → _) (i : Fin (n + 3)),
      nodeValue k θ V ε (c.frame F) col (germVectorOf k V r ε (c.frame F) col
        (onPart (range c.point) fun e => recast V (b (p e)))
        (onPart (range c.point) fun e => recast V (b' (p e)))) (c.node (i + 1)) =
          if p (c.edge F (i + 1)) = p (c.edge F i) then 1 else 0 := fun p i => by
    rw [c.nodeValue_node F hcol, onPart_of_mem, onPart_of_mem, recast_recast,
      FurtherTheory.ThreeDiscs.multiplicityPairing_recast (legs _ 0) (legs _ 1) (legs _ 2)]
    · exact (hdual _ _).2 rfl _
    all_goals simp only [← legs]
  have prod : ∀ p : PartEdge (c.frame F) (range c.point) → _,
      partValue k θ V r ε (c.frame F) col (range c.point) (fun e => recast V (b (p e)))
        (fun e => recast V (b' (p e))) =
          if ∀ i, p (c.edge F (i + 1)) = p (c.edge F i) then 1 else 0 := fun p => by
    rw [partValue_eq_prod]
    split_ifs with hp
    · refine Finset.prod_eq_one fun m hm => ?_
      obtain ⟨i, rfl⟩ := c.exists_node_eq (m := m) (by simpa using hm)
      obtain ⟨i, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, sub_add_cancel _ _⟩
      rw [value, if_pos (hp i)]
    · obtain ⟨i, hi⟩ := not_forall.1 hp
      exact Finset.prod_eq_zero (i := c.node (i + 1))
        (by simpa using ⟨i + 1, (rfl : c.point (i + 1) = nodePoint (c.node (i + 1)))⟩)
        (by rw [value, if_neg hi])
  simp only [prod, Finset.sum_boole]
  congr 1
  refine Eq.trans ?_ (Fintype.card_fin (Module.finrank k (multiplicitySpace V (L 0) (L 1) (L 2))))
  refine Finset.card_bij' (fun p _ => p (c.edge F 0)) (fun i _ _ => i)
    (fun _ _ => Finset.mem_univ _)
    (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩)
    (fun p hp => funext fun e => ?_) fun _ _ => rfl
  have hp := (Finset.mem_filter.1 hp).2
  obtain ⟨i, rfl⟩ := c.edge_surjective F e
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← Fin.coeSucc_eq_succ, hp, ih]

end Circle

end StatementNotions.ShadowCircles

end
