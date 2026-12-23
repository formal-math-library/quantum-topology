/-
The places of the points of numbers of discs and of their two sides.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Simplicial
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Numbers

/-!
# Places of points and sides

A point of the pattern of numbers is placed in the space of weights on the labels, and so are two
points beside it on its edge, a quarter of a gap away, one for each side of a coorientation.  The
two darts of an edge and glued darts give the same places.  A place on an edge that lies on a disc
is that of a point.

## Main definitions

* `IsStageData.pointPlace`, `IsStageData.sidePlace`: the places.

## Main results

* `IsStageData.discLevel_sideSpot`: a side is a quarter off the disc, towards the chosen side.
* `IsStageData.exists_linked`: a point is seen in every tetrahedron at its edge.
* `IsStageData.exists_point_of_discLevel`: the places on an edge that lie on discs.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate LowDimensionalTopology.Tower
  TetrahedralGluing StateCircles

noncomputable section

namespace NormalSurfaces.Knottedness.IsStageData

open Simplicial PatternedComplex

variable {n N : ℕ} {v : Fin n → Fin 4 → Fin N} (h : IsStageData v) {x : Fin n × Fin 10 → ℕ}

/-- The place of a point among the weights on the labels. -/
def pointPlace (h : IsStageData v) (p : Point (h.edgePoints x)) : Fin N → ℝ :=
  placeMap v (h.dartCoord p.1).1 (h.pointSpot p)

/-- The place in its tetrahedron of a side of a point: a quarter of a gap from it, towards the
head of its dart if the side is the upper one. -/
def sideSpot (h : IsStageData v) (s : Point (h.edgePoints x) → Bool) (p : Point (h.edgePoints x))
    (b : Bool) : Fin 4 → ℝ :=
  LowDimensionalTopology.Tower.edgePoint (h.dartCoord p.1).2.1 (far (h.dartCoord p.1).2)
    (((p.2.1 : ℝ) + 1 + if b = s p then 1 / 4 else -(1 / 4)) / (h.edgePoints x p.1 + 1 : ℕ))

/-- The place of a side of a point. -/
def sidePlace (h : IsStageData v) (s : Point (h.edgePoints x) → Bool)
    (p : Point (h.edgePoints x)) (b : Bool) : Fin N → ℝ :=
  placeMap v (h.dartCoord p.1).1 (h.sideSpot s p b)

/-- A point of an edge is one of the simplex. -/
theorem edgePoint_mem {a c : Fin 4} {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    LowDimensionalTopology.Tower.edgePoint a c r ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => ?_, by simp [LowDimensionalTopology.Tower.edgePoint, Finset.sum_add_distrib]⟩
  simp only [LowDimensionalTopology.Tower.edgePoint, Pi.add_apply, Pi.single_apply]
  split_ifs <;> linarith

/-- The parameter of a side is inside the edge. -/
theorem sideSpot_mem (s : Point (h.edgePoints x) → Bool) (p : Point (h.edgePoints x)) (b : Bool) :
    h.sideSpot s p b ∈ stdSimplex ℝ (Fin 4) := by
  have hp : (p.2.1 : ℝ) + 1 ≤ h.edgePoints x p.1 := by exact_mod_cast p.2.2
  have hi : (0 : ℝ) ≤ p.2.1 := Nat.cast_nonneg _
  refine edgePoint_mem (div_nonneg ?_ (Nat.cast_nonneg _)) ((div_le_one (by positivity)).2 ?_) <;>
  · split_ifs <;> push_cast <;> linarith

/-- The level of a type at a point of an edge. -/
theorem discLevel_edgePoint (t : Fin n) (k : Fin 7) (a c : Fin 4) (r : ℝ) :
    discLevel x t k (LowDimensionalTopology.Tower.edgePoint a c r) =
      discWeight x t k a + r * (discWeight x t k c - discWeight x t k a) := by
  rw [discLevel_eq_sum]
  simp only [LowDimensionalTopology.Tower.edgePoint, Pi.add_apply, Pi.single_apply, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The place of a point of an edge is read from the labels of its ends. -/
theorem placeMap_edgePoint_eq {t u : Fin n} {a c a' c' : Fin 4} {r r' : ℝ} (hr : r + r' = 1)
    (ha : v u a' = v t c) (hc : v u c' = v t a) :
    placeMap v u (edgePoint a' c' r') = placeMap v t (edgePoint a c r) := by
  rw [placeMap_edgePoint, placeMap_edgePoint, ha, hc, add_comm,
    show r = 1 - r' by linarith, sub_sub_cancel]

section Crossings

variable (hx : IsLabelledNumbers v x)

/-- The other dart of an edge gives the same places. -/
theorem sidePlace_flipPoint {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) (p : Point (h.edgePoints x)) (b : Bool) :
    h.sidePlace s ((h.numbersPattern hx).flipPoint p) b = h.sidePlace s p b ∧
      h.pointPlace ((h.numbersPattern hx).flipPoint p) = h.pointPlace p := by
  have e₁ := Pattern.fst_flipPoint (h.numbersPattern hx) p
  have e₂ := Pattern.val_flipPoint (h.numbersPattern hx) p
  have e₃ := hs.flip p
  generalize (h.numbersPattern hx).flipPoint p = q at e₁ e₂ e₃ ⊢
  obtain ⟨d', j⟩ := q
  obtain ⟨d, i⟩ := p
  dsimp only at e₁ e₂
  subst e₁
  have hij : (j.1 : ℝ) + 1 = h.edgePoints x d + 1 - ((i.1 : ℝ) + 1) := by
    have hi := i.2
    have : j.1 + i.1 + 1 = h.edgePoints x d := by omega
    have := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at this
    linarith
  have hg : h.edgePoints x (h.simplicialComplex.flip d) = h.edgePoints x d := h.edgePoints_flip d
  have hN : (0 : ℝ) < (h.edgePoints x d + 1 : ℕ) := by positivity
  simp only [sidePlace, sideSpot, pointPlace, pointSpot, h.edgeGaps_dart x]
  simp only [h.dartCoord_flip, hg,
    (ends_flip_rot _).1, (ends_flip_rot _).2.1, e₃, hij]
  constructor <;> refine placeMap_edgePoint_eq ?_ rfl rfl <;> field_simp <;> push_cast
  · cases b <;> cases s ⟨d, i⟩ <;> simp <;> ring
  · ring

include hx

/-- A glued dart gives the same places. -/
theorem sidePlace_gluePoint {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) {p : Point (h.edgePoints x)}
    (hp : h.simplicialComplex.kind p.1 = .glued) (b : Bool) :
    h.sidePlace s ((h.numbersPattern hx).gluePoint p) b = h.sidePlace s p b ∧
      h.pointPlace ((h.numbersPattern hx).gluePoint p) = h.pointPlace p := by
  refine ⟨?_, h.placeMap_pointSpot_gluePoint hx p hp⟩
  have e₁ : ((h.numbersPattern hx).gluePoint p).1 = h.simplicialComplex.glue p.1 :=
    Pattern.fst_gluePoint _ _
  have e₂ := Pattern.val_gluePoint (P := h.numbersPattern hx) hp
  have e₃ := hs.glue p hp
  obtain ⟨t, π, h₁, h₂, h₃, -, hπ⟩ := h.exists_dartCoord_glue p.1 hp
  generalize (h.numbersPattern hx).gluePoint p = q at e₁ e₂ e₃ ⊢
  obtain ⟨d', j⟩ := q
  obtain ⟨d, i⟩ := p
  dsimp only at e₁ e₂
  subst e₁
  have hij : (j.1 : ℝ) + 1 = h.edgePoints x d + 1 - ((i.1 : ℝ) + 1) := by
    have hi := i.2
    have : j.1 + i.1 + 1 = h.edgePoints x d := by omega
    have := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at this
    linarith
  simp only [sidePlace, sideSpot, h.edgePoints_glue hx d, h₁, h₂, h₃, e₃, hij]
  refine placeMap_edgePoint_eq ?_ (hπ _ (ends_ne _).2.2) (hπ _ (ends_ne _).2.1)
  have hN : (0 : ℝ) < (h.edgePoints x d + 1 : ℕ) := by positivity
  field_simp
  push_cast
  cases b <;> cases s ⟨d, i⟩ <;> simp <;> ring

/-- Points joined round an edge. -/
abbrev Linked (h : IsStageData v) (hx : IsLabelledNumbers v x)
    (p q : Point (h.edgePoints x)) : Prop :=
  Relation.EqvGen (fun a b => h.simplicialComplex.kind a.1 = .glued ∧
    b = (h.numbersPattern hx).flipPoint ((h.numbersPattern hx).gluePoint a)) p q

/-- Points joined round an edge are related along the surface and are seen alike. -/
theorem Linked.spec {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) {p q : Point (h.edgePoints x)}
    (hpq : h.Linked hx p q) :
    Relation.ReflTransGen (h.numbersPattern hx).SurfaceStep p q ∧ s q = s p ∧ q.2.1 = p.2.1 ∧
      h.pointPlace q = h.pointPlace p ∧ ∀ b, h.sidePlace s q b = h.sidePlace s p b := by
  have hsymm : ∀ {a b}, Relation.ReflTransGen (h.numbersPattern hx).SurfaceStep a b →
      Relation.ReflTransGen (h.numbersPattern hx).SurfaceStep b a := fun e =>
    Relation.ReflTransGen.mono (r := Function.swap (h.numbersPattern hx).SurfaceStep)
      (fun a b (e' : (h.numbersPattern hx).SurfaceStep b a) => e'.symm) _ _
      (Relation.reflTransGen_swap.2 e)
  induction hpq with
  | rel a b e =>
    obtain ⟨hk, rfl⟩ := e
    refine ⟨((Relation.ReflTransGen.single (r := (h.numbersPattern hx).SurfaceStep)
        (a := a) (b := (h.numbersPattern hx).gluePoint a) (Or.inr (Or.inr rfl))).tail
          (Or.inr (Or.inl rfl))),
      by rw [hs.flip, hs.glue a hk, Bool.not_not], ?_, ?_, fun b => ?_⟩
    · rw [Pattern.val_flipPoint, Pattern.val_gluePoint (P := h.numbersPattern hx) hk]
      have hc : (h.numbersPattern hx).count ((h.numbersPattern hx).gluePoint a).1 =
          (h.numbersPattern hx).count a.1 := by
        rw [Pattern.fst_gluePoint]; exact (h.numbersPattern hx).count_glue a.1
      have : a.2.1 < (h.numbersPattern hx).count a.1 := a.2.2
      omega
    · exact (h.sidePlace_flipPoint hx hs _ true).2.trans (h.sidePlace_gluePoint hx hs hk true).2
    · exact (h.sidePlace_flipPoint hx hs _ b).1.trans (h.sidePlace_gluePoint hx hs hk b).1
  | refl => exact ⟨.refl, rfl, rfl, rfl, fun _ => rfl⟩
  | symm _ _ _ ih =>
    exact ⟨hsymm ih.1, ih.2.1.symm, ih.2.2.1.symm, ih.2.2.2.1.symm,
      fun b => (ih.2.2.2.2 b).symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, ih₂.2.1.trans ih₁.2.1, ih₂.2.2.1.trans ih₁.2.2.1,
      ih₂.2.2.2.1.trans ih₁.2.2.2.1, fun b => (ih₂.2.2.2.2 b).trans (ih₁.2.2.2.2 b)⟩

/-- **A point is seen in every tetrahedron at its edge.** -/
theorem exists_linked (hT : h.simplicialComplex.IsTriangular)
    (hinj : Function.Injective h.vertexLabel) (p : Point (h.edgePoints x)) {u : Fin n}
    (ha : v (h.dartCoord p.1).1 (h.dartCoord p.1).2.1 ∈ range (v u))
    (hb : v (h.dartCoord p.1).1 (far (h.dartCoord p.1).2) ∈ range (v u)) :
    ∃ q, h.Linked hx p q ∧ (h.dartCoord q.1).1 = u ∧
      v u (h.dartCoord q.1).2.1 = v (h.dartCoord p.1).1 (h.dartCoord p.1).2.1 ∧
      v u (far (h.dartCoord q.1).2) = v (h.dartCoord p.1).1 (far (h.dartCoord p.1).2) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨c, hc⟩ := hb
  have hac : a ≠ c := fun e => (ends_ne (h.dartCoord p.1).2).1
    (h.injective _ (ha.symm.trans (e ▸ hc)))
  obtain ⟨e, he⟩ : ∃ e : Fin h.simplicialComplex.size,
      h.dartCoord e = (u, (a, TruncatedTetrahedron.otherIndex a c)) :=
    ⟨(edgeDartEquiv n).symm _, Equiv.apply_symm_apply _ _⟩
  have hfar : far (a, TruncatedTetrahedron.otherIndex a c) = c := ends_otherIndex a c hac
  have hl := hT.linked p.1 e
    (hinj (by
      rw [vertexLabel_vertexOf, vertexLabel_vertexOf]
      show v (h.dartCoord p.1).1 _ = v (h.dartCoord e).1 (h.dartCoord e).2.1
      rw [he]
      exact ha.symm))
    (hinj (by
      rw [vertexLabel_vertexOf_flip, vertexLabel_vertexOf_flip]
      show v (h.dartCoord p.1).1 _ = v (h.dartCoord e).1 (far (h.dartCoord e).2)
      rw [he]
      exact (hfar.symm ▸ hc).symm))
  -- the points of one number on the darts round the edge
  suffices key : ∀ {d e}, Relation.EqvGen (fun x y => h.simplicialComplex.kind x = .glued ∧
      y = h.simplicialComplex.flip (h.simplicialComplex.glue x)) d e →
      (∀ q : Point (h.edgePoints x), q.1 = d → ∃ q', q'.1 = e ∧ h.Linked hx q q') ∧
      ∀ q : Point (h.edgePoints x), q.1 = e → ∃ q', q'.1 = d ∧ h.Linked hx q q' by
    obtain ⟨q, hq, hpq⟩ := (key hl).1 p rfl
    rw [← hq] at he
    exact ⟨q, hpq, by rw [he], by rw [he]; exact ha, by rw [he]; simp only [hfar]; exact hc⟩
  intro d e hde
  induction hde with
  | rel a b e =>
    obtain ⟨hk, rfl⟩ := e
    refine ⟨fun q hq => ⟨_, ?_, .rel _ _ ⟨hq ▸ hk, rfl⟩⟩, fun q hq => ?_⟩
    · rw [Pattern.fst_flipPoint, Pattern.fst_gluePoint, hq]
    · set q' := (h.numbersPattern hx).gluePoint ((h.numbersPattern hx).flipPoint q)
      have hq' : q'.1 = a := by
        rw [Pattern.fst_gluePoint, Pattern.fst_flipPoint, hq, PatternedComplex.flip_flip,
          PatternedComplex.glue_glue]
      refine ⟨q', hq', .symm _ _ (.rel _ _ ⟨hq' ▸ hk, ?_⟩)⟩
      rw [Pattern.gluePoint_gluePoint, Pattern.flipPoint_flipPoint]
  | refl => exact ⟨fun q hq => ⟨q, hq, .refl _⟩, fun q hq => ⟨q, hq, .refl _⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨q₁, hq₁, e₁⟩ := ih₁.1 q hq
      obtain ⟨q₂, hq₂, e₂⟩ := ih₂.1 q₁ hq₁
      exact ⟨q₂, hq₂, e₁.trans _ _ _ e₂⟩
    · obtain ⟨q₁, hq₁, e₁⟩ := ih₂.2 q hq
      obtain ⟨q₂, hq₂, e₂⟩ := ih₁.2 q₁ hq₁
      exact ⟨q₂, hq₂, e₁.trans _ _ _ e₂⟩

/-- Across an edge a level changes by its gaps. -/
theorem discWeight_sub_of_separated {t : Fin n} {k : Fin 7} {a c : Fin 4}
    (hk : 0 < x (t, k.castLE (by norm_num)))
    (hsep : a ∈ separatedCorners k ↔ c ∉ separatedCorners k) :
    discWeight x t k c - discWeight x t k a =
      (if a ∈ separatedCorners k then 1 else -1) * (edgeGaps x t a c : ℝ) := by
  by_cases ha : a ∈ separatedCorners k
  · rw [if_pos ha, one_mul]
    exact discWeight_sub_eq_edgeGaps hx.numbers hk ⟨(a, c), ha, hsep.1 ha⟩
  · rw [if_neg ha, LowDimensionalTopology.Tower.edgeGaps_comm t a c,
      ← discWeight_sub_eq_edgeGaps hx.numbers hk ⟨(c, a), not_not.1 (mt hsep.2 ha), ha⟩]
    ring

/-- **A side is a quarter off the disc, towards the chosen side.** -/
theorem discLevel_sideSpot (ν : Fin n → Fin 7 → ℕ → Bool) (p : Point (h.edgePoints x)) (b : Bool) :
    let t := (h.dartCoord p.1).1
    let k := (h.pointDisc hx p).1
    let j := (h.pointDisc hx p).2
    discLevel x t k (h.sideSpot (h.sideSign hx ν) p b) - ((j : ℝ) + 1) =
      if b = ν t k j then 1 / 4 else -(1 / 4) := by
  intro t k j
  obtain ⟨hj, hl⟩ := h.discLevel_pointDisc hx p
  have hsep := (h.val_add_eq_of_pointDisc hx p).1
  have hw := discWeight_sub_of_separated hx (lt_of_le_of_lt (Nat.zero_le _) hj) hsep
  rw [h.edgeGaps_dart x p.1] at hw
  rw [sideSpot, discLevel_edgePoint, hw]
  rw [h.discLevel_pointSpot, hw] at hl
  have hN : (0 : ℝ) < (h.edgePoints x p.1 + 1 : ℕ) := by positivity
  field_simp at hl ⊢
  simp only [sideSign]
  by_cases ha : (h.dartCoord p.1).2.1 ∈ separatedCorners (h.pointDisc hx p).1
  · simp only [t, k, j, decide_true, ha, if_true, mul_one] at hl ⊢
    cases b <;> cases ν (h.dartCoord p.1).1 (h.pointDisc hx p).1 (h.pointDisc hx p).2 <;>
      simp <;> linarith
  · simp only [t, k, j, decide_false, ha, if_false] at hl ⊢
    cases b <;> cases ν (h.dartCoord p.1).1 (h.pointDisc hx p).1 (h.pointDisc hx p).2 <;>
      simp <;> linarith

/-- **A place on an edge that lies on a disc is that of a point.** -/
theorem exists_point_of_discLevel (d : Fin h.simplicialComplex.size) {k : Fin 7} {j : ℕ}
    (hj : j < x ((h.dartCoord d).1, k.castLE (by norm_num))) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (hr : discLevel x (h.dartCoord d).1 k
      (edgePoint (h.dartCoord d).2.1 (far (h.dartCoord d).2) r) = j + 1) :
    ∃ i, h.pointDisc hx ⟨d, i⟩ = (k, j) ∧ r = ((i.1 : ℝ) + 1) / (h.edgePoints x d + 1 : ℕ) := by
  rw [discLevel_edgePoint] at hr
  have hsplit := isLevelSplit_discWeight hx.numbers (h.dartCoord d).1 k
  have hj' : (j : ℝ) + 1 ≤ x ((h.dartCoord d).1, k.castLE (by norm_num)) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hsep : (h.dartCoord d).2.1 ∈ separatedCorners k ↔
      far (h.dartCoord d).2 ∉ separatedCorners k := by
    constructor
    · intro ha hc
      nlinarith [hsplit.nonpos _ ha, hsplit.nonpos _ hc]
    · intro hc
      by_contra ha
      nlinarith [hsplit.le _ ha, hsplit.le _ hc]
  obtain ⟨i, hi⟩ := h.exists_pointDisc_eq hx d hj hsep
  refine ⟨i, hi, ?_⟩
  obtain ⟨-, hl⟩ := h.discLevel_pointDisc hx (⟨d, i⟩ : Point (h.edgePoints x))
  rw [hi, h.discLevel_pointSpot] at hl
  have hw := discWeight_sub_of_separated hx (lt_of_le_of_lt (Nat.zero_le _) hj) hsep
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right
    (show discWeight x (h.dartCoord d).1 k (far (h.dartCoord d).2) -
      discWeight x (h.dartCoord d).1 k (h.dartCoord d).2.1 ≠ 0 from ?_))
  · linear_combination hr - hl
  · rw [hw, h.edgeGaps_dart x d]
    exact mul_ne_zero (by split_ifs <;> norm_num) (by positivity)

end Crossings

end NormalSurfaces.Knottedness.IsStageData
