/-
A 3-2 move does not change the space of a triangulation.
-/
import Canon.Lemmas.QuantumTeichmuller.Admissible.Stars
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Edges

/-!
# The space of a triangulation after a 3-2 move

The three tetrahedra of a 3-2 move and the two by which they are replaced are the sides of a simplex
with five vertices that omit one of three and one of two of its vertices.  Each of the two sets of
sides is carried to the other along the line through the barycentres of the edge and of the triangle
that are opposite to each other, and their common boundary stays fixed.  So the two triangulations
have the same space.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsThreeTwoMove.exists_homeomorph`
-/

open Set

noncomputable section

namespace QuantumTeichmuller

/-! ### Two parts of the boundary of a simplex -/

section Slide

variable {S T : Finset (Fin 5)} {x : Fin 5 → ℝ}

/-- The point is moved away from the vertices of `S` until one of their coordinates is zero, towards
the vertices of `T`. -/
def slideAway (S T : Finset (Fin 5)) (hS : S.Nonempty) (x : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  if i ∈ S then x i - S.inf' hS x else x i + S.card / T.card * S.inf' hS x

theorem slideAway_mem (h : IsCompl S T) (hS : S.Nonempty) (hT : T.Nonempty)
    (hx : x ∈ stdSimplex ℝ (Fin 5)) : slideAway S T hS x ∈ stdSimplex ℝ (Fin 5) := by
  have h0 : 0 ≤ S.inf' hS x := Finset.le_inf' _ _ fun i _ => hx.1 i
  refine ⟨fun i => ?_, ?_⟩
  · rw [slideAway]
    split_ifs with h
    · exact sub_nonneg.2 (Finset.inf'_le _ h)
    · exact add_nonneg (hx.1 i) (by positivity)
  · have h1 : ∑ i ∈ S, slideAway S T hS x i = ∑ i ∈ S, (x i - S.inf' hS x) :=
      Finset.sum_congr rfl fun i hi => if_pos hi
    have h2 : ∑ i ∈ T, slideAway S T hS x i =
        ∑ i ∈ T, (x i + S.card / T.card * S.inf' hS x) :=
      Finset.sum_congr rfl fun i hi => if_neg (Finset.disjoint_right.1 h.disjoint hi)
    have h3 : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
    rw [← h.sum_add_sum, h1, h2, ← hx.2, ← h.sum_add_sum x, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

theorem exists_slideAway_eq_zero (hS : S.Nonempty) (x : Fin 5 → ℝ) :
    ∃ i ∈ S, slideAway S T hS x i = 0 := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' hS x
  exact ⟨i, hi, by rw [slideAway, if_pos hi, h, sub_self]⟩

theorem slideAway_of_eq_zero (hS : S.Nonempty) (hx : ∀ i, 0 ≤ x i) {i : Fin 5} (hi : i ∈ S)
    (h : x i = 0) : slideAway S T hS x = x := by
  have h0 : S.inf' hS x = 0 :=
    le_antisymm (h ▸ Finset.inf'_le _ hi) (Finset.le_inf' _ _ fun i _ => hx i)
  ext j
  simp [slideAway, h0]

theorem slideAway_slideAway (h : IsCompl S T) (hS : S.Nonempty) (hT : T.Nonempty)
    (hx : ∀ i, 0 ≤ x i) {i : Fin 5} (hi : i ∈ T) (hxi : x i = 0) :
    slideAway T S hT (slideAway S T hS x) = x := by
  have hST {j : Fin 5} (hj : j ∈ T) : j ∉ S := Finset.disjoint_right.1 h.disjoint hj
  have h1 : T.inf' hT (slideAway S T hS x) = S.card / T.card * S.inf' hS x := by
    refine le_antisymm ((Finset.inf'_le _ hi).trans_eq ?_) (Finset.le_inf' _ _ fun j hj => ?_)
    · rw [slideAway, if_neg (hST hi), hxi, zero_add]
    · rw [slideAway, if_neg (hST hj)]
      exact le_add_of_nonneg_left (hx j)
  have h2 : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have h3 : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  ext j
  rw [slideAway, h1, slideAway]
  by_cases hj : j ∈ T
  · rw [if_pos hj, if_neg (hST hj), add_sub_cancel_right]
  · rw [if_neg hj, if_pos ((Finset.mem_union.1 (h.sup_eq_top.ge (Finset.mem_univ j))).resolve_right
      hj)]
    field_simp
    ring

theorem continuous_slideAway (hS : S.Nonempty) : Continuous (slideAway S T hS) := by
  have h1 : Continuous fun x : Fin 5 → ℝ => S.inf' hS x :=
    Continuous.finset_inf'_apply hS fun i _ => continuous_apply i
  refine continuous_pi fun i => ?_
  simp only [slideAway]
  split_ifs
  · exact (continuous_apply i).sub h1
  · exact (continuous_apply i).add (h1.const_mul _)

end Slide

/-- The points of a simplex with five vertices that lie in a side opposite to a vertex with the
property `P`. -/
abbrev FacetUnion (P : Fin 5 → Prop) : Type :=
  {x : stdSimplex ℝ (Fin 5) // ∃ a, P a ∧ x a = 0}

/-- The sides opposite to three vertices of a simplex and those opposite to the other two, or the
other way round, are homeomorphic by a map that fixes the common points. -/
theorem exists_facetUnion_homeomorph {P Q : Fin 5 → Prop} (h : ∀ a, Q a ↔ ¬P a) (hP : ∃ a, P a)
    (hQ : ∃ a, Q a) : ∃ f : FacetUnion P ≃ₜ FacetUnion Q,
      ∀ x, (∃ a, Q a ∧ x.1 a = 0) → (f x).1 = x.1 := by
  classical
  let S : Finset (Fin 5) := {a | P a}
  let T : Finset (Fin 5) := {a | Q a}
  have hST : IsCompl T S := by
    refine ⟨Finset.disjoint_left.2 fun a ha hb => ?_, codisjoint_iff.2 (Finset.eq_univ_of_forall
      fun a => ?_)⟩
    · exact (h a).1 (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    · by_cases ha : P a
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, (h a).2 ha⟩)
  have hS : S.Nonempty := hP.imp fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩
  have hT : T.Nonempty := hQ.imp fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩
  refine ⟨{
    toFun := fun x => ⟨⟨slideAway T S hT x.1, slideAway_mem hST hT hS x.1.2⟩, ?_⟩
    invFun := fun x => ⟨⟨slideAway S T hS x.1, slideAway_mem hST.symm hS hT x.1.2⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, ?_⟩
  · obtain ⟨i, hi, h0⟩ := exists_slideAway_eq_zero (T := S) hT x.1
    exact ⟨i, (Finset.mem_filter.1 hi).2, h0⟩
  · obtain ⟨i, hi, h0⟩ := exists_slideAway_eq_zero (T := T) hS x.1
    exact ⟨i, (Finset.mem_filter.1 hi).2, h0⟩
  · rintro ⟨x, i, hi, h0⟩
    refine Subtype.ext (Subtype.ext ?_)
    exact slideAway_slideAway hST hT hS x.2.1 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0
  · rintro ⟨x, i, hi, h0⟩
    refine Subtype.ext (Subtype.ext ?_)
    exact slideAway_slideAway hST.symm hS hT x.2.1 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0
  · exact (((continuous_slideAway hT).comp (continuous_subtype_val.comp
      continuous_subtype_val)).subtype_mk _).subtype_mk _
  · exact (((continuous_slideAway hS).comp (continuous_subtype_val.comp
      continuous_subtype_val)).subtype_mk _).subtype_mk _
  · rintro x ⟨a, ha, h0⟩
    exact Subtype.ext (slideAway_of_eq_zero hT x.1.2.1
      (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩) h0)

/-- The point of a tetrahedron given by a point of the side opposite to `a`. -/
def facetPoint (x : stdSimplex ℝ (Fin 5)) (a : Fin 5) (h : x a = 0) : stdSimplex ℝ (Fin 4) :=
  ⟨fun k => x (a.succAbove k), fun k => x.2.1 _, by
    have h1 : ∑ i, x i = 1 := x.2.2
    rwa [Fin.sum_univ_succAbove _ a, h, zero_add] at h1⟩

/-- The point of the side opposite to `a` given by a point of a tetrahedron. -/
def facetInclusion (a : Fin 5) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 5) :=
  ⟨fun i => if i = a then 0 else y (sidePos a i), fun i => by
      change 0 ≤ ite _ _ _
      split_ifs
      exacts [le_rfl, y.2.1 _], by
    rw [Fin.sum_univ_succAbove _ a, if_pos rfl, zero_add, ← stdSimplex.sum_eq_one y]
    exact Finset.sum_congr rfl fun k _ => by
      rw [if_neg (Fin.succAbove_ne a k), sidePos_succAbove]⟩

theorem facetInclusion_self (a : Fin 5) (y : stdSimplex ℝ (Fin 4)) : facetInclusion a y a = 0 :=
  if_pos rfl

theorem facetInclusion_succAbove (a : Fin 5) (y : stdSimplex ℝ (Fin 4)) (k : Fin 4) :
    facetInclusion a y (a.succAbove k) = y k := by
  change ite _ _ _ = _
  rw [if_neg (Fin.succAbove_ne a k), sidePos_succAbove]

theorem facetPoint_facetInclusion (a : Fin 5) (y : stdSimplex ℝ (Fin 4)) :
    facetPoint (facetInclusion a y) a (facetInclusion_self a y) = y :=
  stdSimplex.ext (funext fun k => facetInclusion_succAbove a y k)

theorem continuous_facetInclusion (a : Fin 5) : Continuous (facetInclusion a) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp continuous_subtype_val

/-! ### Parts of triangulations -/

namespace OrderedTriangulation

/-- If a barycentric coordinate is `1`, the others are `0`. -/
theorem eq_zero_of_eq_one {y : stdSimplex ℝ (Fin 4)} {i k : Fin 4} (h : y i = 1) (hk : k ≠ i) :
    y k = 0 := by
  have h1 := Finset.sum_le_univ_sum_of_nonneg (s := {k, i}) y.2.1
  rw [Finset.sum_pair hk, y.2.2, show y.1 i = 1 from h, add_le_iff_nonpos_left] at h1
  exact le_antisymm h1 (y.2.1 k)

/-- Points glued along one and the same side are equal. -/
theorem eq_of_isGlued_self {i : Fin 4} {y z : stdSimplex ℝ (Fin 4)} (h : IsGlued i i y.1 z.1) :
    z = y := by
  refine stdSimplex.ext (funext fun k => ?_)
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
  exacts [h.right_eq_zero.trans h.left_eq_zero.symm, h.eq k]

/-- A point of a side is glued to a point of any other side. -/
theorem exists_isGlued {i : Fin 4} {y : stdSimplex ℝ (Fin 4)} (h : y i = 0) (j : Fin 4) :
    ∃ z : stdSimplex ℝ (Fin 4), IsGlued i j y.1 z.1 := by
  have h1 : ∑ k, y (i.succAbove k) = 1 := by
    have h2 : ∑ i, y i = 1 := y.2.2
    rwa [Fin.sum_univ_succAbove _ i, h, zero_add] at h2
  refine ⟨⟨j.insertNth (α := fun _ => ℝ) 0 fun k => y (i.succAbove k), fun k => ?_, ?_⟩, h,
    Fin.insertNth_apply_same (α := fun _ => ℝ) j 0 fun k => y (i.succAbove k),
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j 0 fun k => y (i.succAbove k)⟩
  · rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
    · rw [Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]
      exact y.2.1 _
  · rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same, zero_add, ← h1]
    exact Finset.sum_congr rfl fun k _ => Fin.insertNth_apply_succAbove j _ _ k

variable {X Y : OrderedTriangulation} {P Q : Fin 5 → Prop} {Rest : Type}

theorem continuous_toSpace_mk (t : X.Tet) :
    Continuous fun y : stdSimplex ℝ (Fin 4) => toSpace ⟨t, y⟩ :=
  isQuotientMap_toSpace.continuous.comp continuous_sigmaMk

/-- A map of the space is given by its values on the tetrahedra, which agree on the sides that are
glued to each other. -/
theorem exists_spaceMap {Z : Type*} [TopologicalSpace Z] (F : X.Tet → stdSimplex ℝ (Fin 4) → Z)
    (hF : ∀ t, Continuous (F t)) (h : ∀ (s : X.Tet × Fin 4) (y z : stdSimplex ℝ (Fin 4)),
      IsGlued s.2 (X.partner s).2 y.1 z.1 → F s.1 y = F (X.partner s).1 z) :
    ∃ G : C(X.space, Z), ∀ t y, G (toSpace ⟨t, y⟩) = F t y := by
  refine ⟨⟨Quot.lift (fun p => F p.1 p.2) ?_, continuous_quot_lift _ (continuous_sigma hF)⟩,
    fun _ _ => rfl⟩
  rintro ⟨t, y⟩ ⟨t', z⟩ ⟨i, h0, h1, h2, h3⟩
  obtain rfl : t' = (X.partner (t, i)).1 := h1
  exact h (t, i) y z ⟨h0, h2, h3⟩

/-- Tetrahedra of a triangulation are glued to each other as the sides of a simplex with five
vertices that are opposite to the vertices with the property `P`. -/
def IsGluedAsFacets (u : {a // P a} → X.Tet) : Prop :=
  ∀ (r r' : {a // P a}) (k l : Fin 4), r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
    X.partner (u r, k) = (u r', l)

/-- The map of these sides to the space of the triangulation. -/
def facetMap (u : {a // P a} → X.Tet) (x : FacetUnion P) : X.space :=
  toSpace ⟨u ⟨x.2.choose, x.2.choose_spec.1⟩, facetPoint x.1 _ x.2.choose_spec.2⟩

theorem toSpace_facetPoint_eq {u : {a // P a} → X.Tet} (hu : IsGluedAsFacets u)
    {x : stdSimplex ℝ (Fin 5)} {a b : Fin 5} (ha : P a) (hb : P b) (hxa : x a = 0) (hxb : x b = 0) :
    toSpace ⟨u ⟨a, ha⟩, facetPoint x a hxa⟩ = toSpace ⟨u ⟨b, hb⟩, facetPoint x b hxb⟩ := by
  rcases eq_or_ne a b with rfl | hne
  · rfl
  have hk := succAbove_sidePos hne
  have hl := succAbove_sidePos hne.symm
  have h := hu ⟨a, ha⟩ ⟨b, hb⟩ _ _ hk hl
  exact toSpace_eq_of_isGlued h ⟨(congrArg x hk).trans hxb, (congrArg x hl).trans hxa, fun k =>
    congrArg x (ThreeTwoData.succAbove_succAbove_eq _ _ _ _ hk hl k).symm⟩

theorem facetMap_eq {u : {a // P a} → X.Tet} (hu : IsGluedAsFacets u) (x : FacetUnion P)
    {a : Fin 5} (ha : P a) (h : x.1 a = 0) :
    facetMap u x = toSpace ⟨u ⟨a, ha⟩, facetPoint x.1 a h⟩ :=
  toSpace_facetPoint_eq hu _ ha _ h

theorem facetMap_facetInclusion {u : {a // P a} → X.Tet} (hu : IsGluedAsFacets u) (r : {a // P a})
    (y : stdSimplex ℝ (Fin 4)) :
    facetMap u ⟨facetInclusion r.1 y, r.1, r.2, facetInclusion_self _ _⟩ = toSpace ⟨u r, y⟩ := by
  rw [facetMap_eq hu _ r.2 (facetInclusion_self _ _), facetPoint_facetInclusion]

theorem continuous_facetMap {u : {a // P a} → X.Tet} (hu : IsGluedAsFacets u) :
    Continuous (facetMap u) := by
  classical
  refine (locallyFinite_of_finite fun a : {a // P a} => {x : FacetUnion P | x.1 a.1 = 0}).continuous
    ?_ (fun a => ?_) fun a => ?_
  · exact iUnion_eq_univ_iff.2 fun x => ⟨⟨_, x.2.choose_spec.1⟩, x.2.choose_spec.2⟩
  · exact isClosed_eq ((continuous_apply a.1).comp (continuous_subtype_val.comp
      continuous_subtype_val)) continuous_const
  · rw [continuousOn_iff_continuous_domRestrict]
    have h0 : Continuous fun x : {x : FacetUnion P | x.1 a.1 = 0} => (x.1.1.1 : Fin 5 → ℝ) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    have h1 : Continuous fun x : {x : FacetUnion P | x.1 a.1 = 0} => facetPoint x.1.1 a.1 x.2 :=
      (continuous_pi fun k => (continuous_apply (a.1.succAbove k)).comp h0).subtype_mk _
    exact ((continuous_toSpace_mk _).comp h1).congr fun x => (facetMap_eq hu x.1 a.2 x.2).symm

/-- **Replacing a part of a triangulation.**  Let the tetrahedra `u` of `X` and `v` of `Y` be glued
as the sides of a simplex that are opposite to complementary sets of vertices, and let the other
tetrahedra and gluings of `X` and `Y` correspond.  Then a map of the two parts of the boundary of
the simplex that fixes the common points extends to the spaces. -/
theorem exists_spaceMap_of_facetMap (hPQ : ∀ a, Q a ↔ ¬P a) (hQ : ∀ b, ∃ a, Q a ∧ a ≠ b)
    {u : {a // P a} ⊕ Rest ≃ X.Tet} {v : {a // Q a} ⊕ Rest ≃ Y.Tet}
    (hu : IsGluedAsFacets fun a => u (.inl a)) (hv : IsGluedAsFacets fun a => v (.inl a))
    {R : X.Tet × Fin 4 → Y.Tet × Fin 4 → Prop}
    (hR : ∀ s s', R s s' ↔ (∃ (r : {a // P a}) (c : {a // Q a}) (k l : Fin 4),
      r.1.succAbove k = c.1 ∧ c.1.succAbove l = r.1 ∧ s = (u (.inl r), k) ∧ s' = (v (.inl c), l)) ∨
        ∃ (o : Rest) (i : Fin 4), s = (u (.inr o), i) ∧ s' = (v (.inr o), i))
    (hp : ∀ s s', R s s' → X.partner s ≠ s → R (X.partner s) (Y.partner s'))
    (f : C(FacetUnion P, FacetUnion Q)) (hf : ∀ x, (∃ a, Q a ∧ x.1 a = 0) → (f x).1 = x.1) :
    ∃ F : C(X.space, Y.space),
      (∀ x, F (facetMap (fun a => u (.inl a)) x) = facetMap (fun a => v (.inl a)) (f x)) ∧
        (∀ o y, F (toSpace ⟨u (.inr o), y⟩) = toSpace ⟨v (.inr o), y⟩) ∧
          (∀ s s' (y z : stdSimplex ℝ (Fin 4)), R s s' → IsGlued s.2 s'.2 y.1 z.1 →
            F (toSpace ⟨s.1, y⟩) = toSpace ⟨s'.1, z⟩) ∧ MapsTo F X.vertices Y.vertices := by
  let i (r : {a // P a}) (y : stdSimplex ℝ (Fin 4)) : FacetUnion P :=
    ⟨facetInclusion r.1 y, r.1, r.2, facetInclusion_self _ _⟩
  let F₁ (t : X.Tet) (y : stdSimplex ℝ (Fin 4)) : Y.space :=
    (u.symm t).elim (fun r => facetMap (fun a => v (.inl a)) (f (i r y)))
      fun o => toSpace ⟨v (.inr o), y⟩
  have hF₂ (r y) : F₁ (u (.inl r)) y = facetMap (fun a => v (.inl a)) (f (i r y)) := by
    simp only [F₁, Equiv.symm_apply_apply, Sum.elim_inl]
  have hF₃ (o y) : F₁ (u (.inr o)) y = toSpace ⟨v (.inr o), y⟩ := by
    simp only [F₁, Equiv.symm_apply_apply, Sum.elim_inr]
  -- sides that correspond have the same values
  have hF₁ (s s') (y z : stdSimplex ℝ (Fin 4)) (h : R s s') (hyz : IsGlued s.2 s'.2 y.1 z.1) :
      F₁ s.1 y = toSpace ⟨s'.1, z⟩ := by
    rcases (hR s s').1 h with ⟨r, c, k, l, hk, hl, rfl, rfl⟩ | ⟨o, k, rfl, rfl⟩
    · have h1 : (i r y).1 c.1 = 0 := by
        change facetInclusion r.1 y c.1 = 0
        rw [← hk, facetInclusion_succAbove]
        exact hyz.left_eq_zero
      have h2 : (f (i r y)).1 = (i r y).1 := hf _ ⟨c.1, c.2, h1⟩
      rw [hF₂, facetMap_eq hv _ c.2 (h2 ▸ h1)]
      congr 2
      refine stdSimplex.ext (funext fun m => ?_)
      change (f (i r y)).1 (c.1.succAbove m) = z m
      rw [h2]
      change facetInclusion r.1 y (c.1.succAbove m) = z m
      rcases Fin.eq_self_or_eq_succAbove l m with rfl | ⟨m, rfl⟩
      · rw [hl, facetInclusion_self]
        exact hyz.right_eq_zero.symm
      · rw [← ThreeTwoData.succAbove_succAbove_eq _ _ _ _ hk hl, facetInclusion_succAbove]
        exact (hyz.eq m).symm
    · rw [hF₃, eq_of_isGlued_self hyz]
  have hc (t) : Continuous (F₁ t) := by
    obtain ⟨r | o, rfl⟩ := u.surjective t
    · refine Continuous.congr ?_ fun y => (hF₂ r y).symm
      exact (continuous_facetMap hv).comp (f.continuous.comp
        ((continuous_facetInclusion r.1).subtype_mk _))
    · exact (continuous_toSpace_mk _).congr fun y => (hF₃ o y).symm
  have hs (s : X.Tet × Fin 4) (y z : stdSimplex ℝ (Fin 4))
      (hyz : IsGlued s.2 (X.partner s).2 y.1 z.1) : F₁ s.1 y = F₁ (X.partner s).1 z := by
    obtain ⟨t, k⟩ := s
    by_cases h : ∃ s', R (t, k) s'
    · obtain ⟨s', h⟩ := h
      obtain ⟨w, hw⟩ := exists_isGlued hyz.left_eq_zero s'.2
      by_cases hne : X.partner (t, k) = (t, k)
      · rw [hne] at hyz ⊢
        rw [eq_of_isGlued_self hyz]
      · obtain ⟨w', hw'⟩ := exists_isGlued hw.right_eq_zero (Y.partner s').2
        rw [hF₁ _ s' y w h hw, hF₁ (X.partner (t, k)) (Y.partner s') z w' (hp _ _ h hne) ?_]
        · exact toSpace_eq_of_isGlued rfl hw'
        · exact ⟨hyz.right_eq_zero, hw'.right_eq_zero, fun m => by rw [hw'.eq, hw.eq, hyz.eq]⟩
    · obtain ⟨r | o, rfl⟩ := u.surjective t
      · rcases em (P (r.1.succAbove k)) with hk | hk
        · have hl := succAbove_sidePos (Fin.succAbove_ne r.1 k)
          have h1 := hu r ⟨_, hk⟩ k _ rfl hl
          rw [h1] at hyz ⊢
          rw [hF₂, hF₂]
          congr 2
          refine Subtype.ext (stdSimplex.ext (funext fun m => ?_))
          change facetInclusion r.1 y m = facetInclusion (r.1.succAbove k) z m
          rcases Fin.eq_self_or_eq_succAbove r.1 m with rfl | ⟨m, rfl⟩
          · rw [facetInclusion_self]
            exact hyz.right_eq_zero.symm.trans ((congrArg _ hl).symm.trans
              (facetInclusion_succAbove _ _ _)).symm
          rw [facetInclusion_succAbove]
          rcases Fin.eq_self_or_eq_succAbove k m with rfl | ⟨m, rfl⟩
          · rw [facetInclusion_self]
            exact hyz.left_eq_zero
          · rw [ThreeTwoData.succAbove_succAbove_eq _ _ _ _ rfl hl, facetInclusion_succAbove]
            exact (hyz.eq m).symm
        · exact (h ⟨_, (hR _ _).2 (Or.inl ⟨r, ⟨_, (hPQ _).2 hk⟩, k, _, rfl,
            succAbove_sidePos (Fin.succAbove_ne _ _), rfl, rfl⟩)⟩).elim
      · exact (h ⟨_, (hR _ _).2 (Or.inr ⟨o, k, rfl, rfl⟩)⟩).elim
  obtain ⟨F, hF⟩ := exists_spaceMap F₁ hc hs
  refine ⟨F, fun x => ?_, fun o y => ?_, fun s s' y z h hyz => ?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := x.2
    rw [facetMap_eq hu x ha h, hF, hF₂]
    congr 2
    refine Subtype.ext (stdSimplex.ext (funext fun m => ?_))
    change facetInclusion a _ m = x.1 m
    rcases Fin.eq_self_or_eq_succAbove a m with rfl | ⟨m, rfl⟩
    · rw [facetInclusion_self, h]
    · exact facetInclusion_succAbove _ _ _
  · rw [hF, hF₃]
  · rw [hF, hF₁ s s' y z h hyz]
  · rintro _ ⟨t, y, i, hi, rfl⟩
    change F (toSpace ⟨t, y⟩) ∈ _
    rw [hF]
    obtain ⟨r | o, rfl⟩ := u.surjective t
    · obtain ⟨c, hc, hci⟩ := hQ (r.1.succAbove i)
      have hne : r.1 ≠ c := fun h => (hPQ c).1 hc (h ▸ r.2)
      have hk := succAbove_sidePos hne
      have h1 : i ≠ sidePos r.1 c := fun h => hci (h ▸ hk.symm)
      obtain ⟨z, hz⟩ := exists_isGlued (eq_zero_of_eq_one hi h1.symm) (sidePos c r.1)
      obtain ⟨m, rfl⟩ := (Fin.eq_self_or_eq_succAbove (sidePos r.1 c) i).resolve_left h1
      rw [hF₁ (u (.inl r), sidePos r.1 c) (v (.inl ⟨c, hc⟩), sidePos c r.1) y z ((hR _ _).2
        (Or.inl ⟨r, ⟨c, hc⟩, _, _, hk, succAbove_sidePos hne.symm, rfl, rfl⟩)) hz]
      exact ⟨_, z, _, (hz.eq m).trans hi, rfl⟩
    · rw [hF₃]
      exact ⟨_, y, i, hi, rfl⟩

end OrderedTriangulation

open OrderedTriangulation

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}

/-- **A 3-2 move does not change the space**: there is a homeomorphism that is the identity on all
other tetrahedra and on the boundary and carries vertices to vertices. -/
theorem ThreeTwoData.exists_homeomorph (D : ThreeTwoData X Y B) : ∃ F : X.space ≃ₜ Y.space,
    (∀ o y, F (toSpace ⟨D.u (.inr o), y⟩) = toSpace ⟨D.v (.inr o), y⟩) ∧
      (∀ s s' (y z : stdSimplex ℝ (Fin 4)), D.Corr s s' → IsGlued s.2 s'.2 y.1 z.1 →
        F (toSpace ⟨s.1, y⟩) = toSpace ⟨s'.1, z⟩) ∧ F '' X.vertices = Y.vertices := by
  have hPQ (a : Fin 5) : (a = D.p ∨ a = D.q) ↔ ¬(a ≠ D.p ∧ a ≠ D.q) := by tauto
  have hQP (a : Fin 5) : (a ≠ D.p ∧ a ≠ D.q) ↔ ¬(a = D.p ∨ a = D.q) := by tauto
  have hP (b : Fin 5) : ∃ a, (a ≠ D.p ∧ a ≠ D.q) ∧ a ≠ b := by
    rcases eq_or_ne D.a b with rfl | h
    exacts [⟨D.a', D.mem_a', D.a_lt.ne'⟩, ⟨D.a, D.mem_a, h⟩]
  have hQ (b : Fin 5) : ∃ a, (a = D.p ∨ a = D.q) ∧ a ≠ b := by
    rcases eq_or_ne D.p b with rfl | h
    exacts [⟨D.q, Or.inr rfl, D.pq_lt.ne'⟩, ⟨D.p, Or.inl rfl, h⟩]
  obtain ⟨f, hf⟩ := exists_facetUnion_homeomorph hPQ ⟨D.a, D.mem_a⟩ ⟨D.p, Or.inl rfl⟩
  have hf' (x) (h : ∃ a, (a ≠ D.p ∧ a ≠ D.q) ∧ x.1 a = 0) : (f.symm x).1 = x.1 := by
    have h1 := hf ⟨x.1, h⟩ x.2
    have h2 : f ⟨x.1, h⟩ = x := Subtype.ext h1
    rw [← h2, f.symm_apply_apply]
    exact h1.symm
  have hR (s' s) : D.Corr s s' ↔ (∃ (c : {r : Fin 5 // r = D.p ∨ r = D.q})
      (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) (k l : Fin 4), c.1.succAbove k = r.1 ∧
        r.1.succAbove l = c.1 ∧ s' = (D.v (.inl c), k) ∧ s = (D.u (.inl r), l)) ∨
      ∃ (o : D.Rest) (i : Fin 4), s' = (D.v (.inr o), i) ∧ s = (D.u (.inr o), i) := by
    rw [D.corr_iff]
    exact or_congr ⟨fun ⟨r, c, k, l, h1, h2, h3, h4⟩ => ⟨c, r, l, k, h2, h1, h4, h3⟩,
      fun ⟨c, r, k, l, h1, h2, h3, h4⟩ => ⟨r, c, l, k, h2, h1, h4, h3⟩⟩
        ⟨fun ⟨o, i, h1, h2⟩ => ⟨o, i, h2, h1⟩, fun ⟨o, i, h1, h2⟩ => ⟨o, i, h2, h1⟩⟩
  have hp (s' s) (h : D.Corr s s') (hne : Y.partner s' ≠ s') :
      D.Corr (X.partner s) (Y.partner s') :=
    ((D.corr_partner s s' h).2 fun h' => hne ((D.corr_partner s s' h).1 h')).2
  obtain ⟨F, hF, hFo, hFs, hFv⟩ := exists_spaceMap_of_facetMap hPQ hQ D.glue_three D.glue_two
    D.corr_iff (fun s s' h hne => ((D.corr_partner s s' h).2 hne).2) f hf
  obtain ⟨G, hG, hGo, -, hGv⟩ := exists_spaceMap_of_facetMap hQP hP D.glue_two D.glue_three
    (R := fun s' s => D.Corr s s') hR hp f.symm hf'
  have hGF (x) : G (F x) = x := by
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep x
    change G (F (toSpace ⟨t, y⟩)) = toSpace ⟨t, y⟩
    obtain ⟨r | o, rfl⟩ := D.u.surjective t
    · rw [← facetMap_facetInclusion D.glue_three r y, hF, hG]
      exact congrArg _ (f.symm_apply_apply _)
    · rw [hFo, hGo]
  have hFG (x) : F (G x) = x := by
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep x
    change F (G (toSpace ⟨t, y⟩)) = toSpace ⟨t, y⟩
    obtain ⟨r | o, rfl⟩ := D.v.surjective t
    · rw [← facetMap_facetInclusion D.glue_two r y, hG, hF]
      exact congrArg _ (f.apply_symm_apply _)
    · rw [hGo, hFo]
  exact ⟨⟨⟨F, G, hGF, hFG⟩, F.continuous, G.continuous⟩, hFo, hFs,
    hFv.image_subset.antisymm fun z hz => ⟨G z, hGv hz, hFG z⟩⟩

/-- **A 3-2 move does not change the space of the triangulation**: it replaces three tetrahedra by
two others, and there is a homeomorphism of the spaces that is the identity on the remaining
tetrahedra and on the boundary and carries vertices to vertices. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMove.exists_homeomorph {α : X.Shape} {β : Y.Shape}
    {ℓ ℓ' : ℝ} (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    ∃ (S : Set X.Tet) (T : Set Y.Tet) (e : (Sᶜ : Set X.Tet) ≃ (Tᶜ : Set Y.Tet))
      (F : X.space ≃ₜ Y.space), S.ncard = 3 ∧ T.ncard = 2 ∧
        (∀ t y, F (toSpace ⟨t.1, y⟩) = toSpace ⟨(e t).1, y⟩) ∧
        (∀ s (y z : stdSimplex ℝ (Fin 4)), IsGlued s.1.2 (B s).1.2 y.1 z.1 →
          F (toSpace ⟨s.1.1, y⟩) = toSpace ⟨(B s).1.1, z⟩) ∧ F '' X.vertices = Y.vertices := by
  obtain ⟨D, -⟩ := h.exists_data
  obtain ⟨F, hFo, hFs, hFv⟩ := D.exists_homeomorph
  let S : Set X.Tet := range fun r => D.u (.inl r)
  let T : Set Y.Tet := range fun r => D.v (.inl r)
  let eX : D.Rest ≃ (Sᶜ : Set X.Tet) := .ofBijective
    (fun o => ⟨D.u (.inr o), fun ⟨r, h⟩ => by simp at h⟩)
    ⟨fun o o' h => by simpa using h, fun t => by
      obtain ⟨r | o, h⟩ := D.u.surjective t.1
      exacts [(t.2 ⟨r, h⟩).elim, ⟨o, Subtype.ext h⟩]⟩
  let eY : D.Rest ≃ (Tᶜ : Set Y.Tet) := .ofBijective
    (fun o => ⟨D.v (.inr o), fun ⟨r, h⟩ => by simp at h⟩)
    ⟨fun o o' h => by simpa using h, fun t => by
      obtain ⟨r | o, h⟩ := D.v.surjective t.1
      exacts [(t.2 ⟨r, h⟩).elim, ⟨o, Subtype.ext h⟩]⟩
  have key : ∀ p q : Fin 5, p < q → Fintype.card {r : Fin 5 // r ≠ p ∧ r ≠ q} = 3 ∧
      Fintype.card {r : Fin 5 // r = p ∨ r = q} = 2 := by decide +kernel
  refine ⟨S, T, eX.symm.trans eY, F, ?_, ?_, fun t y => ?_, fun s y z => hFs _ _ y z
    (D.corr_boundary s), hFv⟩
  · rw [← (key _ _ D.pq_lt).1, ← Nat.card_eq_fintype_card]
    exact Nat.card_range_of_injective (D.u.injective.comp Sum.inl_injective)
  · rw [← (key _ _ D.pq_lt).2, ← Nat.card_eq_fintype_card]
    exact Nat.card_range_of_injective (D.v.injective.comp Sum.inl_injective)
  · obtain ⟨o, rfl⟩ := eX.surjective t
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact hFo o y

end QuantumTeichmuller

end
