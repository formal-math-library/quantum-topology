/-
Winding numbers of the systems of curves of small weight on the once-punctured torus.
-/
import Canon.Lemmas.Surface.PuncturedTorusArcs
import Canon.Lemmas.Surface.TorusEvenDiagonal

/-!
# Systems of curves of the once-punctured torus of weight at most one

The once-punctured torus is cut into two ideal triangles by the arcs of the meridian
`Circle × {1}`, of the longitude `{1} × Circle` and of the diagonal.  A system of disjoint simple
closed curves has a geometric intersection number with each of the three arcs, and their sum is
the weight of the system.  If the weight is at most `1`, then two of the three numbers vanish;
in the torus the system then meets two of the three closed curves evenly, and the winding numbers
of its curves around the first factor have an even sum.

## Main results

* `Surface.puncturedTorusFst`: the coordinate of the first factor on the punctured torus.
* `Surface.even_sum_degree_puncturedTorus_of_weight_le_one`: the statement above.
-/

open Set Function

namespace Surface

/-- The coordinate of the first factor, as a continuous map from the punctured torus to the
circle. -/
def puncturedTorusFst : C(puncturedTorus, Circle) :=
  ⟨fun x => (x : Circle × Circle).1, continuous_fst.comp continuous_subtype_val⟩

/-- Of three extended natural numbers with sum at most `1`, the second vanishes or the two
others do. -/
theorem eq_zero_or_eq_zero_of_add_add_le_one {a b c : ℕ∞} (h : a + b + c ≤ 1) :
    b = 0 ∨ (a = 0 ∧ c = 0) := by
  have hfin : a + b + c ≠ ⊤ := ne_top_of_le_ne_top ENat.one_ne_top h
  have ha : a ≠ ⊤ := fun e => hfin (by simp [e])
  have hb : b ≠ ⊤ := fun e => hfin (by simp [e])
  have hc : c ≠ ⊤ := fun e => hfin (by simp [e])
  lift a to ℕ using ha
  lift b to ℕ using hb
  lift c to ℕ using hc
  norm_cast at h ⊢
  omega

/-- **Systems of weight at most one.**  If the geometric intersection numbers of a system of
disjoint simple closed curves of the once-punctured torus with the arcs of the meridian, of the
longitude and of the diagonal add up to at most `1`, then the winding numbers of its curves
around the first factor have an even sum. -/
theorem even_sum_degree_puncturedTorus_of_weight_le_one {n : ℕ}
    {γ : Fin n → C(Circle, puncturedTorus)} (hinj : ∀ i, Injective (γ i))
    (hdisj : Pairwise (onFun Disjoint fun i => range (γ i)))
    (hw : geometricIntersection (⋃ i, range (γ i))
          {x : puncturedTorus | (x : Circle × Circle).2 = 1} +
        geometricIntersection (⋃ i, range (γ i))
          {x : puncturedTorus | (x : Circle × Circle).1 = 1} +
        geometricIntersection (⋃ i, range (γ i))
          {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} ≤ 1) :
    Even (∑ i, Circle.degree (puncturedTorusFst.comp (γ i))) := by
  let ι : C(puncturedTorus, Circle × Circle) := ⟨Subtype.val, continuous_subtype_val⟩
  let γ' : Fin n → C(Circle, Circle × Circle) := fun i => ι.comp (γ i)
  have hr : ∀ i, range (γ' i) = Subtype.val '' range (γ i) := fun i => by
    rw [← range_comp]
    rfl
  have hU : (⋃ i, range (γ' i)) = Subtype.val '' ⋃ i, range (γ i) := by
    rw [image_iUnion]
    exact iUnion_congr hr
  have hinj' : ∀ i, Injective (γ' i) := fun i => Subtype.val_injective.comp (hinj i)
  have hdisj' : Pairwise (onFun Disjoint fun i => range (γ' i)) := by
    intro i j hij
    show Disjoint (range (γ' i)) (range (γ' j))
    rw [hr i, hr j]
    exact (disjoint_image_iff Subtype.val_injective).2 (hdisj hij)
  have h0 : geometricIntersection (⋃ i, range (γ' i)) {p : Circle × Circle | p.2 = 1} ≤
      geometricIntersection (⋃ i, range (γ i))
        {x : puncturedTorus | (x : Circle × Circle).2 = 1} := by
    have h := geometricIntersection_image_opens_union_le (U := puncturedTorus)
      (⋃ i, range (γ i)) {x : puncturedTorus | (x : Circle × Circle).2 = 1} (P := ∅) (Q := {1})
      (Set.empty_disjoint _) disjoint_singleton_one_puncturedTorus (Set.empty_disjoint _)
    rwa [union_empty, image_puncturedTorus_meridian_arc, ← hU] at h
  have h1 : geometricIntersection (⋃ i, range (γ' i)) {p : Circle × Circle | p.1 = 1} ≤
      geometricIntersection (⋃ i, range (γ i))
        {x : puncturedTorus | (x : Circle × Circle).1 = 1} := by
    have h := geometricIntersection_image_opens_union_le (U := puncturedTorus)
      (⋃ i, range (γ i)) {x : puncturedTorus | (x : Circle × Circle).1 = 1} (P := ∅) (Q := {1})
      (Set.empty_disjoint _) disjoint_singleton_one_puncturedTorus (Set.empty_disjoint _)
    rwa [union_empty, image_puncturedTorus_longitude_arc, ← hU] at h
  have h2 : geometricIntersection (⋃ i, range (γ' i)) {p : Circle × Circle | p.1 = p.2} ≤
      geometricIntersection (⋃ i, range (γ i))
        {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} := by
    have h := geometricIntersection_image_opens_union_le (U := puncturedTorus)
      (⋃ i, range (γ i))
      {x : puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} (P := ∅)
      (Q := {1}) (Set.empty_disjoint _) disjoint_singleton_one_puncturedTorus
      (Set.empty_disjoint _)
    rwa [union_empty, image_puncturedTorus_diagonal_arc, ← hU] at h
  have hzero : ∀ {x y : ℕ∞}, x ≤ y → y = 0 → x = ((0 : ℕ) : ℕ∞) := fun hxy hy => by
    rw [Nat.cast_zero]
    exact le_antisymm (hxy.trans hy.le) zero_le
  rcases eq_zero_or_eq_zero_of_add_add_le_one hw with k1 | ⟨k0, k2⟩
  · exact TorusEven.even_sum_degree_fst_of_even_geometricIntersection hinj' hdisj' Even.zero
      (hzero h1 k1)
  · have e0 := TorusEven.even_sum_degree_of_even_geometricIntersection hinj' hdisj' Even.zero
      (hzero h0 k0)
    have e2 := TorusEven.even_sum_degree_sub_of_even_geometricIntersection hinj' hdisj'
      Even.zero (hzero h2 k2)
    have h := e2.add e0
    rw [← Finset.sum_add_distrib] at h
    have hs : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Circle.degree (ContinuousMap.fst.comp (γ' i)) -
            Circle.degree (ContinuousMap.snd.comp (γ' i)) +
          Circle.degree (ContinuousMap.snd.comp (γ' i)) =
        Circle.degree (puncturedTorusFst.comp (γ i)) := fun i _ => by
      rw [sub_add_cancel]
      rfl
    rwa [Finset.sum_congr rfl hs] at h

end Surface
