/-
The legs of a coupon that two diagrams share.
-/
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# The legs of a common coupon

The legs of a coupon are listed in the order in which they touch its sides.  So if the ribbons of a
diagram are some of those of another diagram and they share a coupon, its legs in the first diagram
are those in the second that are left.

## Main results

* `RibbonGraphB.Diagram.map_legs_eq_filter`.
-/

open CategoryTheory MonoidalCategory Set

universe v u v' u'

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary C} {D : Diagram A B} {A' B' : Boundary V} {D' : Diagram A' B'}

/-- The legs of a coupon are listed from left to right. -/
theorem pairwise_legs (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) :
    (D.graph.legs c top).Pairwise fun b b' => ∃ x ∈ Ioo (0 : ℝ) 1, ∃ x' ∈ Ioo (0 : ℝ) 1, x < x' ∧
      D.strand b.1 (level b.2) = D.plaque c (x, level top) ∧
      D.strand b'.1 (level b'.2) = D.plaque c (x', level top) := by
  obtain ⟨xs, hs, hxs, h⟩ := D.legs_attached c top
  obtain ⟨hlen, h⟩ := List.forall₂_iff_get.1 h
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
  exact ⟨xs[i]'(hlen ▸ hi), hxs _ (List.getElem_mem _), xs[j]'(hlen ▸ hj),
    hxs _ (List.getElem_mem _), hs.getElem_lt_getElem_of_lt hij, (h i hi _).1, (h j hj _).1⟩

/-- A base that touches a side of a coupon is a leg there. -/
theorem mem_legs_of_strand_eq (D : Diagram A B) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : D.strand b.1 (level b.2) = D.plaque c (x, level top)) : b ∈ D.graph.legs c top := by
  obtain ⟨e, top', hb, he, ht⟩ := D.strand_plaque b.1 c _ _ (level_mem b.2)
    (mem_unitSquare_level hx top) h
  obtain rfl := level_inj he
  obtain rfl := level_inj ht
  exact hb

open scoped Classical in
/-- **The legs of a common coupon** are, in the diagram with fewer ribbons, those that are left. -/
theorem map_legs_eq_filter {r : Fin D'.graph.ribbons → Fin D.graph.ribbons}
    (hr : ∀ ρ, D'.strand ρ = D.strand (r ρ)) {c' : Fin D'.graph.coupons} {c : Fin D.graph.coupons}
    (hc : D'.plaque c' = D.plaque c) (top : Bool) :
    (D'.graph.legs c' top).map (Prod.map r id) =
      (D.graph.legs c top).filter fun b => b.1 ∈ range r := by
  let R (b b' : Fin D.graph.ribbons × Bool) := ∃ x ∈ Ioo (0 : ℝ) 1, ∃ x' ∈ Ioo (0 : ℝ) 1,
    x < x' ∧ D.strand b.1 (level b.2) = D.plaque c (x, level top) ∧
      D.strand b'.1 (level b'.2) = D.plaque c (x', level top)
  have key : ∀ b b', R b b' → ¬ R b' b := by
    rintro b b' ⟨x, hx, x', hx', hlt, e, e'⟩ ⟨y, hy, y', hy', hlt', f, f'⟩
    have key : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 →
        D.plaque c (x, level top) = D.plaque c (y, level top) → x = y := fun hx hy h =>
      congrArg Prod.fst (D.plaque_injective c c _ _ (mem_unitSquare_level hx top)
        (mem_unitSquare_level hy top) h).2
    rw [key hx hy' (e.symm.trans f'), key hx' hy (e'.symm.trans f)] at hlt
    exact lt_asymm hlt hlt'
  have : Std.Irrefl R := ⟨fun b h => key b b h h⟩
  have : Std.Antisymm R := ⟨fun b b' h h' => (key b b' h h').elim⟩
  refine List.Pairwise.eq_of_mem_iff (r := R) (List.pairwise_map.2
    ((D'.pairwise_legs c' top).imp fun {b b'} h => ?_)) ((D.pairwise_legs c top).filter _)
    fun b => ?_
  · simp only [hr, hc] at h
    exact h
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨x, hx, h, -⟩ := D'.exists_isLegAt hb
      exact ⟨D.mem_legs_of_strand_eq hx (by rwa [hr, hc] at h), mem_range_self _⟩
    · rintro ⟨hb, i, hi⟩
      obtain ⟨x, hx, h, -⟩ := D.exists_isLegAt hb
      exact ⟨(i, b.2), D'.mem_legs_of_strand_eq hx (by rw [hr, hc, hi, h]), Prod.ext hi rfl⟩

end RibbonGraphB.Diagram
