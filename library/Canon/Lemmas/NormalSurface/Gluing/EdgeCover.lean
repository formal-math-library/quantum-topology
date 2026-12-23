/-
An odd vector function near the midpoint of an edge of a gluing.
-/
import Canon.Lemmas.NormalSurface.Gluing.EdgeClasses

/-!
# A sign cover near the midpoint of an edge

Near the midpoint of a class of edges a point of a tetrahedron is read from one of the two
orientations of its edge.  `TetrahedralGluing.edgeVector o x` is a vector of the coordinates of
`x`, read from the oriented edge `o`, that changes sign with the orientation, is carried to itself
by the gluing of the faces at the edge, and vanishes at the midpoint alone.  When an edge is glued
to itself reversed it gives a double cover of a punctured neighbourhood of the midpoint
(`TetrahedralGluing.HasNoReversedEdge`).
-/

open Set

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The oriented edge to which the gluing of the face `d` carries `o`. -/
def across (o : OrientedEdge τ) (d : Fin 4) : OrientedEdge τ :=
  ⟨((g.partner (o.1.1, d)).1, g.vertexMap (o.1.1, d) o.1.2.1, g.vertexMap (o.1.1, d) o.1.2.2),
    (g.vertexMap (o.1.1, d)).injective.ne o.2⟩

/-- Crossing a face and back. -/
theorem across_across (o : OrientedEdge τ) (d : Fin 4) :
    g.across (g.across o d) (g.vertexMap (o.1.1, d) d) = o := by
  obtain ⟨⟨t, a, b⟩, hab⟩ := o
  have hf : ((g.partner (t, d)).1, g.vertexMap (t, d) d) = g.partner (t, d) := by
    rw [g.vertexMap_self (t, d)]
  refine Subtype.ext ?_
  simp only [across, hf, g.partner_partner, g.vertexMap_partner]
  simp

/-- The corners off an oriented edge. -/
def offEdge (o : OrientedEdge τ) : Finset (Fin 4) := {o.1.2.1, o.1.2.2}ᶜ

/-- Membership in the corners off an edge. -/
theorem mem_offEdge {o : OrientedEdge τ} {i : Fin 4} :
    i ∈ offEdge o ↔ i ≠ o.1.2.1 ∧ i ≠ o.1.2.2 := by
  simp [offEdge]

/-- The coordinates of the space of values of `edgeVector`: one for the edge, one for each
oriented edge and one for each face at it. -/
abbrev CoverIndex (τ : Type) := Unit ⊕ OrientedEdge τ ⊕ OrientedEdge τ × Fin 4

open scoped Classical in
/-- The unit vector at `a`. -/
noncomputable def unitVec {α : Type*} (a k : α) : ℝ := if k = a then 1 else 0

/-- The sum of the two unit vectors of a face at an edge and of the glued face. -/
noncomputable def faceVec (o : OrientedEdge τ) (d : Fin 4) (k : OrientedEdge τ × Fin 4) : ℝ :=
  unitVec (o, d) k + unitVec (g.across o d, g.vertexMap (o.1.1, d) d) k

/-- The vector of the point `x` read from the oriented edge `o`. -/
noncomputable def edgeVector (o : OrientedEdge τ) (x : Fin 4 → ℝ) : CoverIndex τ → ℝ :=
  Sum.elim (fun _ => x o.1.2.1 - x o.1.2.2)
    (Sum.elim (fun k => (∏ i ∈ offEdge o, x i) * (unitVec o k - unitVec o.reverse k))
      fun k => ∑ d ∈ offEdge o,
        (1 - x o.1.2.1 - x o.1.2.2 - x d) * (g.faceVec o d k - g.faceVec o.reverse d k))

/-- The corners off an edge do not depend on its orientation. -/
theorem offEdge_reverse (o : OrientedEdge τ) : offEdge o.reverse = offEdge o := by
  simp [offEdge, OrientedEdge.reverse, Finset.pair_comm]

/-- The vector changes sign with the orientation. -/
theorem edgeVector_reverse (o : OrientedEdge τ) (x : Fin 4 → ℝ) :
    g.edgeVector o.reverse x = -g.edgeVector o x := by
  have hrr : o.reverse.reverse = o := rfl
  funext k
  rcases k with _ | k | k <;>
    simp only [edgeVector, Pi.neg_apply, Sum.elim_inl, Sum.elim_inr, offEdge_reverse, hrr]
  · simp [OrientedEdge.reverse]
  · ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [OrientedEdge.reverse]
    ring

/-- The corners off the edge across a face. -/
theorem offEdge_across (o : OrientedEdge τ) (c : Fin 4) :
    offEdge (g.across o c) = (offEdge o).map (g.vertexMap (o.1.1, c)).toEmbedding := by
  ext i
  obtain ⟨j, rfl⟩ := (g.vertexMap (o.1.1, c)).surjective i
  simp [mem_offEdge, across]

/-- Reversal commutes with crossing. -/
theorem across_reverse (o : OrientedEdge τ) (c : Fin 4) :
    g.across o.reverse c = (g.across o c).reverse := rfl

/-- The gluing of a face carries the vector of a point of that face to itself. -/
theorem edgeVector_across (o : OrientedEdge τ) {c : Fin 4} (hc : c ∈ offEdge o)
    {x : Fin 4 → ℝ} (hx : x c = 0) (hsum : ∑ i, x i = 1) {y : Fin 4 → ℝ}
    (hy : ∀ i, y (g.vertexMap (o.1.1, c) i) = x i) :
    g.edgeVector (g.across o c) y = g.edgeVector o x := by
  set σ := g.vertexMap (o.1.1, c) with hσ
  -- the coefficient of every other face at the edge vanishes
  have hcoef : ∀ d ∈ offEdge o, d ≠ c → 1 - x o.1.2.1 - x o.1.2.2 - x d = 0 := fun d hd hdc => by
    rw [mem_offEdge] at hc hd
    have huniv : (Finset.univ : Finset (Fin 4)) = {o.1.2.1, o.1.2.2, c, d} :=
      (Finset.eq_univ_of_card _ (by
        rw [Finset.card_insert_of_notMem (by simp [o.2, hc.1.symm, hd.1.symm]),
          Finset.card_insert_of_notMem (by simp [hc.2.symm, hd.2.symm]),
          Finset.card_pair hdc.symm]
        rfl)).symm
    rw [huniv, Finset.sum_insert (by simp [o.2, hc.1.symm, hd.1.symm]),
      Finset.sum_insert (by simp [hc.2.symm, hd.2.symm]), Finset.sum_pair hdc.symm, hx] at hsum
    linarith
  have ha : (g.across o c).1.2.1 = σ o.1.2.1 := rfl
  have hb : (g.across o c).1.2.2 = σ o.1.2.2 := rfl
  funext k
  rcases k with _ | k | k <;>
    simp only [edgeVector, Sum.elim_inl, Sum.elim_inr, ha, hb, hy, offEdge_across, ← hσ,
      Finset.prod_map, Finset.sum_map, Equiv.coe_toEmbedding]
  · rw [Finset.prod_eq_zero hc hx, zero_mul, zero_mul]
  · rw [Finset.sum_eq_single c (fun d hd hdc => by rw [hcoef d hd hdc, zero_mul])
      (fun h => absurd hc h),
      Finset.sum_eq_single c (fun d hd hdc => by rw [hcoef d hd hdc, zero_mul])
      (fun h => absurd hc h)]
    congr 1
    simp only [faceVec, ← g.across_reverse, hσ]
    rw [g.across_across o c,
      show g.across (g.across o.reverse c) (g.vertexMap (o.1.1, c) c) = o.reverse from
        g.across_across o.reverse c]
    simp only [OrientedEdge.reverse]
    have hback : ∀ o' : OrientedEdge τ, o'.1.1 = o.1.1 →
        g.vertexMap ((g.across o' c).1.1, g.vertexMap (o.1.1, c) c) (g.vertexMap (o.1.1, c) c) =
          c := fun o' h => by
      have hf : ((g.across o' c).1.1, g.vertexMap (o.1.1, c) c) = g.partner (o.1.1, c) := by
        simp only [across, h, g.vertexMap_self (o.1.1, c)]
      rw [hf, g.vertexMap_partner]
      simp
    rw [hback o rfl, hback ⟨(o.1.1, o.1.2.2, o.1.2.1), o.2.symm⟩ rfl]
    ring

/-- The vector vanishes at the midpoint alone. -/
theorem edgeVector_ne_zero (o : OrientedEdge τ) {x : Fin 4 → ℝ} (hsum : ∑ i, x i = 1)
    (hne : ¬(x o.1.2.1 = 1 / 2 ∧ x o.1.2.2 = 1 / 2)) : g.edgeVector o x ≠ 0 := by
  intro h
  have hu : x o.1.2.1 - x o.1.2.2 = 0 := congrFun h (Sum.inl ())
  have horev : o ≠ o.reverse := fun e => o.2 (congrArg (fun o : OrientedEdge τ => o.1.2.1) e)
  have hcell : ∏ i ∈ offEdge o, x i = 0 := by
    simpa [edgeVector, unitVec, horev] using congrFun h (Sum.inr (Sum.inl o))
  obtain ⟨c, hc, hxc⟩ := Finset.prod_eq_zero_iff.1 hcell
  -- the coefficient of the face `c` at the edge is the last coordinate
  have hface := congrFun h (Sum.inr (Sum.inr (o, c)))
  simp only [edgeVector, Sum.elim_inr, Pi.zero_apply] at hface
  rw [Finset.sum_eq_single c ?_ (fun h => absurd hc h)] at hface
  · have hv : g.faceVec o c (o, c) - g.faceVec o.reverse c (o, c) ≠ 0 := by
      have hfix : (o, c) ≠ (g.across o.reverse c, g.vertexMap (o.reverse.1.1, c) c) := fun e => by
        refine g.partner_ne (o.1.1, c) (Prod.ext ?_ ?_)
        · exact (congrArg (fun q : OrientedEdge τ × Fin 4 => q.1.1.1) e).symm
        · rw [← g.vertexMap_self (o.1.1, c)]
          exact (congrArg Prod.snd e).symm
      simp only [faceVec, unitVec, Prod.mk.injEq, horev, false_and, if_false, if_neg hfix]
      split_ifs <;> norm_num
    have h0 := (mul_eq_zero.1 hface).resolve_right hv
    rw [hxc] at h0
    exact hne ⟨by linarith, by linarith⟩
  · intro d hd hdc
    rw [mem_offEdge] at hc hd
    have huniv : (Finset.univ : Finset (Fin 4)) = {o.1.2.1, o.1.2.2, c, d} :=
      (Finset.eq_univ_of_card _ (by
        rw [Finset.card_insert_of_notMem (by simp [o.2, hc.1.symm, hd.1.symm]),
          Finset.card_insert_of_notMem (by simp [hc.2.symm, hd.2.symm]),
          Finset.card_pair hdc.symm]
        rfl)).symm
    rw [huniv, Finset.sum_insert (by simp [o.2, hc.1.symm, hd.1.symm]),
      Finset.sum_insert (by simp [hc.2.symm, hd.2.symm]), Finset.sum_pair hdc.symm, hxc] at hsum
    rw [show 1 - x o.1.2.1 - x o.1.2.2 - x d = 0 by linarith, zero_mul]

/-- The vector of a point on the edge has only the first coordinate. -/
theorem edgeVector_of_mem_edge (o : OrientedEdge τ) {x : Fin 4 → ℝ} (hsum : ∑ i, x i = 1)
    (hx : ∀ i, i ≠ o.1.2.1 → i ≠ o.1.2.2 → x i = 0) :
    g.edgeVector o x = Sum.elim (fun _ => x o.1.2.1 - x o.1.2.2) 0 := by
  have hab : x o.1.2.1 + x o.1.2.2 = 1 := by
    rw [← Finset.sum_pair (f := x) o.2, ← hsum]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hx i hi.1 hi.2
  have hoff : ∀ i ∈ offEdge o, x i = 0 := fun i hi => hx i (mem_offEdge.1 hi).1 (mem_offEdge.1 hi).2
  funext k
  rcases k with _ | k | k
  · rfl
  · obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ o.1.2.1 ∧ c ≠ o.1.2.2 :=
      (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) _ _
    simp only [edgeVector, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply]
    rw [Finset.prod_eq_zero (mem_offEdge.2 ⟨hca, hcb⟩) (hx c hca hcb), zero_mul]
  · simp only [edgeVector, Sum.elim_inr, Pi.zero_apply]
    exact Finset.sum_eq_zero fun d hd => by
      rw [hoff d hd, show 1 - x o.1.2.1 - x o.1.2.2 - 0 = 0 by linarith, zero_mul]

/-- The vector depends continuously on the point. -/
theorem continuous_edgeVector (o : OrientedEdge τ) : Continuous (g.edgeVector o) := by
  refine continuous_pi fun k => ?_
  rcases k with _ | k | k <;> simp only [edgeVector, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

end TetrahedralGluing
