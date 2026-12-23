/-
3-2 moves and gauge equivalence.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Along

/-!
# 3-2 moves and gauge equivalence

A 3-2 move takes based gauge equivalent leveled shapes to based gauge equivalent ones: a function
of the edges before the move changes the shape after it by its restriction to the edges that are
kept.  At the removed edge alone it changes the level before the move but neither shape nor level
after it, which forces the sign of the term that the move subtracts from the level.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsThreeTwoMove.exists_of_isBasedGaugeEquivalent`
* `QuantumTeichmuller.OrderedTriangulation.Shape.IsThreeTwoMove.exists_isBasedGaugeEquivalent_ne`
-/

open Set TuraevViro
open scoped Real Topology

noncomputable section

namespace QuantumTeichmuller

open OrderedTriangulation

/-- A weighted sum over the edges of the tetrahedron that omits `r`, sorted by their points. -/
theorem sum_image_mul (G : Finset (Fin 5) → ℝ) (r : Fin 5) (w : Fin 3 → ℝ) :
    ∑ s : TetEdge, G (s.1.image r.succAbove) * w s.parameterIndex =
      ∑ x : Fin 5 × Fin 5 with x.1 < x.2, G {x.1, x.2} * fiveAngle r x.1 x.2 w := by
  have h : ∀ P, ∑ s : TetEdge, (if s.1.image r.succAbove = P then G P * w s.parameterIndex else 0) =
      ∑ x : Fin 5 × Fin 5 with x.1 < x.2, if {x.1, x.2} = P then
        G P * fiveAngle r x.1 x.2 w else 0 := fun P => by
    simpa only [Finset.mul_sum, mul_ite, mul_zero] using
      congrArg (G P * ·) (ThreeTwoData.sum_ite_image (· = P) r w)
  have h' := Finset.sum_congr (rfl : (Finset.univ : Finset (Finset (Fin 5))) = _) fun P _ => h P
  rw [Finset.sum_comm, Finset.sum_comm (t := Finset.univ.filter _)] at h'
  simpa using h'

section

variable {G : Finset (Fin 5) → ℝ} {w : Fin 5 → Fin 3 → ℝ}
  (hw : ∀ r j, w r j =
    ∑ s : TetEdge, if s.parameterIndex = j then G (s.1.image r.succAbove) else 0)

include hw

/-- The values at the pairs of opposite edges, sorted by the points of the edges. -/
theorem eq_sum_oppositeIndex (r : Fin 5) (j : Fin 3) : w r j =
      ∑ x : Fin 5 × Fin 5 with x.1 < x.2,
        G {x.1, x.2} * if oppositeIndex r x.1 x.2 = some j then 1 else 0 := by
  have h := sum_image_mul G r (Pi.single j 1)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero] at h ⊢
  refine (hw r j).trans (h.trans (Finset.sum_congr rfl fun x hx => ?_))
  rw [fiveAngle_eq_oppositeIndex _ _ _ (Finset.mem_filter.1 hx).2.ne]
  rcases oppositeIndex r x.1 x.2 with _ | k <;> simp [Pi.single_apply]

/-- The changes of the angles of the five tetrahedra cancel at every edge. -/
theorem sum_sign_mul_fiveAngle_eq_zero (i k : Fin 5) : ∑ r : Fin 5, (-1) ^ (r : ℕ) *
    fiveAngle r i k (fun j => w r (j + 1) - w r (j - 1)) = 0 := by
  rcases eq_or_ne i k with rfl | hik
  · simp [fiveAngle_self]
  have key : ∀ i k m n : Fin 5, i ≠ k → m < n → ∑ r : Fin 5, (-1) ^ (r : ℕ) *
      ((oppositeIndex r i k).elim 0 fun j =>
        (if oppositeIndex r m n = some (j + 1) then 1 else 0) -
          (if oppositeIndex r m n = some (j - 1) then 1 else (0 : ℤ))) = 0 := by
    decide +kernel
  have h : ∀ r : Fin 5, (-1) ^ (r : ℕ) * fiveAngle r i k (fun j => w r (j + 1) - w r (j - 1)) =
      ∑ x : Fin 5 × Fin 5 with x.1 < x.2, G {x.1, x.2} * (((-1) ^ (r : ℕ) *
        ((oppositeIndex r i k).elim 0 fun j =>
          (if oppositeIndex r x.1 x.2 = some (j + 1) then 1 else 0) -
            (if oppositeIndex r x.1 x.2 = some (j - 1) then 1 else (0 : ℤ))) : ℤ) : ℝ) := by
    intro r
    rw [fiveAngle_eq_oppositeIndex _ _ _ hik]
    rcases oppositeIndex r i k with _ | j
    · simp
    · simp only [Option.elim_some, eq_sum_oppositeIndex hw, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun x hx => by
    rw [← Finset.mul_sum, ← Int.cast_sum, key i k _ _ hik (Finset.mem_filter.1 hx).2, Int.cast_zero,
      mul_zero]

/-- The second difference at the edge `pq` of the values at the pairs of opposite edges. -/
theorem sum_fiveAngle_add_sub {p q : Fin 5} (hpq : p < q) :
    ∑ r : {r : Fin 5 // r ≠ p ∧ r ≠ q},
        fiveAngle r.1 p q (fun j => w r.1 (j + 1) + w r.1 (j - 1) - 2 * w r.1 j) =
      2 * (∑ r : {r : Fin 5 // r ≠ p ∧ r ≠ q}, ∑ s : TetEdge, G (s.1.image r.1.succAbove) -
        ∑ r : {r : Fin 5 // r = p ∨ r = q}, ∑ s : TetEdge, G (s.1.image r.1.succAbove)) -
      12 * G {p, q} := by
  have key : ∀ p q m n : Fin 5, p < q → m < n → ∑ r : {r : Fin 5 // r ≠ p ∧ r ≠ q},
      ((oppositeIndex r.1 p q).elim 0 fun j =>
        (if oppositeIndex r.1 m n = some (j + 1) then 1 else 0) +
          (if oppositeIndex r.1 m n = some (j - 1) then 1 else 0) -
            2 * (if oppositeIndex r.1 m n = some j then 1 else (0 : ℤ))) =
      2 * (∑ r : {r : Fin 5 // r ≠ p ∧ r ≠ q}, ((oppositeIndex r.1 m n).elim 0 fun _ => 1) -
        ∑ r : {r : Fin 5 // r = p ∨ r = q}, ((oppositeIndex r.1 m n).elim 0 fun _ => 1)) -
      12 * if m = p ∧ n = q then 1 else 0 := by
    decide +kernel
  have h1 : ∀ r : Fin 5, fiveAngle r p q (fun j => w r (j + 1) + w r (j - 1) - 2 * w r j) =
      ∑ x : Fin 5 × Fin 5 with x.1 < x.2, G {x.1, x.2} * (((oppositeIndex r p q).elim 0 fun j =>
        (if oppositeIndex r x.1 x.2 = some (j + 1) then 1 else 0) +
          (if oppositeIndex r x.1 x.2 = some (j - 1) then 1 else 0) -
            2 * (if oppositeIndex r x.1 x.2 = some j then 1 else (0 : ℤ)) : ℤ) : ℝ) := fun r => by
    rw [fiveAngle_eq_oppositeIndex _ _ _ hpq.ne]
    rcases oppositeIndex r p q with _ | j
    · simp
    · simp only [Option.elim_some, eq_sum_oppositeIndex hw, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
  have h2 : ∀ r : Fin 5, ∑ s : TetEdge, G (s.1.image r.succAbove) =
      ∑ x : Fin 5 × Fin 5 with x.1 < x.2, G {x.1, x.2} *
        (((oppositeIndex r x.1 x.2).elim 0 fun _ => 1 : ℤ) : ℝ) := fun r => by
    have h := sum_image_mul G r fun _ => 1
    simp only [mul_one] at h
    refine h.trans (Finset.sum_congr rfl fun x hx => ?_)
    rw [fiveAngle_eq_oppositeIndex _ _ _ (Finset.mem_filter.1 hx).2.ne]
    rcases oppositeIndex r x.1 x.2 with _ | k <;> simp
  have h3 : G {p, q} = ∑ x : Fin 5 × Fin 5 with x.1 < x.2, G {x.1, x.2} *
      ((if x.1 = p ∧ x.2 = q then 1 else 0 : ℤ) : ℝ) := by
    rw [Finset.sum_eq_single (p, q)]
    · simp
    · intro x _ hx
      simp [← Prod.ext_iff (y := (p, q)), hx]
    · simp [hpq]
  rw [h3]
  simp only [h1, h2]
  have hswap : ∀ (ι : Type) [Fintype ι] (f : ι → Fin 5 × Fin 5 → ℤ),
      ∑ r, ∑ x : Fin 5 × Fin 5 with x.1 < x.2, G {x.1, x.2} * (f r x : ℝ) =
        ∑ x : Fin 5 × Fin 5 with x.1 < x.2, G {x.1, x.2} * ((∑ r, f r x : ℤ) : ℝ) := fun ι _ f => by
    rw [Finset.sum_comm]
    simp only [Int.cast_sum, Finset.mul_sum]
  simp only [hswap]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [key p q x.1 x.2 hpq (Finset.mem_filter.1 hx).2, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_sub]
  push_cast
  ring

end

/-- The angle at an edge is linear in the angles of the tetrahedron. -/
theorem fiveAngle_add_mul (r i j : Fin 5) (v w : Fin 3 → ℝ) (c : ℝ) :
    fiveAngle r i j (fun k => v k + c * w k) = fiveAngle r i j v + c * fiveAngle r i j w := by
  simp only [fiveAngle, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by split <;> simp

theorem fiveAngle_mul (r i j : Fin 5) (c : ℝ) (w : Fin 3 → ℝ) :
    fiveAngle r i j (fun k => c * w k) = c * fiveAngle r i j w := by
  simpa [fiveAngle] using fiveAngle_add_mul r i j 0 w c

/-- The cyclic differences sum to zero. -/
theorem sum_cyclicDiff (X : OrderedTriangulation) (t : X.Tet) (v : Fin 3 → ℝ) :
    ∑ j, X.cyclicDiff t v j = 0 := by
  simp only [cyclicDiff, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have h := Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) v
  have h' := Equiv.sum_comp (Equiv.subRight (1 : Fin 3)) v
  simp only [Equiv.coe_addRight, Equiv.subRight_apply] at h h'
  rw [h, h', sub_self, mul_zero]

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}

namespace ThreeTwoData

variable (D : ThreeTwoData X Y B)

/-- An edge of a tetrahedron outside the bipyramid is kept. -/
theorem edgeThree_inr (o : D.Rest) (s : TetEdge) :
    D.edgeThree (Y.edge (D.v (.inr o)) s) = X.edge (D.u (.inr o)) s :=
  D.edgeThree_edge (x := (D.u (.inr o), s)) (y := (D.v (.inr o), s)) (by simp)

/-- A function of the edges before the move as one of the edges of the five points. -/
theorem exists_eq_image (g : X.Edge → ℝ) : ∃ G : Finset (Fin 5) → ℝ, G {D.p, D.q} = g D.pivot ∧
    (∀ r s, g (X.edge (D.u (.inl r)) s) = G (s.1.image r.1.succAbove)) ∧
    ∀ r s, g (D.edgeThree (Y.edge (D.v (.inl r)) s)) = G (s.1.image r.1.succAbove) := by
  classical
  let G : Finset (Fin 5) → ℝ := fun P =>
    if h : ∃ x, D.labelThree x = .inl P then g (X.edge h.choose.1 h.choose.2) else 0
  have hG : ∀ {x P}, D.labelThree x = .inl P → G P = g (X.edge x.1 x.2) := fun {x P} h => by
    have h' : ∃ x, D.labelThree x = .inl P := ⟨x, h⟩
    exact (dif_pos h').trans (congrArg g (D.edge_eq_of_labelThree (h'.choose_spec.trans h.symm)))
  refine ⟨G, hG D.exists_pivot.choose_spec, fun r s => (hG (D.labelThree_inl r s)).symm,
    fun r s => ?_⟩
  obtain ⟨x, hx⟩ := D.exists_labelThree (D.v (.inl r), s)
  rw [D.edgeThree_edge hx]
  exact (hG (hx.trans (D.labelTwo_inl r s))).symm

/-- A sum over the five points. -/
theorem sum_eq_three_add_two (f : Fin 5 → ℝ) :
    ∑ r, f r = ∑ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, f r.1 +
      ∑ r : {r : Fin 5 // r = D.p ∨ r = D.q}, f r.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun r => r ≠ D.p ∧ r ≠ D.q) f]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun r => by tauto) _ _ fun r => rfl

/-- A function of the edges changes the angles on both sides of the move by the same sums. -/
theorem sum_fiveAngle_cyclicDiff {σ : ℤˣ} (hX : ∀ r, X.sign (D.u (.inl r)) = -σ * (-1) ^ (r.1 : ℕ))
    (hY : ∀ r, Y.sign (D.v (.inl r)) = σ * (-1) ^ (r.1 : ℕ)) (g : X.Edge → ℝ) (i j : Fin 5) :
    ∑ r, fiveAngle r.1 i j (X.cyclicDiff (D.u (.inl r)) (X.pairSum g (D.u (.inl r)))) =
      ∑ r, fiveAngle r.1 i j (Y.cyclicDiff (D.v (.inl r))
        (Y.pairSum (fun d => g (D.edgeThree d)) (D.v (.inl r)))) := by
  obtain ⟨G, -, h3, h2⟩ := D.exists_eq_image g
  let w : Fin 5 → Fin 3 → ℝ := fun r j =>
    ∑ s : TetEdge, if s.parameterIndex = j then G (s.1.image r.succAbove) else 0
  have h := sum_sign_mul_fiveAngle_eq_zero (w := w) (fun _ _ => rfl) i j
  rw [D.sum_eq_three_add_two] at h
  have e3 : ∀ r, X.pairSum g (D.u (.inl r)) = w r.1 := fun r => funext fun j => by
    simp only [pairSum, h3, w]
  have e2 : ∀ r, Y.pairSum (fun d => g (D.edgeThree d)) (D.v (.inl r)) = w r.1 := fun r =>
    funext fun j => by simp only [pairSum, h2, w]
  have hc : ∀ (Z : OrderedTriangulation) t v,
      Z.cyclicDiff t v = fun j => ((Z.sign t : ℤ) : ℝ) * (v (j + 1) - v (j - 1)) :=
    fun _ _ _ => rfl
  simp only [e3, e2, hc, hX, hY, fiveAngle_mul]
  push_cast
  simp only [neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum]
  linear_combination (-((σ : ℤ) : ℝ)) * h

/-- The changes of the level before and after the move. -/
theorem levelChange_eq {α : X.Shape} {β : Y.Shape}
    (hrest : ∀ o, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o)))
    (h2π : ∑ r, fiveAngle r.1 D.p D.q (α.angle (D.u (.inl r))) = 2 * π)
    (hedge : ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} →
      ∑ r, fiveAngle r.1 i j (α.angle (D.u (.inl r))) =
        ∑ r, fiveAngle r.1 i j (β.angle (D.v (.inl r)))) (g : X.Edge → ℝ) :
    ∑ x : X.Tet × TetEdge,
        g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / π) =
      ∑ y : Y.Tet × TetEdge,
        g (D.edgeThree (Y.edge y.1 y.2)) * (1 / 3 - β.angle y.1 y.2.parameterIndex / π) +
      1 / 6 * ∑ r, fiveAngle r.1 D.p D.q (X.cyclicDiff (D.u (.inl r))
        (X.cyclicDiff (D.u (.inl r)) (X.pairSum g (D.u (.inl r))))) := by
  obtain ⟨G, hG, h3, h2⟩ := D.exists_eq_image g
  let w : Fin 5 → Fin 3 → ℝ := fun r j =>
    ∑ s : TetEdge, if s.parameterIndex = j then G (s.1.image r.succAbove) else 0
  -- the term of the level
  have hc : ∀ r, X.cyclicDiff (D.u (.inl r)) (X.cyclicDiff (D.u (.inl r))
      (X.pairSum g (D.u (.inl r)))) = fun j => w r.1 (j + 1) + w r.1 (j - 1) - 2 * w r.1 j := by
    intro r
    have e3 : X.pairSum g (D.u (.inl r)) = w r.1 := funext fun j => by simp only [pairSum, h3, w]
    have hs : ((X.sign (D.u (.inl r)) : ℤ) : ℝ) * ((X.sign (D.u (.inl r)) : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have key : ∀ j : Fin 3,
        j + 1 + 1 = j - 1 ∧ j + 1 - 1 = j ∧ j - 1 + 1 = j ∧ j - 1 - 1 = j + 1 := by
      decide
    funext j
    obtain ⟨k1, k2, k3, k4⟩ := key j
    simp only [cyclicDiff, e3, k1, k2, k3, k4]
    linear_combination (w r.1 (j + 1) + w r.1 (j - 1) - 2 * w r.1 j) * hs
  have hterm := sum_fiveAngle_add_sub (w := w) (fun _ _ => rfl) D.pq_lt
  simp only [hc, hterm]
  -- the angles
  have hangle : ∑ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, ∑ s : TetEdge,
        G (s.1.image r.1.succAbove) * α.angle (D.u (.inl r)) s.parameterIndex =
      ∑ r : {r : Fin 5 // r = D.p ∨ r = D.q}, ∑ s : TetEdge,
        G (s.1.image r.1.succAbove) * β.angle (D.v (.inl r)) s.parameterIndex +
      2 * π * G {D.p, D.q} := by
    simp only [sum_image_mul]
    rw [Finset.sum_comm, Finset.sum_comm (t := Finset.univ.filter _), ← sub_eq_iff_eq_add',
      ← Finset.sum_sub_distrib, Finset.sum_eq_single (D.p, D.q)]
    · have h0 : ∀ r : {r : Fin 5 // r = D.p ∨ r = D.q},
          fiveAngle r.1 D.p D.q (β.angle (D.v (.inl r))) = 0 := by
        rintro ⟨r, rfl | rfl⟩
        · exact fiveAngle_omitted _ _ _
        · rw [fiveAngle_comm]
          exact fiveAngle_omitted _ _ _
      simp only [h0, mul_zero, Finset.sum_const_zero, sub_zero, ← Finset.mul_sum, h2π]
      ring
    · intro x hx hne
      have key : ∀ i j p q : Fin 5, i < j → p < q → ({i, j} : Finset (Fin 5)) = {p, q} →
          (i, j) = (p, q) := by
        decide +kernel
      rw [← Finset.mul_sum, ← Finset.mul_sum, hedge _ _ (Finset.mem_filter.1 hx).2.ne fun h =>
        hne (key _ _ _ _ (Finset.mem_filter.1 hx).2 D.pq_lt h), sub_self]
    · simp [D.pq_lt]
  rw [Fintype.sum_prod_type, ← D.u.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← D.v.sum_comp, Fintype.sum_sum_type]
  simp only [h3, h2, D.edgeThree_inr, hrest, mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc,
    mul_one, ← Finset.sum_div, hangle]
  field_simp
  ring

/-- The edge around which the move is made lies in three tetrahedra, once in each. -/
theorem card_pivot [DecidableEq X.Edge] :
    (Finset.univ.filter fun x : X.Tet × TetEdge => X.edge x.1 x.2 = D.pivot).card = 3 := by
  have key : ∀ p q : Fin 5, p < q → ∑ r : {r : Fin 5 // r ≠ p ∧ r ≠ q}, ∑ s : TetEdge,
      (if s.1.image r.1.succAbove = {p, q} then 1 else 0) = 3 := by
    decide +kernel
  classical
  simp only [Finset.card_filter, D.edge_eq_pivot_iff]
  rw [Fintype.sum_prod_type, ← D.u.sum_comp, Fintype.sum_sum_type, ← key _ _ D.pq_lt]
  simp

/-- Edges in the boundary correspond to edges in the boundary. -/
theorem isInternalEdge_of_edgeThree {d : Y.Edge} (h : X.IsInternalEdge (D.edgeThree d)) :
    Y.IsInternalEdge d := by
  have key : ∀ (k : Fin 4) (s : TetEdge), k ∉ s.1 →
      ∃ i j, s.1 = {k.succAbove i, k.succAbove j} := by
    decide +kernel
  intro t k s hk hs hd
  obtain ⟨i, j, hij⟩ := key k s hs
  rcases D.corr_or_two (t, k) with ⟨x, hx⟩ | ⟨c, c', k', l, hc, hl, he⟩
  · have hp : X.partner x = x := by
      by_contra hp
      exact ((D.corr_partner _ _ hx).2 hp).1 hk
    refine h x.1 x.2 (sidePair x.2 (ne_of_eq_pair hij)) hp ?_ ?_
    · simp [sidePair, (Fin.succAbove_ne _ _).symm]
    · rw [← hd]
      exact (D.edgeThree_edge (y := (t, s)) (D.labelThree_eq_labelTwo hx rfl hij)).symm
  · have hg := D.glue_two c c' k' l hc hl
    rw [← he, hk, he] at hg
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at hg
    exact Fin.succAbove_ne _ _ (hc.trans (congrArg Subtype.val hg.1).symm)

end ThreeTwoData

/-- A 3-2 move along `e` goes on to be one when the angles and levels before it change by a
function `g` of the edges and those after it by the restriction of `g` to the other edges. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMoveAlong.exists_gauge {α : X.Shape} {e : X.Edge}
    {β : Y.Shape} {ℓ ℓ' : ℝ} (h : α.IsThreeTwoMoveAlong e β ℓ ℓ' B) :
    ∃ f : Y.Edge → X.Edge, range f = {e}ᶜ ∧
      (∀ d, X.IsInternalEdge (f d) → Y.IsInternalEdge d) ∧
      ∀ (g : X.Edge → ℝ) (α' : X.Shape),
        (∀ t j, α'.angle t j = α.angle t j + π * X.cyclicDiff t (X.pairSum g t) j) →
        ∃ β' : Y.Shape, (∀ t j, β'.angle t j = β.angle t j +
            π * Y.cyclicDiff t (Y.pairSum (fun d => g (f d)) t) j) ∧
          α'.IsThreeTwoMoveAlong e β'
            (ℓ + ∑ x : X.Tet × TetEdge,
              g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / π))
            (ℓ' + ∑ y : Y.Tet × TetEdge,
              g (f (Y.edge y.1 y.2)) * (1 / 3 - β.angle y.1 y.2.parameterIndex / π)) B := by
  obtain ⟨D, σ, rfl, hX, hY, hrest, h2π, hedge, rfl⟩ := h
  refine ⟨D.edgeThree, D.range_edgeThree, fun d => D.isInternalEdge_of_edgeThree,
    fun g α' hα' => ?_⟩
  have hα'' : ∀ t, α'.angle t = fun j => α.angle t j + π * X.cyclicDiff t (X.pairSum g t) j :=
    fun t => funext (hα' t)
  have hsum := D.sum_fiveAngle_cyclicDiff hX hY g
  have hlevel := D.levelChange_eq hrest h2π hedge g
  let v : Y.Tet → Fin 3 → ℝ := fun t k =>
    β.angle t k + π * Y.cyclicDiff t (Y.pairSum (fun d => g (D.edgeThree d)) t) k
  have hv : ∀ o, v (D.v (.inr o)) = α'.angle (D.u (.inr o)) := fun o => funext fun k => by
    have hp : Y.pairSum (fun d => g (D.edgeThree d)) (D.v (.inr o)) = X.pairSum g (D.u (.inr o)) :=
      funext fun j => by simp only [pairSum, D.edgeThree_inr]
    simp only [v, hα', hrest, cyclicDiff, hp, D.sign_rest]
  have hnine : ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} →
      ∑ r, fiveAngle r.1 i j (α'.angle (D.u (.inl r))) =
        ∑ r, fiveAngle r.1 i j (v (D.v (.inl r))) := fun i j hij hne => by
    simp only [hα'', v, fiveAngle_add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hedge i j hij hne, hsum]
  have hpos : ∀ t k, 0 < v t k := fun t k => by
    obtain ⟨c | o, rfl⟩ := D.v.surjective t
    · obtain ⟨i, j, hij, hne, hc⟩ := D.exists_sum_fiveAngle_eq c k
      have key : ∀ p q i j : Fin 5, p < q → i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {p, q} →
          ∃ r, (r ≠ p ∧ r ≠ q) ∧ [r, i, j].Nodup := by
        decide +kernel
      obtain ⟨r, hr, hrij⟩ := key _ _ i j D.pq_lt hij hne
      rw [← hc fun a => v (D.v (.inl a)), ← hnine i j hij hne]
      refine Finset.sum_pos' (fun r _ => Finset.sum_nonneg fun s _ => ?_)
        ⟨⟨r, hr⟩, Finset.mem_univ _, fiveAngle_pos hrij (α'.angle_pos _)⟩
      split
      exacts [(α'.angle_pos _ _).le, le_rfl]
    · rw [hv]
      exact α'.angle_pos _ _
  refine ⟨⟨v, hpos, fun t => ?_⟩, fun t j => rfl, D, σ, rfl, hX, hY, hv, ?_, hnine, ?_⟩
  · simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cyclicDiff, β.sum_angle, mul_zero,
      add_zero]
  · have h0 : ∀ (r : {r : Fin 5 // r = D.p ∨ r = D.q}) w, fiveAngle r.1 D.p D.q w = 0 := by
      rintro ⟨r, rfl | rfl⟩ w
      · exact fiveAngle_omitted _ _ _
      · rw [fiveAngle_comm]
        exact fiveAngle_omitted _ _ _
    simp only [hα'', fiveAngle_add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h2π, hsum, h0,
      Finset.sum_const_zero, mul_zero, add_zero]
  · have hc : ∀ t, X.cyclicDiff t (α'.angle t) = fun j => X.cyclicDiff t (α.angle t) j +
        π * X.cyclicDiff t (X.cyclicDiff t (X.pairSum g t)) j := fun t => funext fun j => by
      rw [hα'']
      simp only [cyclicDiff]
      ring
    simp only [hc, fiveAngle_add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hlevel]
    field_simp
    ring

/-- **3-2 moves respect gauge equivalence**: if the first of two based gauge equivalent leveled
shapes admits a 3-2 move then the second admits one with a based gauge equivalent result. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMove.exists_of_isBasedGaugeEquivalent
    {α α' : X.Shape} {β : Y.Shape} {ℓ ℓ' ℓ₁ : ℝ} (h : α.IsThreeTwoMove β ℓ ℓ' B)
    (hα : α.IsBasedGaugeEquivalent α' ℓ ℓ₁) : ∃ (β' : Y.Shape) (ℓ₁' : ℝ),
      α'.IsThreeTwoMove β' ℓ₁ ℓ₁' B ∧ β.IsBasedGaugeEquivalent β' ℓ' ℓ₁' := by
  obtain ⟨e, h⟩ := isThreeTwoMove_iff_exists_along.1 h
  obtain ⟨g, hg, hang, rfl⟩ := hα
  obtain ⟨f, -, hf, h⟩ := h.exists_gauge
  obtain ⟨β', hβ, h⟩ := h g α' hang
  exact ⟨β', _, isThreeTwoMove_iff_exists_along.2 ⟨e, h⟩, fun d => g (f d),
    fun d hd => hg _ fun h' => hd (hf d h'), hβ, rfl⟩

/-- **The sign of the change of the level**: the term by which a 3-2 move changes the level must be
subtracted from it.  Some gauge equivalent leveled shape before the move, of another level, has the
same result; were the term added, the two results would differ in their levels. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMove.exists_isBasedGaugeEquivalent_ne {α : X.Shape}
    {β : Y.Shape} {ℓ ℓ' : ℝ} (h : α.IsThreeTwoMove β ℓ ℓ' B) : ∃ (α' : X.Shape) (ℓ₁ : ℝ),
      α.IsBasedGaugeEquivalent α' ℓ ℓ₁ ∧ α'.IsThreeTwoMove β ℓ₁ ℓ' B ∧
        ℓ₁ + (ℓ₁ - ℓ') ≠ ℓ + (ℓ - ℓ') := by
  classical
  obtain ⟨e, h⟩ := isThreeTwoMove_iff_exists_along.1 h
  obtain ⟨he, h2π, -⟩ := h.exists_edge
  have hcard : (Finset.univ.filter fun x : X.Tet × TetEdge => X.edge x.1 x.2 = e).card = 3 := by
    obtain ⟨D, -, rfl, -⟩ := h
    exact D.card_pivot
  obtain ⟨f, hf, -, h⟩ := h.exists_gauge
  -- a small function supported at the removed edge
  let δ : X.Edge → ℝ := fun d => if d = e then 1 else 0
  have hlin : ∀ (c : ℝ) t j, π * X.cyclicDiff t (X.pairSum (fun d => c * δ d) t) j =
      c * (π * X.cyclicDiff t (X.pairSum δ t) j) := fun c t j => by
    have hp : ∀ i, X.pairSum (fun d => c * δ d) t i = c * X.pairSum δ t i := fun i => by
      simp only [pairSum, Finset.mul_sum, mul_ite, mul_zero]
    simp only [cyclicDiff, hp]
    ring
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, (∀ t j, 0 < α.angle t j +
      π * X.cyclicDiff t (X.pairSum (fun d => c * δ d) t) j) ∧ 0 < c := by
    have h0 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ t j, 0 < α.angle t j +
        c * (π * X.cyclicDiff t (X.pairSum δ t) j) := by
      simp only [Filter.eventually_all]
      intro t j
      have h1 : Continuous fun c : ℝ =>
          α.angle t j + c * (π * X.cyclicDiff t (X.pairSum δ t) j) := by fun_prop
      exact Filter.Tendsto.eventually_const_lt (α.angle_pos t j)
        ((h1.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    simp only [hlin]
    exact (h0.and self_mem_nhdsWithin).exists
  let α' : X.Shape := ⟨fun t j => α.angle t j +
      π * X.cyclicDiff t (X.pairSum (fun d => c * δ d) t) j, hc, fun t => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cyclicDiff, α.sum_angle, mul_zero, add_zero]⟩
  obtain ⟨β', hβ, h⟩ := h (fun d => c * δ d) α' fun _ _ => rfl
  have hδ : ∀ d, c * δ (f d) = 0 := fun d => by
    have hd : f d ≠ e := mem_compl_singleton_iff.1 (hf ▸ mem_range_self d)
    simp only [δ, if_neg hd, mul_zero]
  obtain rfl : β' = β := by
    have hβ' : β'.angle = β.angle := funext fun t => funext fun j => by
      simp [hβ, hδ, cyclicDiff, pairSum]
    cases β'
    cases β
    congr
  simp only [hδ, zero_mul, Finset.sum_const_zero, add_zero] at h
  refine ⟨α', _, ⟨fun d => c * δ d, fun d hd => ?_, fun _ _ => rfl, rfl⟩,
    isThreeTwoMove_iff_exists_along.2 ⟨e, h⟩, ?_⟩
  · have hd : d ≠ e := by
      rintro rfl
      exact hd he
    simp only [δ, if_neg hd, mul_zero]
  · have hsum : ∑ x : X.Tet × TetEdge, c * δ (X.edge x.1 x.2) *
        (1 / 3 - α.angle x.1 x.2.parameterIndex / π) = -c := by
      have h1 : ∑ x : X.Tet × TetEdge, c * δ (X.edge x.1 x.2) *
          (1 / 3 - α.angle x.1 x.2.parameterIndex / π) =
          c * (((Finset.univ.filter fun x : X.Tet × TetEdge => X.edge x.1 x.2 = e).card : ℝ) / 3 -
            α.weight e / π) := by
        rw [Finset.card_filter, Shape.weight, Nat.cast_sum, Finset.sum_div, Finset.sum_div,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : X.edge x.1 x.2 = e <;> simp [δ, hx]
      rw [h1, hcard, h2π]
      field_simp
      norm_num
    rw [hsum]
    intro h0
    linarith

end QuantumTeichmuller

end
