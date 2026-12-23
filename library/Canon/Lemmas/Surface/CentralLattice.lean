/-
The weights of a side pattern without boundary whose edge form against the balanced weights is
divisible by a given number.
-/
import Canon.Lemmas.Surface.EdgeForm
import Canon.Lemmas.Surface.IdealRealization.CuspChart
import Canon.Surface.IdealTriangulation.Balanced
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The radical of the edge form on the balanced weights

Let finitely many triangles have their sides labelled by edges through `side : F → Fin 3 → E`,
every label being carried by exactly two sides (a pattern without boundary sides).  A weight `k`
on the edges has *corner numbers* `x` when `k (side f j) = x f j + x f (j + 1)`: the weight of
a side is the sum of the numbers at its two ends.  The corners of the triangles are grouped into
vertices, the classes of `Surface.CornerGlued side`.

The monomial of exponent `k` in the quantum torus of the edge form at a root of unity commutes
with the monomials of all balanced exponents exactly when the edge form of `k` against every
balanced weight is a multiple of a number `n`.  This file describes these weights by their
corner numbers.  With `m = n / gcd (n, 4)`:

* the edge form of `k` against a weight `l` is the sum over the sides `p` of `l (side p)` times
  the *jump* of `x` across `p`, the difference of the corner numbers on the two sides of the
  edge at one of its ends (`Surface.edgeForm_eq_sum_sideJump`);
* against the weight `2` on one edge this is four times a jump, so `m` divides every jump, and
  `x = m * y + r` with `r` constant on the vertices and `y` corner numbers of a weight
  (`Surface.exists_cornerNumbers_of_dvd_sideJump`);
* when `4` divides `n`, what is left is that the sum of `l (side p)` times the jump of `y` is a
  multiple of `4` for every balanced `l`; by duality over `ℤ / 2` this says that the parity of
  the jump of `y` across a side is the sum of colours of the two faces of the edge
  (`Surface.forall_four_dvd_sum_iff`), or that the parity of `y` at a corner is a colour of the
  face plus a colour of the vertex (`Surface.forall_sideJump_eq_iff`).

## Main results

* `Surface.forall_dvd_edgeForm_iff`: the description of the weights whose edge form against the
  balanced weights is divisible by `n`.
* `Surface.exists_cornerNumbers_of_forall_dvd_edgeForm`: the same for corner numbers in the
  natural numbers, as for the numbers of points of a curve in normal position on the edges.
* `Surface.exists_colours_of_forall_four_dvd_edgeForm`: the colours of the faces and of the
  vertices from divisibility by `4` against a family which generates the balanced weights up to
  weights with even values.
* `Surface.forall_dvd_edgeForm_of_closure_eq`: the divisibility from the commutation with a
  family of monomials whose exponents generate the balanced weights.
-/

namespace Surface

open IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The partner of a side -/

/-- The partner of a side has the same label. -/
theorem side_partner (hb : ∀ f k, ¬ IsBoundarySide side f k) (p : F × Fin 3) :
    side (partner side p.1 p.2).1 (partner side p.1 p.2).2 = side p.1 p.2 :=
  (partner_spec (hb p.1 p.2)).2

/-- The partner of a side is another side. -/
theorem partner_ne (hb : ∀ f k, ¬ IsBoundarySide side f k) (p : F × Fin 3) :
    partner side p.1 p.2 ≠ p :=
  (partner_spec (hb p.1 p.2)).1

/-- A side with the label of the side `p` is `p` or its partner. -/
theorem eq_or_eq_partner_of_side_eq (hs : SideLeTwo side) {p q : F × Fin 3}
    (h : side q.1 q.2 = side p.1 p.2) : q = p ∨ q = partner side p.1 p.2 := by
  by_cases hq : q = p
  · exact Or.inl hq
  · exact Or.inr (eq_partner hs (g := q.1) (j := q.2) (f := p.1) (k := p.2) hq h)

/-- The permutation of the sides of a pattern without boundary sides that exchanges the two
sides of every edge. -/
noncomputable def partnerPerm (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k) :
    Equiv.Perm (F × Fin 3) where
  toFun p := partner side p.1 p.2
  invFun p := partner side p.1 p.2
  left_inv p := partner_partner hs hb p.1 p.2
  right_inv p := partner_partner hs hb p.1 p.2

/-- The corner at the end of a side and the corner at the start of its partner are the same
vertex. -/
theorem mk_partner (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (p : F × Fin 3) :
    (Quot.mk (CornerGlued side) (partner side p.1 p.2) : Quot (CornerGlued side)) =
      Quot.mk _ (p.1, p.2 + 1) := by
  refine Quot.sound ((cornerGlued_iff hs hb _ _).2 ?_)
  rw [cornerPerm_apply]
  change partner side p.1 (p.2 + 1 + 2) = partner side p.1 p.2
  rw [add_one_add_two]

/-- The corner at the end of the partner of a side and the corner at the start of the side are
the same vertex. -/
theorem mk_partner_add_one (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (p : F × Fin 3) :
    (Quot.mk (CornerGlued side) ((partner side p.1 p.2).1, (partner side p.1 p.2).2 + 1) :
      Quot (CornerGlued side)) = Quot.mk _ p := by
  have h := mk_partner hs hb (partner side p.1 p.2)
  rw [partner_partner hs hb] at h
  exact h.symm

/-- A sum over the sides with the label of the side `p` has two terms: that of `p` and that of
its partner. -/
theorem sum_ite_side_eq [Fintype F] [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k) (p : F × Fin 3)
    (g : F × Fin 3 → M) :
    ∑ q : F × Fin 3, (if side q.1 q.2 = side p.1 p.2 then g q else 0) =
      g p + g (partner side p.1 p.2) := by
  classical
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun q : F × Fin 3 => side q.1 q.2 = side p.1 p.2) =
      {p, partner side p.1 p.2} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact eq_or_eq_partner_of_side_eq hs
    · rintro (rfl | rfl)
      · rfl
      · exact side_partner hb p
  rw [h, Finset.sum_pair (partner_ne hb p).symm]

/-- A sum over all sides is the sum, over the edges, of the sums over the sides of the edge. -/
theorem sum_eq_sum_sum_ite_side [Fintype F] [Fintype E] [DecidableEq E] {M : Type*}
    [AddCommMonoid M] (g : F × Fin 3 → M) :
    ∑ q : F × Fin 3, g q = ∑ e : E, ∑ q : F × Fin 3, if side q.1 q.2 = e then g q else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The sum of an integer function on the sides which takes the same value on the two sides of
every edge is even. -/
theorem even_sum_of_partner_eq [Fintype F] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (g : F × Fin 3 → ℤ)
    (hg : ∀ p, g (partner side p.1 p.2) = g p) : Even (∑ p, g p) := by
  have h : ((∑ p, g p : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_sum]
    refine Finset.sum_involution (fun p _ => partner side p.1 p.2) (fun p _ => ?_)
      (fun p _ _ => partner_ne hb p) (fun p _ => Finset.mem_univ _)
      (fun p _ => partner_partner hs hb p.1 p.2)
    rw [hg p]
    exact CharTwo.add_self_eq_zero _
  exact even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h)

/-! ### The edge form in corner numbers -/

/-- The jump across the side `p` of a function `x` on the corners: its value at the corner where
the side ends minus its value at the corner where the partner side starts.  These two corners
are consecutive around a vertex. -/
noncomputable def sideJump (side : F → Fin 3 → E) (x : F → Fin 3 → ℤ) (p : F × Fin 3) : ℤ :=
  x p.1 (p.2 + 1) - x (partner side p.1 p.2).1 (partner side p.1 p.2).2

/-- Corner numbers of a weight have the same jump across the two sides of an edge. -/
theorem sideJump_partner (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    {k : E → ℤ} {x : F → Fin 3 → ℤ} (hx : ∀ f j, k (side f j) = x f j + x f (j + 1))
    (p : F × Fin 3) : sideJump side x (partner side p.1 p.2) = sideJump side x p := by
  have h := hx (partner side p.1 p.2).1 (partner side p.1 p.2).2
  rw [side_partner hb p, hx p.1 p.2] at h
  unfold sideJump
  rw [partner_partner hs hb]
  linarith

/-- The jump of a function which is constant on the vertices vanishes. -/
theorem sideJump_comp_mk (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (r : Quot (CornerGlued side) → ℤ) (p : F × Fin 3) :
    sideJump side (fun f j => r (Quot.mk _ (f, j))) p = 0 := by
  unfold sideJump
  rw [sub_eq_zero]
  exact congrArg r (mk_partner hs hb p).symm

/-- The jump of `m * y + r`, with `r` constant on the vertices, is `m` times the jump of `y`. -/
theorem sideJump_mul_add_comp_mk (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (m : ℤ) (y : F → Fin 3 → ℤ) (r : Quot (CornerGlued side) → ℤ) (p : F × Fin 3) :
    sideJump side (fun f j => m * y f j + r (Quot.mk _ (f, j))) p = m * sideJump side y p := by
  have h := sideJump_comp_mk hs hb r p
  unfold sideJump at h ⊢
  linarith

variable [Fintype F]

/-- The edge form of a weight with corner numbers `x` against any weight: a sum over the sides
of the faces. -/
theorem edgeForm_eq_sum_of_cornerNumbers {k : E → ℤ} {x : F → Fin 3 → ℤ}
    (hx : ∀ f j, k (side f j) = x f j + x f (j + 1)) (l : E → ℤ) :
    edgeForm side k l = ∑ f, ∑ j : Fin 3, l (side f j) * (x f (j + 1) - x f j) := by
  rw [edgeForm_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  rw [h01, h12, h20, hx f 0, hx f 1, hx f 2, h01, h12, h20]
  ring

/-- **The edge form by jumps.**  For a pattern without boundary sides, the edge form of a weight
with corner numbers `x` against a weight `l` is the sum over the sides of the value of `l` on
the side times the jump of `x` across it. -/
theorem edgeForm_eq_sum_sideJump (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    {k : E → ℤ} {x : F → Fin 3 → ℤ} (hx : ∀ f j, k (side f j) = x f j + x f (j + 1))
    (l : E → ℤ) :
    edgeForm side k l = ∑ p : F × Fin 3, l (side p.1 p.2) * sideJump side x p := by
  have h1 : edgeForm side k l =
      ∑ p : F × Fin 3, l (side p.1 p.2) * (x p.1 (p.2 + 1) - x p.1 p.2) := by
    rw [edgeForm_eq_sum_of_cornerNumbers hx, Fintype.sum_prod_type]
  have h2 : ∑ p : F × Fin 3, l (side p.1 p.2) * (x p.1 (p.2 + 1) - x p.1 p.2) =
      ∑ p : F × Fin 3, l (side (partner side p.1 p.2).1 (partner side p.1 p.2).2) *
        (x (partner side p.1 p.2).1 ((partner side p.1 p.2).2 + 1) -
          x (partner side p.1 p.2).1 (partner side p.1 p.2).2) :=
    (Equiv.sum_comp (partnerPerm hs hb)
      (fun p : F × Fin 3 => l (side p.1 p.2) * (x p.1 (p.2 + 1) - x p.1 p.2))).symm
  have h3 : 2 * edgeForm side k l =
      2 * ∑ p : F × Fin 3, l (side p.1 p.2) * sideJump side x p := by
    calc 2 * edgeForm side k l = edgeForm side k l + edgeForm side k l := two_mul _
      _ = ∑ p : F × Fin 3, l (side p.1 p.2) * (x p.1 (p.2 + 1) - x p.1 p.2) +
          ∑ p : F × Fin 3, l (side (partner side p.1 p.2).1 (partner side p.1 p.2).2) *
            (x (partner side p.1 p.2).1 ((partner side p.1 p.2).2 + 1) -
              x (partner side p.1 p.2).1 (partner side p.1 p.2).2) := by
        rw [← h2, ← h1]
      _ = ∑ p : F × Fin 3, 2 * (l (side p.1 p.2) * sideJump side x p) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h := hx (partner side p.1 p.2).1 (partner side p.1 p.2).2
        rw [side_partner hb p, hx p.1 p.2] at h
        rw [side_partner hb p]
        unfold sideJump
        linear_combination (-l (side p.1 p.2)) * h
      _ = 2 * ∑ p : F × Fin 3, l (side p.1 p.2) * sideJump side x p := Finset.mul_sum _ _ _ |>.symm
  exact mul_left_cancel₀ two_ne_zero h3

/-- **The edge form against a weight on one edge.**  For a pattern without boundary sides, the
edge form of a weight with corner numbers `x` against the weight `c` on the edge of the side `p`
is `2 * c` times the jump of `x` across `p`. -/
theorem edgeForm_single [DecidableEq E] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {k : E → ℤ} {x : F → Fin 3 → ℤ}
    (hx : ∀ f j, k (side f j) = x f j + x f (j + 1)) (p : F × Fin 3) (c : ℤ) :
    edgeForm side k (Pi.single (side p.1 p.2) c) = 2 * c * sideJump side x p := by
  rw [edgeForm_eq_sum_sideJump hs hb hx]
  have h : ∀ q : F × Fin 3,
      (Pi.single (side p.1 p.2) c : E → ℤ) (side q.1 q.2) * sideJump side x q =
        if side q.1 q.2 = side p.1 p.2 then c * sideJump side x q else 0 := fun q => by
    rw [Pi.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun q _ => h q, sum_ite_side_eq hs hb p, sideJump_partner hs hb hx]
  ring

omit [Fintype F] in
/-- The weight `2` on one edge is balanced. -/
theorem single_two_mem_balancedExponents [DecidableEq E] (side : F → Fin 3 → E) (e : E) :
    (Pi.single e 2 : E → ℤ) ∈ balancedExponents side := by
  have h : ∀ e' : E, Even ((Pi.single e 2 : E → ℤ) e') := fun e' => by
    rw [Pi.single_apply]
    split_ifs
    · exact even_two
    · exact Even.zero
  exact fun f => ((h _).add (h _)).add (h _)

/-! ### Corner numbers with jumps divisible by `m` -/

omit [Fintype F] in
/-- If a function `y` on the corners has the same sum at the two ends of a side and at the two
ends of its partner, for every side, then these sums are the values of a weight on the edges. -/
theorem exists_weight_of_partner_eq (hs : SideLeTwo side) (y : F → Fin 3 → ℤ)
    (hy : ∀ p : F × Fin 3, y (partner side p.1 p.2).1 (partner side p.1 p.2).2 +
      y (partner side p.1 p.2).1 ((partner side p.1 p.2).2 + 1) = y p.1 p.2 + y p.1 (p.2 + 1)) :
    ∃ k₁ : E → ℤ, ∀ f j, k₁ (side f j) = y f j + y f (j + 1) := by
  classical
  refine ⟨fun e => if h : ∃ p : F × Fin 3, side p.1 p.2 = e then
    y h.choose.1 h.choose.2 + y h.choose.1 (h.choose.2 + 1) else 0, fun f j => ?_⟩
  have h : ∃ p : F × Fin 3, side p.1 p.2 = side f j := ⟨(f, j), rfl⟩
  simp only [dif_pos h]
  rcases eq_or_eq_partner_of_side_eq hs (p := (f, j)) h.choose_spec with h1 | h1
  · rw [h1]
  · rw [h1]
    exact hy (f, j)

omit [Fintype F] in
/-- **Corner numbers with jumps divisible by `m`.**  Let `x` be corner numbers of a weight on a
pattern without boundary sides, and `m` a positive number which divides the jump of `x` across
every side.  Then `x = m * y + r`, where `r`, with values in `[0, m)`, is constant on every
vertex, and `y` are again corner numbers of a weight. -/
theorem exists_cornerNumbers_of_dvd_sideJump (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {m : ℕ} (hm : 0 < m) {k : E → ℤ}
    {x : F → Fin 3 → ℤ} (hx : ∀ f j, k (side f j) = x f j + x f (j + 1))
    (h : ∀ p, (m : ℤ) ∣ sideJump side x p) :
    ∃ (r : Quot (CornerGlued side) → ℤ) (y : F → Fin 3 → ℤ) (k₁ : E → ℤ),
      (∀ v, 0 ≤ r v ∧ r v < m) ∧ (∀ f j, x f j = m * y f j + r (Quot.mk _ (f, j))) ∧
        ∀ f j, k₁ (side f j) = y f j + y f (j + 1) := by
  have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hm.ne'
  have hmpos : (0 : ℤ) < m := Int.natCast_pos.2 hm
  have hinv : ∀ p q : F × Fin 3, CornerGlued side p q → x p.1 p.2 % m = x q.1 q.2 % m := by
    intro p q hpq
    have h1 := (cornerGlued_iff hs hb p q).1 hpq
    rw [cornerPerm_apply] at h1
    have h2 := h (q.1, q.2 + 2)
    unfold sideJump at h2
    simp only at h2
    rw [add_two_add_one, h1] at h2
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h2)).symm
  set r : Quot (CornerGlued side) → ℤ := Quot.lift (fun p => x p.1 p.2 % m) hinv with hr
  have hxy : ∀ f j, x f j = m * (x f j / m) + r (Quot.mk _ (f, j)) := fun f j =>
    (Int.mul_ediv_add_emod (x f j) m).symm
  obtain ⟨k₁, hk₁⟩ := exists_weight_of_partner_eq hs (fun f j => x f j / m) fun p => by
    have e1 := hx (partner side p.1 p.2).1 (partner side p.1 p.2).2
    rw [side_partner hb p, hx p.1 p.2, hxy p.1 p.2, hxy p.1 (p.2 + 1),
      hxy (partner side p.1 p.2).1 (partner side p.1 p.2).2,
      hxy (partner side p.1 p.2).1 ((partner side p.1 p.2).2 + 1), mk_partner hs hb p,
      mk_partner_add_one hs hb p] at e1
    have e2 : (m : ℤ) * (x (partner side p.1 p.2).1 (partner side p.1 p.2).2 / m +
        x (partner side p.1 p.2).1 ((partner side p.1 p.2).2 + 1) / m) =
        m * (x p.1 p.2 / m + x p.1 (p.2 + 1) / m) := by
      linarith
    exact mul_left_cancel₀ hm0 e2
  refine ⟨r, fun f j => x f j / m, k₁, ?_, hxy, hk₁⟩
  rintro ⟨p⟩
  exact ⟨Int.emod_nonneg _ hm0, Int.emod_lt_of_pos _ hmpos⟩

/-! ### Pairings divisible by four -/

/-- **Pairings divisible by four.**  Let `J` be an integer function on the sides of a pattern
without boundary sides which takes the same value on the two sides of every edge.  The sum of
`l (side p) * J p` over the sides is even for every weight `l`; it is divisible by `4` for every
balanced weight `l` exactly when the parity of `J` is a coboundary: there are colours
`c f` in `ℤ / 2` on the faces such that `J` at a side is, modulo `2`, the sum of the colours of
the two faces of its edge. -/
theorem forall_four_dvd_sum_iff [Finite E] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (J : F × Fin 3 → ℤ)
    (hJ : ∀ p, J (partner side p.1 p.2) = J p) :
    (∀ l ∈ balancedExponents side, (4 : ℤ) ∣ ∑ p : F × Fin 3, l (side p.1 p.2) * J p) ↔
      ∃ c : F → ZMod 2, ∀ p : F × Fin 3,
        (J p : ZMod 2) = c p.1 + c (partner side p.1 p.2).1 := by
  classical
  have := Fintype.ofFinite E
  -- half of the sum of `J` over the sides of an edge
  set D : E → ℤ := fun e => (∑ q : F × Fin 3, if side q.1 q.2 = e then J q else 0) / 2
    with hDdef
  have hDside : ∀ p : F × Fin 3, D (side p.1 p.2) = J p := fun p => by
    simp only [hDdef]
    rw [sum_ite_side_eq hs hb p J, hJ]
    omega
  have hD : ∀ e, ∑ q : F × Fin 3, (if side q.1 q.2 = e then J q else 0) = 2 * D e := fun e => by
    by_cases he : ∃ p : F × Fin 3, side p.1 p.2 = e
    · obtain ⟨p, rfl⟩ := he
      rw [hDside p, sum_ite_side_eq hs hb p J, hJ]
      ring
    · have h0 : ∑ q : F × Fin 3, (if side q.1 q.2 = e then J q else 0) = 0 :=
        Finset.sum_eq_zero fun q _ => if_neg fun h => he ⟨q, h⟩
      simp only [hDdef]
      rw [h0]
      simp
  have hS : ∀ l : E → ℤ,
      ∑ p : F × Fin 3, l (side p.1 p.2) * J p = 2 * ∑ e, l e * D e := fun l => by
    rw [sum_eq_sum_sum_ite_side (side := side) fun p => l (side p.1 p.2) * J p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : ∀ q : F × Fin 3, (if side q.1 q.2 = e then l (side q.1 q.2) * J q else 0) =
        l e * if side q.1 q.2 = e then J q else 0 := fun q => by
      split_ifs with h
      · rw [h]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.mul_sum, hD e]
    ring
  have key : ∀ l : E → ℤ, (4 : ℤ) ∣ ∑ p : F × Fin 3, l (side p.1 p.2) * J p ↔
      ∑ e, (l e : ZMod 2) * (D e : ZMod 2) = 0 := fun l => by
    rw [hS l]
    have h1 : ((∑ e, l e * D e : ℤ) : ZMod 2) = ∑ e, (l e : ZMod 2) * (D e : ZMod 2) := by
      push_cast
      rfl
    rw [← h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor <;> intro h <;> omega
  have hbal : ∀ l : E → ℤ, l ∈ balancedExponents side ↔
      ∀ f, ∑ j : Fin 3, (l (side f j) : ZMod 2) = 0 := fun l => by
    refine forall_congr' fun f => ?_
    rw [Fin.sum_univ_three, ← Int.cast_add, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd,
      even_iff_two_dvd]
    rfl
  -- the parity of `D` is the coboundary of `c`
  have hc : ∀ c : F → ZMod 2,
      (∀ p : F × Fin 3, (J p : ZMod 2) = c p.1 + c (partner side p.1 p.2).1) ↔
        ∀ e, (D e : ZMod 2) = ∑ q : F × Fin 3, if side q.1 q.2 = e then c q.1 else 0 := fun c => by
    constructor
    · intro h e
      by_cases he : ∃ p : F × Fin 3, side p.1 p.2 = e
      · obtain ⟨p, rfl⟩ := he
        rw [hDside p, sum_ite_side_eq hs hb p (fun q => c q.1), h p]
      · have h0 : D e = 0 := by
          have h1 := hD e
          rw [Finset.sum_eq_zero fun q _ => if_neg fun h => he ⟨q, h⟩] at h1
          omega
        rw [h0, Int.cast_zero, Finset.sum_eq_zero fun q _ => if_neg fun h => he ⟨q, h⟩]
    · intro h p
      rw [← hDside p, h, sum_ite_side_eq hs hb p (fun q => c q.1)]
  constructor
  · intro h
    let bd : (E → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2) :=
      LinearMap.pi fun f => ∑ j : Fin 3, LinearMap.proj (side f j)
    have hbd : ∀ (w : E → ZMod 2) (f : F), bd w f = ∑ j : Fin 3, w (side f j) := fun w f => by
      simp [bd, LinearMap.sum_apply]
    let φ : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ e, (D e : ZMod 2) • LinearMap.proj e
    have hφ : ∀ w : E → ZMod 2, φ w = ∑ e, w e * (D e : ZMod 2) := fun w => by
      simp [φ, LinearMap.sum_apply, mul_comm]
    have hker : φ ∈ (LinearMap.ker bd).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      rw [LinearMap.mem_ker] at hw
      have hl : ∀ e, (((w e).val : ℤ) : ZMod 2) = w e := fun e => by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hmem : (fun e => ((w e).val : ℤ)) ∈ balancedExponents side := by
        rw [hbal]
        intro f
        simp only [hl]
        rw [← hbd, hw]
        rfl
      have h2 := (key _).1 (h _ hmem)
      simp only [hl] at h2
      rw [hφ, h2]
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
    obtain ⟨ψ, hψ⟩ := hker
    refine ⟨fun f => ψ fun j => if f = j then 1 else 0,
      (hc fun f => ψ fun j => if f = j then 1 else 0).2 fun e => ?_⟩
    have h3 : φ (Pi.single e 1) = (D e : ZMod 2) := by
      rw [hφ]
      simp [Pi.single_apply]
    rw [← h3, ← hψ, LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ ψ,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hbd, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  · rintro ⟨c, hcc⟩ l hl
    rw [key]
    have h1 := (hc c).1 hcc
    simp only [h1, Finset.mul_sum]
    have h2 : ∑ q : F × Fin 3, (l (side q.1 q.2) : ZMod 2) * c q.1 =
        ∑ e, ∑ q : F × Fin 3, (l e : ZMod 2) * if side q.1 q.2 = e then c q.1 else 0 := by
      rw [sum_eq_sum_sum_ite_side (side := side)]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => ?_
      split_ifs with h
      · rw [h]
      · rw [mul_zero]
    rw [← h2, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun f _ => ?_
    change ∑ j : Fin 3, (l (side f j) : ZMod 2) * c f = 0
    rw [← Finset.sum_mul, (hbal l).1 hl f, zero_mul]

/-! ### Face colours and vertex colours -/

omit [Fintype F] in
/-- For colours `c f` in `ℤ / 2` on the faces of a pattern without boundary sides and a function
`y` on the corners: the jump of `y` across every side is, modulo `2`, the sum of the colours of
the two faces of its edge exactly when the parity of `y` at every corner is the colour of the
face plus a colour of the vertex. -/
theorem forall_sideJump_eq_iff (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (y : F → Fin 3 → ℤ) (c : F → ZMod 2) :
    (∀ p : F × Fin 3, (sideJump side y p : ZMod 2) = c p.1 + c (partner side p.1 p.2).1) ↔
      ∃ t : Quot (CornerGlued side) → ZMod 2,
        ∀ f j, (y f j : ZMod 2) = c f + t (Quot.mk _ (f, j)) := by
  constructor
  · intro h
    have hinv : ∀ p q : F × Fin 3, CornerGlued side p q →
        (y p.1 p.2 : ZMod 2) + c p.1 = (y q.1 q.2 : ZMod 2) + c q.1 := by
      intro p q hpq
      have h1 := (cornerGlued_iff hs hb p q).1 hpq
      rw [cornerPerm_apply] at h1
      have h2 := h (q.1, q.2 + 2)
      unfold sideJump at h2
      simp only at h2
      rw [add_two_add_one, h1, Int.cast_sub] at h2
      linear_combination -h2 - CharTwo.add_self_eq_zero (c q.1)
    refine ⟨Quot.lift (fun p => (y p.1 p.2 : ZMod 2) + c p.1) hinv, fun f j => ?_⟩
    change (y f j : ZMod 2) = c f + ((y f j : ZMod 2) + c f)
    linear_combination -CharTwo.add_self_eq_zero (c f)
  · rintro ⟨t, ht⟩ p
    have h1 : t (Quot.mk _ ((partner side p.1 p.2).1, (partner side p.1 p.2).2)) =
        t (Quot.mk _ (p.1, p.2 + 1)) := congrArg t (mk_partner hs hb p)
    unfold sideJump
    rw [Int.cast_sub, ht, ht, h1]
    linear_combination -CharTwo.add_self_eq_zero (c (partner side p.1 p.2).1)

/-! ### The weights that pair with the balanced weights in multiples of `n` -/

/-- **The weights that pair with the balanced weights in multiples of `n`.**  Let `k` be a
weight with corner numbers `x` on a pattern without boundary sides, `n` a positive number and
`m = n / gcd (n, 4)`.  The edge form of `k` against every balanced weight is a multiple of `n`
exactly when `x = m * y + r`, where `r`, with values in `[0, m)`, is constant on every vertex
and `y` are the corner numbers of a weight `k₁`, and moreover, when `4` divides `n`, the parity
of `y` at every corner is a colour of the face plus a colour of the vertex. -/
theorem forall_dvd_edgeForm_iff [Finite E] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {n : ℕ} (hn : 0 < n) {k : E → ℤ}
    {x : F → Fin 3 → ℤ} (hx : ∀ f j, k (side f j) = x f j + x f (j + 1)) :
    (∀ l ∈ balancedExponents side, (n : ℤ) ∣ edgeForm side k l) ↔
      ∃ (r : Quot (CornerGlued side) → ℤ) (y : F → Fin 3 → ℤ) (k₁ : E → ℤ),
        (∀ v, 0 ≤ r v ∧ r v < (n / n.gcd 4 : ℕ)) ∧
        (∀ f j, x f j = (n / n.gcd 4 : ℕ) * y f j + r (Quot.mk _ (f, j))) ∧
        (∀ f j, k₁ (side f j) = y f j + y f (j + 1)) ∧
        (4 ∣ n → ∃ (c : F → ZMod 2) (t : Quot (CornerGlued side) → ZMod 2),
          ∀ f j, (y f j : ZMod 2) = c f + t (Quot.mk _ (f, j))) := by
  classical
  have hgn : n.gcd 4 ∣ n := Nat.gcd_dvd_left n 4
  have hg4 : n.gcd 4 ∣ 4 := Nat.gcd_dvd_right n 4
  have hgpos : 0 < n.gcd 4 := Nat.gcd_pos_of_pos_left 4 hn
  have hnm : n = n / n.gcd 4 * n.gcd 4 := (Nat.div_mul_cancel hgn).symm
  have hmpos : 0 < n / n.gcd 4 := Nat.div_pos (Nat.le_of_dvd hn hgn) hgpos
  have hm0 : ((n / n.gcd 4 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hmpos.ne'
  have hnm' : (n : ℤ) = (n / n.gcd 4 : ℕ) * (n.gcd 4 : ℕ) := by
    exact_mod_cast hnm
  -- the edge form of `k` when `x = m * y + r`
  have hform : ∀ (r : Quot (CornerGlued side) → ℤ) (y : F → Fin 3 → ℤ),
      (∀ f j, x f j = (n / n.gcd 4 : ℕ) * y f j + r (Quot.mk _ (f, j))) → ∀ l : E → ℤ,
        edgeForm side k l =
          (n / n.gcd 4 : ℕ) * ∑ p : F × Fin 3, l (side p.1 p.2) * sideJump side y p := by
    intro r y hxy l
    have hx' : x = fun f j => ((n / n.gcd 4 : ℕ) : ℤ) * y f j + r (Quot.mk _ (f, j)) :=
      funext fun f => funext fun j => hxy f j
    rw [edgeForm_eq_sum_sideJump hs hb hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hx', sideJump_mul_add_comp_mk hs hb]
    ring
  constructor
  · intro hk
    have hdvd : ∀ p, ((n / n.gcd 4 : ℕ) : ℤ) ∣ sideJump side x p := by
      intro p
      have h1 := hk _ (single_two_mem_balancedExponents side (side p.1 p.2))
      rw [edgeForm_single hs hb hx] at h1
      have hcop : Nat.Coprime (n / n.gcd 4) (4 / n.gcd 4) := Nat.coprime_div_gcd_div_gcd hgpos
      have h4 : (4 : ℤ) = ((4 / n.gcd 4 : ℕ) : ℤ) * (n.gcd 4 : ℕ) := by
        exact_mod_cast (Nat.div_mul_cancel hg4).symm
      have h2 : ((n / n.gcd 4 : ℕ) : ℤ) * (n.gcd 4 : ℕ) ∣
          ((4 / n.gcd 4 : ℕ) : ℤ) * sideJump side x p * (n.gcd 4 : ℕ) := by
        rw [← hnm']
        have h5 : ((4 / n.gcd 4 : ℕ) : ℤ) * sideJump side x p * (n.gcd 4 : ℕ) =
            2 * 2 * sideJump side x p := by
          linear_combination (-sideJump side x p) * h4
        rw [h5]
        exact h1
      have h3 : ((n / n.gcd 4 : ℕ) : ℤ) ∣ ((4 / n.gcd 4 : ℕ) : ℤ) * sideJump side x p :=
        Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.2 hgpos.ne') h2
      exact (Nat.isCoprime_iff_coprime.2 hcop).dvd_of_dvd_mul_left h3
    obtain ⟨r, y, k₁, hr, hxy, hk₁⟩ :=
      exists_cornerNumbers_of_dvd_sideJump hs hb hmpos hx hdvd
    refine ⟨r, y, k₁, hr, hxy, hk₁, fun h4n => ?_⟩
    have hg4' : n.gcd 4 = 4 := Nat.gcd_eq_right h4n
    have hpair : ∀ l ∈ balancedExponents side,
        (4 : ℤ) ∣ ∑ p : F × Fin 3, l (side p.1 p.2) * sideJump side y p := by
      intro l hl
      have h1 := hk l hl
      rw [hform r y hxy l] at h1
      have h2 : (n : ℤ) = (n / n.gcd 4 : ℕ) * 4 := by
        rw [hnm', hg4']
        norm_num
      rw [h2] at h1
      exact Int.dvd_of_mul_dvd_mul_left hm0 h1
    obtain ⟨c, hc⟩ := (forall_four_dvd_sum_iff hs hb (sideJump side y)
      (sideJump_partner hs hb hk₁)).1 hpair
    exact ⟨c, (forall_sideJump_eq_iff hs hb y c).1 hc⟩
  · rintro ⟨r, y, k₁, -, hxy, hk₁, h4⟩ l hl
    rw [hform r y hxy l, hnm']
    refine mul_dvd_mul_left _ ?_
    have heven : Even (∑ p : F × Fin 3, l (side p.1 p.2) * sideJump side y p) :=
      even_sum_of_partner_eq hs hb _ fun p => by
        rw [side_partner hb p, sideJump_partner hs hb hk₁]
    obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show n.gcd 4 ∣ 2 ^ 2 from hg4)
    rw [hgj]
    interval_cases j
    · simp
    · exact_mod_cast heven.two_dvd
    · have h4n : 4 ∣ n := by
        rw [hnm, hgj]
        exact Dvd.intro_left _ rfl
      obtain ⟨c, t, hct⟩ := h4 h4n
      exact_mod_cast (forall_four_dvd_sum_iff hs hb (sideJump side y)
        (sideJump_partner hs hb hk₁)).2 ⟨c, (forall_sideJump_eq_iff hs hb y c).2 ⟨t, hct⟩⟩ l hl

/-- **The corner numbers of a weight that pairs with the balanced weights in multiples of `n`.**
Let `k` be a weight with corner numbers `x` in the natural numbers on a pattern without boundary
sides, whose edge form against every balanced weight is a multiple of the positive number `n`,
and `m = n / gcd (n, 4)`.  Then `x = m * y + a`, where the natural numbers `a`, less than `m`,
are constant on every vertex and the natural numbers `y` are the corner numbers of a weight
`k₁`; when `4` divides `n`, the parity of `y` at every corner is a colour of the face plus a
colour of the vertex. -/
theorem exists_cornerNumbers_of_forall_dvd_edgeForm [Finite E] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {n : ℕ} (hn : 0 < n) {k : E → ℤ}
    {x : F → Fin 3 → ℕ} (hx : ∀ f j, k (side f j) = x f j + x f (j + 1))
    (hk : ∀ l ∈ balancedExponents side, (n : ℤ) ∣ edgeForm side k l) :
    ∃ (a : Quot (CornerGlued side) → ℕ) (y : F → Fin 3 → ℕ) (k₁ : E → ℤ),
      (∀ v, a v < n / n.gcd 4) ∧
      (∀ f j, x f j = n / n.gcd 4 * y f j + a (Quot.mk _ (f, j))) ∧
      (∀ f j, k₁ (side f j) = y f j + y f (j + 1)) ∧
      (4 ∣ n → ∃ (c : F → ZMod 2) (t : Quot (CornerGlued side) → ZMod 2),
        ∀ f j, (y f j : ZMod 2) = c f + t (Quot.mk _ (f, j))) := by
  obtain ⟨r, y, k₁, hr, hxy, hk₁, h4⟩ :=
    (forall_dvd_edgeForm_iff hs hb hn (x := fun f j => (x f j : ℤ)) hx).1 hk
  have hy : ∀ f j, 0 ≤ y f j := by
    intro f j
    have h1 := hxy f j
    have h2 := hr (Quot.mk _ (f, j))
    by_contra hneg
    have h3 : y f j ≤ -1 := by omega
    have h5 : ((n / n.gcd 4 : ℕ) : ℤ) * y f j ≤ ((n / n.gcd 4 : ℕ) : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg _)
    have h6 : (0 : ℤ) ≤ x f j := Int.natCast_nonneg _
    linarith
  refine ⟨fun v => (r v).toNat, fun f j => (y f j).toNat, k₁, fun v => ?_, fun f j => ?_,
    fun f j => ?_, fun h4n => ?_⟩
  · have h1 := hr v
    change (r v).toNat < n / n.gcd 4
    omega
  · have h1 := hxy f j
    have h2 := hr (Quot.mk _ (f, j))
    zify
    rw [Int.toNat_of_nonneg (hy f j), Int.toNat_of_nonneg h2.1]
    exact h1
  · rw [hk₁ f j, Int.toNat_of_nonneg (hy f j), Int.toNat_of_nonneg (hy f (j + 1))]
  · obtain ⟨c, t, hct⟩ := h4 h4n
    refine ⟨c, t, fun f j => ?_⟩
    rw [← hct f j]
    conv_rhs => rw [← Int.toNat_of_nonneg (hy f j)]
    rw [Int.cast_natCast]

/-- **Colours from a generating family.**  Let `g` be a weight with corner numbers `y` on a
pattern without boundary sides, and `S` a family of weights such that every balanced weight
differs from a member of the group generated by `S` by a weight with even values.  If the edge
form of every member of `S` against `g` is a multiple of `4`, then the parity of `y` at every
corner is a colour of the face plus a colour of the vertex. -/
theorem exists_colours_of_forall_four_dvd_edgeForm [Finite E] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {g : E → ℤ} {y : F → Fin 3 → ℤ}
    (hy : ∀ f j, g (side f j) = y f j + y f (j + 1)) {S : Set (E → ℤ)}
    (hS : ∀ l ∈ balancedExponents side, ∃ l' ∈ AddSubgroup.closure S, ∀ e, Even (l e - l' e))
    (h : ∀ k' ∈ S, (4 : ℤ) ∣ edgeForm side k' g) :
    ∃ (c : F → ZMod 2) (t : Quot (CornerGlued side) → ZMod 2),
      ∀ f j, (y f j : ZMod 2) = c f + t (Quot.mk _ (f, j)) := by
  have hcl : ∀ l' ∈ AddSubgroup.closure S, (4 : ℤ) ∣ edgeForm side g l' := by
    intro l' hl'
    induction hl' using AddSubgroup.closure_induction with
    | mem k' hk' =>
      rw [edgeForm_antisymm]
      exact (dvd_neg.2 (h k' hk'))
    | zero =>
      rw [map_zero]
      exact dvd_zero _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact dvd_add ha hb
    | neg a _ ha =>
      rw [map_neg]
      exact (dvd_neg.2 ha)
  have h1 : ∀ l ∈ balancedExponents side, ((4 : ℕ) : ℤ) ∣ edgeForm side g l := by
    intro l hl
    obtain ⟨l', hl', hu⟩ := hS l hl
    have hsub : (4 : ℤ) ∣ edgeForm side g (l - l') := by
      choose u hu using hu
      rw [edgeForm_eq_sum_sideJump hs hb hy]
      obtain ⟨z, hz⟩ : Even (∑ p : F × Fin 3, u (side p.1 p.2) * sideJump side y p) :=
        even_sum_of_partner_eq hs hb _ fun p => by
          rw [side_partner hb p, sideJump_partner hs hb hy]
      refine ⟨z, ?_⟩
      have h2 : ∑ p : F × Fin 3, (l - l') (side p.1 p.2) * sideJump side y p =
          2 * ∑ p : F × Fin 3, u (side p.1 p.2) * sideJump side y p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Pi.sub_apply, hu]
        ring
      rw [h2, hz]
      ring
    have h3 : edgeForm side g l = edgeForm side g l' + edgeForm side g (l - l') := by
      rw [← map_add, add_sub_cancel]
    rw [h3]
    exact_mod_cast dvd_add (hcl l' hl') hsub
  obtain ⟨r, y', k₁, hr, hxy, -, h4⟩ :=
    (forall_dvd_edgeForm_iff hs hb (by norm_num : 0 < 4) hy).1 h1
  obtain ⟨c, t, hct⟩ := h4 (dvd_refl 4)
  refine ⟨c, t, fun f j => ?_⟩
  have h2 := hxy f j
  have h3 := hr (Quot.mk _ (f, j))
  have h5 : (4 / Nat.gcd 4 4 : ℕ) = 1 := by norm_num
  rw [h5] at h2 h3
  have h6 : y f j = y' f j := by omega
  rw [h6]
  exact hct f j

/-! ### The commutation condition -/

/-- Let `q` be an element of a group and `k` a weight such that `q` to the power
`edgeForm k l - edgeForm l k` is `1` for every `l` in a family which generates the balanced
weights.  Then the edge form of `k` against every balanced weight is a multiple of the order of
`q ^ 2`. -/
theorem forall_dvd_edgeForm_of_closure_eq {G : Type*} [Group G] (q : G) {ι : Type*}
    {κ : ι → E → ℤ} (hcl : AddSubgroup.closure (Set.range κ) = balancedExponents side)
    {k : E → ℤ} (hk : ∀ i, q ^ (edgeForm side k (κ i) - edgeForm side (κ i) k) = 1) :
    ∀ l ∈ balancedExponents side, (orderOf (q ^ 2) : ℤ) ∣ edgeForm side k l := by
  intro l hl
  rw [orderOf_dvd_iff_zpow_eq_one]
  rw [← hcl] at hl
  induction hl using AddSubgroup.closure_induction with
  | mem l hl =>
    obtain ⟨i, rfl⟩ := hl
    have h := hk i
    rw [edgeForm_antisymm side (κ i) k, sub_neg_eq_add, ← two_mul, zpow_mul] at h
    exact_mod_cast h
  | zero => rw [map_zero, zpow_zero]
  | add a b _ _ ha hb => rw [map_add, zpow_add, ha, hb, mul_one]
  | neg a _ ha => rw [map_neg, zpow_neg, ha, inv_one]

end Surface
