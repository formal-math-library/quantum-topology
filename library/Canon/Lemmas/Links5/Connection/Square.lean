import Canon.Lemmas.Links5.Connection.Cells
import Canon.Lemmas.Published5.CellMatrix
import Canon.SmallIndexSubfactors.BiunitaryConnection

/-!
# Biunitary connections of squares

A square consists of four bipartite graphs without multiple edges. If two of them are the upper and
the lower graph, each read from its even to its odd vertices, and the other two are the vertical
edges, then the biunitary connections of the square are the connections between these graphs.

## Main definitions

* `Links5.square`: the square of two graphs and vertical edges.

## Main results

* `Links5.isBiunitary_iff`: the biunitary connections of this square are the numbers of the cells of
  connections.
-/

open scoped ComplexConjugate

noncomputable section

namespace Links5

open Published5

variable {K L : PointedGraph} {left : K.Vertex → L.Vertex → Bool}

/-- The four graphs of a connection between two graphs without multiple edges. The graphs `K` and
`L` are read from their even to their odd vertices, and `left` are the vertical edges. -/
def square (K L : PointedGraph) (left : K.Vertex → L.Vertex → Bool) : SmallIndexSubfactors.Square
    {x // K.odd x = false} {y // K.odd y = true} {z // L.odd z = false} {u // L.odd u = true} where
  top x y := Fintype.card (K.Edge x y) != 0
  left x z := left x z
  right y u := left y u
  bottom z u := Fintype.card (L.Edge z u) != 0
  wX x := K.weight x
  wY y := K.weight y
  wZ z := L.weight z
  wU u := L.weight u

/-- A sum over the vertices of one side. -/
theorem sum_side {V : Type} [Fintype V] (odd : V → Bool) {b : Bool} {f : V → ℂ}
    (hf : ∀ v, odd v ≠ b → f v = 0) : ∑ v, f v = ∑ v : {v // odd v = b}, f v :=
  (Fintype.sum_of_injective Subtype.val Subtype.val_injective (fun v => f v) f
    (fun v hv => hf v fun h => hv ⟨⟨v, h⟩, rfl⟩) fun _ => rfl).symm

/-- The weights of two cells that differ in one vertex. -/
theorem sqrt_mul_sqrt_weight {a a' b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : √(a * b / (c * d)) * √(a' * b / (c * d)) = √(a * a') / (c * d) * b := by
  rw [← Real.sqrt_mul (by positivity), show a * b / (c * d) * (a' * b / (c * d)) =
    a * a' * (b / (c * d)) ^ 2 by ring, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (by positivity)]
  ring

section Sums

variable {W : SmallIndexSubfactors.Cells {x // K.odd x = false} {y // K.odd y = true}
    {z // L.odd z = false} {u // L.odd u = true}}
  {c : K.Vertex → K.Vertex → L.Vertex → L.Vertex → ℂ}
  (h : ∀ x z, left x z → L.odd z = K.odd x)
  (hc : ∀ x y z w,
    ¬(Nonempty (K.Edge x y) ∧ left x z ∧ left y w ∧ Nonempty (L.Edge z w)) → c x y z w = 0)
  (turn : ∀ x y z w, c y x w z =
    √(K.weight x * L.weight w / (K.weight y * L.weight z)) * conj (c x y z w))
  (hW : ∀ x u z y, W x u z y = c x y z u)

include hc hW

/-- Sums over the upper right vertex. -/
theorem sum_W_top (x : {x // K.odd x = false}) (u : {u // L.odd u = true})
    (z z' : {z // L.odd z = false}) :
    ∑ y, W x u z y * conj (W x u z' y) = ∑ y, conj (c x y z' u) * c x y z u := by
  simp only [hW]
  rw [sum_side K.odd (b := true) fun y hy => ?_]
  · exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  · rw [hc _ y z _ fun h' => hy (by rw [K.odd_of_edge h'.1.some, x.2]; rfl), mul_zero]

/-- Sums over the lower left vertex. -/
theorem sum_W_bottom (x : {x // K.odd x = false}) (u : {u // L.odd u = true})
    (y y' : {y // K.odd y = true}) :
    ∑ z, W x u z y * conj (W x u z y') = ∑ z, c x y z u * conj (c x y' z u) := by
  simp only [hW]
  rw [sum_side L.odd (b := false) fun z hz => ?_]
  rw [hc _ y z _ fun h' => hz ?_, zero_mul]
  have h1 := L.odd_of_edge h'.2.2.2.some
  rw [u.2] at h1
  simpa using h1.symm

include turn

include h in
/-- Sums over the lower right vertex, with the weights. -/
theorem sum_W_right (z : {z // L.odd z = false}) (y : {y // K.odd y = true})
    (x x' : {x // K.odd x = false}) :
    ((√(K.weight x * K.weight x') / (K.weight y * L.weight z) : ℝ) : ℂ) *
        ∑ u : {u // L.odd u = true}, (L.weight u : ℂ) * (W x u z y * conj (W x' u z y)) =
      ∑ u, c y x' u z * conj (c y x u z) := by
  simp only [hW]
  rw [sum_side L.odd (b := true), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [turn x' y z u, turn x y z u, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have e := sqrt_mul_sqrt_weight (K.weight_pos x) (a' := K.weight x') (L.weight_pos u)
      (K.weight_pos y) (L.weight_pos z)
    have e' := congrArg (fun r : ℝ => (r : ℂ)) e
    push_cast at e' ⊢
    linear_combination (-(c x y z u * conj (c x' y z u))) * e'
  · intro u hu
    rw [hc _ x' _ _ fun h' => hu ?_, zero_mul]
    rw [h _ _ h'.2.1, y.2]

/-- Sums over the upper left vertex, with the weights. -/
theorem sum_W_left (z : {z // L.odd z = false}) (y : {y // K.odd y = true})
    (u u' : {u // L.odd u = true}) :
    ((√(L.weight u * L.weight u') / (K.weight y * L.weight z) : ℝ) : ℂ) *
        ∑ x : {x // K.odd x = false}, (K.weight x : ℂ) * (W x u z y * conj (W x u' z y)) =
      ∑ x, conj (c y x u z) * c y x u' z := by
  simp only [hW]
  rw [sum_side K.odd (b := false), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [turn x y z u', turn x y z u, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have e := sqrt_mul_sqrt_weight (L.weight_pos u) (a' := L.weight u') (K.weight_pos x)
      (K.weight_pos y) (L.weight_pos z)
    rw [mul_comm (L.weight u) (K.weight x), mul_comm (L.weight u') (K.weight x)] at e
    have e' := congrArg (fun r : ℝ => (r : ℂ)) e
    push_cast at e' ⊢
    linear_combination (-(c x y z u * conj (c x y z u'))) * e'
  · intro x hx
    rw [hc _ _ u' _ fun h' => hx ?_, mul_zero]
    have h1 := K.odd_of_edge h'.1.some
    rw [h1, y.2]
    rfl

end Sums

variable {W : SmallIndexSubfactors.Cells {x // K.odd x = false} {y // K.odd y = true}
  {z // L.odd z = false} {u // L.odd u = true}}

/-- The weights in the two forms of the renormalised unitarity. -/
theorem mul_eq_ite_iff {ι : Type} [DecidableEq ι] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {i j : ι}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {S : ℂ} :
    ((√(w i * w j) / (a * b) : ℝ) : ℂ) * S = (if i = j then 1 else 0) ↔
      S = if i = j then ((a * b / w i : ℝ) : ℂ) else 0 := by
  have h0 : ((√(w i * w j) / (a * b) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_pos (Real.sqrt_pos.2 (mul_pos (hw i) (hw j))) (mul_pos ha hb)).ne'
  rw [mul_comm, ← eq_div_iff h0]
  split_ifs with h
  · subst h
    rw [Real.sqrt_mul_self (hw i).le, ← Complex.ofReal_one, ← Complex.ofReal_div, one_div_div]
  · rw [zero_div]

/-- A finite set whose number of elements is not zero. -/
theorem card_bne_zero {α : Type} [Fintype α] : (Fintype.card α != 0) = true ↔ Nonempty α := by
  rw [bne_iff_ne, ← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]

/-- The cells of the square. -/
theorem isCell_iff {x : {x // K.odd x = false}} {u : {u // L.odd u = true}}
    {z : {z // L.odd z = false}} {y : {y // K.odd y = true}} : (square K L left).IsCell x u z y ↔
      Nonempty (K.Edge x y) ∧ left x z ∧ left y u ∧ Nonempty (L.Edge z u) := by
  simp only [square, SmallIndexSubfactors.Square.IsCell, Bool.and_eq_true, card_bne_zero]
  tauto

/-- The numbers of the cells of a connection are a biunitary connection of the square. -/
theorem IsCellFunction.isBiunitary {c : K.Vertex → K.Vertex → L.Vertex → L.Vertex → ℂ}
    (h : ∀ x z, left x z → L.odd z = K.odd x)
    (hc : IsCellFunction left c) (hW : ∀ x u z y, W x u z y = c x y z u) :
    (square K L left).IsBiunitary W where
  eq_zero x u z y h' := by
    exact (hW x u z y).trans (hc.eq_zero _ _ _ _ fun h'' => h' (isCell_iff.2 h''))
  sum_Y x u z z' h1 h2 h3 h4 := by
    rw [sum_W_top hc.eq_zero hW, hc.sum_top x u z' z h3 (card_bne_zero.1 h4) h1
      (card_bne_zero.1 h2)]
    exact if_congr (eq_comm.trans Subtype.ext_iff.symm) rfl rfl
  sum_Z x u y y' h1 h2 h3 h4 := by
    rw [sum_W_bottom hc.eq_zero hW, hc.sum_bottom x u y y' (card_bne_zero.1 h1) h2
      (card_bne_zero.1 h3) h4]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  sum_U z y x x' h1 h2 h3 h4 := by
    refine (mul_eq_ite_iff (w := fun x : {x // K.odd x = false} => K.weight x) (K.weight_pos y)
      (L.weight_pos z) fun x => K.weight_pos x).1
        ((sum_W_right h hc.eq_zero hc.turn hW z y x x').trans ?_)
    rw [hc.sum_bottom y z x' x ((card_bne_zero.1 h4).map K.rev) h3
      ((card_bne_zero.1 h2).map K.rev) h1]
    exact if_congr (eq_comm.trans Subtype.ext_iff.symm) rfl rfl
  sum_X z y u u' h1 h2 h3 h4 := by
    refine (mul_eq_ite_iff (w := fun u : {u // L.odd u = true} => L.weight u) (K.weight_pos y)
      (L.weight_pos z) fun u => L.weight_pos u).1
        ((sum_W_left hc.eq_zero hc.turn hW z y u u').trans ?_)
    rw [hc.sum_top y z u u' h2 ((card_bne_zero.1 h1).map L.rev) h4 ((card_bne_zero.1 h3).map L.rev)]
    exact if_congr Subtype.ext_iff.symm rfl rfl

/-- The values of a connection of the square, extended by zero to all vertices. -/
def extendCells (W : SmallIndexSubfactors.Cells {x // K.odd x = false} {y // K.odd y = true}
    {z // L.odd z = false} {u // L.odd u = true}) (x y : K.Vertex) (z w : L.Vertex) : ℂ :=
  if h : K.odd x = false ∧ L.odd w = true ∧ L.odd z = false ∧ K.odd y = true then
    W ⟨x, h.1⟩ ⟨w, h.2.1⟩ ⟨z, h.2.2.1⟩ ⟨y, h.2.2.2⟩ else 0

/-- A biunitary connection of the square gives the numbers of the cells of a connection. -/
theorem exists_isCellFunction (h : ∀ x z, left x z → L.odd z = K.odd x)
    (hW : (square K L left).IsBiunitary W) :
    ∃ c, IsCellFunction left c ∧ ∀ x u z y, W x u z y = c x y z u := by
  let c (x y : K.Vertex) (z w : L.Vertex) : ℂ := extendCells W x y z w +
    √(K.weight y * L.weight z / (K.weight x * L.weight w)) * conj (extendCells W y x w z)
  have hc : ∀ x u z y, W x u z y = c x y z u := fun x u z y => by
    simp [c, extendCells, x.2, u.2, z.2, y.2]
  have h0 : ∀ x y z w, ¬(Nonempty (K.Edge x y) ∧ left x z ∧ left y w ∧ Nonempty (L.Edge z w)) →
      extendCells W x y z w = 0 := fun x y z w h' => by
    rw [extendCells]
    split_ifs with hp
    · exact hW.eq_zero _ _ _ _ fun h'' => h' (isCell_iff.1 h'')
    · rfl
  have h1 : ∀ x y z w, ¬(Nonempty (K.Edge x y) ∧ left x z ∧ left y w ∧ Nonempty (L.Edge z w)) →
      c x y z w = 0 := fun x y z w h' => by
    simp only [c]
    rw [h0 x y z w h', h0 y x w z fun h'' => h' ⟨h''.1.map K.rev, h''.2.2.1, h''.2.1,
      h''.2.2.2.map L.rev⟩, map_zero, mul_zero, add_zero]
  have h2 : ∀ x y z w, c y x w z =
      √(K.weight x * L.weight w / (K.weight y * L.weight z)) * conj (c x y z w) := fun x y z w => by
    have e := sqrt_div_mul_sqrt_div_inv (K.weight_pos x) (L.weight_pos w) (K.weight_pos y)
      (L.weight_pos z)
    have e' := congrArg (fun r : ℝ => (r : ℂ)) e
    simp only [c, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    push_cast at e' ⊢
    rw [mul_comm (L.weight z) (K.weight y), mul_comm (L.weight w) (K.weight x)] at e'
    linear_combination (-extendCells W y x w z) * e'
  refine ⟨c, ⟨h1, h2, fun x w z z' a1 a2 a3 a4 => ?_, fun x w y y' a1 a2 a3 a4 => ?_⟩, hc⟩
  · have hz := h _ _ a1
    have hz' := h _ _ a3
    have hw := L.odd_of_edge a2.some
    cases hx : K.odd x <;> rw [hx] at hz hz' <;> rw [hz] at hw
    · refine (sum_W_top h1 hc ⟨x, hx⟩ ⟨w, hw⟩ ⟨z', hz'⟩ ⟨z, hz⟩).symm.trans
        ((hW.sum_Y ⟨x, hx⟩ ⟨w, hw⟩ ⟨z', hz'⟩ ⟨z, hz⟩ a3 (card_bne_zero.2 a4) a1
          (card_bne_zero.2 a2)).trans (if_congr ?_ rfl rfl))
      exact Subtype.ext_iff.trans eq_comm
    · refine (sum_W_left h1 h2 hc ⟨w, hw⟩ ⟨x, hx⟩ ⟨z, hz⟩ ⟨z', hz'⟩).symm.trans
        (((mul_eq_ite_iff (w := fun u : {u // L.odd u = true} => L.weight u) (K.weight_pos x)
          (L.weight_pos w) fun u => L.weight_pos u).2 (hW.sum_X ⟨w, hw⟩ ⟨x, hx⟩ ⟨z, hz⟩ ⟨z', hz'⟩
            (card_bne_zero.2 (a2.map L.rev)) a1 (card_bne_zero.2 (a4.map L.rev)) a3)).trans
              (if_congr Subtype.ext_iff rfl rfl))
  · have hy := K.odd_of_edge a1.some
    have hy' := K.odd_of_edge a3.some
    have hw := h _ _ a2
    cases hx : K.odd x <;> rw [hx] at hy hy' <;> rw [hy] at hw
    · refine (sum_W_bottom h1 hc ⟨x, hx⟩ ⟨w, hw⟩ ⟨y, hy⟩ ⟨y', hy'⟩).symm.trans
        ((hW.sum_Z ⟨x, hx⟩ ⟨w, hw⟩ ⟨y, hy⟩ ⟨y', hy'⟩ (card_bne_zero.2 a1) a2 (card_bne_zero.2 a3)
          a4).trans (if_congr Subtype.ext_iff rfl rfl))
    · refine (sum_W_right h h1 h2 hc ⟨w, hw⟩ ⟨x, hx⟩ ⟨y', hy'⟩ ⟨y, hy⟩).symm.trans
        (((mul_eq_ite_iff (w := fun x : {x // K.odd x = false} => K.weight x) (K.weight_pos x)
          (L.weight_pos w) fun x => K.weight_pos x).2 (hW.sum_U ⟨w, hw⟩ ⟨x, hx⟩ ⟨y', hy'⟩ ⟨y, hy⟩
            a4 (card_bne_zero.2 (a3.map K.rev)) a2 (card_bne_zero.2 (a1.map K.rev)))).trans
              (if_congr (Subtype.ext_iff.trans eq_comm) rfl rfl))

/-- **Biunitary connections of squares are connections.** For graphs without multiple edges, the
biunitary connections of `SmallIndexSubfactors.Square` are the numbers of the cells of the
connections with an even upper left vertex. -/
theorem isBiunitary_iff (hK : ∀ x y, Subsingleton (K.Edge x y))
    (hL : ∀ z w, Subsingleton (L.Edge z w)) (h : ∀ x z, left x z → L.odd z = K.odd x) :
    (square K L left).IsBiunitary W ↔ ∃ α : Connection K L,
      (∀ x z, Fintype.card (α.Edge x z) = if left x z then 1 else 0) ∧ ∀ x u z y,
        W x u z y = ∑ k : K.Edge x y, ∑ m : α.Edge x z, ∑ m' : α.Edge y u, ∑ l : L.Edge z u,
          α.val k m m' l := by
  constructor
  · intro hW
    obtain ⟨c, hc, hc'⟩ := exists_isCellFunction h hW
    obtain ⟨α, h1, h2⟩ := (isCellFunction_iff hK hL h).1 hc
    exact ⟨α, h1, fun x u z y => (hc' x u z y).trans (h2 x y z u)⟩
  · rintro ⟨α, h1, h2⟩
    exact ((isCellFunction_iff hK hL h).2 ⟨α, h1, fun _ _ _ _ => rfl⟩).isBiunitary h h2

end Links5
