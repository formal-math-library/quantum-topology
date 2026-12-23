import Canon.Lemmas.Subfactor.Connection.Ops

/-!
# The connection of a graph given by a unit scalar

On a bipartite graph with a Perron–Frobenius weight `μ` of eigenvalue `β` and a complex number
`ε` of absolute value one with `β + ε ^ 2 + ε⁻¹ ^ 2 = 0`, the cells
`ε [y = x'] + ε⁻¹ [x = y'] √(μ y μ x') / μ x` form a biunitary connection from the graph to the
graph with the two classes exchanged, whose vertical edges are the edges of the graph. Its
conjugate has cells given by the same formula.

## Main definitions

* `Subfactor.StringGraph.swapStart`: the graph with the classes exchanged.
* `Subfactor.StringGraph.cell`: the cells.
* `Subfactor.StringGraph.EpsilonData`: a scalar with the two properties.
* `Subfactor.StringGraph.EpsilonData.conn`: the connection.
-/

open scoped ComplexConjugate

namespace Subfactor

namespace StringGraph

variable (K : StringGraph)

/-- The graph with the two classes of the bipartition exchanged. -/
@[reducible] def swapStart : StringGraph where
  V := K.V
  adj := K.adj
  adj_symm := K.adj_symm
  start a := ¬ K.start a
  start_iff_not h := not_congr (K.start_iff_not h)
  μ := K.μ
  μ_pos := K.μ_pos
  β := K.β
  β_pos := K.β_pos
  sum_μ := K.sum_μ

/-- A complex number of absolute value one with `β + ε ^ 2 + ε⁻¹ ^ 2 = 0`. -/
structure EpsilonData where
  /-- The scalar. -/
  ε : ℂ
  /-- It has absolute value one. -/
  conj_eq : conj ε = ε⁻¹
  /-- It is not zero. -/
  ne_zero : ε ≠ 0
  /-- The Kauffman relation with the eigenvalue. -/
  rel : (K.β : ℂ) + ε ^ 2 + ε⁻¹ ^ 2 = 0

/-- The cell with upper edge `(x, x')` and lower edge `(y, y')`. -/
noncomputable def cell (ε : ℂ) (x y x' y' : K.V) : ℂ :=
  (if y = x' then ε else 0) +
    (if x = y' then ε⁻¹ * ((Real.sqrt (K.μ y * K.μ x') / K.μ x : ℝ) : ℂ) else 0)

/-- The edges of the graph, from any vertex. -/
@[reducible] def Edge : Type := {e : K.V × K.V // K.adj e.1 e.2}

/-- A sum over the edges as a double sum. -/
theorem sum_edge {A : Type*} [AddCommMonoid A] (F : K.V → K.V → A) :
    ∑ e : K.Edge, F e.1.1 e.1.2 = ∑ a, ∑ b, if K.adj a b then F a b else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun e : K.V × K.V => K.adj e.1 e.2)
    (p := fun e => K.adj e.1 e.2) (by simp) fun e => F e.1 e.2, Finset.sum_filter,
    Fintype.sum_prod_type]

variable {K}

/-- The unitarity of the cells: for two neighbours `v`, `w` of `d`, with the cup-cap part present
exactly when `P` holds, in which case `a = d`. -/
theorem sum_cell_mul {u : ℂ} (hu : u ≠ 0) (hrel : (K.β : ℂ) + u ^ 2 + u⁻¹ ^ 2 = 0) {a d v w : K.V}
    (hv : K.adj v d) (hw : K.adj w d) :
    ∑ x, (if K.adj x d then
        ((if v = x then u else 0) +
          (if a = d then u⁻¹ * ((Real.sqrt (K.μ v * K.μ x) / K.μ a : ℝ) : ℂ) else 0)) *
        ((if w = x then u⁻¹ else 0) +
          (if a = d then u * ((Real.sqrt (K.μ w * K.μ x) / K.μ a : ℝ) : ℂ) else 0))
      else 0) = if v = w then 1 else 0 := by
  by_cases had : a = d
  · subst had
    simp only [if_true]
    have h1 : ∀ x, (if K.adj x a then
        ((if v = x then u else 0) + u⁻¹ * ((Real.sqrt (K.μ v * K.μ x) / K.μ a : ℝ) : ℂ)) *
        ((if w = x then u⁻¹ else 0) + u * ((Real.sqrt (K.μ w * K.μ x) / K.μ a : ℝ) : ℂ))
        else 0) =
        (if v = x then (if v = w then (1 : ℂ) else 0) else 0) +
        (if v = x then u ^ 2 * ((Real.sqrt (K.μ w * K.μ v) / K.μ a : ℝ) : ℂ) else 0) +
        (if w = x then u⁻¹ ^ 2 * ((Real.sqrt (K.μ v * K.μ w) / K.μ a : ℝ) : ℂ) else 0) +
        (if K.adj a x then ((K.μ x : ℝ) : ℂ) else 0) *
          ((Real.sqrt (K.μ v * K.μ w) / (K.μ a * K.μ a) : ℝ) : ℂ) := by
      intro x
      have hsq : Real.sqrt (K.μ v * K.μ x) / K.μ a * (Real.sqrt (K.μ w * K.μ x) / K.μ a) =
          K.μ x * (Real.sqrt (K.μ v * K.μ w) / (K.μ a * K.μ a)) := by
        rw [div_mul_div_comm, ← Real.sqrt_mul (mul_pos (K.μ_pos v) (K.μ_pos x)).le,
          show K.μ v * K.μ x * (K.μ w * K.μ x) = K.μ v * K.μ w * (K.μ x * K.μ x) by ring,
          Real.sqrt_mul (mul_pos (K.μ_pos v) (K.μ_pos w)).le,
          Real.sqrt_mul_self (K.μ_pos x).le]
        ring
      by_cases hx : K.adj x a
      · rw [if_pos hx, if_pos (K.adj_symm hx), ← Complex.ofReal_mul, ← hsq, Complex.ofReal_mul]
        by_cases hvx : v = x
        · subst hvx
          by_cases hwx : w = v
          · subst hwx
            simp only [if_true]
            field_simp
            ring
          · rw [if_pos rfl, if_neg hwx, if_pos rfl, if_neg fun h => hwx h.symm, if_pos rfl,
              if_neg hwx]
            field_simp
            ring
        · by_cases hwx : w = x
          · subst hwx
            rw [if_neg hvx, if_pos rfl, if_neg hvx, if_neg hvx, if_pos rfl]
            field_simp
            ring
          · rw [if_neg hvx, if_neg hwx, if_neg hvx, if_neg hvx, if_neg hwx]
            field_simp
            ring
      · have hvx : v ≠ x := fun h => hx (h ▸ hv)
        have hwx : w ≠ x := fun h => hx (h ▸ hw)
        rw [if_neg hx, if_neg hvx, if_neg hvx, if_neg hwx,
          if_neg fun h => hx (K.adj_symm h)]
        simp
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_mul]
    have hs : ∑ x, (if K.adj a x then ((K.μ x : ℝ) : ℂ) else 0) = (K.β : ℂ) * K.μ a := by
      rw [← Complex.ofReal_mul, ← K.sum_μ a, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hs, mul_comm (K.μ w) (K.μ v)]
    have ha : (K.μ a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (K.μ_pos a).ne'
    push_cast
    generalize (Real.sqrt (K.μ v * K.μ w) : ℂ) = r
    rw [inv_pow] at hrel ⊢
    field_simp
    field_simp at hrel
    linear_combination r * hrel
  · simp only [if_neg had, add_zero]
    rw [Finset.sum_eq_single v]
    · rw [if_pos hv, if_pos rfl]
      by_cases h : v = w
      · subst h
        rw [if_pos rfl, if_pos rfl, mul_inv_cancel₀ hu]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    · intro x _ hx
      rw [if_neg (Ne.symm hx), zero_mul, ite_self]
    · simp

/-- The cell read from the right is the conjugate of the cell read from the left, up to the
weights. -/
theorem cell_flip (d : EpsilonData K) {a b a' b' : K.V} :
    K.cell d.ε a' b' a b =
      (Real.sqrt (K.μ a * K.μ b' / (K.μ a' * K.μ b)) : ℂ) * conj (K.cell d.ε a b a' b') := by
  have ha := K.μ_pos a
  have hb := K.μ_pos b
  have ha' := K.μ_pos a'
  have hb' := K.μ_pos b'
  simp only [cell, map_add, mul_add, apply_ite conj, map_zero, map_mul, Complex.conj_ofReal,
    map_inv₀, d.conj_eq, inv_inv, mul_ite, mul_zero]
  rw [add_comm]
  congr 1
  · by_cases h : b = a'
    · subst h
      have hs : Real.sqrt (K.μ a * K.μ b' / (K.μ b * K.μ b)) =
          Real.sqrt (K.μ b' * K.μ a) / K.μ b := by
        rw [Real.sqrt_div (mul_pos ha hb').le, Real.sqrt_mul_self hb.le, mul_comm (K.μ b')]
      rw [if_pos rfl, if_pos rfl, hs]
      ring
    · rw [if_neg (Ne.symm h), if_neg h]
  · by_cases h : b' = a
    · subst h
      have hs : Real.sqrt (K.μ b' * K.μ b' / (K.μ a' * K.μ b)) *
          (Real.sqrt (K.μ b * K.μ a') / K.μ b') = 1 := by
        rw [Real.sqrt_div (mul_pos ha hb').le, Real.sqrt_mul_self hb'.le, mul_comm (K.μ b)]
        have := (Real.sqrt_pos.mpr (mul_pos ha' hb)).ne'
        field_simp
      rw [if_pos rfl, if_pos rfl, ← mul_assoc, mul_comm _ d.ε, mul_assoc, ← Complex.ofReal_mul,
        hs, Complex.ofReal_one, mul_one]
    · rw [if_neg h, if_neg fun h' => h h'.symm]

/-- A cell vanishes unless its four vertices are the corners of a cell of the graph. -/
theorem cell_eq_zero {ε : ℂ} {a b a' b' : K.V} (h₁ : K.adj a b) (h₂ : K.adj a' b')
    (h : ¬ (K.adj a a' ∧ K.adj b b')) : K.cell ε a b a' b' = 0 := by
  rw [cell, if_neg, if_neg, add_zero]
  · rintro rfl
    exact h ⟨K.adj_symm h₂, K.adj_symm h₁⟩
  · rintro rfl
    exact h ⟨h₁, h₂⟩

/-- **The connection of the scalar**: from the graph to the graph with the classes exchanged,
with the edges of the graph as vertical edges. -/
@[reducible] noncomputable def EpsilonData.conn (d : EpsilonData K) :
    Connection K K.swapStart where
  E := K.Edge
  s e := e.1.1
  t e := e.1.2
  start_iff e := K.start_iff_not e.2
  W e e' := K.cell d.ε e.1.1 e.1.2 e'.1.1 e'.1.2
  W_eq_zero e e' h := cell_eq_zero e.2 e'.2 h
  unitary_left := by
    rintro ⟨⟨a, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ c (ha : a = a₂) (hd₁ : K.adj b₁ c) (hd₂ : K.adj b₂ c)
    subst ha
    refine (K.sum_edge fun x y => if y = c then
      K.cell d.ε a b₁ x y * conj (K.cell d.ε a b₂ x y) else 0).trans ?_
    have hsw : ∀ x, (∑ y, if K.adj x y then (if y = c then
        K.cell d.ε a b₁ x y * conj (K.cell d.ε a b₂ x y) else 0) else 0) =
        if K.adj x c then K.cell d.ε a b₁ x c * conj (K.cell d.ε a b₂ x c) else 0 := by
      intro x
      rw [Finset.sum_eq_single c (fun y _ hy => by rw [if_neg hy, ite_self])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    simp only [hsw]
    simp only [cell, map_add, apply_ite conj, map_zero, map_mul, Complex.conj_ofReal, map_inv₀,
      d.conj_eq, inv_inv]
    refine (sum_cell_mul d.ne_zero d.rel hd₁ hd₂).trans ?_
    simp [Subtype.ext_iff]
  unitary_right := by
    rintro ⟨⟨a₁, b⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ c (hb : b = b₂) (hd₁ : K.adj c a₁) (hd₂ : K.adj c a₂)
    subst hb
    refine (K.sum_edge fun x y => if x = c then
      conj (K.cell d.ε x y a₁ b) * K.cell d.ε x y a₂ b else 0).trans ?_
    rw [Finset.sum_eq_single c (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      rw [if_neg hx, ite_self]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true]
    have hrel : (K.β : ℂ) + d.ε⁻¹ ^ 2 + d.ε⁻¹⁻¹ ^ 2 = 0 := by
      rw [inv_inv]
      linear_combination d.rel
    have h := sum_cell_mul (K := K) (inv_ne_zero d.ne_zero) hrel (a := b) (K.adj_symm hd₁)
      (K.adj_symm hd₂)
    refine Eq.trans ?_ (h.trans (by simp [Subtype.ext_iff]))
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [cell, map_add, apply_ite conj, map_zero, map_mul, Complex.conj_ofReal, map_inv₀,
      d.conj_eq, inv_inv, @eq_comm _ c b, @eq_comm _ y, mul_comm (K.μ y)]
    by_cases hcb : b = c
    · subst hcb
      exact if_congr ⟨K.adj_symm, K.adj_symm⟩ rfl rfl
    · simp only [if_neg hcb, add_zero]
      exact if_congr ⟨K.adj_symm, K.adj_symm⟩ rfl rfl
  flip e e' := cell_flip d
  dim := K.β
  dim_pos := K.β_pos
  sum_μ_t a := by
    refine (K.sum_edge fun x y => if x = a then K.μ y else 0).trans ?_
    rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      rw [if_neg hx, ite_self]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true]
    exact K.sum_μ a
  sum_μ_s b := by
    refine (K.sum_edge fun x y => if y = b then K.μ x else 0).trans ?_
    rw [Finset.sum_comm, Finset.sum_eq_single b (fun y _ hy => Finset.sum_eq_zero fun x _ => by
      rw [if_neg hy, ite_self]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true]
    rw [← K.sum_μ b]
    exact Finset.sum_congr rfl fun x _ => if_congr ⟨K.adj_symm, K.adj_symm⟩ rfl rfl
  β_eq := rfl

/-- The cells of the conjugate connection are given by the same formula. -/
theorem EpsilonData.conn_dual_W (d : EpsilonData K) (e e' : K.Edge) :
    d.conn.dual.W e e' = K.cell d.ε e.1.2 e.1.1 e'.1.2 e'.1.1 := by
  obtain ⟨⟨a, b⟩, h⟩ := e
  obtain ⟨⟨a', b'⟩, h'⟩ := e'
  change K.cell d.ε a' b' a b = K.cell d.ε b a b' a'
  simp only [cell]
  by_cases h1 : b' = a <;> by_cases h2 : a' = b
  · subst h1 h2
    simp
  · rw [if_pos h1, if_neg h2, if_pos h1.symm, if_neg (Ne.symm h2)]
  · subst h2
    rw [if_neg h1, if_neg (Ne.symm h1), if_pos rfl, if_pos rfl, mul_comm (K.μ b') (K.μ a)]
  · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]

end StringGraph

end Subfactor
