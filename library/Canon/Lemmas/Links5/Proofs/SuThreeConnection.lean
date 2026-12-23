/-
The connection of the `su(3)_4` subfactor: the table of the proofs and the published one.
-/
import Canon.Lemmas.SmallIndexSubfactors.SuThree.Data
import Canon.Models.Published5.SuThreeCells

/-!
# The connection of the `su(3)_4` subfactor

The proofs use the connection `SmallIndexSubfactors.SuThree.conn`, whose cells are a table over
`ℤ[c][w][ζ]`. The published connection `Published5.SuThree.connection` comes from the Ocneanu cells
of the graph `𝒜^(k+3)`. At `k = 4` the table is the published connection on the component of the
corners `(0, 1)`, `(0, 0)`, `(0, 0)` and `(1, 0)`, up to one constant phase (`conn_W_eq`). The
constant phase is a change of gauge. The vertices and edges of the two connections correspond
(`adj_iff_upper`, `adj_iff_lower`, `existsUnique_edge_iff`).
-/

open SmallIndexSubfactors SmallIndexSubfactors.SuThree Subfactor
open SmallIndexSubfactors.SpinOne (value value_pos value_gen IsPos)
open Published5.SuThree (vertices mem_vertices IsEdge quantum)

namespace Links5

namespace SuThree

/-! ### The vertices and the edges -/

/-- The weights that the lower ends of the vertical edges stand for. -/
def lowerTable (b : Fin 10) : ℕ × ℕ :=
  ![(0, 0), (1, 1), (3, 0), (0, 3), (2, 2), (1, 0), (0, 2), (2, 1), (1, 3), (4, 0)] b

/-- The weights that the upper ends of the vertical edges stand for, the images of the lower ones
under a symmetry of the graph `𝒜^(7)`. -/
def upperTable (a : Fin 10) : ℕ × ℕ :=
  ((lowerTable a).2, 4 - (lowerTable a).1 - (lowerTable a).2)

/-- The vertex of `𝒜^(7)` of a lower end. -/
def lower (b : Fin 10) : vertices 4 :=
  ⟨lowerTable b, by revert b; decide⟩

/-- The vertex of `𝒜^(7)` of an upper end. -/
def upper (a : Fin 10) : vertices 4 :=
  ⟨upperTable a, by revert a; decide⟩

/-- The horizontal edges between the upper ends are the edges of `𝒜^(7)`. -/
theorem adj_iff_upper : ∀ a b : Fin 10, graph.start a →
    (graph.adj a b ↔ IsEdge (upper a) (upper b)) := by
  decide

/-- The horizontal edges between the lower ends are the edges of `𝒜^(7)`. -/
theorem adj_iff_lower : ∀ a b : Fin 10, graph.start a →
    (graph.adj a b ↔ IsEdge (lower a) (lower b)) := by
  decide

/-- The vertical edges are the edges of `𝒜^(7)` between the upper and the lower ends. -/
theorem existsUnique_edge_iff : ∀ a b : Fin 10, (graph.start a ↔ graph.start b) →
    ((∃! e : Fin 20, sourceTable e = a ∧ targetTable e = b) ↔ IsEdge (upper a) (lower b)) := by
  unfold ExistsUnique
  decide

/-! ### Quantum integers -/

/-- The recurrence of the quantum integers in the table. -/
theorem quantumTable_add_two : ∀ n : Fin 12,
    quantumTable ⟨n + 2, by omega⟩ + quantumTable ⟨n, by omega⟩ =
      SpinOne.CellRing.gen * quantumTable ⟨n + 1, by omega⟩ := by
  decide

/-- The quantum integer `[2]` is the number `c`. -/
theorem quantum_two : quantum 4 2 = SpinOne.root := by
  rw [quantum, div_eq_iff (Published5.SuThree.sin_angle_pos 4).ne', root_eq_two_cos,
    Nat.cast_ofNat, Real.sin_two_mul]
  norm_num
  ring

/-- The quantum integers in the table are those of the published connection. -/
theorem value_quantumTable : ∀ (n : ℕ) (h : n < 14), value (quantumTable ⟨n, h⟩) = quantum 4 n
  | 0, _ => (map_zero value).trans (Published5.SuThree.quantum_zero 4).symm
  | 1, _ => (map_one value).trans (Published5.SuThree.quantum_one 4).symm
  | n + 2, h => by
    have e := congrArg value (quantumTable_add_two ⟨n, by omega⟩)
    have q := Published5.SuThree.quantum_add_two 4 n
    rw [map_add, map_mul, value_gen] at e
    simp only [value_quantumTable n, value_quantumTable (n + 1)] at e
    rw [quantum_two] at q
    linear_combination e - q

/-- The quantum integer `[n]` in `ℤ[c]`, for `n < 14`. -/
def integer (n : ℕ) : SpinOne.CellRing :=
  quantumTable (Fin.ofNat 14 n)

/-- The value of a quantum integer. -/
theorem value_integer {n : ℕ} (h : n < 14) : value (integer n) = quantum 4 n := by
  rw [← value_quantumTable n h, integer]
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt h)

/-! ### The Boltzmann weights in `ℤ[c]` -/

/-- The weight of a vertex times `[2]`. -/
def numerator (v : ℕ × ℕ) : SpinOne.CellRing :=
  integer (v.1 + 1) * integer (v.2 + 1) * integer (v.1 + v.2 + 2)

/-- The square of a cell times `[2]²`. -/
def radicand (u v w : ℕ × ℕ) : SpinOne.CellRing :=
  if IsEdge u v ∧ IsEdge v w ∧ IsEdge w u then
    let a := min u.1 (min v.1 w.1)
    let b := min u.2 (min v.2 w.2)
    let c := max (u.1 + u.2) (max (v.1 + v.2) (w.1 + w.2))
    integer (a + 1) * integer (a + 2) * integer (b + 1) * integer (b + 2) *
      integer (c + 1) * integer (c + 2)
  else 0

/-- The weight of a vertex. -/
theorem weight_eq (v : vertices 4) :
    Published5.SuThree.weight 4 v = value (numerator v) / quantum 4 2 := by
  have h := mem_vertices.1 v.2
  rw [numerator, map_mul, map_mul, value_integer (by omega), value_integer (by omega),
    value_integer (by omega), Published5.SuThree.weight]

/-- The cell of three vertices. -/
theorem cell_eq (u v w : vertices 4) :
    Published5.SuThree.cell 4 u v w = √(value (radicand u v w)) / quantum 4 2 := by
  have hu := mem_vertices.1 u.2
  have hv := mem_vertices.1 v.2
  have hw := mem_vertices.1 w.2
  rw [radicand, Published5.SuThree.cell, if_congr (and_iff_right ⟨u.2, v.2, w.2⟩) rfl rfl]
  split_ifs with h
  · simp only [map_mul]
    rw [value_integer (by omega), value_integer (by omega), value_integer (by omega),
      value_integer (by omega), value_integer (by omega), value_integer (by omega)]
  · rw [map_zero, Real.sqrt_zero, zero_div]

/-- The Boltzmann weight of two paths. -/
theorem boltzmann_eq (u v v' w : vertices 4) : Published5.SuThree.boltzmann 4 u v v' w =
    √(value (radicand u v w)) * √(value (radicand u v' w)) /
      (value (numerator u) * value (numerator w)) := by
  have h : quantum 4 2 ≠ 0 := (Published5.SuThree.quantum_pos (by norm_num) (by norm_num)).ne'
  rw [Published5.SuThree.boltzmann, cell_eq, cell_eq, weight_eq, weight_eq]
  field_simp

/-- The published connection times the constant phase, on the cells and on the paths with different
middle vertices. -/
theorem phase_mul_connection {u w v' v : vertices 4} (h : v = v' → IsEdge u v ∧ IsEdge v w) :
    Complex.exp (Real.pi * Complex.I / 21) * Published5.SuThree.connection 4 u w v' v =
      (if v = v' then toComplex ⟨0, 1⟩ else 0) - Published5.SuThree.boltzmann 4 u v v' w := by
  have key : Published5.SuThree.connection 4 u w v' v =
      (if v = v' then Complex.exp (2 * Real.pi * Complex.I / (3 * ((4 : ℕ) + 3))) else 0) -
        Complex.exp (-(Real.pi * Complex.I / (3 * ((4 : ℕ) + 3)))) *
          Published5.SuThree.boltzmann 4 u v v' w := by
    by_cases hc : (Published5.SuThree.square 4).IsCell u w v' v
    · exact Published5.SuThree.connection_apply hc
    rw [Published5.SuThree.connection, if_neg hc]
    rw [Published5.SuThree.isCell_iff] at hc
    have hv : v ≠ v' := by
      rintro rfl
      exact hc ⟨(h rfl).1, (h rfl).2, h rfl⟩
    rw [if_neg hv, Published5.SuThree.boltzmann]
    by_cases h1 : IsEdge u.1 v.1 ∧ IsEdge v.1 w.1
    · rw [Published5.SuThree.cell_eq_zero (v := v'.1) fun h2 => hc ⟨h2.1, h2.2.1, h1⟩]
      simp
    · rw [Published5.SuThree.cell_eq_zero (v := v.1) fun h2 => h1 ⟨h2.1, h2.2.1⟩]
      simp
  have e1 : Complex.exp (Real.pi * Complex.I / 21) *
      Complex.exp (2 * Real.pi * Complex.I / (3 * ((4 : ℕ) + 3))) = toComplex ⟨0, 1⟩ := by
    rw [← Complex.exp_add, toComplex, quadraticAlgebraHom_apply, map_zero, map_one, zero_add,
      one_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp (Real.pi * Complex.I / 21) *
      Complex.exp (-(Real.pi * Complex.I / (3 * ((4 : ℕ) + 3)))) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [key, mul_sub, ← mul_assoc, e2, one_mul, mul_ite, e1, mul_zero]

/-! ### The cells of the table -/

/-- The square of the scale of a cell of the table. -/
def scaleSquare (e e' : Fin 20) : SpinOne.CellRing :=
  scaleTable e * weightTable (targetTable e) * (scaleTable e' * weightTable (sourceTable e'))

/-- A cell of a connection that comes from scaled data. -/
theorem toConnection_W {K L : StringGraph} {R : Type} [CommRing R] {ψ : R →+* ℂ}
    (A : ComplexScaledData ψ K L) (e e' : A.E) : A.toConnection.W e e' = ψ (A.S e e') *
      ((√(ψ (A.Δ e * A.νL (A.t e) * (A.Δ e' * A.νK (A.s e')))).re / (ψ A.k).re : ℝ) : ℂ) :=
  rfl

/-- A cell of the connection of the proofs. -/
theorem conn_W (e e' : Fin 20) :
    conn.W e e' = toComplex (cellTable e e') * (√(value (scaleSquare e e')) : ℝ) := by
  have h1 (e : Fin 20) : toComplex (data.Δ e) = (value (scaleTable e) : ℂ) := toComplex_ofReal _
  have h2 : toComplex (data.νL (data.t e)) = (value (weightTable (targetTable e)) : ℂ) :=
    toComplex_ofReal _
  have h3 : toComplex (data.νK (data.s e')) = (value (weightTable (sourceTable e')) : ℂ) :=
    toComplex_ofReal _
  have h4 : toComplex data.k = 1 := map_one toComplex
  refine (toConnection_W data e e').trans ?_
  rw [map_mul toComplex, map_mul toComplex, map_mul toComplex, h1, h2, h1, h3, h4, scaleSquare]
  simp only [map_mul, Complex.one_re, div_one, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

/-- A sufficient condition, decidable on the coordinates, for an element of `ℤ[c]` not to be
negative. -/
def IsNonneg (x : SpinOne.CellRing) : Prop :=
  x = 0 ∨ IsPos x

/-- The condition `IsNonneg` is decidable. -/
instance : DecidablePred IsNonneg := fun x => by
  unfold IsNonneg
  infer_instance

/-- An element with `IsNonneg` has a real value that is not negative. -/
theorem value_nonneg {x : SpinOne.CellRing} (h : IsNonneg x) : 0 ≤ value x := by
  rcases h with rfl | h
  · rw [map_zero]
  · exact (value_pos h).le

/-- The weights are positive. -/
theorem isPos_numerator : ∀ a : Fin 10,
    IsPos (numerator (upperTable a)) ∧ IsPos (numerator (lowerTable a)) := by
  decide

/-- The cells of the table with equal middle vertices. -/
theorem cellTable_of_eq : ∀ e e' : Fin 20, (sourceTable e).1 < 5 →
    upperTable (sourceTable e') = lowerTable (targetTable e) →
    let u := upperTable (sourceTable e)
    let v := upperTable (sourceTable e')
    let w := lowerTable (targetTable e')
    let r := scaleTable e * weightTable (targetTable e)
    (IsEdge u v ∧ IsEdge v w) ∧ IsNonneg (radicand u v w) ∧ IsNonneg r ∧
      scaleTable e' * weightTable (sourceTable e') = r ∧
      (⟨0, 1⟩ - cellTable e e' * ofReal r) * ofReal (numerator u * numerator w) =
        ofReal (radicand u v w) := by
  decide +kernel

/-- The cells of the table with different middle vertices. -/
theorem cellTable_of_ne : ∀ e e' : Fin 20, (sourceTable e).1 < 5 →
    upperTable (sourceTable e') ≠ lowerTable (targetTable e) →
    let u := upperTable (sourceTable e)
    let v := upperTable (sourceTable e')
    let v' := lowerTable (targetTable e)
    let w := lowerTable (targetTable e')
    let x := (cellTable e e').re.re
    let y := (cellTable e e').re.im
    (cellTable e e').im = 0 ∧ IsNonneg (radicand u v w) ∧ IsNonneg (-x) ∧ IsNonneg (-y) ∧
      x * y = 0 ∧ (x * x + y * y * ⟨-1, 1, 1⟩) * scaleSquare e e' *
        (numerator u * numerator w) * (numerator u * numerator w) =
          radicand u v w * radicand u v' w := by
  decide +kernel

/-- The complex value of an element without `ζ`. -/
theorem toComplex_eq {z : CellRing} (h : z.im = 0) :
    toComplex z = (value z.re.re + value z.re.im * √(value ⟨-1, 1, 1⟩) : ℝ) := by
  rw [toComplex, quadraticAlgebraHom_apply, h, map_zero, zero_mul, add_zero, RingHom.comp_apply,
    halfHom, quadraticAlgebraHom_apply]
  rfl

/-- A number that is not positive is determined by its square. -/
theorem mul_sqrt_eq_neg {x y s d p n : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (hx : 0 ≤ -x) (hy : 0 ≤ -y)
    (hxy : x * y = 0) (h : (x * x + y * y * s) * d * p * p = n) :
    (x + y * √s) * √d = -(√n / p) := by
  have e : (x * x + y * y * s) * d * p * p = ((-x + -y * √s) * p) ^ 2 * d := by
    linear_combination -(y ^ 2 * p ^ 2 * d) * Real.sq_sqrt hs - 2 * √s * p ^ 2 * d * hxy
  rw [← h, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- **The table of the proofs is the published connection of level four, up to a constant phase.**
The vertices of the upper and lower ends form the component of the corners `(0, 1)`, `(0, 0)`,
`(0, 0)` and `(1, 0)`. -/
theorem conn_W_eq (e e' : Fin 20) (h : graph.start (sourceTable e)) :
    conn.W e e' = Complex.exp (Real.pi * Complex.I / 21) *
      Published5.SuThree.connection 4 (upper (sourceTable e)) (lower (targetTable e'))
        (lower (targetTable e)) (upper (sourceTable e')) := by
  have hp := mul_pos (value_pos (isPos_numerator (sourceTable e)).1)
    (value_pos (isPos_numerator (targetTable e')).2)
  rw [conn_W]
  by_cases hd : upperTable (sourceTable e') = lowerTable (targetTable e)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := cellTable_of_eq e e' h hd
    have hd' : upper (sourceTable e') = lower (targetTable e) := Subtype.ext hd
    have key := congrArg toComplex h5
    rw [map_mul, map_sub, map_mul, toComplex_ofReal, toComplex_ofReal, toComplex_ofReal,
      map_mul value (numerator _)] at key
    rw [phase_mul_connection fun _ => h1, if_pos hd', ← hd', boltzmann_eq, scaleSquare, h4,
      map_mul value, Real.sqrt_mul_self (value_nonneg h3), upper, upper, lower,
      Real.mul_self_sqrt (value_nonneg h2), eq_sub_iff_add_eq', ← eq_sub_iff_add_eq,
      Complex.ofReal_div, ← key, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hp.ne')]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cellTable_of_ne e e' h hd
    have hd' : upper (sourceTable e') ≠ lower (targetTable e) :=
      fun h => hd (congrArg Subtype.val h)
    have k3 := value_nonneg h3
    have k4 := value_nonneg h4
    have k5 := congrArg value h5
    have k6 := congrArg value h6
    simp only [map_mul, map_add, map_neg, map_zero] at k3 k4 k5 k6
    rw [phase_mul_connection fun h => absurd h hd', if_neg hd', boltzmann_eq, toComplex_eq h1,
      zero_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul, upper, upper, lower, lower,
      ← Real.sqrt_mul (value_nonneg h2),
      mul_sqrt_eq_neg (value_pos (by decide)).le hp k3 k4 k5 k6]

end SuThree

end Links5
