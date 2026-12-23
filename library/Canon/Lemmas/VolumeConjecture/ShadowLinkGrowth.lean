/-
The exponential growth of the coloured Jones invariants of fundamental shadow links.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.StateSum
import Canon.Lemmas.QuantumGroup.SixJ.HyperbolicGrowth
import Canon.Lemmas.VolumeConjecture.SixjPhase

/-!
# The growth of `|ev_n J_b|` for fundamental shadow links

The square of `J_b` is the product over the vertices of the squares of the quantum `6j`-symbols, as
each triangle coefficient of a vertex is that of the other end of its edge.  So `|ev_n J_b|` is
the product of the `|ev_n|` of the symbols.

## Main results

* `FundamentalShadowLink.coloredJones_sq`: the square as a product over the vertices.
* `FundamentalShadowLink.coloredJonesLeadingAbs_eq`: the leading absolute value.
* `FundamentalShadowLink.tendsto_log_coloredJonesLeadingAbs_sixjTotal`: its growth rate.
-/

open Filter Topology Real Finset QuantumGroup VolumeConjecture
open UpperHalfSpace.TruncatedTetrahedron (IsHyperidealAngles isHyperidealAngles_iff)

noncomputable section

namespace QuantumGroup

/-- The square of the triangle coefficient of natural numbers, in factorials. -/
theorem triangleSqFunction_natCast {t : ℂ} (ht : t ≠ 0) (x y z : ℕ) :
    triangleSqFunction x y z t =
      balancedFactorial (Units.mk0 t ht) (x + y - z) *
        balancedFactorial (Units.mk0 t ht) (x + z - y) *
        balancedFactorial (Units.mk0 t ht) (y + z - x) /
          balancedFactorial (Units.mk0 t ht) (x + y + z + 1) := by
  rw [triangleSqFunction, dif_neg ht, spinTriangleCoefficient, cpow_half_sq]
  simp only [← Nat.cast_add, Nat.floor_sub_natCast, Nat.floor_natCast]

/-- Racah's sum of natural numbers is the symbol of their doubles. -/
theorem racahSumFunction_natCast {t : ℂ} (ht : t ≠ 0) (b : Fin 6 → ℕ) :
    racahSumFunction (fun j => (b j : ℚ)) t = sixJSymbol (Units.mk0 t ht) (2 * b 0) (2 * b 1)
      (2 * b 2) (2 * b 3) (2 * b 4) (2 * b 5) := by
  rw [racahSumFunction, dif_neg ht]
  have h : ∀ x : ℕ, ⌊2 * (x : ℚ)⌋₊ = 2 * x := fun x => by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.floor_natCast]
  simp only [h, sixJSymbol]

/-- The tetrahedral coefficient of doubled colours by the excesses of its four triads. -/
theorem tetrahedralCoefficient_two_mul (q : ℂˣ) (b : Fin 6 → ℕ) :
    let E : ℕ → ℕ → ℕ → ℂ := fun x y z => balancedFactorial q (x + y - z) *
      balancedFactorial q (x + z - y) * balancedFactorial q (y + z - x)
    tetrahedralCoefficient q (2 * b 0) (2 * b 1) (2 * b 2) (2 * b 3) (2 * b 4) (2 * b 5) =
      E (b 0) (b 1) (b 2) * E (b 0) (b 4) (b 5) * E (b 1) (b 3) (b 5) * E (b 2) (b 3) (b 4) /
        (balancedFactorial q (2 * b 0) * balancedFactorial q (2 * b 1) *
          balancedFactorial q (2 * b 2) * balancedFactorial q (2 * b 3) *
          balancedFactorial q (2 * b 4) * balancedFactorial q (2 * b 5)) *
        sixJSymbol q (2 * b 0) (2 * b 1) (2 * b 2) (2 * b 3) (2 * b 4) (2 * b 5) := by
  intro E
  have h3 : ∀ x y z : ℕ, (2 * x + 2 * y + 2 * z) / 2 = x + y + z := fun x y z => by omega
  have h4 : ∀ x y z w : ℕ, (2 * x + 2 * y + 2 * z + 2 * w) / 2 = x + y + z + w :=
    fun x y z w => by omega
  rw [tetrahedralCoefficient]
  congr 2
  simp only [E, racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val, h3, h4]
  rw [show b 0 + b 1 + b 3 + b 4 - (b 0 + b 1 + b 2) = b 3 + b 4 - b 2 by omega,
    show b 0 + b 2 + b 3 + b 5 - (b 0 + b 1 + b 2) = b 3 + b 5 - b 1 by omega,
    show b 1 + b 2 + b 4 + b 5 - (b 0 + b 1 + b 2) = b 4 + b 5 - b 0 by omega,
    show b 0 + b 1 + b 3 + b 4 - (b 0 + b 4 + b 5) = b 1 + b 3 - b 5 by omega,
    show b 0 + b 2 + b 3 + b 5 - (b 0 + b 4 + b 5) = b 2 + b 3 - b 4 by omega,
    show b 1 + b 2 + b 4 + b 5 - (b 0 + b 4 + b 5) = b 1 + b 2 - b 0 by omega,
    show b 0 + b 1 + b 3 + b 4 - (b 1 + b 3 + b 5) = b 0 + b 4 - b 5 by omega,
    show b 0 + b 2 + b 3 + b 5 - (b 1 + b 3 + b 5) = b 0 + b 2 - b 1 by omega,
    show b 1 + b 2 + b 4 + b 5 - (b 1 + b 3 + b 5) = b 2 + b 4 - b 3 by omega,
    show b 0 + b 1 + b 3 + b 4 - (b 2 + b 3 + b 4) = b 0 + b 1 - b 2 by omega,
    show b 0 + b 2 + b 3 + b 5 - (b 2 + b 3 + b 4) = b 0 + b 5 - b 4 by omega,
    show b 1 + b 2 + b 4 + b 5 - (b 2 + b 3 + b 4) = b 1 + b 5 - b 3 by omega]
  ring

/-- Near a point finitely many quantum factorials do not vanish. -/
theorem eventually_balancedFactorial_ne_zero (x : ℂ) (k : ℕ) :
    ∀ᶠ t in 𝓝[≠] x, ∀ ht : t ≠ 0, balancedFactorial (Units.mk0 t ht) k ≠ 0 := by
  have h : ∀ j : ℕ, ∀ᶠ t in 𝓝[≠] x, t ^ (2 * (j + 1)) ≠ 1 := fun j => by
    refine Filter.Eventually.filter_mono (nhdsNE_le_cofinite x) ?_
    rw [eventually_cofinite]
    refine (Polynomial.nthRootsFinset (2 * (j + 1)) (1 : ℂ)).finite_toSet.subset fun t ht => ?_
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at ht
    simp [ht]
  filter_upwards [(eventually_all_finset (insert 0 (range k))).2 fun j _ => h j] with t hj ht
  have hne : ∀ j ∈ insert 0 (range k), t ^ (j + 1) - (t ^ (j + 1))⁻¹ ≠ 0 := fun j hjk h0 => by
    refine hj j hjk ?_
    rw [mul_comm 2, pow_mul, sq]
    nth_rewrite 2 [sub_eq_zero.1 h0]
    exact mul_inv_cancel₀ (pow_ne_zero _ ht)
  have h1 : t - t⁻¹ ≠ 0 := by simpa using hne 0 (mem_insert_self ..)
  rw [balancedFactorial_mk0_eq ht h1, Finset.prod_ne_zero_iff]
  exact fun j hjk => div_ne_zero (hne j (mem_insert_of_mem hjk)) h1

end QuantumGroup

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- A product over the ends of a function with equal values at the two ends of each edge. -/
theorem prod_ends_eq_prod_edges_sq {M : Type*} [CommMonoid M] {a : Fin g × Fin 4 → M}
    (h : ∀ e, a (D.partner e) = a e) :
    ∏ e, a e = ∏ e ∈ univ.filter fun e => toLex e < toLex (D.partner e), a e ^ 2 := by
  rw [← prod_filter_mul_prod_filter_not univ fun e => toLex e < toLex (D.partner e)]
  simp only [sq, prod_mul_distrib]
  congr 1
  refine prod_nbij' D.partner D.partner (fun e he => ?_) (fun e he => ?_)
    (fun e _ => D.partner_partner e) (fun e _ => D.partner_partner e) fun e _ => (h e).symm
  · simp only [mem_filter, mem_univ, true_and, D.partner_partner] at he ⊢
    exact lt_of_le_of_ne (not_lt.1 he) (fun he' => D.partner_ne e (toLex.injective he'))
  · simp only [mem_filter, mem_univ, true_and, D.partner_partner] at he ⊢
    exact he.asymm

/-- **The square of the invariant** is the product over the vertices of the squares of the
`6j`-symbols. -/
theorem coloredJones_sq {t : ℂ} (ht : t ≠ 0) {b : ConnectedComponents D.link → ℕ}
    (hadm : ∀ v, IsAdmissibleSpinTuple fun j => (b (D.strand v j) : ℚ))
    (hnz : ∀ v j, balancedFactorial (Units.mk0 t ht) (2 * b (D.strand v j)) ≠ 0) :
    D.coloredJones (fun c => 2 * b c) t ^ 2 =
      ∏ v, (racahSumFunction (fun j => (b (D.strand v j) : ℚ)) t ^ 2 *
        (triangleSqFunction (b (D.strand v 0)) (b (D.strand v 1)) (b (D.strand v 2)) t *
          triangleSqFunction (b (D.strand v 0)) (b (D.strand v 4)) (b (D.strand v 5)) t *
          triangleSqFunction (b (D.strand v 3)) (b (D.strand v 1)) (b (D.strand v 5)) t *
          triangleSqFunction (b (D.strand v 3)) (b (D.strand v 4)) (b (D.strand v 2)) t)) := by
  set F : ℕ → ℂ := balancedFactorial (Units.mk0 t ht)
  set E : ℕ → ℕ → ℕ → ℂ := fun x y z => F (x + y - z) * F (x + z - y) * F (y + z - x) with hE
  set c₁ : Fin g × Fin 4 → ℕ := fun e => b (D.strand e.1 (cornerStrands e.2).1) with hc₁
  set c₂ : Fin g × Fin 4 → ℕ := fun e => b (D.strand e.1 (cornerStrands e.2).2.1) with hc₂
  set c₃ : Fin g × Fin 4 → ℕ := fun e => b (D.strand e.1 (cornerStrands e.2).2.2) with hc₃
  set a : Fin g × Fin 4 → ℂ := fun e => F (2 * c₁ e) * F (2 * c₂ e) * F (2 * c₃ e) /
    (F (c₁ e + c₂ e + c₃ e + 1) * E (c₁ e) (c₂ e) (c₃ e)) with ha
  have hsym : ∀ e, a (D.partner e) = a e := by
    let φ : Multiset ℕ → ℂ := fun m => (m.map fun x => F (2 * x)).prod /
      (F (m.sum + 1) * (m.map fun x => F (m.sum - 2 * x)).prod)
    have hφ : ∀ e, a e = φ ((D.endComponents e).map b) := fun e => by
      simp only [φ, D.endComponents_eq, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, ← add_assoc, ha, hE, hc₁, hc₂, hc₃]
      generalize b (D.strand e.1 (cornerStrands e.2).1) = x,
        b (D.strand e.1 (cornerStrands e.2).2.1) = y, b (D.strand e.1 (cornerStrands e.2).2.2) = z
      rw [show x + y + z - 2 * x = y + z - x by omega, show x + y + z - 2 * y = x + z - y by omega,
        show x + y + z - 2 * z = x + y - z by omega]
      ring
    exact fun e => by rw [hφ, hφ, D.endComponents_partner]
  have hedge : ∀ e, (trihedralCoefficient (Units.mk0 t ht) (2 * c₁ e) (2 * c₂ e)
      (2 * c₃ e))⁻¹ ^ 2 = a e ^ 2 := fun e => by
    simp only [trihedralCoefficient, ha, hE]
    generalize c₁ e = x, c₂ e = y, c₃ e = z
    rw [show (2 * x + 2 * y + 2 * z) / 2 = x + y + z by omega,
      show (2 * x + 2 * y - 2 * z) / 2 = x + y - z by omega,
      show (2 * y + 2 * z - 2 * x) / 2 = y + z - x by omega,
      show (2 * z + 2 * x - 2 * y) / 2 = x + z - y by omega]
    simp only [F, inv_div, div_pow, mul_pow, ← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]
    ring
  have hadm' : ∀ v, IsAdmissibleSpinTuple fun j =>
      (((2 * b (D.strand v j) : ℕ)) : ℚ) / 2 := fun v => by
    have : (fun j => (((2 * b (D.strand v j) : ℕ)) : ℚ) / 2) =
        fun j => (b (D.strand v j) : ℚ) := funext fun j => by push_cast; ring
    rw [this]; exact hadm v
  rw [D.coloredJones_eq ht hadm', mul_pow, ← prod_pow, ← prod_pow,
    prod_congr rfl fun e _ => hedge e, ← D.prod_ends_eq_prod_edges_sq hsym,
    Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  rw [tetrahedralCoefficient_two_mul _ fun j => b (D.strand v j),
    racahSumFunction_natCast ht fun j => b (D.strand v j), triangleSqFunction_natCast ht,
    triangleSqFunction_natCast ht, triangleSqFunction_natCast ht, triangleSqFunction_natCast ht]
  simp only [Fin.prod_univ_four, ha, hE, hc₁, hc₂, hc₃, cornerStrands, Matrix.cons_val]
  have hn : ∀ j, F (2 * b (D.strand v j)) ≠ 0 := hnz v
  generalize hx : (fun j => b (D.strand v j)) = x at hn ⊢
  have hx' : ∀ j, b (D.strand v j) = x j := congrFun hx
  simp only [hx'] at hn ⊢
  generalize sixJSymbol (Units.mk0 t ht) (2 * x 0) (2 * x 1) (2 * x 2) (2 * x 3) (2 * x 4)
    (2 * x 5) = S
  rw [show x 3 + x 1 - x 5 = x 1 + x 3 - x 5 by omega,
    show x 3 + x 5 - x 1 = x 3 + x 5 - x 1 by omega,
    show x 3 + x 1 + x 5 = x 1 + x 3 + x 5 by omega,
    show x 3 + x 4 + x 2 = x 2 + x 3 + x 4 by omega,
    show x 3 + x 2 - x 4 = x 2 + x 3 - x 4 by omega,
    show x 4 + x 2 - x 3 = x 2 + x 4 - x 3 by omega]
  have key : ∀ (e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ p : ℂ), p ≠ 0 →
      (e₀ * e₁ * e₂ * e₃ / p * S) ^ 2 * (p * p / ((h₀ * e₀) * (h₁ * e₁) * (h₂ * e₂) * (h₃ * e₃))) =
        S ^ 2 * (e₀ / h₀ * (e₁ / h₁) * (e₂ / h₂) * (e₃ / h₃)) := fun e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ p hp => by
    calc _ = S ^ 2 * (p * p / (p * p)) * ((e₀ * e₀ * e₀⁻¹) / h₀ * ((e₁ * e₁ * e₁⁻¹) / h₁) *
          ((e₂ * e₂ * e₂⁻¹) / h₂) * ((e₃ * e₃ * e₃⁻¹) / h₃)) := by ring
      _ = _ := by simp only [mul_self_mul_inv, div_self (mul_ne_zero hp hp), mul_one]
  have := key (E (x 0) (x 1) (x 2)) (E (x 0) (x 4) (x 5)) (E (x 1) (x 3) (x 5))
    (E (x 2) (x 3) (x 4)) (F (x 0 + x 1 + x 2 + 1)) (F (x 0 + x 4 + x 5 + 1))
    (F (x 1 + x 3 + x 5 + 1)) (F (x 2 + x 3 + x 4 + 1))
    (F (2 * x 0) * F (2 * x 1) * F (2 * x 2) * F (2 * x 3) * F (2 * x 4) * F (2 * x 5))
    (by simp [hn])
  simp only [hE] at this
  linear_combination this

/-- The invariant is meromorphic at `exp (πi/n)` if the sums of the `6j`-symbols are. -/
theorem meromorphicAt_coloredJones {n : ℕ} (hn : 2 ≤ n) {b : ConnectedComponents D.link → ℕ}
    (hadm : ∀ v, IsAdmissibleSpinTuple fun j => (b (D.strand v j) : ℚ))
    (hS : ∀ v, MeromorphicAt (racahSumFunction fun j => (b (D.strand v j) : ℚ)) (halfRoot n)) :
    MeromorphicAt (D.coloredJones fun c => 2 * b c) (halfRoot n) := by
  set P : ℕ → ℂ → ℂ := fun k t => ∏ j ∈ range k, quantumQuotient (j + 1) t
  set c : Fin g → Fin 6 → ℕ := fun v j => 2 * b (D.strand v j) with hc
  set T : Fin g → Fin 4 → ℕ := fun v =>
    racahFaceSum (c v 0) (c v 1) (c v 2) (c v 3) (c v 4) (c v 5)
  set Q : Fin g → Fin 3 → ℕ := fun v =>
    racahQuadSum (c v 0) (c v 1) (c v 2) (c v 3) (c v 4) (c v 5)
  set C : Fin g × Fin 4 → ℕ × ℕ × ℕ := fun e =>
    (c e.1 (cornerStrands e.2).1, c e.1 (cornerStrands e.2).2.1, c e.1 (cornerStrands e.2).2.2)
  have hP : ∀ k, MeromorphicAt (P k) (halfRoot n) := fun k =>
    (Finset.analyticAt_fun_prod _ fun j _ => analyticAt_quantumQuotient hn _).meromorphicAt
  have hev : (D.coloredJones fun c => 2 * b c) =ᶠ[𝓝[≠] halfRoot n] fun t =>
      (∏ v, (∏ i, ∏ j, P (Q v j - T v i) t) /
        (P (c v 0) t * P (c v 1) t * P (c v 2) t * P (c v 3) t * P (c v 4) t * P (c v 5) t) *
          racahSumFunction (fun j => (b (D.strand v j) : ℚ)) t) *
        ∏ e ∈ univ.filter fun e => toLex e < toLex (D.partner e),
          (let (x, y, z) := C e
           (-1 : ℂ) ^ ((x + y + z) / 2) * (P ((x + y + z) / 2 + 1) t * P ((x + y - z) / 2) t *
            P ((y + z - x) / 2) t * P ((z + x - y) / 2) t) / (P x t * P y t * P z t))⁻¹ := by
    filter_upwards [eventually_ne_zero_and_sub_inv hn] with t ⟨h0, h1⟩
    have hadm' : ∀ v, IsAdmissibleSpinTuple fun j => ((c v j : ℕ) : ℚ) / 2 := fun v => by
      have : (fun j => ((c v j : ℕ) : ℚ) / 2) = fun j => (b (D.strand v j) : ℚ) :=
        funext fun j => by simp [hc]
      rw [this]; exact hadm v
    rw [D.coloredJones_eq h0 hadm']
    simp only [tetrahedralCoefficient, trihedralCoefficient, balancedFactorial_mk0_eq h0 h1,
      racahSumFunction_natCast h0, P, T, Q, C, c]
  rw [MeromorphicAt.meromorphicAt_congr hev]
  fun_prop

/-- **The leading absolute value** is the product of those of the `6j`-symbols. -/
theorem coloredJonesLeadingAbs_eq {n : ℕ} (hn : 2 ≤ n) {b : ConnectedComponents D.link → ℕ}
    (hadm : ∀ v, IsAdmissibleSpinTuple fun j => (b (D.strand v j) : ℚ))
    (hS : ∀ v, meromorphicOrderAt (racahSumFunction fun j => (b (D.strand v j) : ℚ))
      (halfRoot n) = 1)
    (hT : ∀ v (i : Fin 4), meromorphicOrderAt
      (triangleSqFunction (b (D.strand v (![0, 0, 3, 3] i))) (b (D.strand v (![1, 4, 1, 4] i)))
        (b (D.strand v (![2, 5, 5, 2] i)))) (halfRoot n) = -1) :
    D.coloredJonesLeadingAbs n (fun c => 2 * b c) =
      ∏ v, sixJLeadingAbs n fun j => (b (D.strand v j) : ℚ) := by
  have hmS : ∀ v, MeromorphicAt (racahSumFunction fun j => (b (D.strand v j) : ℚ)) (halfRoot n) :=
    fun v => meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hS]; decide)
  set τ : Fin g → Fin 4 → ℂ → ℂ := fun v i =>
    triangleSqFunction (b (D.strand v (![0, 0, 3, 3] i))) (b (D.strand v (![1, 4, 1, 4] i)))
      (b (D.strand v (![2, 5, 5, 2] i)))
  have hmT : ∀ v i, MeromorphicAt (τ v i) (halfRoot n) := fun v i =>
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hT]; decide)
  set f := D.coloredJones fun c => 2 * b c with hfdef
  set s := sqrtNearRoot n with hsdef
  set p := Complex.exp (2 * Real.pi * Complex.I / n) with hpdef
  have hf : MeromorphicAt (fun q => f (s q)) p :=
    meromorphicAt_comp_sqrtNearRoot (D.meromorphicAt_coloredJones hn hadm hmS)
  have hcS : ∀ v, MeromorphicAt
      (fun q => racahSumFunction (fun j => (b (D.strand v j) : ℚ)) (s q)) p :=
    fun v => meromorphicAt_comp_sqrtNearRoot (hmS v)
  have hcT : ∀ v i, MeromorphicAt (fun q => τ v i (s q)) p :=
    fun v i => meromorphicAt_comp_sqrtNearRoot (hmT v i)
  have hsq : (fun t => f t ^ 2) =ᶠ[𝓝[≠] halfRoot n] fun t =>
      ∏ v, (racahSumFunction (fun j => (b (D.strand v j) : ℚ)) t ^ 2 * ∏ i, τ v i t) := by
    have h : ∀ᶠ t in 𝓝[≠] halfRoot n, ∀ v j, ∀ ht : t ≠ 0,
        balancedFactorial (Units.mk0 t ht) (2 * b (D.strand v j)) ≠ 0 :=
      eventually_all.2 fun v => eventually_all.2 fun j => eventually_balancedFactorial_ne_zero _ _
    filter_upwards [h, eventually_ne_zero_and_sub_inv hn] with t h ⟨h0, _⟩
    rw [hfdef, D.coloredJones_sq h0 hadm fun v j => h v j h0]
    simp [τ, Fin.prod_univ_four]
  have hmv : ∀ v, MeromorphicAt (fun q =>
      racahSumFunction (fun j => (b (D.strand v j) : ℚ)) (s q) ^ 2 * ∏ i, τ v i (s q)) p :=
    fun v => ((hcS v).fun_pow 2).fun_mul (MeromorphicAt.fun_prod fun i _ => hcT v i)
  have hnorm : ‖meromorphicTrailingCoeffAt (fun q => f (s q)) p‖ =
      ∏ v, sixJLeadingAbs n fun j => (b (D.strand v j) : ℚ) := by
    have h := meromorphicTrailingCoeffAt_congr_nhdsNE (hsq.comp_tendsto (tendsto_sqrtNearRoot n))
    simp only [Function.comp_def, ← hsdef, ← hpdef] at h
    rw [hf.meromorphicTrailingCoeffAt_fun_pow,
      meromorphicTrailingCoeffAt_fun_prod fun v _ => hmv v] at h
    refine (pow_left_inj₀ (norm_nonneg _) ?_ two_ne_zero).1 ?_
    · exact prod_nonneg fun v _ => by unfold sixJLeadingAbs; positivity
    rw [← norm_pow, h, norm_prod, ← prod_pow]
    refine prod_congr rfl fun v _ => ?_
    rw [((hcS v).fun_pow 2).meromorphicTrailingCoeffAt_fun_mul
      (MeromorphicAt.fun_prod fun i _ => hcT v i), (hcS v).meromorphicTrailingCoeffAt_fun_pow,
      meromorphicTrailingCoeffAt_fun_prod fun i _ => hcT v i]
    simp [sixJLeadingAbs_eq n (hadm v), τ, hsdef, hpdef, Fin.prod_univ_four, mul_pow,
      Real.sq_sqrt (norm_nonneg _)]
  rw [coloredJonesLeadingAbs, ← hfdef]
  exact hnorm

/-- Near `0` the six angles at each vertex have the hyperideal shape. -/
theorem eventually_isHyperidealAngles :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ v,
      IsHyperidealAngles fun j => π * a (D.strand v j) := by
  refine eventually_all.2 fun v => ?_
  simp only [isHyperidealAngles_iff]
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)) <;>
    exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually (Iio_mem_nhds Real.pi_pos)

/-- **The growth of `|ev_n J_b|`**: colours `bⁿ` with `bⁿ / n → (1 + a) / 2`, for angles `π a` of
the hyperideal shape at each vertex. -/
theorem tendsto_log_coloredJonesLeadingAbs_sixjTotal {a : ConnectedComponents D.link → ℝ}
    (ha : ∀ v, IsHyperidealAngles fun j => π * a (D.strand v j))
    {b : ℕ → ConnectedComponents D.link → ℕ}
    (hb : ∀ c, Tendsto (fun n : ℕ => (b n c : ℝ) / n) atTop (𝓝 ((1 + a c) / 2))) :
    (∀ᶠ n : ℕ in atTop, D.coloredJonesLeadingAbs n (fun c => 2 * b n c) ≠ 0) ∧
      Tendsto (fun n : ℕ => 2 * π / n * log (D.coloredJonesLeadingAbs n fun c => 2 * b n c))
        atTop (𝓝 (∑ v, 2 * sixjTotal fun j => π * a (D.strand v j))) := by
  classical
  set θ : Fin g → Fin 6 → ℝ := fun v j => (1 + a (D.strand v j)) / 2 with hθ
  have hangle : ∀ v j, 2 * π * (θ v j - 1 / 2) = π * a (D.strand v j) := fun v j => by
    simp only [hθ]; ring
  have htriad : ∀ v, IsHyperidealTriad (θ v 0) (θ v 1) (θ v 2) ∧
      IsHyperidealTriad (θ v 0) (θ v 4) (θ v 5) ∧ IsHyperidealTriad (θ v 3) (θ v 1) (θ v 5) ∧
      IsHyperidealTriad (θ v 3) (θ v 4) (θ v 2) := fun v => by
    obtain ⟨h1, h2, h3, h4⟩ := isHyperidealAngles_iff.1 (ha v)
    have e : ∀ j, |θ v j - 1 / 2| = |π * a (D.strand v j)| / (2 * π) := fun j => by
      rw [← hangle, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
        mul_div_cancel_left₀ _ (by positivity)]
    simp only [IsHyperidealTriad, e, ← add_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  -- eventually the colours are admissible at each vertex
  have hev : ∀ v, ∀ᶠ n in atTop,
      IsAdmissibleSpinTuple fun j => (b n (D.strand v j) : ℚ) := fun v => by
    have tri : ∀ i j k, IsHyperidealTriad (θ v i) (θ v j) (θ v k) →
        ∀ᶠ n in atTop, IsAdmissibleSpinTriple (b n (D.strand v i) : ℚ) (b n (D.strand v j))
          (b n (D.strand v k)) := fun i j k h => by
      obtain ⟨-, -, ⟨hz, -⟩, ⟨hy, -⟩, hx, -⟩ := h.bounds
      have le : ∀ p q r, 0 < θ v p + θ v q - θ v r → ∀ᶠ n in atTop,
          b n (D.strand v r) ≤ b n (D.strand v p) + b n (D.strand v q) := fun p q r hpos => by
        filter_upwards [(tendsto_order.1 (((hb (D.strand v p)).add (hb (D.strand v q))).sub
          (hb (D.strand v r)))).1 0 hpos, eventually_gt_atTop 0] with n hn hn0
        rw [← add_div, ← sub_div, lt_div_iff₀ (by exact_mod_cast hn0), zero_mul, sub_pos] at hn
        exact_mod_cast hn.le
      filter_upwards [le i j k hz, le i k j hy, le j k i hx] with n h1 h2 h3
      exact ⟨⟨2 * b n (D.strand v i), 2 * b n (D.strand v j), 2 * b n (D.strand v k),
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩,
        by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
        b n (D.strand v i) + b n (D.strand v j) + b n (D.strand v k), by push_cast; ring⟩
    obtain ⟨t1, t2, t3, t4⟩ := htriad v
    filter_upwards [tri _ _ _ t1, tri _ _ _ t2, tri _ _ _ t3, tri _ _ _ t4] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  set B : Fin g → ℕ → Fin 6 → ℚ := fun v n =>
    if IsAdmissibleSpinTuple (fun j => (b n (D.strand v j) : ℚ)) then
      fun j => (b n (D.strand v j) : ℚ) else 0 with hB
  have hBadm : ∀ v n, IsAdmissibleSpinTuple (B v n) := fun v n => by
    simp only [hB]
    split_ifs with h
    · exact h
    · have : IsAdmissibleSpinTriple 0 0 0 :=
        ⟨⟨0, 0, 0, by simp, by simp, by simp⟩, by simp, by simp, by simp, 0, by simp⟩
      exact ⟨this, this, this, this⟩
  have hBeq : ∀ v, ∀ᶠ n in atTop, B v n = fun j => (b n (D.strand v j) : ℚ) := fun v =>
    (hev v).mono fun n h => if_pos h
  have hBlim : ∀ v j, Tendsto (fun n : ℕ => (B v n j : ℝ) / n) atTop (𝓝 (θ v j)) := fun v j =>
    (hb (D.strand v j)).congr' ((hBeq v).mono fun n h => by simp [h])
  have hvert : ∀ v,
      (∀ᶠ n : ℕ in atTop, meromorphicOrderAt (racahSumFunction fun j => (b n (D.strand v j) : ℚ))
          (halfRoot n) = 1 ∧ ∀ i : Fin 4, meromorphicOrderAt
        (triangleSqFunction (b n (D.strand v (![0, 0, 3, 3] i)))
          (b n (D.strand v (![1, 4, 1, 4] i))) (b n (D.strand v (![2, 5, 5, 2] i))))
          (halfRoot n) = -1) ∧
      (∀ᶠ n : ℕ in atTop, 0 < sixJLeadingAbs n fun j => (b n (D.strand v j) : ℚ)) ∧
      Tendsto (fun n : ℕ => 2 * π / n * log (sixJLeadingAbs n fun j => (b n (D.strand v j) : ℚ)))
        atTop (𝓝 (2 * sixjTotal fun j => π * a (D.strand v j))) := fun v => by
    obtain ⟨t1, t2, t3, t4⟩ := htriad v
    have hM := isGreatest_quantumSixjExponent (θ := θ v) (by simp only [hangle]; exact ha v)
      rfl rfl
    obtain ⟨hS, hL⟩ := tendsto_log_sixJLeadingAbs_of_isGreatest t1 t2 t3 t4
      (fun n _ => hBadm v n) (hBlim v) rfl rfl hM
    rw [← sixjVolumeSum_eq, ← mul_add] at hL
    simp only [hangle] at hL
    have T1 := (tendsto_log_sqrt_triangleSq (fun n _ => (hBadm v n).1) (hBlim v 0) (hBlim v 1)
      (hBlim v 2) t1).1
    have T2 := (tendsto_log_sqrt_triangleSq (fun n _ => (hBadm v n).2.1) (hBlim v 0) (hBlim v 4)
      (hBlim v 5) t2).1
    have T3 := (tendsto_log_sqrt_triangleSq (fun n _ => (hBadm v n).2.2.1) (hBlim v 3) (hBlim v 1)
      (hBlim v 5) t3).1
    have T4 := (tendsto_log_sqrt_triangleSq (fun n _ => (hBadm v n).2.2.2) (hBlim v 3) (hBlim v 4)
      (hBlim v 2) t4).1
    refine ⟨?_, ?_, hL.congr' ((hBeq v).mono fun n h => by simp only [h])⟩
    · filter_upwards [hS, T1, T2, T3, T4, hBeq v] with n h ⟨h1, _⟩ ⟨h2, _⟩ ⟨h3, _⟩ ⟨h4, _⟩ e
      rw [e] at h h1 h2 h3 h4
      refine ⟨h, fun i => ?_⟩
      fin_cases i
      exacts [h1, h2, h3, h4]
    · filter_upwards [hS, T1, T2, T3, T4, hBeq v] with n h ⟨o1, h1⟩ ⟨o2, h2⟩ ⟨o3, h3⟩ ⟨o4, h4⟩ e
      rw [← e, sixJLeadingAbs_eq_two_mul (hBadm v n) h o1 o2 o3 o4, halfRoot]
      refine mul_pos two_pos (mul_pos
        (norm_pos_iff.2 (MeromorphicAt.meromorphicTrailingCoeffAt_ne_zero ?_ ?_))
        (mul_pos (mul_pos (mul_pos h1 h2) h3) h4))
      · exact meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [h]; decide)
      · rw [h]; decide
  have heq : ∀ᶠ n : ℕ in atTop, D.coloredJonesLeadingAbs n (fun c => 2 * b n c) =
      ∏ v, sixJLeadingAbs n fun j => (b n (D.strand v j) : ℚ) := by
    filter_upwards [eventually_ge_atTop 2, eventually_all.2 hev,
      eventually_all.2 fun v => (hvert v).1] with n hn h h'
    exact D.coloredJonesLeadingAbs_eq hn h (fun v => (h' v).1) fun v => (h' v).2
  have hpos := eventually_all.2 fun v => (hvert v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [heq, hpos] with n e hp
    rw [e]
    exact (prod_pos fun v _ => hp v).ne'
  · have h := tendsto_finsetSum univ fun v _ => (hvert v).2.2
    refine h.congr' ?_
    filter_upwards [heq, hpos] with n e hp
    rw [e, Real.log_prod fun v _ => (hp v).ne', mul_sum]

end FundamentalShadowLink
