import Canon.Lemmas.Subfactor.Connection.Basic
import Canon.SmallIndexSubfactors.BiunitaryConnection

/-!
# The biunitary connections of the constructions of subfactors

The constructions of subfactors work with connections `Subfactor.Connection K L` between an upper
graph `K` and a lower graph `L`, whose cells are named by their two vertical edges. The initial and
the other vertices of `K` and of `L` are the vertices of a square of four graphs. When no two
vertical edges have the same ends, the values of the connection on the cells of this square are a
biunitary connection in the official sense.

## Main definitions and results

* `Published3.Links.ConnectionSquare.square`: the square of four graphs of a connection.
* `Published3.Links.ConnectionSquare.cells`: the values on its cells.
* `Published3.Links.ConnectionSquare.isBiunitary`: the values are a biunitary connection.
-/

open SmallIndexSubfactors Subfactor
open scoped ComplexConjugate

noncomputable section

namespace Published3.Links.ConnectionSquare

variable {K L : StringGraph} (γ : Connection K L)

/-- The square of a connection: the initial and the other vertices of the upper graph and those of
the lower graph, with the edges of the two graphs and the vertical edges. -/
def square : Square {a // K.start a} {a // ¬ K.start a} {b // L.start b} {b // ¬ L.start b} where
  top x y := K.adj x y
  left x z := ∃ e, γ.s e = x ∧ γ.t e = z
  right y u := ∃ e, γ.s e = y ∧ γ.t e = u
  bottom z u := L.adj z u
  wX x := K.μ x
  wY y := K.μ y
  wZ z := L.μ z
  wU u := L.μ u

/-- The values of a connection on the cells of its square: the value at four vertices is that of the
cell with the vertical edges from `x` to `z` and from `y` to `u`. -/
def cells : Cells {a // K.start a} {a // ¬ K.start a} {b // L.start b} {b // ¬ L.start b} :=
  fun x u z y => ∑ e, ∑ e', if (γ.s e = x ∧ γ.t e = z) ∧ γ.s e' = y ∧ γ.t e' = u
    then γ.W e e' else 0

/-- A sum over the vertices of one class and over the edges that start there. -/
theorem sum_sum_ite {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] {p : A → Prop}
    [DecidablePred p] (f : E → A) (q : E → Prop) [DecidablePred q] (F : E → ℂ)
    (hq : ∀ e, q e → p (f e)) :
    ∑ a : {a // p a}, ∑ e, (if f e = a ∧ q e then F e else 0) = ∑ e, if q e then F e else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : q e
  · rw [Finset.sum_eq_single ⟨f e, hq e he⟩
      (fun a _ ha => if_neg fun h => ha (Subtype.ext h.1.symm))
      fun h => absurd (Finset.mem_univ _) h]
    simp [he]
  · simp [he]

/-- The product of two sums over the edges with a property that at most one edge has. -/
theorem sum_ite_mul_conj {E : Type*} [Fintype E] [DecidableEq E] {P : E → Prop} [DecidablePred P]
    (hP : ∀ e e', P e → P e' → e = e') (f g : E → ℂ) :
    (∑ e, if P e then f e else 0) * conj (∑ e, if P e then g e else 0) =
      ∑ e, if P e then f e * conj (g e) else 0 := by
  by_cases h : ∃ e, P e
  · obtain ⟨e₀, h₀⟩ := h
    have hiff : ∀ e, P e ↔ e = e₀ := fun e => ⟨fun he => hP e e₀ he h₀, fun he => he ▸ h₀⟩
    simp [hiff]
  · have hno : ∀ e, ¬ P e := fun e he => h ⟨e, he⟩
    simp [hno]

variable {γ} {x x' : {a // K.start a}} {y y' : {a // ¬ K.start a}} {z z' : {b // L.start b}}
  {u u' : {b // ¬ L.start b}} {e : γ.E}

/-- Reading the cell from the right, with the weights as products of square roots. -/
theorem W_flip (e e' : γ.E) : γ.W e' e =
    (√(K.μ (γ.s e)) * √(L.μ (γ.t e')) / (√(K.μ (γ.s e')) * √(L.μ (γ.t e))) : ℝ) *
      conj (γ.W e e') := by
  rw [γ.flip e e', Real.sqrt_div (mul_nonneg (K.μ_pos _).le (L.μ_pos _).le),
    Real.sqrt_mul (K.μ_pos _).le, Real.sqrt_mul (K.μ_pos _).le]

/-- The product of the factors of two cells with a common edge. -/
theorem sqrt_mul_sqrt {a a' b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (√a * √b / (√c * √d)) * (√a' * √b / (√c * √d)) = √a * √a' / (c * d) * b := by
  have h1 : √a * √b * (√a' * √b) = √a * √a' * b := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hb.le]
  have h2 : √c * √d * (√c * √d) = c * d := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hc.le, Real.mul_self_sqrt hd.le]
  rw [div_mul_div_comm, h1, h2]
  ring

/-- The products of the values of two cells with a common left edge, read from the right. -/
theorem conj_W_mul_W {e₁ e₂ : γ.E} (e : γ.E) (ht : γ.t e₁ = γ.t e₂) :
    conj (γ.W e e₁) * γ.W e e₂ =
      ((√(K.μ (γ.s e₁)) * √(K.μ (γ.s e₂)) / (K.μ (γ.s e) * L.μ (γ.t e₁)) : ℝ) : ℂ) *
        (L.μ (γ.t e) * (γ.W e₁ e * conj (γ.W e₂ e))) := by
  have key := congrArg (fun r : ℝ => (r : ℂ)) (sqrt_mul_sqrt (a := K.μ (γ.s e₁))
    (a' := K.μ (γ.s e₂)) (L.μ_pos (γ.t e)) (K.μ_pos (γ.s e)) (L.μ_pos (γ.t e₁)))
  simp only [Complex.ofReal_mul] at key
  rw [W_flip e₁ e, W_flip e₂ e, map_mul, Complex.conj_ofReal, Complex.conj_conj, ← ht]
  linear_combination (γ.W e₁ e * conj (γ.W e₂ e)) * key

/-- The products of the values of two cells with a common right edge, read from the left. -/
theorem W_mul_conj_W {e₁ e₂ : γ.E} (e : γ.E) (hs : γ.s e₁ = γ.s e₂) :
    γ.W e₂ e * conj (γ.W e₁ e) =
      ((√(L.μ (γ.t e₁)) * √(L.μ (γ.t e₂)) / (K.μ (γ.s e₁) * L.μ (γ.t e)) : ℝ) : ℂ) *
        (K.μ (γ.s e) * (γ.W e e₁ * conj (γ.W e e₂))) := by
  have key := congrArg (fun r : ℝ => (r : ℂ)) (sqrt_mul_sqrt (a := L.μ (γ.t e₁))
    (a' := L.μ (γ.t e₂)) (K.μ_pos (γ.s e)) (K.μ_pos (γ.s e₁)) (L.μ_pos (γ.t e)))
  simp only [Complex.ofReal_mul] at key
  rw [W_flip e e₁, W_flip e e₂, map_mul, Complex.conj_ofReal, Complex.conj_conj, ← hs,
    mul_comm (√(K.μ (γ.s e))), mul_comm (√(K.μ (γ.s e)))]
  linear_combination (γ.W e e₁ * conj (γ.W e e₂)) * key

/-- A complex number that becomes `1` or `0` after multiplication by `√a * √a' / b`. -/
theorem eq_ite_of_mul {P Q : Prop} [Decidable P] [Decidable Q] {a a' b : ℝ} (ha : 0 < a)
    (ha' : 0 < a') (hb : 0 < b) (hPQ : P ↔ Q) (hQ : Q → a = a') {S : ℂ}
    (h : ((√a * √a' / b : ℝ) : ℂ) * S = if P then 1 else 0) :
    S = if Q then ((b / a : ℝ) : ℂ) else 0 := by
  have hc : ((√a * √a' / b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (div_pos (mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 ha')) hb).ne'
  refine mul_left_cancel₀ hc (h.trans ?_)
  by_cases hq : Q
  · rw [if_pos (hPQ.2 hq), if_pos hq, ← hQ hq, Real.mul_self_sqrt ha.le, ← Complex.ofReal_mul,
      div_mul_div_cancel₀ hb.ne', div_self ha.ne', Complex.ofReal_one]
  · rw [if_neg fun hp => hq (hPQ.1 hp), if_neg hq, mul_zero]

variable (h : Function.Injective fun e => (γ.s e, γ.t e))

include h

/-- The value of a cell with a given left edge. -/
theorem cells_left (hx : γ.s e = x) (hz : γ.t e = z) :
    cells γ x u z y = ∑ e', if γ.s e' = y ∧ γ.t e' = u then γ.W e e' else 0 := by
  refine (Finset.sum_eq_single e (fun e₁ _ he => Finset.sum_eq_zero fun e' _ => if_neg fun hh =>
    he (h (Prod.ext (hh.1.1.trans hx.symm) (hh.1.2.trans hz.symm)))) fun h =>
      absurd (Finset.mem_univ _) h).trans ?_
  simp [hx, hz]

/-- The value of a cell with a given right edge. -/
theorem cells_right (hy : γ.s e = y) (hu : γ.t e = u) :
    cells γ x u z y = ∑ e', if γ.s e' = x ∧ γ.t e' = z then γ.W e' e else 0 := by
  refine Finset.sum_congr rfl fun e' _ => (Finset.sum_eq_single e (fun e₁ _ he => if_neg fun hh =>
    he (h (Prod.ext (hh.2.1.trans hy.symm) (hh.2.2.trans hu.symm)))) fun h =>
      absurd (Finset.mem_univ _) h).trans ?_
  simp [hy, hu]

/-- Two vertical edges are equal exactly when their ends are. -/
theorem edge_eq_iff {e₁ e₂ : γ.E} {a a' : K.V} {b b' : L.V} (h₁ : γ.s e₁ = a ∧ γ.t e₁ = b)
    (h₂ : γ.s e₂ = a' ∧ γ.t e₂ = b') : e₁ = e₂ ↔ a = a' ∧ b = b' := by
  rw [← h₁.1, ← h₁.2, ← h₂.1, ← h₂.2, ← h.eq_iff, Prod.mk.injEq]

/-- At most one vertical edge has given ends. -/
theorem edge_unique {a : K.V} {b : L.V} (e e' : γ.E) (he : γ.s e = a ∧ γ.t e = b)
    (he' : γ.s e' = a ∧ γ.t e' = b) : e = e' :=
  (edge_eq_iff h he he').2 ⟨rfl, rfl⟩

/-- **Biunitary connections agree**: when no two vertical edges have the same ends, the values of a
connection on the cells of its square are a biunitary connection in the official sense. -/
theorem isBiunitary : (square γ).IsBiunitary (cells γ) where
  eq_zero x u z y hc := by
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun e' _ => ?_
    by_cases he : (γ.s e = x ∧ γ.t e = z) ∧ γ.s e' = y ∧ γ.t e' = u
    · rw [if_pos he]
      refine γ.W_eq_zero e e' fun hh => hc ?_
      have h1 : ∃ e, γ.s e = x ∧ γ.t e = z := ⟨e, he.1⟩
      have h2 : ∃ e, γ.s e = y ∧ γ.t e = u := ⟨e', he.2⟩
      rw [he.1.1, he.1.2, he.2.1, he.2.2] at hh
      simp [square, h1, h2, hh]
    · exact if_neg he
  sum_Y x u z z' h₁ h₂ h₃ h₄ := by
    obtain ⟨e₁, he₁⟩ : ∃ e, γ.s e = x ∧ γ.t e = z := of_decide_eq_true h₁
    obtain ⟨e₂, he₂⟩ : ∃ e, γ.s e = x ∧ γ.t e = z' := of_decide_eq_true h₃
    have key := γ.unitary_left e₁ e₂ u (he₁.1.trans he₂.1.symm) (he₁.2 ▸ of_decide_eq_true h₂)
      (he₂.2 ▸ of_decide_eq_true h₄)
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) ((sum_sum_ite (p := fun a => ¬ K.start a)
      γ.s (fun e => γ.t e = u) _ fun e he => (γ.start_iff e).not.2 (he ▸ u.2)).trans (key.trans
        (if_congr ((edge_eq_iff h he₁ he₂).trans (by simp [Subtype.ext_iff])) rfl rfl)))
    rw [cells_left h he₁.1 he₁.2, cells_left h he₂.1 he₂.2, sum_ite_mul_conj (edge_unique h)]
  sum_Z x u y y' h₁ h₂ h₃ h₄ := by
    obtain ⟨e₁, he₁⟩ : ∃ e, γ.s e = y ∧ γ.t e = u := of_decide_eq_true h₂
    obtain ⟨e₂, he₂⟩ : ∃ e, γ.s e = y' ∧ γ.t e = u := of_decide_eq_true h₄
    have key := γ.unitary_right e₂ e₁ x (he₂.2.trans he₁.2.symm) (he₂.1 ▸ of_decide_eq_true h₃)
      (he₁.1 ▸ of_decide_eq_true h₁)
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) ((sum_sum_ite (p := L.start) γ.t
      (fun e => γ.s e = x) _ fun e he => (γ.start_iff e).1 (he ▸ x.2)).trans (key.trans
        (if_congr ((edge_eq_iff h he₂ he₁).trans (by simp [Subtype.ext_iff, eq_comm])) rfl rfl)))
    rw [cells_right h he₁.1 he₁.2, cells_right h he₂.1 he₂.2, sum_ite_mul_conj (edge_unique h)]
    exact Finset.sum_congr rfl fun e _ => if_congr and_comm (mul_comm _ _) rfl
  sum_U z y x x' h₁ h₂ h₃ h₄ := by
    obtain ⟨e₁, he₁⟩ : ∃ e, γ.s e = x ∧ γ.t e = z := of_decide_eq_true h₁
    obtain ⟨e₂, he₂⟩ : ∃ e, γ.s e = x' ∧ γ.t e = z := of_decide_eq_true h₃
    have key := γ.unitary_right e₁ e₂ y (he₁.2.trans he₂.2.symm)
      (he₁.1 ▸ K.adj_symm (of_decide_eq_true h₂)) (he₂.1 ▸ K.adj_symm (of_decide_eq_true h₄))
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) ((sum_sum_ite (p := fun b => ¬ L.start b)
      γ.t (fun e => γ.s e = y)
      (fun e => (L.μ (γ.t e) : ℂ) * (γ.W e₁ e * conj (γ.W e₂ e))) fun e he =>
        (γ.start_iff e).not.1 (he ▸ y.2)).trans ?_)
    · rw [cells_left h he₁.1 he₁.2, cells_left h he₂.1 he₂.2, sum_ite_mul_conj (edge_unique h),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : γ.s e = y ∧ γ.t e = u
      · rw [if_pos he, if_pos he.symm, he.2]
        rfl
      · rw [if_neg he, if_neg fun he' => he he'.symm, mul_zero]
    · refine eq_ite_of_mul (K.μ_pos x) (K.μ_pos x') (mul_pos (K.μ_pos y) (L.μ_pos z))
        ((edge_eq_iff h he₁ he₂).trans (by simp [Subtype.ext_iff])) (fun hx : x = x' => hx ▸ rfl)
        (Eq.trans ?_ key)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : γ.s e = y
      · rw [if_pos he, if_pos he, conj_W_mul_W e (he₁.2.trans he₂.2.symm), he₁.1, he₂.1, he₁.2, he]
      · rw [if_neg he, if_neg he, mul_zero]
  sum_X z y u u' h₁ h₂ h₃ h₄ := by
    obtain ⟨e₁, he₁⟩ : ∃ e, γ.s e = y ∧ γ.t e = u := of_decide_eq_true h₂
    obtain ⟨e₂, he₂⟩ : ∃ e, γ.s e = y ∧ γ.t e = u' := of_decide_eq_true h₄
    have key := γ.unitary_left e₂ e₁ z (he₂.1.trans he₁.1.symm)
      (he₂.2 ▸ L.adj_symm (of_decide_eq_true h₃)) (he₁.2 ▸ L.adj_symm (of_decide_eq_true h₁))
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) ((sum_sum_ite (p := K.start) γ.s
      (fun e => γ.t e = z) (fun e => (K.μ (γ.s e) : ℂ) * (γ.W e e₁ * conj (γ.W e e₂)))
      fun e he => (γ.start_iff e).2 (he ▸ z.2)).trans ?_)
    · rw [cells_right h he₁.1 he₁.2, cells_right h he₂.1 he₂.2, sum_ite_mul_conj (edge_unique h),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : γ.s e = x ∧ γ.t e = z
      · rw [if_pos he, if_pos he, he.1]
        rfl
      · rw [if_neg he, if_neg he, mul_zero]
    · refine eq_ite_of_mul (L.μ_pos u) (L.μ_pos u') (mul_pos (K.μ_pos y) (L.μ_pos z))
        ((edge_eq_iff h he₂ he₁).trans (by simp [Subtype.ext_iff, eq_comm]))
        (fun hu : u = u' => hu ▸ rfl) (Eq.trans ?_ key)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : γ.t e = z
      · rw [if_pos he, if_pos he, W_mul_conj_W e (he₁.1.trans he₂.1.symm), he₁.1, he₁.2, he₂.2, he]
      · rw [if_neg he, if_neg he, mul_zero]

end Published3.Links.ConnectionSquare
