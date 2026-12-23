/-
The graph sum of the resolved conifold.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant.FixedIntegral
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant.TorusWeight
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldGraph

/-!
# The graph sum of the resolved conifold

Virtual localisation writes an invariant of the resolved conifold as a sum over the localisation
graphs of the line.  The term of a graph is a product of contributions of its edges and vertices, a
rational function of the weights of the torus.

## Main definitions

* `StatementNotions.GromovWitten.conifoldTerm`: the term of a graph.
* `StatementNotions.GromovWitten.conifoldSum`: the sum over the graphs.

## Main results

* `StatementNotions.GromovWitten.torusWeight_resolvedConifold`: the weights of the three-torus.
* `StatementNotions.GromovWitten.graphTerm_eq_conifoldTerm`: the term is that of the localisation
  graph.
* `StatementNotions.GromovWitten.conifoldTerm_smul`: a term does not change when all weights are
  multiplied by a number.
* `StatementNotions.GromovWitten.fixedIntegral_eq_conifoldSum`: the integral over the fixed maps is
  the sum of the terms.
-/

noncomputable section

open Finset GromovWitten

namespace StatementNotions.GromovWitten

/-! ### Weights and terms -/

/-- **The weights on the resolved conifold**: `t` on the tangent line of the zero section at the
first fixed point, `a` and `b` on the fibres of the two summands of its normal bundle. -/
theorem torusWeight_resolvedConifold {K : Type*} [CommRing K] (t a b : K) :
    resolvedConifold.torusWeight ![a, b, a + b + t] =
      fun σ => if σ.val = 0 then ![b, t, a] else ![a + t, -t, b + t] := by
  refine funext fun σ => ?_
  obtain rfl | rfl : σ = ⟨0, Nat.two_pos⟩ ∨ σ = ⟨1, Nat.one_lt_two⟩ := by
    obtain ⟨_ | _ | _, h⟩ := σ
    exacts [.inl rfl, .inr rfl, absurd h (by simp [resolvedConifold])]
  all_goals
    refine funext fun i => ?_
    fin_cases i <;>
      simp [ToricTriangulation.torusWeight_eq, resolvedConifold, conifoldVertex, planeDet] <;> ring

section Weight

variable {K : Type*} [Field K]

/-- The weights of the torus at the two fixed points of the resolved conifold, on the tangent line
of the zero section and on the fibres of the two summands of its normal bundle. -/
def conifoldWeight (t a b : K) (σ : Fin resolvedConifold.numTriangles) : Fin 3 → K :=
  if (σ : ℕ) = 0 then ![t, a, b] else ![-t, a + t, b + t]

theorem conifoldWeight_smul (c t a b : K) (σ : Fin resolvedConifold.numTriangles) (i : Fin 3) :
    conifoldWeight (c * t) (c * a) (c * b) σ i = c * conifoldWeight t a b σ i := by
  unfold conifoldWeight
  split_ifs <;> fin_cases i <;> simp [mul_add]

theorem conifoldWeight_zero_ne_zero {t : K} (ht : t ≠ 0) (a b : K)
    (σ : Fin resolvedConifold.numTriangles) : conifoldWeight t a b σ 0 ≠ 0 := by
  unfold conifoldWeight
  split_ifs
  exacts [ht, neg_ne_zero.2 ht]

/-- The quotient of the tangent weight at a vertex by the degree of an edge is not zero. -/
theorem conifoldWeight_div_ne_zero [CharZero K] {t : K} (ht : t ≠ 0) (a b : K)
    (Γ : resolvedConifold.LocalizationGraph) (v : Fin Γ.numVertices) (e : Fin Γ.numEdges) :
    conifoldWeight t a b (Γ.place v) 0 / (Γ.degree e : K) ≠ 0 :=
  div_ne_zero (conifoldWeight_zero_ne_zero ht a b _) (Nat.cast_ne_zero.2 (Γ.degree_pos e).ne')

end Weight

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The term of a numbered graph: the contributions of its edges and vertices over the number of its
numberings. -/
def conifoldTerm (t a b : K) (Γ : resolvedConifold.LocalizationGraph) : K :=
  (∏ e, edgeContribution t a b (-1) (-1) (Γ.degree e)) *
    (∏ v, markedVertexContribution (Γ.genus v) (conifoldWeight t a b (Γ.place v))
      (fun j : Fin (Γ.flags v).length =>
        conifoldWeight t a b (Γ.place v) 0 / Γ.degree ((Γ.flags v).get j).1) 0) /
    (Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ)

/-- The sum over the graphs of genus `g` and degree `d`. -/
def conifoldSum (t : K) (g d : ℕ) (a b : K) : K :=
  ∑ᶠ Γ : {Γ : resolvedConifold.LocalizationGraph //
    Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d}, conifoldTerm t a b Γ.1

/-! ### Graphs and edges -/

/-- Every vertex is the end of an edge. -/
theorem length_flags_pos {X : ToricTriangulation} (Γ : X.LocalizationGraph)
    (v : Fin Γ.numVertices) : 0 < (Γ.flags v).length := by
  obtain ⟨e, b, h⟩ := Γ.exists_edge v
  refine List.length_pos_of_mem (a := (e, b)) ?_
  cases b <;> simp [ToricTriangulation.LocalizationGraph.flags, h]

/-- Every end of an edge is at one vertex. -/
theorem sum_length_flags {X : ToricTriangulation} (Γ : X.LocalizationGraph) :
    ∑ v, (Γ.flags v).length = 2 * Γ.numEdges := by
  simpa [mul_comm] using sum_flags Γ fun _ => (1 : ℕ)

/-- The Euler class of the first cohomology of a cover of degree `d` with values in `O(-1)`. -/
theorem lineBundleFactor_neg_one {K : Type*} [Field K] (t a : K) (d : ℕ) :
    lineBundleFactor t a (-1) d = ∏ j ∈ Icc 1 (d - 1), (a + (j : K) * t / (d : K)) := by
  rw [lineBundleFactor, if_neg (by decide), show (- -1 : ℤ).toNat * d - 1 = d - 1 by simp]

/-- From the other end of a cover the Euler class of the first cohomology is the same. -/
theorem lineBundleFactor_neg_one_neg {K : Type*} [Field K] [CharZero K] (t a : K) {d : ℕ}
    (hd : 0 < d) : lineBundleFactor (-t) (a + t) (-1) d = lineBundleFactor t a (-1) d := by
  rw [lineBundleFactor_neg_one, lineBundleFactor_neg_one]
  refine prod_nbij' (fun j => d - j) (fun j => d - j) ?_ ?_ ?_ ?_ ?_
  all_goals intro j hj; rw [mem_Icc] at hj
  · exact mem_Icc.2 (by omega)
  · exact mem_Icc.2 (by omega)
  · omega
  · omega
  · have h : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    rw [Nat.cast_sub (by omega)]
    field_simp
    ring

/-- **A term does not change** when all weights are multiplied by a number. -/
theorem conifoldTerm_smul {c t : K} (hc : c ≠ 0) (a b : K)
    (Γ : resolvedConifold.LocalizationGraph) :
    conifoldTerm (c * t) (c * a) (c * b) Γ = conifoldTerm t a b Γ := by
  have hl : ∀ (a : K) (d : ℕ), lineBundleFactor (c * t) (c * a) (-1) d =
      c ^ (d - 1) * lineBundleFactor t a (-1) d := fun a d => by
    rw [lineBundleFactor_neg_one, lineBundleFactor_neg_one,
      show c ^ (d - 1) = ∏ _j ∈ Icc 1 (d - 1), c by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  have he : ∀ e, edgeContribution (c * t) (c * a) (c * b) (-1) (-1) (Γ.degree e) =
      (c ^ 2)⁻¹ * edgeContribution t a b (-1) (-1) (Γ.degree e) := fun e => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Γ.degree_pos e).ne'
    rw [edgeContribution, edgeContribution, hl, hl, hd, mul_pow, Nat.succ_sub_one,
      show 2 * d.succ = d + d + 2 by omega, pow_add c, pow_add c]
    field_simp
  have hv : ∀ v, markedVertexContribution (Γ.genus v)
        (conifoldWeight (c * t) (c * a) (c * b) (Γ.place v)) (fun j : Fin (Γ.flags v).length =>
          conifoldWeight (c * t) (c * a) (c * b) (Γ.place v) 0 /
            Γ.degree ((Γ.flags v).get j).1) 0 =
      c ^ (Γ.flags v).length * markedVertexContribution (Γ.genus v)
        (conifoldWeight t a b (Γ.place v)) (fun j : Fin (Γ.flags v).length =>
          conifoldWeight t a b (Γ.place v) 0 / Γ.degree ((Γ.flags v).get j).1) 0 := fun v => by
    rw [← vertex_smul _ _ _ hc]
    simp only [conifoldWeight_smul, mul_div_assoc]
    congr 1
    exact funext fun i => conifoldWeight_smul c t a b _ i
  unfold conifoldTerm
  simp only [he, hv, prod_mul_distrib]
  rw [prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, sum_length_flags, pow_mul,
    inv_pow]
  field_simp

/-! ### The terms of the localisation graphs -/

/-- The three weights may be permuted. -/
theorem vertex_perm (g : ℕ) (w : Fin 3 → K) (e : Equiv.Perm (Fin 3)) {m : ℕ} (z : Fin m → K) :
    markedVertexContribution g (fun i => w (e i)) z 0 = markedVertexContribution g w z 0 := by
  simp only [markedVertexContribution, vertexContribution, Equiv.prod_comp e w,
    Equiv.prod_comp e fun i => dualHodgePolynomial g (w i)]

/-- Every edge leaves a fixed point of the conifold along the second axis. -/
theorem endAxis_resolvedConifold (Γ : resolvedConifold.LocalizationGraph) (e : Fin Γ.numEdges)
    (b : Bool) : Γ.endAxis e b = 1 := by
  have h : ∀ e : resolvedConifold.InteriorSide, e.source.2 = 1 ∧ e.target.2 = 1 := fun e => by
    rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl <;> exact ⟨rfl, rfl⟩
  cases b
  · exact (h (Γ.side e)).1
  · exact (h (Γ.side e)).2

/-- The zero section is the second axis at both fixed points. -/
theorem exists_perm_conifoldWeight {K : Type*} [Field K] (t a b : K)
    (σ : Fin resolvedConifold.numTriangles) : ∃ e : Equiv.Perm (Fin 3), e 1 = 0 ∧
      (if (σ : ℕ) = 0 then ![b, t, a] else ![a + t, -t, b + t]) =
        fun i => conifoldWeight t a b σ (e i) := by
  rw [conifoldWeight]
  split_ifs
  · refine ⟨(finRotate 3).symm, by decide, funext fun i => ?_⟩
    rw [show (finRotate 3).symm i = ![2, 0, 1] i by revert i; decide]
    fin_cases i <;> rfl
  · refine ⟨Equiv.swap 0 1, by decide, funext fun i => ?_⟩
    rw [show Equiv.swap (0 : Fin 3) 1 i = ![1, 0, 2] i by revert i; decide]
    fin_cases i <;> rfl

/-- **The term of a localisation graph** of the conifold. -/
theorem graphTerm_eq_conifoldTerm (t a b : K) (Γ : resolvedConifold.LocalizationGraph) :
    Γ.graphTerm (fun σ => if (σ : ℕ) = 0 then ![b, t, a] else ![a + t, -t, b + t]) =
      conifoldTerm t a b Γ := by
  have := algebraRat.charZero K
  have he : ∀ e, edgeContribution
      ((if ((Γ.side e).source.1 : ℕ) = 0 then ![b, t, a] else ![a + t, -t, b + t])
        (Γ.side e).source.2)
      ((if ((Γ.side e).source.1 : ℕ) = 0 then ![b, t, a] else ![a + t, -t, b + t])
        ((Γ.side e).source.2 + 1))
      ((if ((Γ.side e).source.1 : ℕ) = 0 then ![b, t, a] else ![a + t, -t, b + t])
        ((Γ.side e).source.2 + 2))
      (Γ.side e).normalDegree.1 (Γ.side e).normalDegree.2 (Γ.degree e) =
      edgeContribution t a b (-1) (-1) (Γ.degree e) := fun e => by
    rcases GopakumarVafa.interiorSide_eq_or (Γ.side e) with h | h
    · rw [h, show conifoldCurve.normalDegree = (-1, -1) by decide]
      rfl
    · rw [h, show conifoldCurve.swap.normalDegree = (-1, -1) by decide]
      change edgeContribution (-t) (b + t) (a + t) (-1) (-1) (Γ.degree e) = _
      rw [edgeContribution, edgeContribution, lineBundleFactor_neg_one_neg _ _ (Γ.degree_pos e),
        lineBundleFactor_neg_one_neg _ _ (Γ.degree_pos e), Even.neg_pow (even_two_mul _),
        mul_right_comm]
  rw [ToricTriangulation.LocalizationGraph.graphTerm, conifoldTerm, prod_congr rfl fun e _ => he e]
  refine congrArg (fun x => _ * x / _) (prod_congr rfl fun v _ => ?_)
  obtain ⟨e, he, hw⟩ := exists_perm_conifoldWeight t a b (Γ.place v)
  simp only [endAxis_resolvedConifold, hw, he, vertex_perm]

/-- **The integral over the fixed maps is the sum over the localisation graphs.** -/
theorem fixedIntegral_eq_conifoldSum {t : ℂ} (ht : t ≠ 0) (g : ℕ) {d : ℕ} (hd : 0 < d) (a b : ℂ) :
    resolvedConifold.fixedIntegral ![a, b, a + b + t] g (conifoldClass d) ![] ![] =
      conifoldSum t g d a b := by
  have hβ : conifoldClass d ≠ 0 := fun h =>
    hd.ne' (GopakumarVafa.conifoldClass_injective (h.trans (zero_nsmul _).symm))
  rw [ToricTriangulation.fixedIntegral, torusWeight_resolvedConifold, if_neg hβ, conifoldSum]
  refine finsum_congr fun Γ => ?_
  have hn : ∀ e : resolvedConifold.InteriorSide, e.normalDegree = (-1, -1) := fun e => by
    rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl <;> decide
  have := Γ.1.fixedIntegral_eq_graphTerm
    (w := fun σ => if (σ : ℕ) = 0 then ![b, t, a] else ![a + t, -t, b + t]) (fun e c => ?_)
    (fun e i hi k hk => ?_) fun _ => []
  · simpa [graphTerm_eq_conifoldTerm] using this
  · simp only [endAxis_resolvedConifold]
    split_ifs
    exacts [ht, neg_ne_zero.2 ht]
  · have := Γ.1.degree_pos e
    simp only [hn, mem_Icc] at hk
    fin_cases i
    · exact (hi rfl).elim
    all_goals
      simp at hk
      omega

end StatementNotions.GromovWitten
