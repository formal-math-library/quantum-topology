/-
The graph sum of the resolved conifold for weights that fix the volume form.
-/
import Canon.Lemmas.GopakumarVafa.ConifoldInvariants
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldValues

/-!
# The graph sum for weights that fix the volume form

When the torus fixes the volume form of the resolved conifold, the sum over the localisation graphs
does not depend on its weights: it is the multiple-cover number, in every genus up to which the
Hodge integrals are the numbers of the recursions.

## Main results

* `StatementNotions.GromovWitten.conifoldSum_equivariantParameter`: the equivariant invariants.
* `StatementNotions.GromovWitten.exists_aeval_eq_conifoldSum`: the sum is a polynomial in the weights
  of the two summands.
* `StatementNotions.GromovWitten.conifoldSum_eq`: the multiple-cover numbers.
* `StatementNotions.GromovWitten.conifoldSum_doubleCovers`: the double covers, for any weights.
-/

noncomputable section

open Finset GromovWitten MvPolynomial

namespace StatementNotions.GromovWitten

/-! ### The equivariant invariants -/

/-- The weights at the two fixed points of the conifold. -/
theorem tangentWeight_resolvedConifold (σ : Fin resolvedConifold.numTriangles) :
    resolvedConifold.tangentWeight σ = if (σ : ℕ) = 0 then
      ![equivariantParameter 1, -equivariantParameter 0 - equivariantParameter 1,
        equivariantParameter 0]
    else ![-equivariantParameter 1, equivariantParameter 0 + equivariantParameter 1,
      -equivariantParameter 0] := by
  have h : ∀ σ : Fin 2, σ = 0 ∨ σ = 1 := by decide
  rcases h σ with rfl | rfl <;> funext i <;> fin_cases i <;>
    simp [ToricTriangulation.tangentWeight, resolvedConifold, conifoldVertex]
  all_goals ring

/-- The weight of the torus on the tangent line is not zero. -/
theorem tangentWeight_ne_zero : -equivariantParameter 0 - equivariantParameter 1 ≠ 0 := by
  rw [show -equivariantParameter 0 - equivariantParameter 1 =
      algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField (-X 0 - X 1) by
    simp [equivariantParameter], map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h
  simpa using congrArg (MvPolynomial.eval ![(1 : ℚ), 0]) h

/-- **The equivariant invariants of the conifold** are the sums over the graphs for the weights of
its torus. -/
theorem conifoldSum_equivariantParameter (g : ℕ) {d : ℕ} (hd : 0 < d) :
    conifoldSum (-equivariantParameter 0 - equivariantParameter 1) g d (equivariantParameter 0)
      (equivariantParameter 1) = resolvedConifold.gwInvariant g (conifoldClass d) := by
  rw [ToricTriangulation.gwInvariant_of_ne_zero _ _ (GopakumarVafa.conifoldClass_ne_zero hd.ne'),
    conifoldSum]
  refine finsum_congr fun Γ => ?_
  rw [← graphTerm_eq_conifoldTerm]
  change _ = Γ.1.graphTerm resolvedConifold.tangentWeight
  congr 1
  funext σ
  rw [tangentWeight_resolvedConifold]
  split_ifs
  · rfl
  · congr 1
    · ring
    · congr 1
      · ring
      · congr 1
        ring

/-! ### The multiple-cover numbers -/

/-- The quotient of two weights at a fixed point of the conifold is transcendental. -/
theorem eq_zero_of_aeval_equivariantParameter_div [Algebra ℚ EquivariantField]
    {P : Polynomial ℚ} (h : Polynomial.aeval (equivariantParameter 0 /
      (-equivariantParameter 0 - equivariantParameter 1)) P = 0) : P = 0 := by
  set f : MvPolynomial (Fin 2) ℚ →+* EquivariantField := algebraMap _ _
  have ht : (-equivariantParameter 0 - equivariantParameter 1 : EquivariantField) =
      f (-X 0 - X 1) := by simp [f, equivariantParameter]
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hne : f (-X 0 - X 1) ≠ 0 := ht ▸ tangentWeight_ne_zero
  have key : ∑ i ∈ range (P.natDegree + 1),
      C (P.coeff i) * (X 0 ^ i * (-X 0 - X 1) ^ (P.natDegree - i)) =
        (0 : MvPolynomial (Fin 2) ℚ) := by
    refine hf ?_
    rw [map_zero, ← mul_zero (f (-X 0 - X 1) ^ P.natDegree), ← h, Polynomial.aeval_eq_sum_range,
      map_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [Algebra.smul_def, ht, map_mul, map_mul, map_pow, map_pow, hk, Nat.add_sub_cancel_left,
      show f (C (P.coeff i)) = algebraMap ℚ EquivariantField (P.coeff i) from
        RingHom.congr_fun (RingHom.ext_rat (f.comp C) (algebraMap ℚ EquivariantField)) _,
      show equivariantParameter 0 = f (X 0) from rfl, div_pow, pow_add]
    field_simp
  have h1 := congrArg (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℚ), -1 - Polynomial.X]) key
  rw [map_zero, map_sum] at h1
  rw [P.as_sum_range_C_mul_X_pow, ← h1]
  refine sum_congr rfl fun i _ => ?_
  simp [Polynomial.algebraMap_eq,
    show -Polynomial.X - (-1 - Polynomial.X) = (1 : Polynomial ℚ) by ring]

/-- A vertex contribution is a polynomial in the parameters on which its weights depend. -/
theorem exists_aeval_eq_vertex (g : ℕ) {m : ℕ} (hm : m ≠ 0) (w : Fin 3 → MvPolynomial (Fin 2) ℚ)
    {z : Fin m → ℚ} (hz : ∀ j, z j ≠ 0) :
    ∃ P : MvPolynomial (Fin 2) ℚ, ∀ (K : Type) [Field K] [Algebra ℚ K] (x : Fin 2 → K),
      markedVertexContribution g (fun i => aeval x (w i)) (fun j => algebraMap ℚ K (z j)) 0 =
        aeval x P := by
  refine ⟨if g = 0 ∧ m = 1 then C (∏ j, z j)
    else if g = 0 ∧ m = 2 then (∏ i, w i) * C (∑ j, z j)⁻¹
    else (∏ i, w i) ^ (m - 1) * ∑ k : Fin m → Fin (3 * g + m + 1),
      C (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
        hodgeIntegral g (univ.val.map fun j => (k j : ℕ)) (∏ i, dualHodgePolynomial g (w i)),
    fun K _ _ x => ?_⟩
  have := algebraRat.charZero K
  have hh : ∀ d, aeval x (hodgeIntegral g d (∏ i, dualHodgePolynomial g (w i))) =
      hodgeIntegral g d (∏ i, dualHodgePolynomial g (aeval x (w i))) := fun d => by
    have := map_hodgeIntegral (aeval x).toRingHom g d (∏ i, dualHodgePolynomial g (w i))
    simpa [map_prod, map_dualHodgePolynomial] using this
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1
    simp [vertex_zero_one]
  · obtain ⟨rfl, rfl⟩ := h2
    rw [vertex_zero_two _ fun j => (map_ne_zero _).2 (hz j)]
    simp [Fin.prod_univ_three, div_eq_mul_inv]
  · rw [vertex_eq_sum g _ _ fun hg => ⟨fun hm => h1 ⟨hg, hm⟩, fun hm => h2 ⟨hg, hm⟩⟩]
    simp only [map_mul, map_sum, map_prod, map_pow, hh, aeval_C, map_inv₀]
    rw [← zpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]

/-- A term is a polynomial in the weights of the two summands. -/
theorem exists_aeval_eq_conifoldTerm (Γ : resolvedConifold.LocalizationGraph) :
    ∃ P : MvPolynomial (Fin 2) ℚ, ∀ (K : Type) [Field K] [Algebra ℚ K] (x : Fin 2 → K),
      conifoldTerm 1 (x 0) (x 1) Γ = aeval x P := by
  have hv : ∀ v, ∃ P : MvPolynomial (Fin 2) ℚ, ∀ (K : Type) [Field K] [Algebra ℚ K]
      (x : Fin 2 → K), markedVertexContribution (Γ.genus v)
        (conifoldWeight 1 (x 0) (x 1) (Γ.place v)) (fun j : Fin (Γ.flags v).length =>
          conifoldWeight 1 (x 0) (x 1) (Γ.place v) 0 / Γ.degree ((Γ.flags v).get j).1) 0 =
        aeval x P := fun v => by
    have hm : (Γ.flags v).length ≠ 0 := (length_flags_pos Γ v).ne'
    have hd : ∀ j : Fin (Γ.flags v).length, (Γ.degree ((Γ.flags v).get j).1 : ℚ) ≠ 0 := fun j =>
      Nat.cast_ne_zero.2 (Γ.degree_pos _).ne'
    obtain ⟨s, hs, w, hw⟩ : ∃ s : ℚ, s ≠ 0 ∧ ∃ w : Fin 3 → MvPolynomial (Fin 2) ℚ,
        ∀ (K : Type) [Field K] [Algebra ℚ K] (x : Fin 2 → K),
          conifoldWeight 1 (x 0) (x 1) (Γ.place v) = (fun i => aeval x (w i)) ∧
            aeval x (w 0) = algebraMap ℚ K s := by
      by_cases h : (Γ.place v : ℕ) = 0
      · refine ⟨1, one_ne_zero, ![1, X 0, X 1], fun K _ _ x => ⟨funext fun i => ?_, by simp⟩⟩
        fin_cases i <;> simp [conifoldWeight, h]
      · refine ⟨-1, neg_ne_zero.2 one_ne_zero, ![-1, X 0 + 1, X 1 + 1],
          fun K _ _ x => ⟨funext fun i => ?_, by simp⟩⟩
        fin_cases i <;> simp [conifoldWeight, h]
    obtain ⟨P, hP⟩ := exists_aeval_eq_vertex (Γ.genus v) hm w fun j => div_ne_zero hs (hd j)
    refine ⟨P, fun K _ _ x => ?_⟩
    rw [← hP K x, (hw K x).1]
    simp [(hw K x).2]
  choose V hV using hv
  refine ⟨(∏ e, (C ((Γ.degree e : ℚ)⁻¹ * ((-1) ^ Γ.degree e * (Γ.degree e : ℚ) ^ (2 * Γ.degree e) /
      ((Γ.degree e).factorial : ℚ) ^ 2)) *
        (∏ j ∈ Icc 1 (Γ.degree e - 1), (X 0 + C ((j : ℚ) / Γ.degree e))) *
        ∏ j ∈ Icc 1 (Γ.degree e - 1), (X 1 + C ((j : ℚ) / Γ.degree e)))) *
      (∏ v, V v) * C ((Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ) : ℚ)⁻¹,
    fun K _ _ x => ?_⟩
  rw [conifoldTerm]
  simp only [hV, map_mul, map_prod, edgeContribution, lineBundleFactor_neg_one]
  simp [div_eq_mul_inv]

/-- **The sum over the graphs is a polynomial** in the weights of the two summands, in terms of that
of the tangent line. -/
theorem exists_aeval_eq_conifoldSum (g d : ℕ) :
    ∃ P : MvPolynomial (Fin 2) ℚ, ∀ (K : Type) [Field K] [Algebra ℚ K] {t : K}, t ≠ 0 → ∀ a b : K,
      conifoldSum t g d a b = aeval ![a / t, b / t] P := by
  have := finite_conifoldGraphs g d
  have := Fintype.ofFinite {Γ : resolvedConifold.LocalizationGraph //
    Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d}
  choose P hP using exists_aeval_eq_conifoldTerm
  refine ⟨∑ Γ : {Γ : resolvedConifold.LocalizationGraph //
    Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d}, P Γ.1, fun K _ _ t ht a b => ?_⟩
  rw [conifoldSum, finsum_eq_sum_of_fintype, map_sum]
  refine sum_congr rfl fun Γ _ => ?_
  rw [← hP Γ.1 K, ← conifoldTerm_smul (t := 1) ht, mul_one]
  simp [mul_div_cancel₀ _ ht]

/-- **The sum over the graphs is the multiple-cover number** for all weights that fix the volume
form. -/
theorem conifoldSum_eq {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ}
    (hd : 0 < d) {t a b : K} (ht : t ≠ 0) (h : t + a + b = 0) :
    conifoldSum t g d a b = algebraMap ℚ K (GopakumarVafa.conifoldNumber g d) := by
  obtain ⟨P, hP⟩ := exists_aeval_eq_conifoldSum g d
  let Q : Polynomial ℚ := aeval ![Polynomial.X, -1 - Polynomial.X] P
  have key : ∀ (K : Type) [Field K] [Algebra ℚ K] {t a b : K}, t ≠ 0 → t + a + b = 0 →
      conifoldSum t g d a b = Polynomial.aeval (a / t) Q := by
    intro K _ _ t a b ht h
    rw [hP K ht, show b / t = -1 - a / t by field_simp; linear_combination h, ← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp
  have hc : Q = Polynomial.C (GopakumarVafa.conifoldNumber g d) := by
    refine sub_eq_zero.1 (eq_zero_of_aeval_equivariantParameter_div ?_)
    rw [map_sub,
      ← key EquivariantField (b := equivariantParameter 1) tangentWeight_ne_zero (by ring),
      conifoldSum_equivariantParameter g hd, GopakumarVafa.gwInvariant_conifoldClass H hd,
      Polynomial.aeval_C, sub_self]
  rw [key K ht h, hc, Polynomial.aeval_C]

/-- **The double covers of a line by lines count `1 / 8`**, for any weights. -/
theorem conifoldSum_doubleCovers {K : Type} [Field K] [Algebra ℚ K] {t : K} (ht : t ≠ 0) (a b : K) :
    conifoldSum t 0 2 a b = 1 / 8 := by
  have := algebraRat.charZero K
  have := finite_conifoldGraphs 0 2
  have := Fintype.ofFinite {Γ : resolvedConifold.LocalizationGraph //
    Γ.totalGenus = 0 ∧ Γ.curveClass = conifoldClass 2}
  let F (t a b : K) (Γ : resolvedConifold.LocalizationGraph) : K :=
    if Γ.numEdges = 1 then conifoldTerm t a b Γ else 0
  have h : ∀ Γ : {Γ : resolvedConifold.LocalizationGraph //
      Γ.totalGenus = 0 ∧ Γ.curveClass = conifoldClass 2}, ∃ x y : K, ∀ {t : K}, t ≠ 0 → ∀ a b : K,
      conifoldTerm t a b Γ.1 = F t a b Γ.1 +
        (x * (a * b / (96 * t ^ 2)) + y * ((a + t) * (b + t) / (96 * t ^ 2))) := fun Γ => by
    by_cases hE : Γ.1.numEdges = 1
    · exact ⟨0, 0, fun _ _ _ => by simp [F, hE]⟩
    · simp only [F, if_neg hE, zero_add]
      rcases conifoldTerm_chain (K := K) Γ.2.1 Γ.2.2 hE with h | h
      · exact ⟨1, 0, fun ht a b => by rw [h ht]; ring⟩
      · exact ⟨0, 1, fun ht a b => by rw [h ht]; ring⟩
  choose x y hxy using h
  have hF : ∀ {t : K}, t ≠ 0 → ∀ a b : K, conifoldSum t 0 2 a b =
      -((a + t / 2) * (b + t / 2)) / (2 * t ^ 2) + ((∑ Γ, x Γ) * (a * b / (96 * t ^ 2)) +
        (∑ Γ, y Γ) * ((a + t) * (b + t) / (96 * t ^ 2))) := fun {t} ht a b => by
    have h1 := finsum_coverGraph two_pos 0 (F t a b) fun Γ _ _ hE => if_neg hE
    rw [finsum_eq_sum_of_fintype, Finset.Nat.antidiagonal_zero, sum_singleton] at h1
    rw [conifoldSum, finsum_eq_sum_of_fintype, sum_congr rfl fun Γ _ => hxy Γ ht a b,
      sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, h1,
      sum_congr rfl fun x _ => (if_pos rfl).trans
        (conifoldTerm_coverGraph t a b two_pos ![0, 0] x.1 x.2)]
    simp [edgeContribution, lineBundleFactor_neg_one, vertex_zero_one]
    field_simp
  have h1 := (hF ht t (-2 * t)).symm.trans
    (conifoldSum_eq (hasHodgeNumbers_one.mono zero_le_one) two_pos ht (by ring))
  have h2 := conifoldSum_exchange t 0 2 0 0
  rw [hF ht, hF (neg_ne_zero.2 ht)] at h2
  generalize ∑ Γ, x Γ = X at *
  generalize ∑ Γ, y Γ = Y at *
  have hs : X + Y = 48 := by
    rw [GopakumarVafa.conifoldNumber_zero] at h1
    simp at h1
    field_simp at h1
    linear_combination -h1 / 16
  have hd : X = Y := by
    field_simp at h2
    exact mul_left_cancel₀ (pow_ne_zero 2 ht) (by linear_combination h2 / 8)
  rw [hF ht, show X = 24 by linear_combination (hs + hd) / 2,
    show Y = 24 by linear_combination (hs - hd) / 2]
  field_simp
  ring

end StatementNotions.GromovWitten
