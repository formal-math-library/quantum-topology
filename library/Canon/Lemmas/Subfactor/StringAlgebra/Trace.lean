import Canon.Lemmas.Subfactor.StringAlgebra.Basic

/-!
# The trace of the string algebra

The string algebra `K.Alg` of a bipartite graph with a Perron–Frobenius weight `μ` of eigenvalue
`β` carries the trace `K.tr` whose value on a matrix `x` of the level `n` is
`(β ^ n * mass)⁻¹ * ∑ p, μ (end of p) * x p p`, where `mass` is the total weight of the initial
vertices. It is positive and faithful, and the numbers of paths that end at a vertex grow like
`β ^ n`, so that the string algebra is infinite-dimensional when `β > 1`.

## Main definitions

* `Subfactor.StringGraph.mass K`: the total weight of the initial vertices.
* `Subfactor.StringGraph.levelTr K n`: the trace of the level `n`.
* `Subfactor.StringGraph.tr K`: the trace of the string algebra.
-/

open Matrix

open scoped ComplexConjugate

namespace Subfactor

namespace StringGraph

variable (K : StringGraph)

/-- The total weight of the initial vertices. -/
noncomputable def mass : ℝ := ∑ v, if K.start v then K.μ v else 0

/-- The mass of the graph is non-negative. -/
theorem mass_nonneg : 0 ≤ K.mass :=
  Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact (K.μ_pos v).le
    · exact le_rfl

/-- The mass of the graph is positive as soon as some vertex is a starting vertex. -/
theorem mass_pos_of_start {v : K.V} (hv : K.start v) : 0 < K.mass := by
  have h1 : (if K.start v then K.μ v else 0) ≤ ∑ w, if K.start w then K.μ w else 0 :=
    Finset.single_le_sum (f := fun v => if K.start v then K.μ v else 0)
      (fun w _ => by
        change 0 ≤ if K.start w then K.μ w else 0
        split_ifs
        · exact (K.μ_pos w).le
        · exact le_rfl) (Finset.mem_univ v)
  rw [if_pos hv] at h1
  exact (K.μ_pos v).trans_le h1

/-- The mass of the graph is positive when the type of starting vertices is nonempty. -/
theorem mass_pos [Nonempty {v // K.start v}] : 0 < K.mass := by
  obtain ⟨v, hv⟩ := ‹Nonempty {v // K.start v}›
  exact K.mass_pos_of_start hv

variable {K} in
/-- The paths of length `0` are the initial vertices. -/
def Path.zeroEquiv : K.Path 0 ≃ {v // K.start v} where
  toFun p := ⟨p.1 0, p.2.1⟩
  invFun v := ⟨fun _ => v.1, v.2, fun i => i.elim0⟩
  left_inv p := Path.ext fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  right_inv _ := rfl

/-- The total weight of the end points of the paths of length `n`. -/
theorem sum_μ_last (n : ℕ) : ∑ p : K.Path n, K.μ p.last = K.β ^ n * K.mass := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, mass, ← Finset.sum_filter,
      Finset.sum_subtype (p := K.start) (Finset.univ.filter K.start) (fun v => by simp) K.μ]
    exact Fintype.sum_equiv Path.zeroEquiv _ _ fun p => rfl
  | succ n ih =>
    rw [sum_path_succ]
    have key : ∀ s : K.Path n,
        (∑ w, if h : K.adj s.last w then K.μ (s.snoc w h).last else 0) = K.β * K.μ s.last := by
      intro s
      rw [← K.sum_μ s.last]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : K.adj s.last w
      · rw [dif_pos h, if_pos h, Path.last_snoc]
      · rw [dif_neg h, if_neg h]
    rw [Finset.sum_congr rfl fun s _ => key s, ← Finset.mul_sum, ih, pow_succ]
    ring

/-! ### The trace -/

/-- The trace of the level `n`. -/
noncomputable def levelTr (n : ℕ) : K.Level n →ₗ[ℂ] ℂ where
  toFun x := ((K.β ^ n * K.mass : ℝ) : ℂ)⁻¹ * ∑ p, (K.μ p.last : ℂ) * x.1 p p
  map_add' x y := by
    change _ * ∑ p, (K.μ p.last : ℂ) * (x.1 p p + y.1 p p) = _
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    change _ * ∑ p, (K.μ p.last : ℂ) * (c * x.1 p p) = c * (_ * ∑ p, (K.μ p.last : ℂ) * x.1 p p)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

/-- The trace on the `n`-th level is the sum of the diagonal entries weighted by `μ` at the ends of
the paths, divided by `β ^ n * mass`. -/
theorem levelTr_apply (n : ℕ) (x : K.Level n) :
    K.levelTr n x = ((K.β ^ n * K.mass : ℝ) : ℂ)⁻¹ * ∑ p, (K.μ p.last : ℂ) * x.1 p p :=
  rfl

/-- The traces on the levels are compatible with the inclusion of a level in the next. -/
theorem levelTr_inclSucc (n : ℕ) (x : K.Level n) :
    K.levelTr (n + 1) (K.inclSucc n x) = K.levelTr n x := by
  rw [levelTr_apply, levelTr_apply, sum_path_succ]
  have key : ∀ s : K.Path n,
      (∑ w, if h : K.adj s.last w then
        (K.μ (s.snoc w h).last : ℂ) * (K.inclSucc n x).1 (s.snoc w h) (s.snoc w h) else 0) =
      (K.β : ℂ) * ((K.μ s.last : ℂ) * x.1 s s) := by
    intro s
    have h1 : ∀ w, (if h : K.adj s.last w then
          (K.μ (s.snoc w h).last : ℂ) * (K.inclSucc n x).1 (s.snoc w h) (s.snoc w h) else 0) =
        ((if K.adj s.last w then K.μ w else 0 : ℝ) : ℂ) * x.1 s s := by
      intro w
      by_cases h : K.adj s.last w
      · rw [dif_pos h, if_pos h, inclSucc_apply, if_pos rfl, Path.last_snoc, Path.init_snoc]
      · rw [dif_neg h, if_neg h, Complex.ofReal_zero, zero_mul]
    rw [Finset.sum_congr rfl fun w _ => h1 w, ← Finset.sum_mul, ← Complex.ofReal_sum, K.sum_μ,
      Complex.ofReal_mul, mul_assoc]
  have hβ : (K.β ^ (n + 1) * K.mass)⁻¹ * K.β = (K.β ^ n * K.mass)⁻¹ := by
    rw [pow_succ, mul_inv, mul_inv, mul_inv]
    calc (K.β ^ n)⁻¹ * K.β⁻¹ * K.mass⁻¹ * K.β
        = (K.β ^ n)⁻¹ * K.mass⁻¹ * (K.β⁻¹ * K.β) := by ring
      _ = _ := by rw [inv_mul_cancel₀ K.β_pos.ne', mul_one]
  have hβ' : ((K.β ^ (n + 1) * K.mass : ℝ) : ℂ)⁻¹ * (K.β : ℂ) = ((K.β ^ n * K.mass : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hβ, Complex.ofReal_inv]
  rw [Finset.sum_congr rfl fun s _ => key s, ← Finset.mul_sum, ← mul_assoc, hβ']

/-- The trace on a level takes the same value on `a * b` and on `b * a`. -/
theorem levelTr_mul_comm (n : ℕ) (a b : K.Level n) :
    K.levelTr n (a * b) = K.levelTr n (b * a) := by
  rw [levelTr_apply, levelTr_apply]
  congr 1
  change ∑ p, (K.μ p.last : ℂ) * (a.1 * b.1) p p = ∑ p, (K.μ p.last : ℂ) * (b.1 * a.1) p p
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.last = q.last
  · rw [h]
    ring
  · rw [mem_Level.mp a.2 p q h]
    ring

/-- The trace on a level of an adjoint is the complex conjugate of the trace. -/
theorem levelTr_star (n : ℕ) (a : K.Level n) :
    K.levelTr n (star a) = starRingEnd ℂ (K.levelTr n a) := by
  rw [levelTr_apply, levelTr_apply, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  rfl

/-- The trace on a level of `star a * a` is a weighted sum of the squared absolute values of the
entries of `a`. -/
theorem levelTr_star_mul_self (n : ℕ) (a : K.Level n) :
    K.levelTr n (star a * a) =
      (((K.β ^ n * K.mass)⁻¹ * ∑ p, ∑ q, K.μ p.last * Complex.normSq (a.1 q p) : ℝ) : ℂ) := by
  rw [levelTr_apply]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  change (K.μ p.last : ℂ) * (star a.1 * a.1) p p = _
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.star_apply, Complex.normSq_eq_conj_mul_self]
  rfl

/-- The trace of the string algebra. -/
noncomputable def tr : K.Alg →ₗ[ℂ] ℂ :=
  StarTower.liftLinear (A := fun n => K.Level n) (f := K.inclSucc) (fun n => K.levelTr n)
    K.levelTr_inclSucc

/-- The trace of the string algebra on the image of an element of the `n`-th level, by the formula
of the trace of that level. -/
theorem tr_ofLevel (n : ℕ) (x : K.Level n) :
    K.tr (K.ofLevel n x) = ((K.β ^ n * K.mass : ℝ) : ℂ)⁻¹ * ∑ p, (K.μ p.last : ℂ) * x.1 p p :=
  rfl

/-- The trace of the string algebra takes the same value on `x * y` and on `y * x`. -/
theorem tr_mul_comm (x y : K.Alg) : K.tr (x * y) = K.tr (y * x) :=
  StarTower.liftLinear_mul_comm (A := fun n => K.Level n) (f := K.inclSucc)
    (fun n => K.levelTr n) K.levelTr_inclSucc K.levelTr_mul_comm x y

/-- The trace of an adjoint is the complex conjugate of the trace. -/
theorem tr_star (x : K.Alg) : K.tr (star x) = conj (K.tr x) :=
  StarTower.liftLinear_star (A := fun n => K.Level n) (f := K.inclSucc)
    (fun n => K.levelTr n) K.levelTr_inclSucc K.levelTr_star x

/-- The trace of `star x * x` is a non-negative real number. -/
theorem tr_star_mul_self_nonneg (x : K.Alg) :
    0 ≤ (K.tr (star x * x)).re ∧ (K.tr (star x * x)).im = 0 := by
  refine StarTower.liftLinear_star_mul_self (A := fun n => K.Level n) (f := K.inclSucc)
    (fun n => K.levelTr n) K.levelTr_inclSucc (P := fun z => 0 ≤ z.re ∧ z.im = 0)
    (fun n a => ?_) x
  rw [levelTr_star_mul_self, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨mul_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg K.β_pos.le n) K.mass_nonneg))
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (K.μ_pos _).le (Complex.normSq_nonneg _)), rfl⟩

/-- The trace is faithful: if the trace of `star x * x` is zero, then `x` is zero. -/
theorem eq_zero_of_tr_star_mul_self (x : K.Alg) (h : K.tr (star x * x) = 0) : x = 0 := by
  refine StarTower.eq_zero_of_liftLinear_star_mul_self (A := fun n => K.Level n)
    (f := K.inclSucc) (fun n => K.levelTr n) K.levelTr_inclSucc (fun n a ha => ?_) h
  rw [levelTr_star_mul_self, Complex.ofReal_eq_zero] at ha
  refine Subtype.ext (Matrix.ext fun q p => ?_)
  have hm : 0 < K.β ^ n * K.mass := mul_pos (pow_pos K.β_pos n) (K.mass_pos_of_start p.2.1)
  have h0 := (mul_eq_zero.mp ha).resolve_left (inv_pos.mpr hm).ne'
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (K.μ_pos _).le (Complex.normSq_nonneg _)).mp h0 p (Finset.mem_univ p)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
    mul_nonneg (K.μ_pos _).le (Complex.normSq_nonneg _)).mp h1 q (Finset.mem_univ q)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (K.μ_pos _).ne')

/-- The trace of the unit is one. -/
theorem tr_one [Nonempty {v // K.start v}] : K.tr 1 = 1 := by
  rw [← map_one (K.ofLevel 0), tr_ofLevel, pow_zero, one_mul]
  have h : ∑ p : K.Path 0, (K.μ p.last : ℂ) * (1 : K.Level 0).1 p p = (K.mass : ℂ) := by
    rw [← one_mul K.mass, ← pow_zero K.β, ← K.sum_μ_last 0, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (K.μ p.last : ℂ) * (1 : Matrix (K.Path 0) (K.Path 0) ℂ) p p = _
    rw [Matrix.one_apply_eq, mul_one]
  rw [h, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr K.mass_pos.ne')]

/-- The trace of the projection at a starting vertex `v` is `μ v / mass`. -/
theorem tr_vertexProj {v : K.V} (hv : K.start v) :
    K.tr (K.vertexProj v) = (K.μ v / K.mass : ℝ) := by
  unfold vertexProj
  rw [tr_ofLevel, pow_zero, one_mul]
  change _ * ∑ p : K.Path 0, (K.μ p.last : ℂ) * (if p = p ∧ p.1 0 = v then 1 else 0) = _
  rw [Finset.sum_eq_single (Path.zeroEquiv.symm ⟨v, hv⟩)]
  · have h1 : (Path.zeroEquiv.symm ⟨v, hv⟩ : K.Path 0).1 0 = v := rfl
    have h2 : (Path.zeroEquiv.symm ⟨v, hv⟩ : K.Path 0).last = v := rfl
    rw [if_pos ⟨rfl, h1⟩, h2, mul_one, Complex.ofReal_div, div_eq_inv_mul]
  · intro p _ hp
    have h1 : ¬ (p = p ∧ p.1 0 = v) := fun h => hp (by
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext h.2)
    rw [if_neg h1, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The numbers of paths -/

/-- The number of paths of length `n` ending at `v`, as a sum of indicators over all paths. -/
theorem card_path_eq_sum (n : ℕ) (v : K.V) :
    (Fintype.card {p : K.Path n // p.last = v} : ℝ) =
      ∑ p : K.Path n, if p.last = v then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

/-- There is one path of length zero ending at a starting vertex, and none ending at another vertex.
-/
theorem card_path_zero (v : K.V) :
    (Fintype.card {p : K.Path 0 // p.last = v} : ℝ) = if K.start v then 1 else 0 := by
  by_cases hv : K.start v
  · rw [if_pos hv]
    have h : Fintype.card {p : K.Path 0 // p.last = v} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨Path.zeroEquiv.symm ⟨v, hv⟩, rfl⟩, fun p =>
        Subtype.ext (Path.ext fun i => by
          obtain rfl : i = Fin.last 0 := Fin.fin_one_eq_zero i
          exact p.2)⟩
    rw [h, Nat.cast_one]
  · rw [if_neg hv]
    have h : Fintype.card {p : K.Path 0 // p.last = v} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun p => hv (p.2 ▸ p.1.2.1)⟩
    rw [h, Nat.cast_zero]

/-- The number of paths of length `n + 1` ending at `v` is the sum over the neighbours `w` of `v` of
the number of paths of length `n` ending at `w`. -/
theorem card_path_succ (n : ℕ) (v : K.V) :
    (Fintype.card {p : K.Path (n + 1) // p.last = v} : ℝ) =
      ∑ w, if K.adj w v then (Fintype.card {p : K.Path n // p.last = w} : ℝ) else 0 := by
  rw [card_path_eq_sum, sum_path_succ]
  have h1 : ∀ s : K.Path n,
      (∑ w, if h : K.adj s.last w then (if (s.snoc w h).last = v then (1 : ℝ) else 0) else 0) =
        ∑ w, if K.adj w v then (if s.last = w then (1 : ℝ) else 0) else 0 := by
    intro s
    rw [Finset.sum_eq_single v, Finset.sum_eq_single s.last]
    · by_cases h : K.adj s.last v
      · rw [dif_pos h, Path.last_snoc, if_pos rfl, if_pos h, if_pos rfl]
      · rw [dif_neg h, if_neg h]
    · intro w _ hw
      rw [if_neg (Ne.symm hw), ite_self]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro w _ hw
      by_cases h : K.adj s.last w
      · rw [dif_pos h, Path.last_snoc, if_neg hw]
      · rw [dif_neg h]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : K.adj w v
  · simp only [if_pos h]
    rw [card_path_eq_sum]
  · simp only [if_neg h, Finset.sum_const_zero]

/-- The number of paths of length `n` that end at `v`, between the Perron–Frobenius bounds. -/
theorem card_path_le (n : ℕ) (v : K.V) :
    (Fintype.card {p : K.Path n // p.last = v} : ℝ) * ⨅ a, K.μ a ≤ K.β ^ n * K.μ v := by
  induction n generalizing v with
  | zero =>
    rw [card_path_zero, pow_zero, one_mul]
    split_ifs
    · rw [one_mul]
      exact ciInf_le (Set.finite_range K.μ).bddBelow v
    · rw [zero_mul]
      exact (K.μ_pos v).le
  | succ n ih =>
    rw [card_path_succ, Finset.sum_mul, pow_succ, mul_assoc, ← K.sum_μ v, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h : K.adj w v
    · rw [if_pos h, if_pos (K.adj_symm h)]
      exact ih w
    · rw [if_neg h, if_neg fun h' => h (K.adj_symm h'), zero_mul, mul_zero]

/-- If `v` is a starting vertex exactly when `n` is even, then `β ^ n * μ v` is at most the number
of paths of length `n` ending at `v` times the largest value of `μ`. -/
theorem le_card_path (n : ℕ) (v : K.V) (hv : K.start v ↔ Even n) :
    K.β ^ n * K.μ v ≤ (Fintype.card {p : K.Path n // p.last = v} : ℝ) * ⨆ a, K.μ a := by
  induction n generalizing v with
  | zero =>
    rw [card_path_zero, pow_zero, one_mul, if_pos (hv.mpr Even.zero), one_mul]
    exact le_ciSup (Set.finite_range K.μ).bddAbove v
  | succ n ih =>
    rw [card_path_succ, Finset.sum_mul, pow_succ, mul_assoc, ← K.sum_μ v, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h : K.adj w v
    · rw [if_pos h, if_pos (K.adj_symm h)]
      refine ih w ?_
      rw [K.start_iff_not h, hv, Nat.even_add_one, not_not]
    · rw [if_neg h, if_neg fun h' => h (K.adj_symm h'), zero_mul, mul_zero]

/-- The string algebra is infinite-dimensional when the eigenvalue exceeds `1`. -/
theorem not_finiteDimensional_alg [Nonempty {v // K.start v}] (hβ : 1 < K.β) :
    ¬ FiniteDimensional ℂ K.Alg := by
  intro hfin
  have hcard : ∀ n, (Fintype.card (K.Path n) : ℝ) ≤ Module.finrank ℂ K.Alg := by
    intro n
    have h1 : Fintype.card (K.Path n) ≤ Module.finrank ℂ K.Alg := by
      rw [← Module.finrank_fintype_fun_eq_card ℂ]
      let d : (K.Path n → ℂ) →ₗ[ℂ] K.Alg :=
        (K.ofLevel n).toAlgHom.toLinearMap ∘ₗ
          { toFun := fun c => (⟨Matrix.diagonal c, fun p q hpq =>
              Matrix.diagonal_apply_ne _ fun h => hpq (congrArg Path.last h)⟩ : K.Level n)
            map_add' := fun c c' => Subtype.ext (Matrix.diagonal_add c c').symm
            map_smul' := fun r c => Subtype.ext (Matrix.diagonal_smul r c) }
      refine LinearMap.finrank_le_finrank_of_injective (f := d) ?_
      intro c c' hcc
      have h2 := congrArg Subtype.val (K.ofLevel_injective n hcc)
      exact Matrix.diagonal_injective h2
    exact_mod_cast h1
  have hsum : ∀ n, K.β ^ n * K.mass ≤ Module.finrank ℂ K.Alg * ∑ a, K.μ a := by
    intro n
    rw [← K.sum_μ_last n]
    calc ∑ p : K.Path n, K.μ p.last ≤ ∑ _p : K.Path n, ∑ a, K.μ a :=
          Finset.sum_le_sum fun p _ =>
            Finset.single_le_sum (fun a _ => (K.μ_pos a).le) (Finset.mem_univ _)
      _ = Fintype.card (K.Path n) * ∑ a, K.μ a := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcard n)
          (Finset.sum_nonneg fun a _ => (K.μ_pos a).le)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (Module.finrank ℂ K.Alg * (∑ a, K.μ a) / K.mass) hβ
  rw [div_lt_iff₀ K.mass_pos] at hn
  exact absurd (hsum n) (not_le.mpr hn)

end StringGraph

end Subfactor
