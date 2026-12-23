/-
Rational solutions of families of linear systems on finitely many pieces.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexRational
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Matrices
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Sections of families of linear systems

Let a linear system with complex rational coefficients on a constructible set have, at every
point, a solution at which a given polynomial does not vanish.  Then the set is covered by
finitely many disjoint constructible pieces on each of which such a solution is rational.  The
free unknowns are given values in a fixed finite grid and the others are found by Cramer's rule.
In particular an orbit of a group of invertible matrices on pairs of an endomorphism and a
vector has rational frames on pieces.

## Main results

* `SkeinStructure.Constructible.exists_rational_solution`.
* `SkeinStructure.Constructible.isConstructible_setOf_exists_solution`.
-/

open Set MvPolynomial Matrix

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} {ι κ : Type*} [Fintype ι]

open scoped Classical in
/-- The solution of the chosen square subsystem with the other unknowns taken from `v`. -/
def completion (A : Matrix κ ι ℂ) (b : κ → ℂ) {r : ℕ} (R : Fin r → κ) (c : Fin r → ι)
    (v : ι → ℂ) (j : ι) : ℂ :=
  (if j ∈ Set.range c then 0 else v j) +
    ∑ k, if c k = j then
      ((A.submatrix R c)⁻¹ *ᵥ fun i => b (R i) -
        ∑ l, A (R i) l * if l ∈ Set.range c then 0 else v l) k
    else 0

/-- A solvable system has a square subsystem whose completions are the solutions, and every
solution is one of them. -/
theorem exists_subsystem [Fintype κ] (A : Matrix κ ι ℂ) (b : κ → ℂ) {g : ι → ℂ}
    (hg : A *ᵥ g = b) :
    ∃ r ≤ Fintype.card ι, ∃ (R : Fin r → κ) (c : Fin r → ι), (A.submatrix R c).det ≠ 0 ∧
      (∀ v, A *ᵥ completion A b R c v = b) ∧ completion A b R c g = g := by
  classical
  obtain ⟨R, hR⟩ := exists_linearIndependent_rows A (r := A.rank) le_rfl
  have hrank : (A.submatrix R id)ᵀ.rank = A.rank := by
    rw [Matrix.rank_transpose, hR.rank_matrix, Fintype.card_fin]
  obtain ⟨c, hc⟩ := exists_linearIndependent_rows _ hrank.ge
  have hdet : (A.submatrix R c).det ≠ 0 := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hc)
    rw [← Matrix.det_transpose]
    exact hu.ne_zero
  have hinj : Function.Injective c := fun i j h => by
    by_contra hij
    exact hdet (Matrix.det_zero_of_column_eq hij fun k => by simp [h])
  have hspan : ∀ i, A.row i ∈ Submodule.span ℂ (Set.range (A.submatrix R id).row) := fun i => by
    have hle : Submodule.span ℂ (Set.range (A.submatrix R id).row) ≤
        Submodule.span ℂ (Set.range A.row) :=
      Submodule.span_mono (Set.range_subset_iff.2 fun k => ⟨R k, rfl⟩)
    rw [Submodule.eq_of_le_of_finrank_le hle (by
      rw [← Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hR, Fintype.card_fin])]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hlin : ∀ (i : κ) (v : ι → ℂ), (A *ᵥ completion A b R c v) i =
      (∑ l, A i l * if l ∈ Set.range c then 0 else v l) +
        ∑ k, A i (c k) * ((A.submatrix R c)⁻¹ *ᵥ fun m => b (R m) -
          ∑ l, A (R m) l * if l ∈ Set.range c then 0 else v l) k := fun i v => by
    simp only [Matrix.mulVec, dotProduct, completion, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_ite, Finset.mul_sum]
  have hsol : ∀ v, A *ᵥ completion A b R c v = b := fun v => by
    have hRows : ∀ m, (A *ᵥ completion A b R c v) (R m) = b (R m) := fun m => by
      rw [hlin]
      have := congrFun (Matrix.mulVec_mulVec (fun m => b (R m) -
        ∑ l, A (R m) l * if l ∈ Set.range c then 0 else v l) (A.submatrix R c)
        (A.submatrix R c)⁻¹) m
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec] at this
      rw [show (∑ k, A (R m) (c k) * _) = _ from this]
      ring
    funext i
    obtain ⟨α, hα⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hspan i)
    have key : ∀ x : ι → ℂ, (A *ᵥ x) i = ∑ m, α m * (A *ᵥ x) (R m) := fun x => by
      show A.row i ⬝ᵥ x = _
      rw [← hα, sum_dotProduct]
      simp only [Matrix.mulVec, smul_dotProduct, smul_eq_mul]
      rfl
    rw [key]
    simp only [hRows]
    rw [← congrFun hg i, key]
    simp [hg]
  refine ⟨A.rank, A.rank_le_card_width, R, c, hdet, hsol, ?_⟩
  set d := completion A b R c g - g with hd
  have hoff : ∀ j, j ∉ Set.range c → d j = 0 := fun j hj => by
    have : ∀ k, c k ≠ j := fun k h => hj ⟨k, h⟩
    simp [hd, completion, hj, this]
  have hAd : A *ᵥ d = 0 := by rw [hd, Matrix.mulVec_sub, hsol, hg, sub_self]
  have hz : (A.submatrix R c) *ᵥ (d ∘ c) = 0 := by
    funext m
    refine Eq.trans ?_ (congrFun hAd (R m))
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Fintype.sum_of_injective c hinj _ (fun l => A (R m) l * d l)
      (fun l hl => by simp [hoff l hl]) fun _ => rfl
  have hd0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hz
  refine sub_eq_zero.1 (show d = 0 from funext fun j => ?_)
  by_cases hj : j ∈ Set.range c
  · obtain ⟨k, rfl⟩ := hj
    exact congrFun hd0 k
  · exact hoff j hj

/-- A grid of fixed size meets the non-zeros of a polynomial of bounded degree. -/
theorem exists_grid_eval_ne_zero {p : MvPolynomial ι ℂ} (hp : p ≠ 0) {D : ℕ}
    (hD : p.totalDegree ≤ D) : ∃ v : ι → Fin (D + 1), eval (fun i => ((v i : ℕ) : ℂ)) p ≠ 0 := by
  classical
  by_contra! h
  refine hp (eq_zero_of_eval_zero_at_prod_finset p
    (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : ℂ)) (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree p i).trans hD)
  · simp only [Finset.mem_image, Finset.mem_range] at hx
    choose v hv hvx using hx
    rw [show x = fun i => (((⟨v i, hv i⟩ : Fin (D + 1)) : ℕ) : ℂ) from funext fun i => (hvx i).symm]
    exact h _

omit [Fintype ι] in
/-- Affine substitutions do not raise the degree. -/
theorem totalDegree_bind₁_le (p : MvPolynomial ι ℂ) (q : ι → MvPolynomial ι ℂ)
    (hq : ∀ i, (q i).totalDegree ≤ 1) : (bind₁ q p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_totalDegree hm))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hq i))

/-- A completion at which `p` does not vanish has values in the grid. -/
theorem exists_grid_completion (A : Matrix κ ι ℂ) (b : κ → ℂ) {r : ℕ} (R : Fin r → κ)
    (c : Fin r → ι) (p : MvPolynomial ι ℂ) {g : ι → ℂ}
    (hg : eval (completion A b R c g) p ≠ 0) :
    ∃ v : ι → Fin (p.totalDegree + 1),
      eval (completion A b R c fun i => ((v i : ℕ) : ℂ)) p ≠ 0 := by
  classical
  let w : ι → MvPolynomial ι ℂ := fun l => if l ∈ Set.range c then 0 else X l
  let q : ι → MvPolynomial ι ℂ := fun j => w j + ∑ k, if c k = j then
    ∑ m, C ((A.submatrix R c)⁻¹ k m) * (C (b (R m)) - ∑ l, C (A (R m) l) * w l) else 0
  have hq : ∀ v j, eval v (q j) = completion A b R c v j := fun v j => by
    have hw : ∀ l, eval v (w l) = if l ∈ Set.range c then 0 else v l := fun l => by
      simp only [w]
      split <;> simp
    simp only [q, completion, map_add, map_sum, hw]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split <;> simp [Matrix.mulVec, dotProduct, hw]
  have hev : ∀ v, eval v (bind₁ q p) = eval (completion A b R c v) p := fun v =>
    (eval₂Hom_bind₁ (RingHom.id ℂ) v q p).trans
      (congrArg (fun x => eval x p) (funext (hq v)))
  have hne : bind₁ q p ≠ 0 := fun h => hg (by rw [← hev, h, map_zero])
  have hw1 : ∀ l, (w l).totalDegree ≤ 1 := fun l => by
    simp only [w]
    split <;> simp
  have hq1 : ∀ j, (q j).totalDegree ≤ 1 := fun j => by
    refine (totalDegree_add _ _).trans (max_le (hw1 j) (totalDegree_finsetSum_le fun k _ => ?_))
    split
    · refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun l _ =>
        (totalDegree_mul _ _).trans ?_))
      rw [totalDegree_C, zero_add]
      exact hw1 l
    · simp
  obtain ⟨v, hv⟩ := exists_grid_eval_ne_zero hne (totalDegree_bind₁_le p q hq1)
  exact ⟨v, by rwa [← hev]⟩

/-- The zeros of a rational function on a constructible set are constructible. -/
theorem IsRationalOn.isConstructible_zeros {φ : (σ → ℝ) → ℂ} {X : Set (σ → ℝ)}
    (hφ : IsRationalOn φ X) (hX : IsConstructible X) :
    IsConstructible (X ∩ {x | φ x = 0}) := by
  obtain ⟨B, hB, h⟩ := hφ.exists_isAlgebraic_zeros
  exact h ▸ hX.inter hB.isConstructible

/-- The determinant of a matrix of rational functions is rational. -/
theorem IsRationalOn.det {r : Type*} [Fintype r] [DecidableEq r] {M : (σ → ℝ) → Matrix r r ℂ}
    {X : Set (σ → ℝ)} (h : ∀ i j, IsRationalOn (fun x => M x i j) X) :
    IsRationalOn (fun x => (M x).det) X := by
  simp only [Matrix.det_apply']
  exact IsRationalOn.sum _ fun π _ =>
    (IsRationalOn.const _ X).mul (IsRationalOn.prod _ fun i _ => h _ i)

/-- The entries of the inverse of a matrix of rational functions are rational where it is
invertible. -/
theorem IsRationalOn.nonsingInv {r : Type*} [Fintype r] [DecidableEq r]
    {M : (σ → ℝ) → Matrix r r ℂ} {X : Set (σ → ℝ)} (h : ∀ i j, IsRationalOn (fun x => M x i j) X)
    (h0 : ∀ x ∈ X, (M x).det ≠ 0) (i j : r) : IsRationalOn (fun x => (M x)⁻¹ i j) X := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((IsRationalOn.det h).inv h0).mul (IsRationalOn.det fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split
  · exact IsRationalOn.const _ X
  · exact h a b

omit [Fintype ι] in
/-- A polynomial of rational functions is rational. -/
theorem IsRationalOn.eval {f : (σ → ℝ) → ι → ℂ} {X : Set (σ → ℝ)}
    (h : ∀ i, IsRationalOn (fun x => f x i) X) (p : MvPolynomial ι ℂ) :
    IsRationalOn (fun x => MvPolynomial.eval (f x) p) X := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using IsRationalOn.const a X
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (h i)

/-- The points of a constructible set at which a linear system with rational coefficients has a
solution with `p` non-zero fall into finitely many disjoint constructible pieces on which such a
solution is rational. -/
theorem exists_rational_solution_pieces [Fintype κ] {X : Set (σ → ℝ)} (hX : IsConstructible X)
    (A : (σ → ℝ) → Matrix κ ι ℂ) (b : (σ → ℝ) → κ → ℂ)
    (hA : ∀ k i, IsRationalOn (fun x => A x k i) X) (hb : ∀ k, IsRationalOn (fun x => b x k) X)
    (p : MvPolynomial ι ℂ) :
    ∃ (N : ℕ) (S : Fin N → Set (σ → ℝ)) (g : Fin N → (σ → ℝ) → ι → ℂ),
      (∀ n, IsConstructible (S n)) ∧ (Pairwise fun m n => Disjoint (S m) (S n)) ∧
      {x ∈ X | ∃ g, A x *ᵥ g = b x ∧ eval g p ≠ 0} = ⋃ n, S n ∧
      (∀ n i, IsRationalOn (fun x => g n x i) (S n)) ∧
      ∀ n, ∀ x ∈ S n, A x *ᵥ g n x = b x ∧ eval (g n x) p ≠ 0 := by
  classical
  let T := Σ r : Fin (Fintype.card ι + 1),
    (Fin r → κ) × (Fin r → ι) × (ι → Fin (p.totalDegree + 1))
  let sol : T → (σ → ℝ) → ι → ℂ := fun t x =>
    completion (A x) (b x) t.2.1 t.2.2.1 fun i => ((t.2.2.2 i : ℕ) : ℂ)
  let D : T → Set (σ → ℝ) := fun t => X \ (X ∩ {x | ((A x).submatrix t.2.1 t.2.2.1).det = 0})
  let U : T → Set (σ → ℝ) := fun t =>
    (D t ∩ ⋂ k : κ, D t ∩ {x | (A x *ᵥ sol t x) k - b x k = 0}) \
      (D t ∩ {x | eval (sol t x) p = 0})
  have hDsub : ∀ t, D t ⊆ X := fun t => sdiff_subset
  have hdetX : ∀ t : T, IsRationalOn (fun x => ((A x).submatrix t.2.1 t.2.2.1).det) X :=
    fun t => IsRationalOn.det fun i j => hA (t.2.1 i) (t.2.2.1 j)
  have hDc : ∀ t, IsConstructible (D t) := fun t =>
    hX.diff ((hdetX t).isConstructible_zeros hX)
  have hD0 : ∀ t, ∀ x ∈ D t, ((A x).submatrix t.2.1 t.2.2.1).det ≠ 0 :=
    fun t x hx h => hx.2 ⟨hx.1, h⟩
  have hsolRat : ∀ t i, IsRationalOn (fun x => sol t x i) (D t) := fun t i => by
    simp only [sol, completion, Matrix.mulVec, dotProduct]
    refine IsRationalOn.add ?_ (IsRationalOn.sum _ fun k _ => ?_)
    · exact IsRationalOn.const _ _
    · split
      · exact IsRationalOn.sum _ fun m _ => (IsRationalOn.nonsingInv
          (fun a c => (hA (t.2.1 a) (t.2.2.1 c)).mono (hDsub t)) (hD0 t) k m).mul
          (((hb _).mono (hDsub t)).sub (IsRationalOn.sum _ fun l _ =>
            ((hA _ l).mono (hDsub t)).mul (IsRationalOn.const _ _)))
      · exact IsRationalOn.const _ _
  have hU : ∀ t, IsConstructible (U t) := fun t => by
    refine IsConstructible.diff ?_ ((IsRationalOn.eval (hsolRat t) p).isConstructible_zeros (hDc t))
    have hk : ∀ k, IsConstructible (D t ∩ {x | (A x *ᵥ sol t x) k - b x k = 0}) := fun k => by
      refine IsRationalOn.isConstructible_zeros
        (IsRationalOn.sub ?_ ((hb k).mono (hDsub t))) (hDc t)
      simp only [Matrix.mulVec, dotProduct]
      exact IsRationalOn.sum _ fun l _ => ((hA k l).mono (hDsub t)).mul (hsolRat t l)
    rw [show (⋂ k : κ, D t ∩ {x | (A x *ᵥ sol t x) k - b x k = 0}) =
      (⋃ k ∈ (Finset.univ : Finset κ), (D t ∩ {x | (A x *ᵥ sol t x) k - b x k = 0})ᶜ)ᶜ by
        simp [Set.compl_iUnion]]
    exact (hDc t).inter (IsConstructible.iUnion_finset _ fun k _ => (hk k).compl).compl
  have hUmem : ∀ t x, x ∈ U t → x ∈ D t ∧ A x *ᵥ sol t x = b x ∧ eval (sol t x) p ≠ 0 :=
    fun t x hx => ⟨hx.1.1, funext fun k => sub_eq_zero.1 ((mem_iInter.1 hx.1.2 k).2),
      fun h => hx.2 ⟨hx.1.1, h⟩⟩
  have hcover : ∀ x ∈ X, (∃ g, A x *ᵥ g = b x ∧ eval g p ≠ 0) → ∃ t, x ∈ U t :=
      fun x hx hsol => by
    obtain ⟨g, hg, hgp⟩ := hsol
    obtain ⟨r, hr, R, c, hdet, hall, hfix⟩ := exists_subsystem (A x) (b x) hg
    obtain ⟨v, hv⟩ := exists_grid_completion (A x) (b x) R c p (g := g) (by rwa [hfix])
    have hxD : x ∈ D ⟨⟨r, Nat.lt_succ_of_le hr⟩, R, c, v⟩ := ⟨hx, fun h => hdet h.2⟩
    exact ⟨⟨⟨r, Nat.lt_succ_of_le hr⟩, R, c, v⟩,
      ⟨hxD, mem_iInter.2 fun k => ⟨hxD, sub_eq_zero.2 (congrFun (hall _) k)⟩⟩,
      fun h => hv h.2⟩
  let e := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun n => U (e n) \
      ⋃ m ∈ Finset.univ.filter (· < n), U (e m), fun n => sol (e n),
    fun n => (hU _).diff (IsConstructible.iUnion_finset _ fun m _ => hU _), ?_, ?_,
    fun n i => (hsolRat (e n) i).mono fun x hx => (hUmem _ x hx.1).1,
    fun n x hx => (hUmem _ x hx.1).2⟩
  · intro m n hmn
    refine Set.disjoint_left.2 fun x hm hn => ?_
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hn.2 (mem_iUnion₂.2 ⟨m, by simpa using h, hm.1⟩)
    · exact hm.2 (mem_iUnion₂.2 ⟨n, by simpa using h, hn.1⟩)
  · ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨t, ht⟩ := hcover x hx.1 hx.2
      have hne : (Finset.univ.filter fun n => x ∈ U (e n)).Nonempty :=
        ⟨e.symm t, by simpa using ht⟩
      obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image _ id hne
      refine mem_iUnion.2 ⟨n, (Finset.mem_filter.1 hn).2, fun h => ?_⟩
      obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 h
      exact absurd (hmin m (by simpa using hxm)) (not_le.2 (Finset.mem_filter.1 hm).2)
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact ⟨hDsub _ (hUmem _ x hn.1).1, _, (hUmem _ x hn.1).2⟩

/-- The points at which a linear system with rational coefficients has a solution with `p`
non-zero form a constructible set, such as an orbit of a group of invertible matrices. -/
theorem isConstructible_setOf_exists_solution [Fintype κ] {X : Set (σ → ℝ)}
    (hX : IsConstructible X) (A : (σ → ℝ) → Matrix κ ι ℂ) (b : (σ → ℝ) → κ → ℂ)
    (hA : ∀ k i, IsRationalOn (fun x => A x k i) X) (hb : ∀ k, IsRationalOn (fun x => b x k) X)
    (p : MvPolynomial ι ℂ) :
    IsConstructible {x ∈ X | ∃ g, A x *ᵥ g = b x ∧ eval g p ≠ 0} := by
  obtain ⟨N, S, g, hS, -, hU, -⟩ := exists_rational_solution_pieces hX A b hA hb p
  rw [hU]
  simpa using IsConstructible.iUnion_finset Finset.univ fun n _ => hS n

/-- **Rational solutions on pieces.**  If at every point of a constructible set a linear system
with rational coefficients has a solution at which `p` does not vanish, then the set is a finite
disjoint union of constructible pieces on which such a solution is rational. -/
theorem exists_rational_solution [Fintype κ] {X : Set (σ → ℝ)} (hX : IsConstructible X)
    (A : (σ → ℝ) → Matrix κ ι ℂ) (b : (σ → ℝ) → κ → ℂ)
    (hA : ∀ k i, IsRationalOn (fun x => A x k i) X) (hb : ∀ k, IsRationalOn (fun x => b x k) X)
    (p : MvPolynomial ι ℂ) (hsol : ∀ x ∈ X, ∃ g, A x *ᵥ g = b x ∧ eval g p ≠ 0) :
    ∃ (N : ℕ) (S : Fin N → Set (σ → ℝ)) (g : Fin N → (σ → ℝ) → ι → ℂ),
      (∀ n, IsConstructible (S n)) ∧ (Pairwise fun m n => Disjoint (S m) (S n)) ∧
      X = ⋃ n, S n ∧ (∀ n i, IsRationalOn (fun x => g n x i) (S n)) ∧
      ∀ n, ∀ x ∈ S n, A x *ᵥ g n x = b x ∧ eval (g n x) p ≠ 0 := by
  obtain ⟨N, S, g, h1, h2, h3, h4⟩ := exists_rational_solution_pieces hX A b hA hb p
  refine ⟨N, S, g, h1, h2, ?_, h4⟩
  rw [← h3]
  exact Set.ext fun x => ⟨fun hx => ⟨hx, hsol x hx⟩, fun hx => hx.1⟩

end SkeinStructure.Constructible

end
