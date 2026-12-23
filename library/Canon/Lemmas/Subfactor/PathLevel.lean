import Canon.Lemmas.JonesRep.PathModel
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.BigOperators.Field

/-!
# The levels of the path model and their traces

The path model on the line graph with vertices `1, …, r - 1` gives, for every `N`, matrices on
the sequences of `N + 1` vertices (`JonesRep.bigTL`) that satisfy the Temperley–Lieb relations on
the walks from `1`. This file organises these levels into a tower with traces:

* `Subfactor.PathLevel.up`: the unital `*`-embedding of the matrices of level `N` into those of
  level `N + 1` (`up_one`, `up_mul`, `up_star`);
* `Subfactor.PathLevel.ltr`: the trace of level `N`, the sum of the diagonal entries against the
  weights `λ_ℓ / (d ^ N λ_1)` of the walks; it is compatible with the embedding (`ltr_up`),
  positive (`ltr_star_mul_self_nonneg`), unital (`ltr_one`) and tracial on the matrices that
  respect the walks (`ltr_mul_comm`);
* `Subfactor.PathLevel.proj`: the Jones projections of a level, which are coherent (`up_proj`),
  satisfy the relations of Jones on the walks (`nullOn_proj_sq`, `nullOn_proj_triple`,
  `nullOn_proj_triple'`, `proj_comm`) and the Markov property `ltr_up_mul_proj`.
-/

open JonesRep Matrix
open scoped ComplexOrder ComplexConjugate

namespace Subfactor

namespace PathLevel

variable {r N : ℕ}

/-- The matrices of level `N` of the path model: the complex matrices on all sequences of
`N + 1` vertices. -/
abbrev Level (r N : ℕ) : Type := Matrix (Fin (N + 1) → Fin r) (Fin (N + 1) → Fin r) ℂ

/-- A sequence of vertices is a walk when it is a walk from `1` to its last vertex. -/
def IsWalk (p : Fin (N + 1) → Fin r) : Prop := IsPath r N (p (Fin.last N)) p

/-- Being a walk is decidable. -/
instance IsWalk.instDecidable (p : Fin (N + 1) → Fin r) : Decidable (IsWalk p) :=
  inferInstanceAs (Decidable (IsPath r N (p (Fin.last N)) p))

/-- A walk from `1` to `ℓ` is a walk whose last vertex is `ℓ`. -/
theorem isPath_iff {ℓ : ℕ} {p : Fin (N + 1) → Fin r} :
    IsPath r N ℓ p ↔ IsWalk p ∧ (p (Fin.last N) : ℕ) = ℓ := by
  constructor
  · intro h
    have h2 : (p (Fin.last N) : ℕ) = ℓ := h.2.1
    refine ⟨?_, h2⟩
    unfold IsWalk
    rw [h2]
    exact h
  · rintro ⟨h, rfl⟩
    exact h

/-- Appending a vertex to a sequence gives a walk exactly when the sequence is a walk and the
new vertex is a neighbour of its last vertex. -/
theorem isWalk_snoc (s : Fin (N + 1) → Fin r) (v : Fin r) :
    IsWalk (Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) ↔
      IsWalk s ∧ Adj v (s (Fin.last N)) := by
  unfold IsWalk IsPath Adj
  have h0 : (Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) 0 = s 0 :=
    Fin.snoc_castSucc (α := fun _ => Fin r) v s 0
  have hl : (Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) (Fin.last (N + 1)) = v :=
    Fin.snoc_last (α := fun _ => Fin r) v s
  have hc : ∀ i : Fin (N + 1),
      (Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) i.castSucc = s i :=
    fun i => Fin.snoc_castSucc (α := fun _ => Fin r) v s i
  rw [h0, hl, Fin.forall_fin_succ' (P := fun j =>
    ((Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) j : ℕ) ≠ 0),
    Fin.forall_fin_succ' (P := fun j : Fin (N + 1) =>
      ((Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) j.castSucc : ℕ) + 1 =
        (Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) j.succ ∨
      ((Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) j.succ : ℕ) + 1 =
        (Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) j.castSucc)]
  simp only [hc, hl, Fin.succ_last]
  have hc' : ∀ i : Fin N,
      (Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) i.succ.castSucc = s i.succ :=
    fun i => hc i.succ
  simp only [Fin.succ_castSucc, hc']
  tauto

/-- The restriction of a walk to its first vertices is a walk. -/
theorem IsWalk.init {p : Fin (N + 2) → Fin r} (h : IsWalk p) :
    IsWalk (Fin.init (α := fun _ => Fin r) p : Fin (N + 1) → Fin r) := by
  have h1 : (Fin.snoc (α := fun _ => Fin r) (Fin.init (α := fun _ => Fin r) p)
      (p (Fin.last (N + 1))) : Fin (N + 2) → Fin r) = p :=
    Fin.snoc_init_self (α := fun _ => Fin r) p
  rw [← h1] at h
  exact ((isWalk_snoc _ _).mp h).1

/-- A sum over the sequences of `N + 2` vertices is a sum over the sequences of `N + 1`
vertices and the last vertex. -/
theorem sum_snoc {M : Type*} [AddCommMonoid M] (F : (Fin (N + 2) → Fin r) → M) :
    ∑ p, F p = ∑ s : Fin (N + 1) → Fin r, ∑ v : Fin r,
      F (Fin.snoc (α := fun _ => Fin r) s v) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (N + 2) => Fin r)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-! ### The embedding of a level into the next -/

/-- The embedding of the matrices of level `N` into those of level `N + 1`: a matrix acts on the
first `N + 1` vertices and leaves the last vertex alone. -/
def up (x : Level r N) : Level r (N + 1) := fun p q =>
  if p (Fin.last (N + 1)) = q (Fin.last (N + 1)) then
    x (Fin.init (α := fun _ => Fin r) p) (Fin.init (α := fun _ => Fin r) q) else 0

/-- The entries of an embedded matrix at extended sequences. -/
theorem up_snoc (x : Level r N) (s t : Fin (N + 1) → Fin r) (v w : Fin r) :
    up x (Fin.snoc (α := fun _ => Fin r) s v) (Fin.snoc (α := fun _ => Fin r) t w) =
      if v = w then x s t else 0 := by
  unfold up
  rw [Fin.snoc_last (α := fun _ => Fin r), Fin.snoc_last (α := fun _ => Fin r),
    Fin.init_snoc (α := fun _ => Fin r), Fin.init_snoc (α := fun _ => Fin r)]

/-- Two sequences are equal when their last vertices and their restrictions are equal. -/
theorem eq_of_last_of_init {p q : Fin (N + 2) → Fin r}
    (h1 : p (Fin.last (N + 1)) = q (Fin.last (N + 1)))
    (h2 : (Fin.init (α := fun _ => Fin r) p : Fin (N + 1) → Fin r) =
      Fin.init (α := fun _ => Fin r) q) : p = q := by
  rw [← Fin.snoc_init_self (α := fun _ => Fin r) p, ← Fin.snoc_init_self (α := fun _ => Fin r) q,
    h1, h2]

/-- The embedding is unital. -/
theorem up_one : up (1 : Level r N) = 1 := by
  ext p q
  unfold up
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [Matrix.one_apply_ne hpq]
    by_cases h1 : p (Fin.last (N + 1)) = q (Fin.last (N + 1))
    · rw [if_pos h1, Matrix.one_apply_ne]
      exact fun h2 => hpq (eq_of_last_of_init h1 h2)
    · rw [if_neg h1]

/-- The entries of an embedded matrix. -/
theorem up_apply (x : Level r N) (p q : Fin (N + 2) → Fin r) :
    up x p q = if p (Fin.last (N + 1)) = q (Fin.last (N + 1)) then
      x (Fin.init (α := fun _ => Fin r) p) (Fin.init (α := fun _ => Fin r) q) else 0 := rfl

/-- The embedding is additive. -/
theorem up_add (x y : Level r N) : up (x + y) = up x + up y := by
  ext p q
  rw [Matrix.add_apply, up_apply, up_apply, up_apply]
  by_cases h1 : p (Fin.last (N + 1)) = q (Fin.last (N + 1))
  · rw [if_pos h1, if_pos h1, if_pos h1, Matrix.add_apply]
  · rw [if_neg h1, if_neg h1, if_neg h1, add_zero]

/-- The embedding is homogeneous. -/
theorem up_smul (c : ℂ) (x : Level r N) : up (c • x) = c • up x := by
  ext p q
  rw [Matrix.smul_apply, up_apply, up_apply]
  by_cases h1 : p (Fin.last (N + 1)) = q (Fin.last (N + 1))
  · rw [if_pos h1, if_pos h1, Matrix.smul_apply]
  · rw [if_neg h1, if_neg h1, smul_zero]

/-- The embedding preserves adjoints. -/
theorem up_star (x : Level r N) : up (star x) = star (up x) := by
  ext p q
  rw [Matrix.star_apply]
  unfold up
  by_cases h1 : p (Fin.last (N + 1)) = q (Fin.last (N + 1))
  · rw [if_pos h1, if_pos h1.symm, Matrix.star_apply]
  · rw [if_neg h1, if_neg (fun h => h1 h.symm), star_zero]

/-- The embedding is multiplicative. -/
theorem up_mul (x y : Level r N) : up (x * y) = up x * up y := by
  ext p q
  rw [Matrix.mul_apply, sum_snoc]
  rw [← Fin.snoc_init_self (α := fun _ => Fin r) p, ← Fin.snoc_init_self (α := fun _ => Fin r) q]
  simp only [up_snoc]
  by_cases h1 : p (Fin.last (N + 1)) = q (Fin.last (N + 1))
  · rw [if_pos h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_eq_single (p (Fin.last (N + 1)))]
    · rw [if_pos rfl, if_pos h1]
    · intro v _ hv
      rw [if_neg (fun h => hv h.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg h1]
    symm
    refine Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun v _ => ?_))
    by_cases h2 : p (Fin.last (N + 1)) = v
    · rw [if_pos h2, if_neg (fun h => h1 (h2.trans h)), mul_zero]
    · rw [if_neg h2, zero_mul]

/-- The embedding sends scalar matrices to scalar matrices. -/
theorem up_algebraMap (c : ℂ) :
    up (algebraMap ℂ (Level r N) c) = algebraMap ℂ (Level r (N + 1)) c := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, up_smul, up_one]

/-! ### The weights and the level traces -/

/-- The loop value `d = 2 cos (π / r)`. -/
noncomputable def loop (r : ℕ) : ℝ := 2 * Real.cos (Real.pi / r)

/-- The loop value is positive for `r ≥ 3`. -/
theorem loop_pos (hr : 3 ≤ r) : 0 < loop r := by
  unfold loop
  have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : Real.pi / r < Real.pi / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have h2 : 0 < Real.pi / r := by positivity
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  linarith

/-- The weight of a sequence of `N + 1` vertices: `λ_ℓ / (d ^ N λ_1)` for a walk that ends at
`ℓ`, and `0` for a sequence that is not a walk. -/
noncomputable def wt (r N : ℕ) (p : Fin (N + 1) → Fin r) : ℝ :=
  if IsWalk p then weight r (p (Fin.last N)) / (loop r ^ N * weight r 1) else 0

/-- The weights are nonnegative. -/
theorem wt_nonneg (hd : 0 < loop r) (p : Fin (N + 1) → Fin r) : 0 ≤ wt r N p := by
  unfold wt
  split_ifs
  · exact div_nonneg (fin_weight_nonneg _)
      (mul_nonneg (pow_nonneg hd.le N) (weight_nonneg (by have := (p 0).isLt; omega)))
  · exact le_rfl

/-- The weight of a sequence that is not a walk vanishes. -/
theorem wt_of_not_isWalk {p : Fin (N + 1) → Fin r} (h : ¬ IsWalk p) : wt r N p = 0 :=
  if_neg h

/-- The weights of the extensions of a sequence by one vertex add up to its weight: the weights
of the vertices form an eigenvector of the line graph. -/
theorem sum_wt_snoc (hd : 0 < loop r) (s : Fin (N + 1) → Fin r) :
    ∑ v : Fin r, wt r (N + 1) (Fin.snoc (α := fun _ => Fin r) s v) = wt r N s := by
  unfold wt
  simp only [isWalk_snoc, Fin.snoc_last (α := fun _ => Fin r)]
  by_cases hs : IsWalk s
  · rw [if_pos hs]
    have h0 : (s (Fin.last N) : ℕ) ≠ 0 := hs.2.2.1 _
    have hlt : (s (Fin.last N) : ℕ) < r := (s (Fin.last N)).isLt
    have key := sum_adj_weight h0 hlt
    have e : ∀ v : Fin r, (if IsWalk s ∧ Adj v (s (Fin.last N)) then
        weight r v / (loop r ^ (N + 1) * weight r 1) else 0) =
        (if Adj v (s (Fin.last N)) then weight r v else 0) / (loop r ^ (N + 1) * weight r 1) := by
      intro v
      by_cases hv : Adj v (s (Fin.last N))
      · rw [if_pos ⟨hs, hv⟩, if_pos hv]
      · rw [if_neg (fun h => hv h.2), if_neg hv, zero_div]
    rw [Finset.sum_congr rfl (fun v _ => e v), ← Finset.sum_div (Finset.univ : Finset (Fin r)), key]
    have hd' : loop r ≠ 0 := hd.ne'
    show loop r * weight r (s (Fin.last N)) / (loop r ^ (N + 1) * weight r 1) = _
    rw [pow_succ', mul_assoc, mul_div_mul_left _ _ hd']
  · rw [if_neg hs]
    refine Finset.sum_eq_zero (fun v _ => ?_)
    rw [if_neg (fun h => hs h.1)]

/-- The trace of level `N`: the sum of the diagonal entries against the weights. -/
noncomputable def ltr (r N : ℕ) (x : Level r N) : ℂ := ∑ p, (wt r N p : ℂ) * x p p

/-- The level trace is additive. -/
theorem ltr_add (x y : Level r N) : ltr r N (x + y) = ltr r N x + ltr r N y := by
  unfold ltr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Matrix.add_apply, mul_add]

/-- The level trace is homogeneous. -/
theorem ltr_smul (c : ℂ) (x : Level r N) : ltr r N (c • x) = c * ltr r N x := by
  unfold ltr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- The level trace of an adjoint is the conjugate of the level trace. -/
theorem ltr_star (x : Level r N) : ltr r N (star x) = conj (ltr r N x) := by
  unfold ltr
  rw [map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Matrix.star_apply, map_mul, Complex.conj_ofReal]
  rfl

/-- The level trace is compatible with the embedding of levels. -/
theorem ltr_up (hd : 0 < loop r) (x : Level r N) : ltr r (N + 1) (up x) = ltr r N x := by
  unfold ltr
  rw [sum_snoc]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [up_snoc, if_true]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_wt_snoc hd]

/-- The level trace of a product `y⋆ y` is nonnegative. -/
theorem ltr_star_mul_self_nonneg (hd : 0 < loop r) (y : Level r N) :
    0 ≤ ltr r N (star y * y) := by
  unfold ltr
  refine Finset.sum_nonneg (fun p _ => ?_)
  refine mul_nonneg (by exact_mod_cast wt_nonneg hd p) ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg (fun s _ => ?_)
  rw [Matrix.star_apply]
  exact star_mul_self_nonneg (y s p)

/-! ### Matrices that respect the walks -/

/-- A matrix of level `N` respects the walks: its nonzero entries join sequences that are walks
from `1` to the same vertex, or that are both not such walks. -/
def IsGood (x : Level r N) : Prop :=
  ∀ p q, x p q ≠ 0 → ∀ ℓ : ℕ, IsPath r N ℓ p ↔ IsPath r N ℓ q

/-- A matrix that respects the walks joins walks to walks. -/
theorem IsGood.isWalk_iff {x : Level r N} (hx : IsGood x) {p q : Fin (N + 1) → Fin r}
    (h : x p q ≠ 0) : IsWalk p ↔ IsWalk q := by
  constructor
  · intro hp
    exact (isPath_iff.mp ((hx p q h _).mp hp)).1
  · intro hq
    exact (isPath_iff.mp ((hx p q h _).mpr hq)).1

/-- A matrix that respects the walks joins walks with the same last vertex. -/
theorem IsGood.last_eq {x : Level r N} (hx : IsGood x) {p q : Fin (N + 1) → Fin r}
    (h : x p q ≠ 0) (hp : IsWalk p) : q (Fin.last N) = p (Fin.last N) :=
  Fin.ext (isPath_iff.mp ((hx p q h _).mp hp)).2

/-- A matrix that respects the walks joins sequences of the same weight. -/
theorem IsGood.wt_eq {x : Level r N} (hx : IsGood x) {p q : Fin (N + 1) → Fin r}
    (h : x p q ≠ 0) : wt r N p = wt r N q := by
  unfold wt
  by_cases hp : IsWalk p
  · rw [if_pos hp, if_pos ((hx.isWalk_iff h).mp hp), hx.last_eq h hp]
  · rw [if_neg hp, if_neg (fun hq => hp ((hx.isWalk_iff h).mpr hq))]

/-- Scalar matrices respect the walks. -/
theorem isGood_algebraMap (c : ℂ) : IsGood (algebraMap ℂ (Level r N) c) := by
  intro p q h ℓ
  by_cases hpq : p = q
  · rw [hpq]
  · exact absurd (by rw [Matrix.algebraMap_matrix_apply, if_neg hpq]) h

/-- Sums of matrices that respect the walks respect the walks. -/
theorem IsGood.add {x y : Level r N} (hx : IsGood x) (hy : IsGood y) : IsGood (x + y) := by
  intro p q h ℓ
  by_cases h1 : x p q = 0
  · refine hy p q (fun h2 => h ?_) ℓ
    rw [Matrix.add_apply, h1, h2, add_zero]
  · exact hx p q h1 ℓ

/-- Products of matrices that respect the walks respect the walks. -/
theorem IsGood.mul {x y : Level r N} (hx : IsGood x) (hy : IsGood y) : IsGood (x * y) := by
  intro p q h ℓ
  rw [Matrix.mul_apply] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hx p s (left_ne_zero_of_mul hs) ℓ).trans (hy s q (right_ne_zero_of_mul hs) ℓ)

/-- Adjoints of matrices that respect the walks respect the walks. -/
theorem IsGood.star {x : Level r N} (hx : IsGood x) : IsGood (star x) := by
  intro p q h ℓ
  rw [Matrix.star_apply] at h
  exact (hx q p (fun h0 => h (by rw [h0, star_zero])) ℓ).symm

/-- The level trace is tracial on the matrices that respect the walks. -/
theorem ltr_mul_comm {x : Level r N} (hx : IsGood x) (y : Level r N) :
    ltr r N (x * y) = ltr r N (y * x) := by
  unfold ltr
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun p _ => ?_))
  by_cases h : x p s = 0
  · rw [h, zero_mul, mul_zero, mul_zero, mul_zero]
  · rw [hx.wt_eq h]
    ring

/-- A matrix of level `N` vanishes on the walks: its columns at the walks are zero. -/
def NullOn (x : Level r N) : Prop := ∀ p q, IsWalk q → x p q = 0

/-- Left multiples of a matrix that vanishes on the walks vanish on the walks. -/
theorem NullOn.mul_left {z : Level r N} (hz : NullOn z) (y : Level r N) : NullOn (y * z) := by
  intro p q hq
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun s _ => by rw [hz s q hq, mul_zero])

/-- Right multiples of a matrix that vanishes on the walks by a matrix that respects the walks
vanish on the walks. -/
theorem NullOn.mul_right {z y : Level r N} (hz : NullOn z) (hy : IsGood y) : NullOn (z * y) := by
  intro p q hq
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun s _ => ?_)
  by_cases h : y s q = 0
  · rw [h, mul_zero]
  · rw [hz p s ((hy.isWalk_iff h).mpr hq), zero_mul]

/-- The level trace of a matrix that vanishes on the walks is zero. -/
theorem ltr_of_nullOn {z : Level r N} (hz : NullOn z) : ltr r N z = 0 := by
  unfold ltr
  refine Finset.sum_eq_zero (fun p _ => ?_)
  by_cases hp : IsWalk p
  · rw [hz p p hp, mul_zero]
  · rw [wt_of_not_isWalk hp, Complex.ofReal_zero, zero_mul]

/-- The zero matrix vanishes on the walks. -/
theorem nullOn_zero : NullOn (0 : Level r N) := fun _ _ _ => rfl

/-! ### The generators -/

/-- The Temperley–Lieb generator at the sites `k, k + 1, k + 2` as a matrix of level `N`; it is
zero when the level is too small to contain these sites. -/
noncomputable def gen (r N k : ℕ) : Level r N :=
  if h : k + 2 ≤ N then (bigTL r N k h).map Complex.ofReal else 0

/-- The generator on a level that contains its sites. -/
theorem gen_of_le {k : ℕ} (h : k + 2 ≤ N) : gen r N k = (bigTL r N k h).map Complex.ofReal :=
  dif_pos h

/-- The generator on a level that does not contain its sites. -/
theorem gen_of_not_le {k : ℕ} (h : ¬ k + 2 ≤ N) : gen r N k = 0 :=
  dif_neg h

/-- The generators are selfadjoint. -/
theorem star_gen (k : ℕ) : star (gen r N k) = gen r N k := by
  by_cases h : k + 2 ≤ N
  · rw [gen_of_le h]
    ext p q
    rw [Matrix.star_apply, Matrix.map_apply, Matrix.map_apply, bigTL_symm]
    exact Complex.conj_ofReal _
  · rw [gen_of_not_le h, star_zero]

/-- The generators respect the walks. -/
theorem isGood_gen (k : ℕ) : IsGood (gen r N k) := by
  by_cases h : k + 2 ≤ N
  · intro p q hpq ℓ
    rw [gen_of_le h, Matrix.map_apply] at hpq
    have h1 : bigTL r N k h p q ≠ 0 := fun h0 => hpq (by rw [h0]; rfl)
    constructor
    · intro hp
      by_contra hq
      exact h1 (bigTL_isBlock k h ℓ p q hp hq)
    · intro hq
      by_contra hp
      rw [bigTL_symm] at h1
      exact h1 (bigTL_isBlock k h ℓ q p hq hp)
  · rw [gen_of_not_le h]
    intro p q hpq
    exact absurd rfl hpq

/-- The generators are compatible with the embedding of levels. -/
theorem up_gen {k : ℕ} (h : k + 2 ≤ N) : up (gen r N k) = gen r (N + 1) k := by
  rw [gen_of_le h, gen_of_le (by omega : k + 2 ≤ N + 1)]
  ext p q
  rw [up_apply, Matrix.map_apply, Matrix.map_apply, bigTL_apply, bigTL_apply]
  have hiff : (∀ j : Fin (N + 1 + 1), (j : ℕ) ≠ k + 1 → p j = q j) ↔
      p (Fin.last (N + 1)) = q (Fin.last (N + 1)) ∧
        ∀ j : Fin (N + 1), (j : ℕ) ≠ k + 1 →
          (Fin.init (α := fun _ => Fin r) p : Fin (N + 1) → Fin r) j =
            Fin.init (α := fun _ => Fin r) q j := by
    constructor
    · intro hh
      refine ⟨hh _ (by simp; omega), fun j hj => hh j.castSucc (by simpa using hj)⟩
    · rintro ⟨h1, h2⟩ j hj
      induction j using Fin.lastCases with
      | last => exact h1
      | cast i => exact h2 i (by simpa using hj)
  by_cases h1 : p (Fin.last (N + 1)) = q (Fin.last (N + 1))
  · rw [if_pos h1]
    by_cases h2 : ∀ j : Fin (N + 1), (j : ℕ) ≠ k + 1 →
        (Fin.init (α := fun _ => Fin r) p : Fin (N + 1) → Fin r) j =
          Fin.init (α := fun _ => Fin r) q j
    · rw [if_pos h2, if_pos (hiff.mpr ⟨h1, h2⟩)]
      rfl
    · rw [if_neg h2, if_neg (fun hh => h2 (hiff.mp hh).2)]
  · rw [if_neg h1, if_neg (fun hh => h1 (hiff.mp hh).1)]
    rfl

/-- Generators at sites that are at least two apart commute. -/
theorem gen_comm {k k' : ℕ} (h : k + 2 ≤ k') : gen r N k * gen r N k' = gen r N k' * gen r N k := by
  by_cases h' : k' + 2 ≤ N
  · rw [gen_of_le h', gen_of_le (by omega : k + 2 ≤ N), ← map_ofReal_mul, ← map_ofReal_mul,
      bigTL_comm k k' (by omega) h' h]
  · rw [gen_of_not_le h', mul_zero, zero_mul]

/-- `E² = d E` on the walks. -/
theorem nullOn_gen_sq (k : ℕ) :
    NullOn (gen r N k * gen r N k - (loop r : ℂ) • gen r N k) := by
  by_cases h : k + 2 ≤ N
  · intro p q hq
    rw [gen_of_le h, ← map_ofReal_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.map_apply, bigTL_sq_apply k h p q (hq.2.2.1 _), smul_eq_mul]
    unfold loop
    push_cast
    ring
  · rw [gen_of_not_le h, mul_zero, smul_zero, sub_zero]
    exact nullOn_zero

/-- `E_k E_{k+1} E_k = E_k` on the walks. -/
theorem nullOn_gen_triple {k : ℕ} (h : k + 3 ≤ N) :
    NullOn (gen r N k * gen r N (k + 1) * gen r N k - gen r N k) := by
  intro p q hq
  rw [gen_of_le (by omega : k + 2 ≤ N), gen_of_le (by omega : k + 1 + 2 ≤ N), ← map_ofReal_mul,
    ← map_ofReal_mul, Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply,
    bigTL_triple_apply k h p q hq, sub_self]

/-- `E_{k+1} E_k E_{k+1} = E_{k+1}` on the walks. -/
theorem nullOn_gen_triple' {k : ℕ} (h : k + 3 ≤ N) :
    NullOn (gen r N (k + 1) * gen r N k * gen r N (k + 1) - gen r N (k + 1)) := by
  intro p q hq
  rw [gen_of_le (by omega : k + 2 ≤ N), gen_of_le (by omega : k + 1 + 2 ≤ N), ← map_ofReal_mul,
    ← map_ofReal_mul, Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply,
    bigTL_triple_apply' k h p q hq, sub_self]

/-! ### The Markov property of the level traces -/

/-- The entries of an extended sequence before the last one. -/
theorem snoc_mk (s : Fin (N + 1) → Fin r) (v : Fin r) {j : ℕ} (hj : j < N + 1) :
    (Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) ⟨j, by omega⟩ = s ⟨j, hj⟩ :=
  Fin.snoc_castSucc (α := fun _ => Fin r) v s ⟨j, hj⟩

/-- The last entry of an extended sequence. -/
theorem snoc_mk_last (s : Fin (N + 1) → Fin r) (v : Fin r) :
    (Fin.snoc (α := fun _ => Fin r) s v : Fin (N + 2) → Fin r) ⟨N + 1, by omega⟩ = v :=
  Fin.snoc_last (α := fun _ => Fin r) v s

/-- The weighted sum of the diagonal entries of the last generator over the extensions of a
sequence by one vertex. -/
theorem sum_wt_snoc_mul_bigTL (hd : 0 < loop r) {L : ℕ} (s : Fin (L + 2) → Fin r) :
    ∑ v : Fin r, wt r (L + 2) (Fin.snoc (α := fun _ => Fin r) s v) *
        bigTL r (L + 2) L le_rfl (Fin.snoc (α := fun _ => Fin r) s v)
          (Fin.snoc (α := fun _ => Fin r) s v) = (loop r)⁻¹ * wt r (L + 1) s := by
  have hd' : loop r ≠ 0 := hd.ne'
  have hterm : ∀ v : Fin r, wt r (L + 2) (Fin.snoc (α := fun _ => Fin r) s v) *
        bigTL r (L + 2) L le_rfl (Fin.snoc (α := fun _ => Fin r) s v)
          (Fin.snoc (α := fun _ => Fin r) s v) =
      (if IsWalk s ∧ Adj v (s (Fin.last (L + 1))) then
          weight r v / (loop r ^ (L + 2) * weight r 1) else 0) *
        kern r (s ⟨L, by omega⟩) (s (Fin.last (L + 1))) (s (Fin.last (L + 1))) v := by
    intro v
    rw [bigTL_apply, if_pos (fun _ _ => rfl), snoc_mk s v (by omega : L < L + 1 + 1),
      snoc_mk s v (by omega : L + 1 < L + 1 + 1), snoc_mk_last s v]
    unfold wt
    simp only [isWalk_snoc, Fin.snoc_last (α := fun _ => Fin r)]
    rfl
  rw [Finset.sum_congr rfl (fun v _ => hterm v)]
  by_cases hs : IsWalk s
  · have hadj1 : Adj (s (Fin.last (L + 1))) (s ⟨L, by omega⟩) :=
      IsPath.adj_succ hs (by omega : L < L + 1)
    have hadj2 : Adj (s ⟨L, by omega⟩) (s (Fin.last (L + 1))) :=
      IsPath.adj_pred hs (by omega : L < L + 1)
    have ha0 : ((s ⟨L, by omega⟩ : Fin r) : ℕ) ≠ 0 := hs.2.2.1 _
    have hapos : 0 < weight r (s ⟨L, by omega⟩) := weight_pos ha0 (s ⟨L, by omega⟩).isLt
    rw [Finset.sum_eq_single (s ⟨L, by omega⟩)]
    · rw [if_pos ⟨hs, hadj2⟩]
      unfold kern
      rw [if_pos ⟨rfl, hadj1, hadj1⟩, Real.sqrt_mul_self (fin_weight_nonneg _)]
      unfold wt
      rw [if_pos hs]
      field_simp
      ring
    · intro v _ hv
      have hk : kern r (s ⟨L, by omega⟩) (s (Fin.last (L + 1))) (s (Fin.last (L + 1))) v = 0 := by
        unfold kern
        rw [if_neg]
        rintro ⟨h1, -, -⟩
        exact hv (Fin.ext h1.symm)
      rw [hk, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [wt_of_not_isWalk hs, mul_zero]
    refine Finset.sum_eq_zero (fun v _ => ?_)
    rw [if_neg (fun h => hs h.1), zero_mul]

/-- On a walk, the diagonal entry of the product of an embedded matrix that respects the walks
with the last generator is the product of the diagonal entries. -/
theorem up_mul_gen_apply_self {L : ℕ} {x : Level r (L + 1)} (hx : IsGood x)
    {p : Fin (L + 3) → Fin r} (hp : IsWalk p) :
    (up x * gen r (L + 2) L) p p =
      x (Fin.init (α := fun _ => Fin r) p) (Fin.init (α := fun _ => Fin r) p) *
        gen r (L + 2) L p p := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · rw [up_apply, if_pos rfl]
  · intro q _ hqp
    by_contra hne
    have h1 : up x p q ≠ 0 := left_ne_zero_of_mul hne
    have h2 : gen r (L + 2) L q p ≠ 0 := right_ne_zero_of_mul hne
    rw [up_apply] at h1
    have h3 : p (Fin.last (L + 2)) = q (Fin.last (L + 2)) := by
      by_contra h
      rw [if_neg h] at h1
      exact h1 rfl
    rw [if_pos h3] at h1
    have h4 := hx.last_eq h1 hp.init
    rw [gen_of_le le_rfl, Matrix.map_apply, bigTL_apply] at h2
    have h5 : ∀ j : Fin (L + 2 + 1), (j : ℕ) ≠ L + 1 → q j = p j := by
      by_contra h
      rw [if_neg h] at h2
      exact h2 rfl
    apply hqp
    funext j
    by_cases hj : (j : ℕ) = L + 1
    · have hj' : j = (Fin.last (L + 1)).castSucc := Fin.ext hj
      rw [hj']
      exact h4
    · exact h5 j hj
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The Markov property of the level traces.** For a matrix `x` of level `L + 1` that respects
the walks, the trace of level `L + 2` of the product of `x` with the generator at the last
three sites is the trace of `x` divided by the loop value. -/
theorem ltr_up_mul_gen (hd : 0 < loop r) {L : ℕ} {x : Level r (L + 1)} (hx : IsGood x) :
    ltr r (L + 2) (up x * gen r (L + 2) L) = (loop r : ℂ)⁻¹ * ltr r (L + 1) x := by
  have h1 : ltr r (L + 2) (up x * gen r (L + 2) L) = ∑ p : Fin (L + 3) → Fin r,
      (wt r (L + 2) p : ℂ) * (x (Fin.init (α := fun _ => Fin r) p)
        (Fin.init (α := fun _ => Fin r) p) * gen r (L + 2) L p p) := by
    unfold ltr
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hp : IsWalk p
    · rw [up_mul_gen_apply_self hx hp]
    · rw [wt_of_not_isWalk hp, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [h1, sum_snoc]
  unfold ltr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have h2 : ∀ v : Fin r, (wt r (L + 2) (Fin.snoc (α := fun _ => Fin r) s v) : ℂ) *
      (x (Fin.init (α := fun _ => Fin r) (Fin.snoc (α := fun _ => Fin r) s v))
        (Fin.init (α := fun _ => Fin r) (Fin.snoc (α := fun _ => Fin r) s v)) *
          gen r (L + 2) L (Fin.snoc (α := fun _ => Fin r) s v)
            (Fin.snoc (α := fun _ => Fin r) s v)) =
      x s s * ((wt r (L + 2) (Fin.snoc (α := fun _ => Fin r) s v) *
        bigTL r (L + 2) L le_rfl (Fin.snoc (α := fun _ => Fin r) s v)
          (Fin.snoc (α := fun _ => Fin r) s v) : ℝ) : ℂ) := by
    intro v
    rw [Fin.init_snoc (α := fun _ => Fin r), gen_of_le le_rfl, Matrix.map_apply]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun v _ => h2 v), ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_wt_snoc_mul_bigTL hd]
  push_cast
  ring

/-- The level trace of the identity is `1`. -/
theorem ltr_one (hd : 0 < loop r) (hr : 2 ≤ r) : ltr r N 1 = 1 := by
  induction N with
  | zero =>
    unfold ltr
    rw [Finset.sum_eq_single (fun _ => (⟨1, by omega⟩ : Fin r))]
    · have hw : IsWalk (fun _ : Fin (0 + 1) => (⟨1, by omega⟩ : Fin r)) := by
        refine ⟨rfl, rfl, fun _ => by simp, fun j => j.elim0⟩
      have hpos : 0 < weight r 1 := weight_pos one_ne_zero (by omega)
      unfold wt
      rw [if_pos hw, Matrix.one_apply_eq, mul_one, pow_zero, one_mul]
      show ((weight r 1 / weight r 1 : ℝ) : ℂ) = 1
      rw [div_self hpos.ne', Complex.ofReal_one]
    · intro p _ hp
      rw [wt_of_not_isWalk, Complex.ofReal_zero, zero_mul]
      intro hw
      apply hp
      funext j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      rw [hj]
      exact Fin.ext hw.1
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ N ih => rw [← up_one, ltr_up hd, ih]

/-! ### The Jones projections of a level -/

/-- Multiples of matrices that respect the walks respect the walks. -/
theorem IsGood.smul {x : Level r N} (hx : IsGood x) (c : ℂ) : IsGood (c • x) := by
  intro p q h ℓ
  refine hx p q (fun h0 => h ?_) ℓ
  rw [Matrix.smul_apply, h0, smul_zero]

/-- Multiples of matrices that vanish on the walks vanish on the walks. -/
theorem NullOn.smul {z : Level r N} (hz : NullOn z) (c : ℂ) : NullOn (c • z) := by
  intro p q hq
  rw [Matrix.smul_apply, hz p q hq, smul_zero]

/-- The Jones projection at the sites `k, k + 1, k + 2` as a matrix of level `N`: the generator
divided by the loop value. -/
noncomputable def proj (r N k : ℕ) : Level r N := ((loop r : ℂ)⁻¹) • gen r N k

/-- The Jones projections are selfadjoint. -/
theorem star_proj (k : ℕ) : star (proj r N k) = proj r N k := by
  unfold proj
  rw [star_smul, star_gen, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The Jones projections respect the walks. -/
theorem isGood_proj (k : ℕ) : IsGood (proj r N k) :=
  (isGood_gen k).smul _

/-- The Jones projections are compatible with the embedding of levels. -/
theorem up_proj {k : ℕ} (h : k + 2 ≤ N) : up (proj r N k) = proj r (N + 1) k := by
  unfold proj
  rw [up_smul, up_gen h]

/-- Jones projections at sites that are at least two apart commute. -/
theorem proj_comm {k k' : ℕ} (h : k + 2 ≤ k') :
    proj r N k * proj r N k' = proj r N k' * proj r N k := by
  unfold proj
  rw [smul_mul_smul_comm, smul_mul_smul_comm, gen_comm h]

/-- The Jones projections are idempotent on the walks. -/
theorem nullOn_proj_sq (hd : 0 < loop r) (k : ℕ) :
    NullOn (proj r N k * proj r N k - proj r N k) := by
  have hd' : (loop r : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : proj r N k * proj r N k - proj r N k =
      ((loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹) • (gen r N k * gen r N k - (loop r : ℂ) • gen r N k) := by
    unfold proj
    rw [smul_mul_smul_comm, smul_sub, smul_smul]
    congr 2
    field_simp
  rw [h]
  exact (nullOn_gen_sq k).smul _

/-- `e_k e_{k+1} e_k = τ e_k` on the walks, with `τ = d⁻²`. -/
theorem nullOn_proj_triple {k : ℕ} (h : k + 3 ≤ N) :
    NullOn (proj r N k * proj r N (k + 1) * proj r N k -
      ((loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹) • proj r N k) := by
  have h' : proj r N k * proj r N (k + 1) * proj r N k -
      ((loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹) • proj r N k =
      ((loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹) •
        (gen r N k * gen r N (k + 1) * gen r N k - gen r N k) := by
    unfold proj
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, smul_smul]
  rw [h']
  exact (nullOn_gen_triple h).smul _

/-- `e_{k+1} e_k e_{k+1} = τ e_{k+1}` on the walks, with `τ = d⁻²`. -/
theorem nullOn_proj_triple' {k : ℕ} (h : k + 3 ≤ N) :
    NullOn (proj r N (k + 1) * proj r N k * proj r N (k + 1) -
      ((loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹) • proj r N (k + 1)) := by
  have h' : proj r N (k + 1) * proj r N k * proj r N (k + 1) -
      ((loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹) • proj r N (k + 1) =
      ((loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹) •
        (gen r N (k + 1) * gen r N k * gen r N (k + 1) - gen r N (k + 1)) := by
    unfold proj
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, smul_smul]
  rw [h']
  exact (nullOn_gen_triple' h).smul _

/-- The Markov property of the level traces for the Jones projections. -/
theorem ltr_up_mul_proj (hd : 0 < loop r) {L : ℕ} {x : Level r (L + 1)} (hx : IsGood x) :
    ltr r (L + 2) (up x * proj r (L + 2) L) =
      ((loop r : ℂ)⁻¹ * (loop r : ℂ)⁻¹) * ltr r (L + 1) x := by
  unfold proj
  rw [mul_smul_comm, ltr_smul, ltr_up_mul_gen hd hx, mul_assoc]

/-- Left multiplication by a Jones projection does not increase the level trace of `y⋆ y`, for
`y` respecting the walks. -/
theorem ltr_proj_mul_le (hd : 0 < loop r) (k : ℕ) {y : Level r N} (hy : IsGood y) :
    ltr r N (star (proj r N k * y) * (proj r N k * y)) ≤ ltr r N (star y * y) := by
  set p := proj r N k with hp
  have hps : star p = p := star_proj k
  have hz : NullOn (p - p * p) := by
    have h := (nullOn_proj_sq (N := N) hd k).smul (-1)
    rwa [neg_one_smul, neg_sub] at h
  have h0 : ltr r N (star y * ((p - p * p) * y)) = 0 :=
    ltr_of_nullOn ((hz.mul_right hy).mul_left _)
  have h1 : star y * y = star (p * y) * (p * y) + (star ((1 - p) * y) * ((1 - p) * y)
      + (star y * ((p - p * p) * y) + star y * ((p - p * p) * y))) := by
    rw [star_mul, star_mul, star_sub, star_one, hps]
    noncomm_ring
  have h2 := ltr_star_mul_self_nonneg hd ((1 - p) * y)
  rw [h1, ltr_add, ltr_add, ltr_add, h0, add_zero, add_zero]
  exact le_add_of_nonneg_right h2

end PathLevel

end Subfactor
