/-
Twisted Hilbert 90 under the closure of chord diagrams along a permutation.
-/
import Canon.Lemmas.StrandChord.ClosureCyclic
import Canon.Lemmas.StrandChord.PullComp
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Twisted Hilbert 90 under the closure along a permutation

The closure of chord diagrams on strands along a permutation `τ` of the strands is a trace twisted
by `τ`: the closure of `x * τ(y)` is the closure of `y * x`.  Extended to the completed algebra
term by term, it cannot tell an element `a` from a central element `r` fixed by `τ` as soon as
the norm `a * τ(a) * ⋯ * τ^n(a)` is `r ^ (n + 1)`: the element `a * r⁻¹` has norm `1`, hence it is
`c * τ(c)⁻¹` for the average `c` of its partial norms, as in Hilbert's Theorem 90.

## Main results

* `StrandChord.closurePerm_component_mul_permute`: the closure along `τ` is a twisted trace on
  the completed algebra, term by term.
* `StrandChord.exists_isUnit_mul_permute_eq`: an element with constant term `1` and norm `1` is
  of the form `c * τ(c)⁻¹`.
* `StrandChord.closurePerm_component_mul_eq_of_prod_eq`: twisted Hilbert 90 under the closure.
-/

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **The closure along a permutation is a twisted trace on the completed algebra**, term by
term: the closure of the term of degree `k` of `x * τ(y)` is that of `y * x`. -/
theorem closurePerm_component_mul_permute (τ : Equiv.Perm ι) (x₀ : ι)
    (x y : CompletedChordAlgebra R ι) (k : ℕ) :
    ChordAlgebra.closurePerm R τ x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) k (x * permute R τ y)) =
      ChordAlgebra.closurePerm R τ x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) k (y * x)) := by
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap]
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 (permute R τ y) =
      ChordAlgebra.pull R (fun i => some (τ.symm i))
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 y) :=
    component_pull R _ _ _
  have key := ChordAlgebra.closurePerm_mul_comm R τ 1 x₀ x₀
    (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.2 x)
    (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 y)
  rw [mul_one, one_mul] at key
  have e : ChordAlgebra.pull R (fun a => some ((1 : Equiv.Perm ι).symm a))
      (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.2 x) =
      GradedCompletion.component (ChordAlgebra.degreePart R ι) p.2 x :=
    DFunLike.congr_fun (ChordAlgebra.pull_some R) _
  rw [e] at key
  rw [h1]
  exact key

/-- The partial norms of `x` under a permutation `τ` of the strands: the product
`x * τ(x) * ⋯ * τ^m(x)` is `x` times the image under `τ` of the product one factor shorter. -/
theorem prod_map_permute_pow_succ (τ : Equiv.Perm ι) (x : CompletedChordAlgebra R ι) (m : ℕ) :
    ((List.range (m + 1)).map fun i => permute R (τ ^ i) x).prod =
      x * permute R τ ((List.range m).map fun i => permute R (τ ^ i) x).prod := by
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, pow_zero, permute_one, List.map_map,
    map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, Function.comp_apply, permute_permute, pow_succ']

/-- The partial norms of an element with constant term `1` have constant term `1`. -/
theorem component_zero_prod_map_permute_pow (τ : Equiv.Perm ι) (x : CompletedChordAlgebra R ι)
    (hx : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 x = 1) (m : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0
      ((List.range m).map fun i => permute R (τ ^ i) x).prod = 1 := by
  induction m with
  | zero => rw [List.range_zero, List.map_nil, List.prod_nil, GradedCompletion.component_zero_one]
  | succ m ih =>
    have h : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0
        (permute R τ ((List.range m).map fun i => permute R (τ ^ i) x).prod) =
        ChordAlgebra.pull R (fun i => some (τ.symm i))
          (GradedCompletion.component (ChordAlgebra.degreePart R ι) 0
            ((List.range m).map fun i => permute R (τ ^ i) x).prod) :=
      component_pull R _ _ _
    rw [prod_map_permute_pow_succ, GradedCompletion.component_zero_mul, hx, h, ih, map_one,
      mul_one]

/-- An element fixed by a permutation of the strands is fixed by its powers. -/
theorem permute_pow_eq_self {τ : Equiv.Perm ι} {w : CompletedChordAlgebra R ι}
    (hw : permute R τ w = w) (m : ℕ) : permute R (τ ^ m) w = w := by
  induction m with
  | zero => rw [pow_zero, permute_one]
  | succ m ih => rw [pow_succ', ← permute_permute, ih, hw]

/-- The partial norms of `x * w`, for `w` central and fixed by `τ`, are those of `x` times the
powers of `w`. -/
theorem prod_map_permute_pow_mul (τ : Equiv.Perm ι) (x : CompletedChordAlgebra R ι)
    {w : CompletedChordAlgebra R ι} (hw : ∀ y, Commute w y) (hwτ : permute R τ w = w) (m : ℕ) :
    ((List.range m).map fun i => permute R (τ ^ i) (x * w)).prod =
      ((List.range m).map fun i => permute R (τ ^ i) x).prod * w ^ m := by
  induction m with
  | zero => rw [List.range_zero, List.map_nil, List.prod_nil, List.map_nil, List.prod_nil,
      pow_zero, mul_one]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      ih, List.map_singleton, List.prod_singleton, List.map_singleton, List.prod_singleton,
      map_mul, permute_pow_eq_self hwτ, pow_succ, mul_assoc, mul_assoc, ← mul_assoc (w ^ m),
      ((hw _).pow_left m).eq, mul_assoc]

omit [Fintype ι] in
/-- An element of the completed algebra with constant term `1` has a two-sided inverse. -/
theorem exists_mul_eq_one_of_component_zero (x : CompletedChordAlgebra R ι)
    (hx : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 x = 1) :
    ∃ y : CompletedChordAlgebra R ι, y * x = 1 ∧ x * y = 1 := by
  obtain ⟨u, hu⟩ := GradedCompletion.isUnit_of_component_zero_eq_one x hx
  exact ⟨(u⁻¹ : (CompletedChordAlgebra R ι)ˣ), by rw [← hu]; exact u.inv_mul,
    by rw [← hu]; exact u.mul_inv⟩

section Rat

variable [Algebra ℚ R]

/-- **Hilbert's Theorem 90 for a permutation of the strands.**  An element `x` of the completed
algebra with constant term `1` whose norm `x * τ(x) * ⋯ * τ^n(x)` is `1` satisfies
`x * τ(c) = c` for an invertible `c`: the average of the partial norms of `x`. -/
theorem exists_isUnit_mul_permute_eq {n : ℕ} (τ : Equiv.Perm ι) (x : CompletedChordAlgebra R ι)
    (hx : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 x = 1)
    (hN : ((List.range (n + 1)).map fun i => permute R (τ ^ i) x).prod = 1) :
    ∃ c : CompletedChordAlgebra R ι, IsUnit c ∧ x * permute R τ c = c := by
  have hb : x * permute R τ (∑ m ∈ Finset.range (n + 1),
        ((List.range m).map fun i => permute R (τ ^ i) x).prod) =
      ∑ m ∈ Finset.range (n + 1), ((List.range m).map fun i => permute R (τ ^ i) x).prod := by
    rw [map_sum, Finset.mul_sum]
    have h1 := (Finset.sum_range_succ' (fun m =>
      ((List.range m).map fun i => permute R (τ ^ i) x).prod) (n + 1)).symm.trans
      (Finset.sum_range_succ (fun m =>
        ((List.range m).map fun i => permute R (τ ^ i) x).prod) (n + 1))
    rw [hN, List.range_zero, List.map_nil, List.prod_nil] at h1
    rw [← add_right_cancel h1]
    exact Finset.sum_congr rfl fun m _ => (prod_map_permute_pow_succ τ x m).symm
  refine ⟨algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • ∑ m ∈ Finset.range (n + 1),
    ((List.range m).map fun i => permute R (τ ^ i) x).prod, ?_, ?_⟩
  · apply GradedCompletion.isUnit_of_component_zero_eq_one
    rw [map_smul, map_sum,
      Finset.sum_congr rfl fun i _ => component_zero_prod_map_permute_pow τ x hx i,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R, smul_smul]
    have h2 : algebraMap ℚ R ((n + 1 : ℚ)⁻¹) * ((n + 1 : ℕ) : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, Nat.cast_add, Nat.cast_one,
        inv_mul_cancel₀ (by positivity), map_one]
    rw [h2, one_smul]
  · rw [map_smul, mul_smul_comm, hb]

/-- **Twisted Hilbert 90 under the closure.**  If `a * τ(a) * ⋯ * τ^n(a) = r ^ (n + 1)` with `r`
central and fixed by `τ`, and `a`, `r` start with `1`, then `a` and `r` have the same closure
along `τ` after multiplication by any central element fixed by `τ`. -/
theorem closurePerm_component_mul_eq_of_prod_eq {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (a r z : CompletedChordAlgebra R (Fin (n + 1)))
    (ha : GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) 0 a = 1)
    (hr0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) 0 r = 1)
    (hr : ∀ x, Commute r x) (hrτ : permute R τ r = r)
    (hz : ∀ x, Commute z x) (hzτ : permute R τ z = z)
    (hN : ((List.range (n + 1)).map fun i => permute R (τ ^ i) a).prod = r ^ (n + 1))
    (x₀ : Fin (n + 1)) (k : ℕ) :
    ChordAlgebra.closurePerm R τ x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) k (a * z)) =
      ChordAlgebra.closurePerm R τ x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) k (r * z)) := by
  -- the inverse `u` of `r` is central, fixed by `τ`, and starts with `1`
  obtain ⟨u, hur, hru⟩ := exists_mul_eq_one_of_component_zero r hr0
  have hu : ∀ x, Commute u x := fun x =>
    calc u * x = u * x * (r * u) := by rw [hru, mul_one]
      _ = u * (r * x) * u := by rw [(hr x).eq]; simp only [mul_assoc]
      _ = x * u := by rw [← mul_assoc, hur, one_mul]
  have huτ : permute R τ u = u :=
    calc permute R τ u = permute R τ u * (r * u) := by rw [hru, mul_one]
      _ = permute R τ (u * r) * u := by rw [map_mul, hrτ, mul_assoc]
      _ = u := by rw [hur, map_one, one_mul]
  have hu0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) 0 u = 1 := by
    have h := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) 0) hru
    rwa [GradedCompletion.component_zero_mul, hr0, one_mul,
      GradedCompletion.component_zero_one] at h
  -- `a * u` has constant term `1` and norm `1`
  have ha' : GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) 0 (a * u) = 1 := by
    rw [GradedCompletion.component_zero_mul, ha, hu0, mul_one]
  have hN' : ((List.range (n + 1)).map fun i => permute R (τ ^ i) (a * u)).prod = 1 := by
    rw [prod_map_permute_pow_mul τ a hu huτ, hN, ← (hr u).mul_pow, hru, one_pow]
  obtain ⟨c, hc, hcτ⟩ := exists_isUnit_mul_permute_eq τ (a * u) ha' hN'
  obtain ⟨cu, rfl⟩ := hc
  obtain ⟨d, hdc, hcd⟩ : ∃ d : CompletedChordAlgebra R (Fin (n + 1)),
      d * (cu : CompletedChordAlgebra R (Fin (n + 1))) = 1 ∧
        (cu : CompletedChordAlgebra R (Fin (n + 1))) * d = 1 :=
    ⟨(cu⁻¹ : (CompletedChordAlgebra R (Fin (n + 1)))ˣ), cu.inv_mul, cu.mul_inv⟩
  have hτcd : permute R τ (cu : CompletedChordAlgebra R (Fin (n + 1))) * permute R τ d = 1 := by
    rw [← map_mul, hcd, map_one]
  -- `a * z` is `c` times the image under `τ` of `c⁻¹ * (r * z)`
  have e : a * z = (cu : CompletedChordAlgebra R (Fin (n + 1))) * permute R τ (d * (r * z)) :=
    calc a * z = a * (u * r) * z := by rw [hur, mul_one]
      _ = a * u * (permute R τ (cu : CompletedChordAlgebra R (Fin (n + 1))) * permute R τ d) *
            (r * z) := by rw [hτcd, mul_one]; simp only [mul_assoc]
      _ = a * u * permute R τ (cu : CompletedChordAlgebra R (Fin (n + 1))) *
            (permute R τ d * (r * z)) := by simp only [mul_assoc]
      _ = (cu : CompletedChordAlgebra R (Fin (n + 1))) * permute R τ (d * (r * z)) := by
        rw [hcτ, map_mul, map_mul, hrτ, hzτ]
  have e' : d * (r * z) * (cu : CompletedChordAlgebra R (Fin (n + 1))) = r * z := by
    rw [((hr d).mul_left (hz d)).eq.symm, mul_assoc, hdc, mul_one]
  rw [e, closurePerm_component_mul_permute, e']

end Rat

end StrandChord
