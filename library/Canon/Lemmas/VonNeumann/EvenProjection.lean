import Canon.Lemmas.VonNeumann.Diagonal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# A diagonal operator that is no norm limit of eventually constant ones

On `ℓ²(ℕ)` the algebras `DiagonalOperators.diagAlg n` consist of the diagonal operators that are
constant from the `n`-th coordinate on. Their union is a unital `*`-algebra; its norm closure
`DiagonalOperators.limitAlg` is a norm-closed unital `*`-algebra that contains every coordinate
projection. The orthogonal projection `DiagonalOperators.evenProj` onto the coordinates of even
index is a diagonal operator at distance at least `1 / 2` from every eventually constant
diagonal operator, so it does not belong to `limitAlg`.

## Main statements

* `DiagonalOperators.evenProj_single_even`, `DiagonalOperators.evenProj_single_odd`: the values
  of the projection on the coordinate vectors.
* `DiagonalOperators.evenProj_mem_diagonal`: it is a diagonal operator.
* `DiagonalOperators.exists_eventually_smul_of_mem_diagAlg`: an operator of `diagAlg n` multiplies
  all coordinate vectors of index at least `n` by one number.
* `DiagonalOperators.evenProj_not_mem_limitAlg`: the projection is not a norm limit of operators
  of the algebras `diagAlg n`.
-/

namespace DiagonalOperators

open scoped InnerProductSpace

/-- The span of the coordinate vectors of odd index in `ℓ²(ℕ)`. -/
noncomputable def oddSpan : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  Submodule.span ℂ (Set.range fun j : ℕ =>
    (lp.single 2 (2 * j + 1) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2))

/-- The orthogonal projection of `ℓ²(ℕ)` onto the closed subspace of the sequences that vanish
at every odd index, which is the orthogonal complement of the coordinate vectors of odd
index. -/
noncomputable def evenProj : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  oddSpanᗮ.starProjection

/-- Coordinate vectors of different indices are orthogonal. -/
theorem inner_single_single_of_ne {j k : ℕ} (h : j ≠ k) :
    ⟪(lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2), lp.single 2 k (1 : ℂ)⟫_ℂ = 0 := by
  rw [lp.inner_single_left, lp.single_apply_ne _ _ _ h, inner_zero_right]

/-- The coordinate vectors of even index are orthogonal to those of odd index. -/
theorem single_even_mem_orthogonal_oddSpan (j : ℕ) :
    (lp.single 2 (2 * j) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) ∈ oddSpanᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [oddSpan] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact inner_single_single_of_ne (by omega)
  | zero => rw [inner_zero_left]
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- The coordinate vectors of odd index are orthogonal to the sequences that vanish at every
odd index. -/
theorem single_odd_mem_orthogonal_orthogonal_oddSpan (j : ℕ) :
    (lp.single 2 (2 * j + 1) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) ∈ oddSpanᗮᗮ :=
  Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The projection `evenProj` fixes the coordinate vectors of even index. -/
theorem evenProj_single_even (j : ℕ) :
    evenProj (lp.single 2 (2 * j) (1 : ℂ)) = lp.single 2 (2 * j) (1 : ℂ) :=
  Submodule.starProjection_eq_self_iff.mpr (single_even_mem_orthogonal_oddSpan j)

/-- The projection `evenProj` kills the coordinate vectors of odd index. -/
theorem evenProj_single_odd (j : ℕ) : evenProj (lp.single 2 (2 * j + 1) (1 : ℂ)) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (single_odd_mem_orthogonal_orthogonal_oddSpan j)

/-- The projection `evenProj` is a diagonal operator. -/
theorem evenProj_mem_diagonal : evenProj ∈ diagonal ℕ := by
  rw [mem_diagonal_iff]
  refine ⟨fun k => if Even k then 1 else 0, fun k => ?_⟩
  beta_reduce
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [if_pos (even_two_mul j), one_smul, evenProj_single_even]
  · rw [if_neg (Nat.not_even_bit1 j), zero_smul, evenProj_single_odd]

/-- An operator of `diagAlg n` multiplies all coordinate vectors of index at least `n` by one
and the same number. -/
theorem exists_eventually_smul_of_mem_diagAlg {n : ℕ}
    {x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2} (hx : x ∈ diagAlg n) :
    ∃ c : ℂ, ∀ k, n ≤ k → x (lp.single 2 k (1 : ℂ)) =
      c • (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) := by
  have hx' : x ∈ Submodule.span ℂ (diagSet n) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨i, hi, rfl⟩
    · exact ⟨1, fun k _ => by rw [one_smul]; rfl⟩
    · refine ⟨0, fun k hk => ?_⟩
      have hik : i ≠ k := ne_of_lt (lt_of_lt_of_le hi hk)
      rw [zero_smul, coordProj_apply, lp.single_apply_ne _ _ _ hik, zero_smul]
  | zero => exact ⟨0, fun k _ => by rw [zero_smul]; rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, hc⟩ := hy
    obtain ⟨d, hd⟩ := hz
    exact ⟨c + d, fun k hk => by
      rw [add_apply, hc k hk, hd k hk, add_smul]⟩
  | smul a y _ hy =>
    obtain ⟨c, hc⟩ := hy
    exact ⟨a * c, fun k hk => by
      rw [smul_apply, hc k hk, smul_smul]⟩

/-- The projection `evenProj` is at distance at least `1 / 2` from every operator of the
algebras `diagAlg n`. -/
theorem half_le_norm_evenProj_sub {n : ℕ}
    {x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2} (hx : x ∈ diagAlg n) :
    1 / 2 ≤ ‖evenProj - x‖ := by
  obtain ⟨c, hc⟩ := exists_eventually_smul_of_mem_diagAlg hx
  have h1 : ‖(1 : ℂ) - c‖ ≤ ‖evenProj - x‖ := by
    have h := (evenProj - x).le_opNorm (lp.single 2 (2 * n) (1 : ℂ))
    rw [sub_apply, evenProj_single_even, hc (2 * n) (by omega),
      norm_single_one, mul_one] at h
    have e : (lp.single 2 (2 * n) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) -
        c • (lp.single 2 (2 * n) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) =
        ((1 : ℂ) - c) • (lp.single 2 (2 * n) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) := by
      rw [sub_smul, one_smul]
    rwa [e, norm_smul, norm_single_one, mul_one] at h
  have h2 : ‖c‖ ≤ ‖evenProj - x‖ := by
    have h := (evenProj - x).le_opNorm (lp.single 2 (2 * n + 1) (1 : ℂ))
    rw [sub_apply, evenProj_single_odd, hc (2 * n + 1) (by omega),
      norm_single_one, mul_one, zero_sub, norm_neg, norm_smul, norm_single_one, mul_one] at h
    exact h
  have h3 : (1 : ℝ) ≤ ‖(1 : ℂ) - c‖ + ‖c‖ := by
    have := norm_add_le ((1 : ℂ) - c) c
    rwa [sub_add_cancel, norm_one] at this
  linarith

/-- The norm closure of the union of the algebras `diagAlg n`: a norm-closed unital `*`-algebra
of diagonal operators on `ℓ²(ℕ)`. -/
noncomputable def limitAlg : StarSubalgebra ℂ (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :=
  (WeakClosure.chainUnion diagAlg diagAlg_mono).topologicalClosure

/-- The algebra `limitAlg` is closed for the norm. -/
theorem isClosed_limitAlg :
    IsClosed (limitAlg : Set (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Every coordinate projection belongs to the union of the algebras `diagAlg n`. -/
theorem coordProj_mem_chainUnion (k : ℕ) :
    coordProj ℕ k ∈ WeakClosure.chainUnion diagAlg diagAlg_mono :=
  Set.mem_iUnion.mpr ⟨k + 1,
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, Nat.lt_succ_self k, rfl⟩)⟩

/-- Every coordinate projection belongs to `limitAlg`. -/
theorem coordProj_mem_limitAlg (k : ℕ) : coordProj ℕ k ∈ limitAlg :=
  StarSubalgebra.le_topologicalClosure _ (coordProj_mem_chainUnion k)

/-- The projection onto the even coordinates is no norm limit of operators of the algebras
`diagAlg n`. -/
theorem evenProj_not_mem_limitAlg : evenProj ∉ limitAlg := by
  intro h
  have h' : evenProj ∈ closure
      ((WeakClosure.chainUnion diagAlg diagAlg_mono :
        StarSubalgebra ℂ (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) :
        Set (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) := h
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp h' (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  have := half_le_norm_evenProj_sub hn
  rw [dist_eq_norm] at hd
  linarith

end DiagonalOperators
