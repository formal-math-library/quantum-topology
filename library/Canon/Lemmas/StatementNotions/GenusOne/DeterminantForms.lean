import Canon.Lemmas.StatementNotions.GenusOne.BaseLocus
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Determinant

/-!
# Lattices whose determinants span a line bundle

The field `K` is the function field of a projective scheme over `R` with the homogeneous coordinates
`x i`. If the determinants of a lattice span a line bundle on it, the lattice spans a vector bundle.

## Main results

* `StatementNotions.GenusOne.sum_det_update_smul`: Cramer's rule.
* `StatementNotions.GenusOne.div_pow_mem_chartRing`: forms give functions on the charts.
* `StatementNotions.GenusOne.projective_span_of_le_traceForms`: vector bundles from determinants.
-/

open Module

namespace StatementNotions.GenusOne

/-- **Cramer's rule** for a family of vectors. -/
theorem sum_det_update_smul {K W κ : Type*} [CommRing K] [AddCommGroup W] [Module K W] [Fintype κ]
    [DecidableEq κ] (b : Basis κ K W) (v : κ → W) (w : W) :
    ∑ k, b.det (Function.update v k w) • v k = b.det v • w := by
  refine b.ext_elem fun l => ?_
  have := congrFun ((b.toMatrix v).mulVec_cramer (b.repr w)) l
  simp only [b.det_apply, b.toMatrix_update, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans this

variable {R K W ι κ : Type*} [CommRing R] [Field K] [Algebra R K]

/-- A form of degree `n` over the `n`-th power of a coordinate is a function on its chart. -/
theorem div_pow_mem_chartRing {x : ι → K} {i : ι} {n : ℕ} {f : K}
    (hf : f ∈ Submodule.span R (Set.range x) ^ n) : f / x i ^ n ∈ chartRing R x i := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [(chartRing R x i).algebraMap_mem r]
  | add f g n _ _ hf hg => rw [add_div]; exact add_mem hf hg
  | mem_mul f hf n g _ hg =>
    rw [pow_succ', mul_div_mul_comm]
    refine mul_mem ?_ hg
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, rfl⟩ := hf
      exact Algebra.subset_adjoin ⟨j, rfl⟩
    | zero => simp
    | add f g _ _ hf hg => rw [add_div]; exact add_mem hf hg
    | smul r f _ hf =>
      rw [smul_div_assoc]
      exact (chartRing R x i).smul_mem hf r

/-- **Vector bundles from determinants**: if the determinants of a lattice span a line bundle, the
lattice spans a vector bundle. -/
theorem projective_span_of_le_traceForms [AddCommGroup W] [Module R W] [Module K W] [Fintype κ]
    [DecidableEq κ] (b : Basis κ K W) {x : ι → K} {N : Submodule R W} {n : ℕ}
    (h : Submodule.span R (Set.range x) ^ n ≤
      traceForms R x (Submodule.span R {d | ∃ v : κ → W, (∀ j, v j ∈ N) ∧ b.det v = d}) n) {i : ι}
    (hi : x i ≠ 0) :
    Projective (chartRing R x i) (Submodule.span (chartRing R x i) (N : Set W)) := by
  let O := chartRing R x i
  let P := Submodule.span O (N : Set W)
  let D := Submodule.span R {d | ∃ v : κ → W, (∀ j, v j ∈ N) ∧ b.det v = d}
  let L := Submodule.span R (Set.range x) ^ n / D
  have h1 : x i ^ n ∈ Submodule.span R (L : Set K) * D := by
    rw [Submodule.span_eq]
    exact h (Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self i)) n)
  rw [Submodule.span_mul_span] at h1
  obtain ⟨m, r, g, hg⟩ := Submodule.mem_span_set'.1 h1
  choose l hl d hd hld using fun j => (g j).2
  choose v hv hvd using hd
  -- the coordinates by Cramer's rule
  let φ (p : Fin m × κ) : W →ₗ[K] K :=
    (r p.1 • l p.1 / x i ^ n) • b.det.toMultilinearMap.toLinearMap (v p.1) p.2
  have hφ (p : Fin m × κ) (w : W) (hw : w ∈ P) : φ p w ∈ O := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      have h2 : l p.1 * b.det (Function.update (v p.1) p.2 w) ∈
          Submodule.span R (Set.range x) ^ n :=
        Submodule.mem_div_iff_forall_mul_mem.1 (hl p.1) _
          (Submodule.subset_span ⟨_, fun j => by
            obtain rfl | hj := eq_or_ne j p.2
            · rwa [Function.update_self]
            · rw [Function.update_of_ne hj]; exact hv p.1 j, rfl⟩)
      have h3 := div_pow_mem_chartRing (i := i) (Submodule.smul_mem _ (r p.1) h2)
      rwa [← smul_mul_assoc, mul_div_right_comm] at h3
    | zero => simp
    | add w w' _ _ hw hw' => rw [map_add]; exact add_mem hw hw'
    | smul a w _ hw => rw [LinearMap.map_smul_of_tower]; exact O.mul_mem a.2 hw
  have hsum (w : W) : ∑ p, φ p w • v p.1 p.2 = w := by
    have h2 (j : Fin m) : ∑ k, φ (j, k) w • v j k = (r j • (g j : K) / x i ^ n) • w := by
      rw [← hld j, ← hvd j, ← smul_mul_assoc, mul_div_right_comm, mul_smul, ← sum_det_update_smul b,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun j _ => h2 j, ← Finset.sum_smul,
      ← Finset.sum_div, hg, div_self (pow_ne_zero n hi), one_smul]
  let s : P →ₗ[O] Fin m × κ → O :=
    LinearMap.pi fun p => ⟨⟨fun w => ⟨φ p w, hφ p w w.2⟩, fun _ _ =>
      Subtype.ext (map_add (φ p) _ _)⟩, fun a _ => Subtype.ext ((φ p).map_smul_of_tower a _)⟩
  refine .of_split s (Fintype.linearCombination O fun p =>
    (⟨v p.1 p.2, Submodule.subset_span (hv p.1 p.2)⟩ : P)) (LinearMap.ext fun w => Subtype.ext ?_)
  refine Eq.trans ?_ (hsum w)
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply, Submodule.coe_sum]
  rfl

end StatementNotions.GenusOne
