/-
The faces of an affine simplex around a point of a manifold, read through the preferred chart.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.AlgebraicTopology.OpenSimplex
import Canon.Manifold.FundamentalCycle

/-!
# Faces of a simplex around a point

Let `τ` be an affine simplex in the preferred chart at `x`, with linearly independent edge
vectors, which has `x` at the barycentric coordinates `t₀`, and let `z` be a chain which is
homologous to `c τ` relative to the complement of `x`.

## Main results

* `Manifold.singularChainBoundary_mem_compl_of_local`: if the coordinates `t₀` are positive, the
  boundary of `z` misses `x`.
* `Manifold.forall_pos_of_local`: conversely, if the boundary of `z` misses `x` and `c ≠ 0`, the
  coordinates `t₀` are positive.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} {x : M}
  {a : Fin (n + 1) → E} {t₀ : stdSimplex ℝ (Fin (n + 1))}
  {τ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌}

/-- An affine simplex in the chart with independent edge vectors is an injective singular
simplex. -/
theorem injective_toMap_of_chart (hn : finrank ℝ E = n) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (hb : ∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 → b i = a k - a 0)
    (hτ : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ (extChartAt I x).target ∧
      TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌) τ t =
        (extChartAt I x).symm (∑ k, t.1 k • a k)) :
    Function.Injective (SingularSimplex.toMap τ) := by
  intro t t' h
  refine affine_injective_of_basis a (b.reindex (finCongr hn)) (fun i => ?_) ?_
  · rw [Basis.reindex_apply]
    exact hb _ _ (by simp)
  · refine (extChartAt I x).symm.injOn (hτ t).1 (hτ t').1 ?_
    exact ((hτ t).2.symm.trans h).trans (hτ t').2

/-- The point `x` is the value of the simplex at the barycentric coordinates of its image. -/
theorem toMap_eq_of_chart (hp : ∑ k, t₀.1 k • a k = extChartAt I x x)
    (hτ : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ (extChartAt I x).target ∧
      TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌) τ t =
        (extChartAt I x).symm (∑ k, t.1 k • a k)) :
    SingularSimplex.toMap τ t₀ = x := by
  refine (hτ t₀).2.trans ?_
  rw [hp]
  exact extChartAt_to_inv x

/-- The boundary of the boundary of a singular chain vanishes, in every degree. -/
theorem singularChainBoundary_boundary_eq_zero (w : singularChain M (n + 1)) :
    singularChainBoundary M n (singularChainBoundary M (n + 1) w) = 0 := by
  cases n with
  | zero => rfl
  | succ m => exact singularChainBoundary_singularChainBoundary m w

/-- **The boundary misses the point.**  A chain which is homologous, relative to the complement
of `x`, to a multiple of an affine simplex with `x` in its open interior has its boundary in the
complement of `x`. -/
theorem singularChainBoundary_mem_compl_of_local (hn : finrank ℝ E = n)
    (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (hb : ∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 → b i = a k - a 0)
    (ht₀ : ∀ k, 0 < t₀.1 k) (hp : ∑ k, t₀.1 k • a k = extChartAt I x x)
    (hτ : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ (extChartAt I x).target ∧
      TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌) τ t =
        (extChartAt I x).symm (∑ k, t.1 k • a k))
    {z u : singularChain M n} {w : singularChain M (n + 1)} {c : ℤ}
    (hu : u ∈ singularChainsIn M {x}ᶜ n)
    (hw : singularChainBoundary M (n + 1) w = z - Finsupp.single τ c - u) :
    singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) := by
  have h := congrArg (singularChainBoundary M n) hw
  rw [singularChainBoundary_boundary_eq_zero, map_sub, map_sub] at h
  obtain ⟨dz, hdz⟩ : ∃ d, d = singularChainBoundary M n z := ⟨_, rfl⟩
  rw [← hdz] at h ⊢
  have hz : dz = singularChainBoundary M n (Finsupp.single τ c) + singularChainBoundary M n u := by
    rw [sub_sub] at h
    exact sub_eq_zero.1 h.symm
  rw [hz]
  refine Submodule.add_mem _ ?_ (singularChainBoundary_mem_singularChainsIn hu)
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ m =>
    rw [singularChainBoundary_single_succ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) c
    intro htx
    rw [Set.mem_singleton_iff] at htx
    have hδ : SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of M)).δ i τ) t =
        SingularSimplex.toMap τ (stdSimplex.map i.succAbove t) := by
      conv_lhs => rw [← SingularSimplex.ofMap_toMap τ, SingularSimplex.δ_ofMap,
        SingularSimplex.toMap_ofMap]
      rfl
    have h0 := injective_toMap_of_chart hn b hb hτ
      ((hδ.symm.trans htx).trans (toMap_eq_of_chart hp hτ).symm)
    refine (ht₀ i).ne' ?_
    rw [← h0]
    exact stdSimplex_map_apply_eq_zero _ t i fun j => Fin.succAbove_ne i j

/-- **The point is in the open simplex.**  If the boundary of a chain misses `x` and the chain is
homologous, relative to the complement of `x`, to a non-zero multiple of an affine simplex
through `x`, then `x` has positive barycentric coordinates in that simplex. -/
theorem forall_pos_of_local (hn : finrank ℝ E = n) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (hb : ∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 → b i = a k - a 0)
    (hp : ∑ k, t₀.1 k • a k = extChartAt I x x)
    (hτ : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ (extChartAt I x).target ∧
      TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌) τ t =
        (extChartAt I x).symm (∑ k, t.1 k • a k))
    {z u : singularChain M n} {w : singularChain M (n + 1)} {c : ℤ} (hc : c ≠ 0)
    (hz : singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1))
    (hu : u ∈ singularChainsIn M {x}ᶜ n)
    (hw : singularChainBoundary M (n + 1) w = z - Finsupp.single τ c - u) :
    ∀ k, 0 < t₀.1 k := by
  classical
  cases n with
  | zero =>
    intro k
    have h : t₀.1 0 = 1 := by simpa using t₀.2.2
    rw [Fin.fin_one_eq_zero k, h]
    exact one_pos
  | succ m =>
    intro k
    refine lt_of_le_of_ne (t₀.2.1 k) fun hk => ?_
    have hinj := injective_toMap_of_chart hn b hb hτ
    -- the point lies on the face opposite to the vertex `k`
    have hsum : ∑ j : Fin (m + 1), t₀.1 (k.succAbove j) = 1 := by
      have h := t₀.2.2
      rw [Fin.sum_univ_succAbove _ k, ← hk, zero_add] at h
      exact h
    let s : stdSimplex ℝ (Fin (m + 1)) :=
      ⟨fun j => t₀.1 (k.succAbove j), fun j => t₀.2.1 _, hsum⟩
    have hs : stdSimplex.map k.succAbove s = t₀ := by
      refine Subtype.ext (funext fun l => ?_)
      change FunOnFinite.linearMap ℝ ℝ k.succAbove (fun j => t₀.1 (k.succAbove j)) l = t₀.1 l
      rw [FunOnFinite.linearMap_apply_apply]
      rcases Fin.eq_self_or_eq_succAbove k l with rfl | ⟨j, rfl⟩
      · rw [Finset.sum_eq_zero fun j hj =>
          absurd (Finset.mem_filter.1 hj).2 (Fin.succAbove_ne l j)]
        exact hk
      · rw [Finset.sum_eq_single j]
        · intro j' hj' hne
          exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hj').2) hne
        · intro h
          simp at h
    have hδ : ∀ (i : Fin (m + 2)) (t : stdSimplex ℝ (Fin (m + 1))),
        SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of M)).δ i τ) t =
          SingularSimplex.toMap τ (stdSimplex.map i.succAbove t) := by
      intro i t
      conv_lhs => rw [← SingularSimplex.ofMap_toMap τ, SingularSimplex.δ_ofMap,
        SingularSimplex.toMap_ofMap]
      rfl
    -- distinct faces of the simplex are distinct singular simplices
    have hne : ∀ i, i ≠ k → (TopCat.toSSet.obj (TopCat.of M)).δ i τ ≠
        (TopCat.toSSet.obj (TopCat.of M)).δ k τ := by
      intro i hik h
      refine hik (Fin.succAbove_left_injective (funext fun j => ?_))
      have h1 := congrArg (fun σ => SingularSimplex.toMap σ (stdSimplex.vertex j)) h
      simp only [hδ, stdSimplex.map_vertex] at h1
      have h2 := congrArg (fun t : stdSimplex ℝ (Fin (m + 2)) => t.1 (k.succAbove j)) (hinj h1)
      by_contra hij
      simp [Ne.symm hij] at h2
    have h := congrArg (singularChainBoundary M (m + 1)) hw
    rw [singularChainBoundary_boundary_eq_zero, map_sub, map_sub, eq_comm,
      sub_eq_zero, sub_eq_iff_eq_add] at h
    have hτx : singularChainBoundary M (m + 1) (Finsupp.single τ c) ∈
        singularChainsIn M {x}ᶜ m := by
      have h1 := Submodule.sub_mem _ hz (singularChainBoundary_mem_singularChainsIn hu)
      rwa [h, add_sub_cancel_left] at h1
    -- the face through `x` has a non-zero coefficient in the boundary of the simplex
    have hcoef : singularChainBoundary M (m + 1) (Finsupp.single τ c)
        ((TopCat.toSSet.obj (TopCat.of M)).δ k τ) = (-1 : ℤ) ^ (k : ℕ) * c := by
      rw [singularChainBoundary_single_succ, Finsupp.finsetSum_apply,
        Finset.sum_eq_single k (fun i _ hik => by
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (hne i hik).symm, smul_zero])
          (fun h => absurd (Finset.mem_univ k) h)]
      simp
    have hsupp : (TopCat.toSSet.obj (TopCat.of M)).δ k τ ∈
        (singularChainBoundary M (m + 1) (Finsupp.single τ c)).support := by
      rw [Finsupp.mem_support_iff, hcoef]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
    refine (mem_singularChainsIn_iff _).1 hτx _ hsupp s ?_
    rw [Set.mem_singleton_iff, hδ, hs]
    exact toMap_eq_of_chart hp hτ

end Manifold
