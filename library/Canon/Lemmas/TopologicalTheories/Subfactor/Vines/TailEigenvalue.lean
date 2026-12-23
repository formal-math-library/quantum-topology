import Canon.Lemmas.TopologicalTheories.Subfactor.NumberTheory.RepeatedSum
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.VertexEigenvector
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.EigenCertificate
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf
import Canon.Lemmas.Subfactor.Gap.Graded

/-!
# Finished states with an eigenvalue hidden behind the chain

The vertices behind the chain of a finished state do not depend on the length `n` of the chain.
If their adjacency `M` has a real eigenvalue `μ` with an eigenvector that vanishes at the end of
the chain and `y (μ - M) = σ a`, then `σ * cheb μ (n + 1) = (y · a) * cheb μ n`. At `μ = 1` the
values are periodic in `n` and at `μ = 2` linear, so the relation fails at every length as soon
as it fails on one period, or by the size of `y · a - σ`.

## Main definitions

* `FarTopology.Subf.TailEigen`, `FarTopology.Subf.tailEigenCheck`: vectors that are polynomials
  in the eigenvalue, with their identities.
* `FarTopology.Subf.tailIntegerDead`: the test at the eigenvalues `1` and `2`.

## Main results

* `FarTopology.Subf.chain_relation_of_tailEigenCheck`: the relation from checked identities.
* `FarTopology.Subf.false_of_tailIntegerDead`: soundness of the test.
-/

open Polynomial GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The edges from the end of the chain to the stored vertices behind it. -/
def tailEdges (T : List (List (List ℕ))) : List ℕ :=
  (tailLabels T).map fun p => pieceEntry T (0, 0) p

/-- The edges among the stored vertices behind the chain. -/
def tailMatrix (T : List (List (List ℕ))) : List (List ℕ) :=
  (tailLabels T).map fun p => (tailLabels T).map fun p' => pieceEntry T p p'

/-- Vectors over the vertices behind a chain, polynomial in an eigenvalue `t`. -/
structure TailEigen where
  /-- A polynomial with the eigenvalue as a root. -/
  q : List ℤ
  /-- The eigenvector. -/
  ψ : List (List ℤ)
  /-- The quotients of `(t - M) ψ` by `q`. -/
  u : List (List ℤ)
  /-- The vector that reaches the end of the chain. -/
  y : List (List ℤ)
  /-- The quotients of `y (t - M) - σ a` by `q`. -/
  w : List (List ℤ)
  /-- The multiple of `a`. -/
  σ : ℤ

/-- The product `y · a` of a certificate. -/
def TailEigen.pairing (K : TailEigen) (T : List (List (List ℕ))) : List ℤ :=
  SmallIndexSubfactors.sumCoeffs ((List.range (tailMatrix T).length).map fun i =>
    (K.y.getD i []).map ((((tailEdges T).getD i 0 : ℕ) : ℤ) * ·))

/-- The combination of the lists `v` with the first `N` of the multiples `e`. -/
def repeatedSum (N : ℕ) (e : List ℕ) (v : List (List ℤ)) : List ℤ :=
  SmallIndexSubfactors.sumCoeffs ((e.take N).zipWith List.replicate v).flatten

/-- The check that modulo `q` the vector `ψ` is an eigenvector of `M` orthogonal to `a` and that
`y (t - M) = σ a`. -/
def tailEigenCheck (T : List (List (List ℕ))) (K : TailEigen) : Bool :=
  -- the rows of `M` are run through once, as the kernel evaluates indexing slowly
  polyEq (repeatedSum (tailMatrix T).length (tailEdges T) K.ψ) [] &&
    (List.range (tailMatrix T).length).all fun i =>
      polyEq (0 :: K.ψ.getD i []) (addCoeffs
          (repeatedSum (tailMatrix T).length ((tailMatrix T).getD i []) K.ψ)
          (mulCoeffs (K.u.getD i []) K.q)) &&
      polyEq (0 :: K.y.getD i []) (addCoeffs
          (repeatedSum (tailMatrix T).length ((tailMatrix T).getD i []) K.y)
          (addCoeffs [K.σ * ((tailEdges T).getD i 0 : ℕ)] (mulCoeffs (K.w.getD i []) K.q)))

/-- The edges behind the chain have no direction. -/
theorem entry_tailMatrix_comm (T : List (List (List ℕ))) (i j : Fin (tailMatrix T).length) :
    entry (tailMatrix T) i j = entry (tailMatrix T) j i := by
  have hlen : (tailMatrix T).length = (tailLabels T).length := List.length_map _
  have hi : (i : ℕ) < (tailLabels T).length := hlen ▸ i.isLt
  have hj : (j : ℕ) < (tailLabels T).length := hlen ▸ j.isLt
  simp only [tailMatrix, entry, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  unfold pieceEntry
  split_ifs <;> first | rfl | omega

/-- The value of a sum over repeated lists. -/
theorem aeval_coeffPoly_repeatedSum (x : ℝ) (N : ℕ) (e : List ℕ) (v : List (List ℤ)) :
    aeval x (coeffPoly (repeatedSum N e v)) =
      ∑ i : Fin N, (e.getD i 0 : ℝ) * certVector v x i := by
  rw [repeatedSum, aeval_coeffPoly_sumCoeffs,
    sum_map_flatten_zipWith_replicate (z := []) (by simp [coeffPoly]),
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The value of a combination of lists. -/
theorem aeval_coeffPoly_combination (x : ℝ) (N : ℕ) (v : List (List ℤ)) (e : ℕ → ℕ) :
    aeval x (coeffPoly (SmallIndexSubfactors.sumCoeffs ((List.range N).map fun i =>
      (v.getD i []).map ((e i : ℤ) * ·)))) =
      ∑ i : Fin N, (e i : ℝ) * certVector v x i := by
  rw [aeval_coeffPoly_sumCoeffs, List.map_map,
    show ∀ F : ℕ → ℝ, ((List.range N).map F).sum = ∑ i : Fin N, F i from
      fun F => (Fin.sum_univ_eq_sum_range F N).symm]
  exact Finset.sum_congr rfl fun i _ => by simp [certVector, coeffPoly_map_mul]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **The relation of a finished state from checked identities**, at a root `μ ≠ 0` of `q` at
which `ψ` does not vanish. -/
theorem chain_relation_of_tailEigenCheck (hst : L.IsStandard) {V' : Type*} {G' : WGraph V'}
    {D : DepthMatching L.wgraph G'} {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List V'} {t : List LevelUnits}
    (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (h : IsTruncationFrom D m lv lv' (chainState r ++ t))
    (hend : endsEmpty ((chainState r ++ t).map LevelUnits.leftRows) = true) {K : TailEigen}
    (hK : tailEigenCheck (t.map LevelUnits.leftRows) K = true) {μ : ℝ} (hμ : μ ≠ 0)
    (hq : aeval μ (coeffPoly K.q) = 0) {i₀ : ℕ}
    (hi₀ : i₀ < (tailMatrix (t.map LevelUnits.leftRows)).length)
    (hne : certVector K.ψ μ i₀ ≠ 0) :
    (K.σ : ℝ) * cheb μ (m + r + 1) =
      aeval μ (coeffPoly (K.pairing (t.map LevelUnits.leftRows))) * cheb μ (m + r) := by
  set T := (chainState r ++ t).map LevelUnits.leftRows with hT
  have hlen : T.length = (chainState r ++ t).length := List.length_map _
  set A := t.map LevelUnits.leftRows with hA
  have hdrop : T.drop r = A := by
    rw [hT, hA, ← List.map_drop, List.drop_left' (length_chainState r)]
  obtain ⟨hbase, hlv, hrows, hfin⟩ := tail_of_endsEmpty (L.isGraded_wgraph hst) hc
    (by rw [hlen, List.length_append, length_chainState]; omega) hend lv
    (fun i hi => h.isLevelList_left i (by omega)) fun i hi => by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
      exact (h.describes i (by omega)).rows_eq.1
  rw [hdrop] at hlv hrows hfin
  obtain ⟨f, hrange, ha, hM⟩ := exists_tail_embedding (L.isGraded_wgraph hst) hc
    (fun i => lv (r + i)) hbase hlv hrows hfin
  simp only [tailEigenCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hK
  obtain ⟨ho, hK⟩ := hK
  have horth := congrArg (aeval μ) (coeffPoly_eq_of_polyEq ho)
  rw [aeval_coeffPoly_repeatedSum] at horth
  simp only [coeffPoly, map_zero] at horth
  have hψ : ∀ i : Fin (tailMatrix A).length,
      ∑ j : Fin (tailMatrix A).length, (entry (tailMatrix A) i j : ℝ) * certVector K.ψ μ j =
        μ * certVector K.ψ μ i := fun i => by
    have h1 := congrArg (aeval μ) (coeffPoly_eq_of_polyEq (hK i i.isLt).1)
    rw [coeffPoly_addCoeffs, map_add, aeval_coeffPoly_repeatedSum, coeffPoly_mulCoeffs, map_mul,
      hq, mul_zero, add_zero] at h1
    simp only [coeffPoly, map_zero, zero_add, map_mul, aeval_X] at h1
    exact h1.symm
  have hy : ∀ j : Fin (tailMatrix A).length,
      μ * certVector K.y μ j -
          ∑ i : Fin (tailMatrix A).length, certVector K.y μ i * (entry (tailMatrix A) i j : ℝ) =
        (K.σ : ℝ) * ((tailEdges A).getD j 0 : ℕ) := fun j => by
    have h1 := congrArg (aeval μ) (coeffPoly_eq_of_polyEq (hK j j.isLt).2)
    rw [coeffPoly_addCoeffs, map_add, aeval_coeffPoly_repeatedSum, coeffPoly_addCoeffs,
      coeffPoly_mulCoeffs, map_add, map_mul _ (coeffPoly (K.w.getD _ _)), hq, mul_zero,
      add_zero] at h1
    simp only [coeffPoly, map_zero, zero_add, map_mul, aeval_X, mul_zero, add_zero] at h1
    rw [Finset.sum_congr rfl fun i _ => by rw [mul_comm, entry_tailMatrix_comm A i j]]
    change μ * certVector K.y μ j = _ at h1
    simp only [entry] at h1 ⊢
    rw [h1, add_sub_cancel_left]
    simp
  rw [chain_relation_of_tail_eigenvector hst hc f hrange (fun i => (tailEdges A).getD i 0)
    (fun i j => entry (tailMatrix A) i j) ha hM hμ hψ horth (i₀ := ⟨i₀, hi₀⟩) hne hy]
  rw [TailEigen.pairing, aeval_coeffPoly_combination]
  exact congrArg (· * _) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- The certificate at an integer eigenvalue `k`. -/
def integerTailEigen (k : ℕ) (ψ y : List ℤ) (σ : ℤ) : TailEigen where
  q := [-(k : ℤ), 1]
  ψ := ψ.map fun v => [v]
  u := ψ.map fun v => [v]
  y := y.map fun v => [v]
  w := y.map fun v => [v]
  σ := σ

/-- No chain of `r` or more edges has `σ * cheb k (n + 1) = τ * cheb k n`, for `k = 1, 2`. -/
def chainApart (r k : ℕ) (σ τ : ℤ) : Bool :=
  if k = 1 then
    ([(1, 1), (1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1)] : List (ℤ × ℤ)).all fun p =>
      decide (σ * p.2 ≠ τ * p.1)
  else k == 2 && decide (σ.natAbs < (τ - σ).natAbs * (r + 1))

/-- The values at `1` run through six pairs. -/
theorem cheb_one_pair_mem (n : ℕ) : ∃ p ∈ ([(1, 1), (1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1)] :
    List (ℤ × ℤ)), cheb 1 n = (p.1 : ℝ) ∧ cheb 1 (n + 1) = (p.2 : ℝ) := by
  induction n with
  | zero => exact ⟨(1, 1), by simp, by simp [cheb_zero], by simp [cheb_one]⟩
  | succ n ih =>
    obtain ⟨p, hp, h0, h1⟩ := ih
    refine ⟨(p.2, p.2 - p.1), ?_, h1, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [cheb_add_two, h0, h1, one_mul]
      push_cast
      rfl

/-- The values at `2`. -/
theorem cheb_two_eq (n : ℕ) : cheb 2 n = n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb_zero]
  | one => rw [cheb_one]; norm_num
  | more n ih0 ih1 => rw [cheb_add_two, ih0, ih1]; push_cast; ring

/-- The test on the tail `t` of a state behind `r` chain edges: `t` is finished and its first
graph has the vectors at the eigenvalue `k`, nonzero at `i₀`, that no length of chain allows. -/
def tailIntegerDead (r k i₀ : ℕ) (ψ y : List ℤ) (σ τ : ℤ) (t : List LevelUnits) : Bool :=
  let A := t.map LevelUnits.leftRows
  endsEmpty ((chainState r ++ t).map LevelUnits.leftRows) &&
    tailEigenCheck A (integerTailEigen k ψ y σ) &&
    decide (i₀ < (tailMatrix A).length) && decide (ψ.getD i₀ 0 ≠ 0) &&
    polyEq ((integerTailEigen k ψ y σ).pairing A) [τ] && chainApart r k σ τ

/-- **Soundness of the test.** -/
theorem false_of_tailIntegerDead (hst : L.IsStandard) {V' : Type*} {G' : WGraph V'}
    {D : DepthMatching L.wgraph G'} {m r k i₀ : ℕ} {c : ℕ → L.PrincipalVertex}
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List V'} {t : List LevelUnits} {ψ y : List ℤ}
    {σ τ : ℤ} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (h : IsTruncationFrom D m lv lv' (chainState r ++ t))
    (hdead : tailIntegerDead r k i₀ ψ y σ τ t = true) : False := by
  simp only [tailIntegerDead, Bool.and_eq_true, decide_eq_true_eq] at hdead
  obtain ⟨⟨⟨⟨⟨hend, hK⟩, hi₀⟩, hne⟩, hτ⟩, hap⟩ := hdead
  have hk : k = 1 ∨ k = 2 := by
    by_contra hk
    rw [not_or] at hk
    simp [chainApart, hk.1, hk.2] at hap
  have hrel := chain_relation_of_tailEigenCheck hst hc h hend hK (μ := (k : ℝ))
    (by rcases hk with rfl | rfl <;> norm_num) (by simp [integerTailEigen, coeffPoly]) hi₀ (by
      have : i₀ < ψ.length := by
        by_contra hge
        exact hne (List.getD_eq_default _ _ (by omega))
      simp only [integerTailEigen, certVector]
      rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map]
      simpa [coeffPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this] using hne)
  rw [coeffPoly_eq_of_polyEq hτ] at hrel
  simp only [integerTailEigen, coeffPoly, mul_zero, add_zero, eq_intCast, map_intCast] at hrel
  rcases hk with rfl | rfl
  · simp only [chainApart, if_pos, List.all_eq_true, decide_eq_true_eq] at hap
    obtain ⟨p, hp, h0, h1⟩ := cheb_one_pair_mem (m + r)
    rw [Nat.cast_one, h0, h1] at hrel
    exact hap p hp (by exact_mod_cast hrel)
  · simp only [chainApart, show (2 : ℕ) ≠ 1 by decide, if_false, Bool.and_eq_true,
      decide_eq_true_eq] at hap
    rw [Nat.cast_ofNat, cheb_two_eq, cheb_two_eq] at hrel
    have hz : σ * ((m + r + 1 : ℕ) + 1) = τ * ((m + r : ℕ) + 1) := by exact_mod_cast hrel
    have hσ : σ = (τ - σ) * ((m + r : ℕ) + 1) := by push_cast at hz ⊢; linarith
    have hab := congrArg Int.natAbs hσ
    rw [Int.natAbs_mul, show ((m + r : ℕ) : ℤ) + 1 = ((m + r + 1 : ℕ) : ℤ) by push_cast; rfl,
      Int.natAbs_natCast] at hab
    have hle : (τ - σ).natAbs * (r + 1) ≤ (τ - σ).natAbs * (m + r + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end FarTopology.Subf
