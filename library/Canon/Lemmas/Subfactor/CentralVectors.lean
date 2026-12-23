import Canon.Lemmas.Subfactor.TensorPowerBasis
import Canon.PrincipalGraph.Pointed
import Mathlib.Algebra.Central.Defs
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Central vectors of the tensor powers over a subalgebra

For a subalgebra `N` of a complex algebra `M`, a vector `t` of a tensor power `M ⊗_N ⋯ ⊗_N M` is
*central* for `N` when `n t = t n` for every `n` in `N`. This file computes the space of central
vectors, written with `Subfactor.TensorPowerSucc N k`, in a few cases.

## Main results

* `Subfactor.TensorPowerSucc.central N k`: the space of central vectors.
* `Subfactor.TensorPowerSucc.central_bot`: over the scalars every vector is central.
* `Subfactor.TensorPowerSucc.mem_central_top_iff`, `Subfactor.TensorPowerSucc.central_top`,
  `Subfactor.TensorPowerSucc.finrank_central_top`: over `M` itself a vector is central exactly
  when the product of its factors is in the centre of `M`; when the centre is the scalars, the
  central vectors of every tensor power are the multiples of `1 ⊗ ⋯ ⊗ 1`.
* `Subfactor.TensorPowerSucc.mem_central_zero_iff`,
  `Subfactor.TensorPowerSucc.finrank_central_zero`: with one factor a vector is central exactly
  when it commutes with `N` in `M`; when the centraliser of `N` is the scalars, the central
  vectors form a space of dimension `1`.
* `Subfactor.TensorPowerSucc.mem_central_one_iff_of_unit`,
  `Subfactor.TensorPowerSucc.finrank_central_one_of_unit`: for `M = N + N u` with a unit `u` that
  normalises the simple ring `N`, and trivial centraliser, the central vectors of `M ⊗_N M` are
  the combinations of `1 ⊗ 1` and `u⁻¹ ⊗ u`, a space of dimension `2`.
* `PointedGraph.Isomorphic.pow_base`, `PointedGraph.pow_edge_base`, `PointedGraph.pow_edges_base`,
  `PointedGraph.pow_line_base`: the numbers of walks from the base vertex to itself, which are
  diagonal entries of powers of the adjacency matrix, for isomorphic graphs and for three small
  graphs. The tests compare them with the dimensions above.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace TensorPowerSucc

variable (N : Subalgebra ℂ M)

/-- A scalar of `M` in the first slot of the enveloping algebra acts as the scalar. -/
theorem algebraMap_tmul_one_smul (k : ℕ) (c : ℂ) (t : TensorPowerSucc N k) :
    (algebraMap ℂ M c ⊗ₜ[ℂ] op (1 : M)) • t = c • t := by
  have h : algebraMap ℂ M c ⊗ₜ[ℂ] op (1 : M) = c • (1 : M ⊗[ℂ] Mᵐᵒᵖ) := by
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul']
    rfl
  rw [h, smul_assoc, one_smul]

/-- A scalar of `M` in the second slot of the enveloping algebra acts as the scalar. -/
theorem one_tmul_algebraMap_smul (k : ℕ) (c : ℂ) (t : TensorPowerSucc N k) :
    ((1 : M) ⊗ₜ[ℂ] op (algebraMap ℂ M c)) • t = c • t := by
  have h : (1 : M) ⊗ₜ[ℂ] op (algebraMap ℂ M c) = c • (1 : M ⊗[ℂ] Mᵐᵒᵖ) := by
    rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, TensorProduct.tmul_smul]
    rfl
  rw [h, smul_assoc, one_smul]

/-- The scalars commute with the enveloping algebra on a tensor power. -/
theorem smul_comm_env (k : ℕ) (c : ℂ) (e : M ⊗[ℂ] Mᵐᵒᵖ) (t : TensorPowerSucc N k) :
    e • c • t = c • e • t := by
  rw [← algebraMap_tmul_one_smul N k c t, ← mul_smul, ← algebraMap_tmul_one_smul N k c (e • t),
    ← mul_smul]
  congr 1
  have h : algebraMap ℂ M c ⊗ₜ[ℂ] op (1 : M) = algebraMap ℂ (M ⊗[ℂ] Mᵐᵒᵖ) c := by
    rw [Algebra.TensorProduct.algebraMap_apply]
    rfl
  rw [h]
  exact (Algebra.commutes c e).symm

/-- The central vectors of the tensor power `M ⊗_N ⋯ ⊗_N M`: the vectors `t` with `n t = t n`
for every `n` in `N`. -/
def central (k : ℕ) : Submodule ℂ (TensorPowerSucc N k) where
  carrier := {t | ∀ n : N, ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t}
  add_mem' := fun hs ht n => by rw [smul_add, smul_add, hs n, ht n]
  zero_mem' := fun n => by rw [smul_zero, smul_zero]
  smul_mem' := fun c t ht n => by rw [smul_comm_env, smul_comm_env, ht n]

/-- The dimension of the span of the set of central vectors is the dimension of the space of
central vectors. -/
theorem setFinrank_central (k : ℕ) :
    Set.finrank ℂ {t : TensorPowerSucc N k |
      ∀ n : N, ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} =
      Module.finrank ℂ (central N k) := by
  show Module.finrank ℂ (Submodule.span ℂ ((central N k : Set (TensorPowerSucc N k)))) = _
  rw [Submodule.span_eq]

/-- Over the scalars every vector is central. -/
theorem central_bot (k : ℕ) : central (⊥ : Subalgebra ℂ M) k = ⊤ := by
  refine eq_top_iff.2 fun t _ n => ?_
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 n.2
  rw [← hc, algebraMap_tmul_one_smul, one_tmul_algebraMap_smul]

/-- Over `M` itself a vector is central exactly when the product of its factors is in the
centre of `M`. -/
theorem mem_central_top_iff {k : ℕ} {t : TensorPowerSucc (⊤ : Subalgebra ℂ M) k} :
    t ∈ central (⊤ : Subalgebra ℂ M) k ↔ ∀ x : M, x * topEquiv k t = topEquiv k t * x := by
  refine ⟨fun h x => ?_, fun h n => ?_⟩
  · have h1 := congrArg (topEquiv k) (h ⟨x, Algebra.mem_top⟩)
    rwa [topEquiv_tmul_smul, topEquiv_tmul_smul, mul_one, one_mul] at h1
  · apply (topEquiv k).injective
    rw [topEquiv_tmul_smul, topEquiv_tmul_smul, mul_one, one_mul]
    exact h n

/-- Over `M` itself, when the centre of `M` is the scalars, the central vectors of each tensor
power are the multiples of `1 ⊗ ⋯ ⊗ 1`. -/
theorem central_top [Algebra.IsCentral ℂ M] (k : ℕ) :
    central (⊤ : Subalgebra ℂ M) k = Submodule.span ℂ {incl (⊤ : Subalgebra ℂ M) k 1} := by
  refine le_antisymm (fun t ht => ?_) ?_
  · have hz : topEquiv k t ∈ Subalgebra.center ℂ M :=
      Subalgebra.mem_center_iff.2 (mem_central_top_iff.1 ht)
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hz)
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    apply (topEquiv k).injective
    rw [map_smul, topEquiv_incl, ← hc, Algebra.algebraMap_eq_smul_one]
  · refine Submodule.span_le.2 ?_
    rintro _ rfl
    refine mem_central_top_iff.2 fun x => ?_
    rw [topEquiv_incl, mul_one, one_mul]

/-- Over `M` itself, when the centre of `M` is the scalars, the central vectors of each tensor
power form a space of dimension `1`. -/
theorem finrank_central_top [Algebra.IsCentral ℂ M] [Nontrivial M] (k : ℕ) :
    Module.finrank ℂ (central (⊤ : Subalgebra ℂ M) k) = 1 := by
  rw [central_top]
  exact finrank_span_singleton fun h => one_ne_zero (incl_injective ⊤ k (h.trans (map_zero _).symm))

/-- With one factor a vector is central exactly when it commutes with `N` in `M`. -/
theorem mem_central_zero_iff {t : TensorPowerSucc N 0} :
    t ∈ central N 0 ↔ ∀ n ∈ N, n * zeroEquiv N t = zeroEquiv N t * n := by
  refine ⟨fun h n hn => ?_, fun h n => ?_⟩
  · have h1 := congrArg (zeroEquiv N) (h ⟨n, hn⟩)
    rwa [zeroEquiv_tmul_smul, zeroEquiv_tmul_smul, mul_one, one_mul] at h1
  · apply (zeroEquiv N).injective
    rw [zeroEquiv_tmul_smul, zeroEquiv_tmul_smul, mul_one, one_mul]
    exact h n n.2

/-- With one factor, when the centraliser of `N` in `M` is the scalars, the central vectors form
a space of dimension `1`. -/
theorem finrank_central_zero [Nontrivial M]
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    Module.finrank ℂ (central N 0) = 1 := by
  have h : central N 0 = Submodule.span ℂ {incl N 0 1} := by
    refine le_antisymm (fun t ht => ?_) ?_
    · obtain ⟨c, hc⟩ := hcent (zeroEquiv N t) fun n hn => ((mem_central_zero_iff N).1 ht n hn).symm
      refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
      apply (zeroEquiv N).injective
      rw [map_smul, ← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply, hc]
    · refine Submodule.span_le.2 ?_
      rintro _ rfl
      refine (mem_central_zero_iff N).2 fun n _ => ?_
      rw [← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply, mul_one, one_mul]
  rw [h]
  exact finrank_span_singleton fun h => one_ne_zero (incl_injective N 0 (h.trans (map_zero _).symm))

/-- On `x ⊗ y` the right multiplication acts on the second factor. -/
theorem one_tmul_smul_pair (b x y : M) :
    ((1 : M) ⊗ₜ[ℂ] op b) • pair N x y = pair N x (y * b) := by
  rw [pair_apply, tmul_smul_mk_tprod, pair_apply]
  congr 2
  ext i
  fin_cases i <;> simp [Fin.last]

section Unit

variable (hN : IsSimpleRing N) (u : Mˣ) (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N)
  (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
  (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
  (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))

include hu in
/-- The vector `u⁻¹ ⊗ u` is central when the unit `u` normalises `N`. -/
theorem pair_inv_unit_mem_central : pair N (↑u⁻¹ : M) ↑u ∈ central N 1 := by
  intro n
  rw [tmul_one_smul_pair, one_tmul_smul_pair]
  have h1 : (↑u : M) * n = (⟨↑u * n * ↑u⁻¹, hu n n.2⟩ : N) * ↑u := by
    show (↑u : M) * n = ↑u * n * ↑u⁻¹ * ↑u
    rw [mul_assoc, Units.inv_mul, mul_one]
  rw [h1, ← pair_mul]
  congr 2
  show (n : M) * ↑u⁻¹ = ↑u⁻¹ * (↑u * n * ↑u⁻¹)
  rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]

/-- The vector `1 ⊗ 1` is central. -/
theorem pair_one_one_mem_central : pair N (1 : M) 1 ∈ central N 1 := by
  intro n
  rw [tmul_one_smul_pair, one_tmul_smul_pair, mul_one, one_mul]
  have h := pair_mul N 1 1 n
  rwa [one_mul, mul_one] at h

include hN hu hu' hdec hnot hcent in
/-- Let `N` be a simple ring with trivial centraliser in `M`, and `u` a unit of `M` outside `N`
that normalises `N`, with `M = N + N u`. A vector of `M ⊗_N M` is central exactly when it is a
combination of `1 ⊗ 1` and `u⁻¹ ⊗ u`. -/
theorem mem_central_one_iff_of_unit {t : TensorPowerSucc N 1} :
    t ∈ central N 1 ↔ ∃ c d : ℂ, t = c • pair N 1 1 + d • pair N (↑u⁻¹ : M) ↑u := by
  constructor
  · intro ht
    obtain ⟨⟨x, y⟩, hxy, -⟩ := existsUnique_pair_add_pair_unit N hN u hu' hdec hnot t
    have hxy' : t = pair N x 1 + pair N y ↑u := hxy
    have key : ∀ n : N, (n : M) * x = x * n ∧
        (n : M) * y = y * (⟨↑u * n * ↑u⁻¹, hu n n.2⟩ : N) := by
      intro n
      have h1 : ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = pair N (n * x) 1 + pair N (n * y) ↑u := by
        rw [hxy', smul_add, tmul_one_smul_pair, tmul_one_smul_pair]
      have h2 : ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t =
          pair N (x * n) 1 + pair N (y * (⟨↑u * n * ↑u⁻¹, hu n n.2⟩ : N)) ↑u := by
        rw [hxy', smul_add, one_tmul_smul_pair, one_tmul_smul_pair, one_mul, pair_mul, mul_one,
          pair_mul]
        congr 2
        show (↑u : M) * n = ↑u * n * ↑u⁻¹ * ↑u
        rw [mul_assoc, Units.inv_mul, mul_one]
      have h3 := (existsUnique_pair_add_pair_unit N hN u hu' hdec hnot
        (((n : M) ⊗ₜ[ℂ] op (1 : M)) • t)).unique (y₁ := ((n : M) * x, (n : M) * y))
        (y₂ := (x * n, y * (⟨↑u * n * ↑u⁻¹, hu n n.2⟩ : N))) h1 ((ht n).trans h2)
      exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
    obtain ⟨c, hc⟩ := hcent x fun n hn => ((key ⟨n, hn⟩).1).symm
    obtain ⟨d, hd⟩ := hcent (y * ↑u) fun n hn => by
      have h' : (n : M) * y = y * (↑u * n * ↑u⁻¹) := (key ⟨n, hn⟩).2
      rw [← mul_assoc, h']
      simp only [mul_assoc, Units.inv_mul, mul_one]
    have hy : y = d • (↑u⁻¹ : M) := by
      have h := congrArg (· * (↑u⁻¹ : M)) hd
      simpa [mul_assoc] using h
    refine ⟨c, d, ?_⟩
    rw [hxy', hc, hy, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  · rintro ⟨c, d, rfl⟩
    exact (central N 1).add_mem ((central N 1).smul_mem c (pair_one_one_mem_central N))
      ((central N 1).smul_mem d (pair_inv_unit_mem_central N u hu))

include hN hu hu' hdec hnot hcent in
/-- In the same situation the central vectors of `M ⊗_N M` form a space of dimension `2`. -/
theorem finrank_central_one_of_unit : Module.finrank ℂ (central N 1) = 2 := by
  have hM : (1 : M) ≠ 0 := fun h => hnot (by
    have h0 : (↑u : M) = 0 := by rw [← mul_one (↑u : M), h, mul_zero]
    rw [h0]
    exact N.zero_mem)
  have hspan : central N 1 = Submodule.span ℂ
      (Set.range (![pair N 1 1, pair N (↑u⁻¹ : M) ↑u] : Fin 2 → TensorPowerSucc N 1)) := by
    ext t
    rw [mem_central_one_iff_of_unit N hN u hu hu' hdec hnot hcent,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, d, rfl⟩
      exact ⟨![c, d], by simp [Fin.sum_univ_two]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c 0, c 1, by simp [Fin.sum_univ_two]⟩
  have hli : LinearIndependent ℂ
      (![pair N 1 1, pair N (↑u⁻¹ : M) ↑u] : Fin 2 → TensorPowerSucc N 1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hg' : (0 : TensorPowerSucc N 1) =
        pair N (g 0 • (1 : M)) 1 + pair N (g 1 • (↑u⁻¹ : M)) ↑u := by
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
      simpa using hg.symm
    have h0 : (0 : TensorPowerSucc N 1) = pair N (0 : M) 1 + pair N (0 : M) ↑u := by
      simp
    have h3 := (existsUnique_pair_add_pair_unit N hN u hu' hdec hnot 0).unique
      (y₁ := (g 0 • (1 : M), g 1 • (↑u⁻¹ : M))) (y₂ := ((0 : M), (0 : M))) hg' h0
    have e0 : g 0 • (1 : M) = 0 := congrArg Prod.fst h3
    have e1 : g 1 • (↑u⁻¹ : M) = 0 := congrArg Prod.snd h3
    have e1' : g 1 • (1 : M) = 0 := by
      have h := congrArg (· * (↑u : M)) e1
      simpa using h
    intro i
    fin_cases i
    · exact (smul_eq_zero.1 e0).resolve_right hM
    · exact (smul_eq_zero.1 e1').resolve_right hM
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

end Unit

end TensorPowerSucc

end Subfactor

namespace PointedGraph

universe v w

/-- Isomorphic pointed graphs have the same number of walks of each length from the base vertex
to itself: the diagonal entries at the base vertex of the powers of the adjacency matrices
agree. -/
theorem Isomorphic.pow_base {V : Type v} {W : Type w} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : PointedGraph V} {H : PointedGraph W} (h : G.Isomorphic H) (n : ℕ) :
    (Matrix.of H.adj ^ n) H.base H.base = (Matrix.of G.adj ^ n) G.base G.base := by
  obtain ⟨e, hb, hadj⟩ := h
  have h1 : Matrix.of H.adj = Matrix.reindexAlgEquiv ℕ ℕ e (Matrix.of G.adj) := by
    ext v w
    rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.of_apply, ← hadj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [h1, ← map_pow, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← hb, Equiv.symm_apply_apply]

/-- On a single edge there is one walk of each even length from an end to itself. -/
theorem pow_edge_base (k : ℕ) :
    (Matrix.of (ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0).adj ^ (2 * k)) 0 0 = 1 := by
  have h : Matrix.of (ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0).adj ^ 2 = 1 := by
    show (⊤ : SimpleGraph (Fin 2)).adjMatrix ℕ ^ 2 = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, SimpleGraph.adjMatrix_apply]
  rw [pow_mul, h, one_pow]
  rfl

/-- On two vertices joined by `n` edges there are `n ^ (2 * k)` walks of length `2 * k` from a
vertex to itself. -/
theorem pow_edges_base (n k : ℕ) :
    (Matrix.of (fun v w : Fin 2 => if v = w then 0 else n) ^ (2 * k)) 0 0 = n ^ (2 * k) := by
  have h : Matrix.of (fun v w : Fin 2 => if v = w then 0 else n) ^ 2 = (n ^ 2) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [pow_mul, h, smul_pow, one_pow, ← pow_mul]
  simp

/-- On three vertices on a line there is one walk of length `2` and there are two walks of length
`4` from an end to itself. -/
theorem pow_line_base :
    (Matrix.of (fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0) ^ 2)
        0 0 = 1 ∧
      (Matrix.of (fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0) ^ 4)
        0 0 = 2 := by
  constructor
  · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end PointedGraph
