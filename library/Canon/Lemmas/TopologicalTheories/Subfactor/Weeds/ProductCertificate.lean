import Canon.Lemmas.TopologicalTheories.Subfactor.NumberTheory.RepeatedSum
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.VertexProduct
import Canon.Lemmas.SmallIndexSubfactors.NormBound
import Canon.Lemmas.Subfactor.Gap.Graded

/-!
# Certificates against the product by an even vertex on a finite graph

On a finite graph with adjacency matrix `A` the products `N` by an even vertex `v` are natural
numbers that commute with `A` and whose row at the base is the indicator of `v`. An integral
combination of these equations with right side `c` and all coefficients non-negative while
`c < 0`, or all even while `c` is odd, shows that there is no such `v`.

## Main definitions

* `FarTopology.Subf.productForm`: the coefficients of a combination.
* `FarTopology.Subf.productKill`: the check of a certificate.

## Main results

* `FarTopology.Subf.false_of_productKill`: no standard lattice has a graph with a certificate.
-/

open Finset SmallIndexSubfactors

namespace FarTopology.Subf

/-- The coefficient at `(i, j)` of the combination with the multipliers `μ` of the commutation
with `A` and `ν` of the row at `b`. -/
def productForm (A : List (List ℕ)) (b : ℕ) (μ : List (List ℤ)) (ν : List ℤ) (i j : ℕ) : ℤ :=
  -- the rows of `A` are run through once, as the kernel evaluates indexing slowly
  ((((A.getD i []).take A.length).zipWith List.replicate μ).flatten.map fun r => r.getD j 0).sum -
    (((A.getD j []).take A.length).zipWith List.replicate (μ.getD i [])).flatten.sum +
    if i = b then ν.getD j 0 else 0

/-- The check of a certificate for the vertex at position `v` and the base at position `b`. -/
def productKill (A : List (List ℕ)) (b v : ℕ) (μ : List (List ℤ)) (ν : List ℤ) : Bool :=
  decide (v < A.length) &&
    (decide (ν.getD v 0 < 0) && ((List.range A.length).all fun i => (List.range A.length).all
        fun j => decide (0 ≤ productForm A b μ ν i j)) ||
      ν.getD v 0 % 2 != 0 && (List.range A.length).all fun i => (List.range A.length).all
        fun j => productForm A b μ ν i j % 2 == 0)

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The adjacency of the graph of a lattice vanishes away from neighbouring depths. -/
theorem nearAdj_eq_adj (x y : L.PrincipalVertex) : nearAdj L.wgraph x y = L.wgraph.adj x y := by
  unfold nearAdj
  split_ifs with h
  · rfl
  · rw [not_or] at h
    exact (L.adj_eq_zero_of_fst h.1 h.2).symm

/-- The vertices joined to a vertex lie on the level above it. -/
theorem mem_levelVertices_of_nearAdj {x y : L.PrincipalVertex} (h : nearAdj L.wgraph x y ≠ 0) :
    y ∈ L.levelVertices (x.1 + 1) := by
  unfold nearAdj at h
  split_ifs at h with hxy
  · refine L.mem_levelVertices.2 ?_
    rcases hxy with hxy | hxy
    · exact ⟨0, by change y.1 = x.1 + 1 at hxy; omega⟩
    · exact ⟨1, by change x.1 = y.1 + 1 at hxy; omega⟩
  · exact absurd rfl h

/-- The product by an even vertex commutes with the adjacency, summed over all vertices. -/
theorem sum_nearAdj_mul_productCount (hst : L.IsStandard) [Fintype L.PrincipalVertex]
    {v : L.PrincipalVertex} (hv : Even v.1) (x w : L.PrincipalVertex) :
    ∑ z, nearAdj L.wgraph x z * productCount L v z w =
      ∑ z, productCount L v x z * nearAdj L.wgraph z w := by
  classical
  have hl : ∀ z ∉ L.levelVertices (x.1 + 1), nearAdj L.wgraph x z = 0 := fun z hz => by
    by_contra h
    exact hz (mem_levelVertices_of_nearAdj h)
  by_cases hw : w ∈ L.levelVertices (v.1 + x.1 + 1)
  · rw [← sum_subset (subset_univ (L.levelVertices (x.1 + 1)))
      (fun z _ hz => by rw [hl z hz, zero_mul]),
      ← sum_subset (subset_univ (L.levelVertices (v.1 + x.1)))
        (fun z _ hz => by rw [productCount_eq_zero hz, zero_mul])]
    simp only [nearAdj_eq_adj]
    exact sum_adj_mul_productCount hst hv hw
  · obtain ⟨h1, h2⟩ : (∀ z, nearAdj L.wgraph x z * productCount L v z w = 0) ∧
        ∀ z, productCount L v x z * nearAdj L.wgraph z w = 0 := by
      constructor
      · intro z
        by_contra h
        obtain ⟨hz, hzw⟩ := mul_ne_zero_iff.1 h
        obtain ⟨s, hs⟩ := L.mem_levelVertices.1 (mem_levelVertices_of_nearAdj hz)
        obtain ⟨t, ht⟩ := L.mem_levelVertices.1
          (show w ∈ L.levelVertices (v.1 + z.1) by
            by_contra hc
            exact hzw (productCount_eq_zero hc))
        exact hw (L.mem_levelVertices.2 ⟨s + t, by omega⟩)
      · intro z
        by_contra h
        obtain ⟨hz, hzw⟩ := mul_ne_zero_iff.1 h
        obtain ⟨s, hs⟩ := L.mem_levelVertices.1 (mem_levelVertices_of_nearAdj hzw)
        obtain ⟨t, ht⟩ := L.mem_levelVertices.1
          (show z ∈ L.levelVertices (v.1 + x.1) by
            by_contra hc
            exact hz (productCount_eq_zero hc))
        exact hw (L.mem_levelVertices.2 ⟨s + t, by omega⟩)
    rw [sum_eq_zero fun z _ => h1 z, sum_eq_zero fun z _ => h2 z]

/-- **A certified graph does not occur.** -/
theorem false_of_productKill (hst : L.IsStandard) {A : List (List ℕ)}
    (φ : Fin A.length ≃ L.PrincipalVertex)
    (hA : ∀ i j : Fin A.length, nearAdj L.wgraph (φ i) (φ j) = (A.getD i []).getD j 0)
    {b v : ℕ} (hb : (φ.symm L.wgraph.base : ℕ) = b)
    (hv : ∀ i : Fin A.length, (i : ℕ) = v → Even (φ i).1) {μ : List (List ℤ)} {ν : List ℤ}
    (hkill : productKill A b v μ ν = true) : False := by
  classical
  let _ : Fintype L.PrincipalVertex := Fintype.ofEquiv _ φ
  simp only [productKill, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, beq_iff_eq, ne_eq] at hkill
  obtain ⟨hlt, hcases⟩ := hkill
  set v' : Fin A.length := ⟨v, hlt⟩
  have hev : Even (φ v').1 := hv v' rfl
  let N : Fin A.length → Fin A.length → ℤ := fun x w => productCount L (φ v') (φ x) (φ w)
  let a : Fin A.length → Fin A.length → ℤ := fun x w => ((A.getD x []).getD w 0 : ℕ)
  let M : Fin A.length → Fin A.length → ℤ := fun x w => (μ.getD x []).getD w 0
  have hsymm : ∀ x w, a x w = a w x := fun x w => by
    simp only [a, ← hA, nearAdj_comm (L.isGraded_wgraph hst)]
  have hcomm : ∀ x w, ∑ z, a x z * N z w = ∑ z, N x z * a z w := fun x w => by
    have h := sum_nearAdj_mul_productCount hst hev (φ x) (φ w)
    rw [← φ.sum_comp, ← φ.sum_comp] at h
    simp only [hA] at h
    simpa [N, a] using congrArg (fun n : ℕ => (n : ℤ)) h
  set b' := φ.symm L.wgraph.base with hb'
  have hbase : ∀ w, N b' w = if w = v' then 1 else 0 := fun w => by
    simp only [N, hb', φ.apply_symm_apply, productCount_base hev, φ.injective.eq_iff]
    split_ifs <;> rfl
  have hform : ∀ i j : Fin A.length, productForm A b μ ν i j =
      (∑ x, a i x * M x j) - (∑ w, M i w * a j w) + if i = b' then
        ν.getD j 0 else 0 := fun i j => by
    have hrep := fun (r : List ℕ) (y : List ℤ) =>
      sum_map_flatten_zipWith_replicate (f := id) (z := 0) rfl A.length r y
    simp only [List.map_id, id] at hrep
    simp only [productForm, a, M, ← hb, Fin.ext_iff, hb', hrep,
      sum_map_flatten_zipWith_replicate (f := fun r : List ℤ => r.getD j 0) (z := []) rfl,
      ← Fin.sum_univ_eq_sum_range, mul_comm]
  have key : ∑ i : Fin A.length, ∑ j : Fin A.length, productForm A b μ ν i j * N i j =
      ν.getD v 0 := by
    have h1 : ∑ i, ∑ j, (∑ x, a i x * M x j) * N i j = ∑ i, ∑ j, (∑ w, M i w * a j w) * N i j := by
      calc _ = ∑ x, ∑ j, M x j * ∑ i, a x i * N i j := by
            simp only [sum_mul, mul_sum]
            rw [sum_comm_cycle]
            refine sum_congr rfl fun x _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hsymm x i]; ring
        _ = ∑ x, ∑ j, M x j * ∑ z, N x z * a z j := by simp only [hcomm]
        _ = _ := by
            simp only [sum_mul, mul_sum]
            refine sum_congr rfl fun x _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ring
    simp only [hform, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, h1, sub_self, zero_add,
      ite_mul, zero_mul]
    rw [sum_comm]
    simp [hbase]
    rfl
  rcases hcases with ⟨hneg, hpos⟩ | ⟨hodd, heven⟩
  · exact absurd (key ▸ sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hpos i i.isLt j j.isLt) (Int.natCast_nonneg _)) (not_le.2 hneg)
  · refine hodd (Int.emod_eq_zero_of_dvd (key ▸ dvd_sum fun i _ => dvd_sum fun j _ =>
      Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero (heven i i.isLt j j.isLt)) _))

end FarTopology.Subf
