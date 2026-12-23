/-
The triangular basis of `V(n) ⊗ V(m)` under a bar map.
-/
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Canon.Lemmas.Crystal.Global.Triangular
import Canon.Lemmas.Crystal.Loop.TensorLattice

/-!
# The bar-invariant basis of a tensor product of two integrable modules

Let `V(n)`, `V(m)` be integrable highest weight modules of the generic quantum group, with
families `g`, `g'` of bar-invariant weight vectors that are bases over `ℚ(q)`, span the rational
forms over `A' = ℚ[q, q⁻¹]` and the crystal lattices over the ring `A₀` of functions regular at
`q = 0`.  Let `Ψ` be an additive involution of `V(n) ⊗ V(m)`, semilinear for the bar involution of
`ℚ(q)`, that preserves the lattice `V_A'(n) ⊗ V_A'(m)` and is unitriangular: `Ψ (x ⊗ y)` is
`bar x ⊗ bar y` plus tensors whose first factor has a higher weight, of the same total weight.

* `Tilting.exists_triangularBasis_tensor`: there is a `Ψ`-fixed family `G` indexed by the pairs,
  congruent to `g ⊗ g'` modulo `q (L(n) ⊗ L(m))`, which is a basis of `V(n) ⊗ V(m)`, spans
  `V_A'(n) ⊗ V_A'(m)` over `A'` and `L(n) ⊗ L(m)` over `A₀`, each member of the total weight of
  its pair.

The proof applies `Crystal.exists_triangular` in each total weight to `t = g ⊗ g'` and
`T = (t + Ψ t) / 2`, with the depth of a pair decreasing in the height of its first weight; the
spans are compared through coordinates in the basis `t`.
-/

namespace Tilting

open QuantumGroup
open scoped TensorProduct Pointwise

section Coordinates

variable {F k W J : Type*} [CommSemiring F] [Field k] {_ : Algebra F k} [AddCommGroup W]
  [Module k W]

/-- A vector lies in the span, over a subalgebra `S` of the field, of a part of a basis if and
only if its coordinates lie in `S` and vanish outside that part. -/
theorem mem_span_image_iff_repr (S : Subalgebra F k) (b : Module.Basis J k W) (s : Set J)
    (x : W) : x ∈ Submodule.span S (b '' s) ↔ ∀ j, b.repr x j ∈ S ∧ (j ∉ s → b.repr x j = 0) := by
  classical
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      intro j
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with hij
      · exact ⟨one_mem S, fun hj => absurd (hij ▸ hi) hj⟩
      · exact ⟨zero_mem S, fun _ => rfl⟩
    | zero =>
      intro j
      rw [map_zero, Finsupp.zero_apply]
      exact ⟨zero_mem S, fun _ => rfl⟩
    | add x y _ _ hx hy =>
      intro j
      rw [map_add, Finsupp.add_apply]
      exact ⟨add_mem (hx j).1 (hy j).1, fun hj => by rw [(hx j).2 hj, (hy j).2 hj, add_zero]⟩
    | smul a x _ hx =>
      intro j
      have h1 : a • x = (a : k) • x := rfl
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨mul_mem a.2 (hx j).1, fun hj => by rw [(hx j).2 hj, mul_zero]⟩
  · intro h
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hjs : j ∈ s := by
      by_contra hjs
      exact (Finsupp.mem_support_iff.mp hj) ((h j).2 hjs)
    exact Submodule.smul_mem _ (⟨b.repr x j, (h j).1⟩ : S) (Submodule.subset_span ⟨j, hjs, rfl⟩)

/-- The span over a subalgebra `S` of the tensors `x ⊗ y`, with `x` and `y` in the `S`-spans of
two sets, is the `S`-span of the tensors of the members of the two sets. -/
theorem span_image2_tmul_span (S : Subalgebra F k) {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (s : Set M) (t : Set N) :
    Submodule.span S (Set.image2 (fun x y => x ⊗ₜ[k] y) (Submodule.span S s : Set M)
      (Submodule.span S t : Set N)) =
      Submodule.span S (Set.image2 (fun x y => x ⊗ₜ[k] y) s t) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.image2_subset Submodule.subset_span Submodule.subset_span))
  have key : ∀ x ∈ Submodule.span S s, ∀ y ∈ Submodule.span S t,
      x ⊗ₜ[k] y ∈ Submodule.span S (Set.image2 (fun x y => x ⊗ₜ[k] y) s t) := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add y y' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
      | smul a y _ h =>
        have h1 : x ⊗ₜ[k] (a • y) = a • (x ⊗ₜ[k] y) := by
          change x ⊗ₜ[k] ((a : k) • y) = (a : k) • (x ⊗ₜ[k] y)
          rw [TensorProduct.tmul_smul]
        rw [h1]
        exact Submodule.smul_mem _ a h
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add x x' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'
    | smul a x _ h =>
      have h1 : (a • x) ⊗ₜ[k] y = a • (x ⊗ₜ[k] y) := by
        change ((a : k) • x) ⊗ₜ[k] y = (a : k) • (x ⊗ₜ[k] y)
        rw [TensorProduct.smul_tmul']
      rw [h1]
      exact Submodule.smul_mem _ a h
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact key x hx y hy

end Coordinates

section Depth

variable {R M J : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If every `T j - t j` is a combination of the `t j'` that are strictly deeper than `j`, for a
bounded depth, then `t j` is a combination of the `T j'` at least as deep as `j`. -/
theorem mem_span_image_of_sub_mem (d : J → ℕ) {N : ℕ} (hd : ∀ j, d j ≤ N) (T t : J → M)
    (h : ∀ j, T j - t j ∈ Submodule.span R (t '' {j' | d j < d j'})) (j : J) :
    t j ∈ Submodule.span R (T '' {j' | d j ≤ d j'}) := by
  have key : ∀ (l : ℕ) (j : J), N - d j ≤ l → t j ∈ Submodule.span R (T '' {j' | d j ≤ d j'}) := by
    intro l
    induction l with
    | zero =>
      intro j hj
      have h2 : t j = T j - (T j - t j) := by abel
      rw [h2]
      refine sub_mem
        (Submodule.subset_span (Set.mem_image_of_mem T (show d j ≤ d j from le_rfl))) ?_
      refine Submodule.span_le.mpr ?_ (h j)
      rintro _ ⟨j', hj', rfl⟩
      have h3 : d j < d j' := hj'
      have h4 := hd j'
      omega
    | succ l ih =>
      intro j hj
      have h2 : t j = T j - (T j - t j) := by abel
      rw [h2]
      refine sub_mem
        (Submodule.subset_span (Set.mem_image_of_mem T (show d j ≤ d j from le_rfl))) ?_
      refine Submodule.span_le.mpr ?_ (h j)
      rintro _ ⟨j', hj', rfl⟩
      have h3 : d j < d j' := hj'
      exact Submodule.span_mono
        (Set.image_mono fun j'' (hj'' : d j' ≤ d j'') => le_trans h3.le hj'')
        (ih j' (by omega))
  exact key _ j le_rfl

/-- If every `T j - t j` is a combination of the `t j'` that are strictly deeper than `j`, for a
bounded depth, then it is a combination of the `T j'` that are strictly deeper than `j`. -/
theorem sub_mem_span_image_of_sub_mem (d : J → ℕ) {N : ℕ} (hd : ∀ j, d j ≤ N) (T t : J → M)
    (h : ∀ j, T j - t j ∈ Submodule.span R (t '' {j' | d j < d j'})) (j : J) :
    T j - t j ∈ Submodule.span R (T '' {j' | d j < d j'}) := by
  refine Submodule.span_le.mpr ?_ (h j)
  rintro _ ⟨j', hj', rfl⟩
  have h3 : d j < d j' := hj'
  exact Submodule.span_mono
    (Set.image_mono fun j'' (hj'' : d j' ≤ d j'') => lt_of_lt_of_le h3 hj'')
    (mem_span_image_of_sub_mem d hd T t h j')

/-- Two families with the same bounded depth have the same span when every `G j - t j` is a
combination of the `t j'` that are strictly deeper than `j`. -/
theorem span_range_eq_of_sub_mem (d : J → ℕ) {N : ℕ} (hd : ∀ j, d j ≤ N) (G t : J → M)
    (h : ∀ j, G j - t j ∈ Submodule.span R (t '' {j' | d j < d j'})) :
    Submodule.span R (Set.range G) = Submodule.span R (Set.range t) :=
  Crystal.span_range_eq_of_sub_mem d t G h fun j => by
    rw [← neg_sub]
    exact neg_mem (sub_mem_span_image_of_sub_mem d hd G t h j)

end Depth

section Involution

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- **The triangular basis of a bar involution.**  Let `bar` be an additive involution of `V`,
semilinear for the bar involution of `ℚ(q)`, let `L` be an `A₀`-submodule of `V`, and let `t j`
be vectors of `L`, with a bounded depth, such that every `bar (t j) - t j` is a combination over
`ℚ[q, q⁻¹]` of the `t j'` strictly deeper than `j`.  Then there are bar-invariant vectors `G j`,
congruent to `t j` modulo `q L`, such that every `G j - t j` is a combination over `ℚ[q, q⁻¹]` of
the `t j'` strictly deeper than `j`. -/
theorem exists_triangular_of_involutive (L : Submodule Crystal.regularAtZero V) (bar : V →+ V)
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    (hinv : ∀ v, bar (bar v) = v) {J : Type*} (d : J → ℕ) {N : ℕ} (hd : ∀ j, d j ≤ N)
    (t : J → V) (ht : ∀ j, t j ∈ L)
    (h : ∀ j, bar (t j) - t j ∈
      Submodule.span (laurentSubalgebra ℚ ℚ) (t '' {j' | d j < d j'})) :
    ∃ G : J → V, (∀ j, bar (G j) = G j) ∧ (∀ j, G j - t j ∈ (RatFunc.X : RatFunc ℚ) • L) ∧
      ∀ j, G j - t j ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (t '' {j' | d j < d j'}) := by
  obtain ⟨c, hc⟩ : ∃ c : RatFunc ℚ, c = algebraMap ℚ (RatFunc ℚ) 2⁻¹ := ⟨_, rfl⟩
  have hcA : c ∈ laurentSubalgebra ℚ ℚ := hc ▸ Crystal.algebraMap_rat_mem_laurentSubalgebra _
  have hcb : ratFuncBar c = c := by rw [hc, Crystal.ratFuncBar_algebraMap_rat]
  have hc2 : c + c = 1 := by
    rw [hc, ← map_add, ← map_one (algebraMap ℚ (RatFunc ℚ))]
    norm_num
  have hT : ∀ j, bar (c • (t j + bar (t j))) = c • (t j + bar (t j)) := by
    intro j
    rw [hbar, hcb, map_add, hinv, add_comm]
  have hTt : ∀ j, c • (t j + bar (t j)) - t j ∈
      Submodule.span (laurentSubalgebra ℚ ℚ) (t '' {j' | d j < d j'}) := by
    intro j
    have h1 : c • (t j + bar (t j)) - t j = c • (bar (t j) - t j) := by
      have h2 : c • t j + c • t j = t j := by rw [← add_smul, hc2, one_smul]
      calc c • (t j + bar (t j)) - t j
          = c • (t j + bar (t j)) - (c • t j + c • t j) := by rw [h2]
        _ = c • (bar (t j) - t j) := by
          rw [smul_add, smul_sub]
          abel
    rw [h1]
    exact Submodule.smul_mem _ (⟨c, hcA⟩ : laurentSubalgebra ℚ ℚ) (h j)
  obtain ⟨G, h1, -, h3, -, h5⟩ := Crystal.exists_triangular_correction bar hbar L d hd
    (fun j => c • (t j + bar (t j))) t hT ht fun j => Crystal.mem_span_of_mem_span_laurent
      (sub_mem_span_image_of_sub_mem d hd (fun j => c • (t j + bar (t j))) t hTt j)
  refine ⟨G, h3, h5, fun j => ?_⟩
  have e : G j - t j = G j - c • (t j + bar (t j)) + (c • (t j + bar (t j)) - t j) := by abel
  rw [e]
  refine add_mem (Submodule.span_le.mpr ?_ (h1 j)) (hTt j)
  rintro _ ⟨j', hj', rfl⟩
  have h4 : d j < d j' := hj'
  have e' : c • (t j' + bar (t j')) = t j' + (c • (t j' + bar (t j')) - t j') := by abel
  change c • (t j' + bar (t j')) ∈ _
  rw [e']
  exact add_mem (Submodule.subset_span (Set.mem_image_of_mem t h4)) (Submodule.span_mono
    (Set.image_mono fun j'' (hj'' : d j' < d j'') => lt_trans h4 hj'') (hTt j'))

end Involution

section Weights

variable {k V ι β : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If a finite family of vectors spans `V`, each member in one of a family of independent
subspaces, then each of these subspaces is contained in the span of the members that lie
in it. -/
theorem mem_span_image_of_mem_of_iSupIndep [Finite β] {U : ι → Submodule k V} (hU : iSupIndep U)
    {g : β → V} (hg : Submodule.span k (Set.range g) = ⊤) {wt : β → ι}
    (hwt : ∀ b, g b ∈ U (wt b)) {η : ι} {x : V} (hx : x ∈ U η) :
    x ∈ Submodule.span k (g '' {b | wt b = η}) := by
  classical
  cases nonempty_fintype β
  have hx' : x ∈ Submodule.span k (Set.range g) := by
    rw [hg]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx'
  have hsplit : ∑ b, c b • g b = ∑ b with wt b = η, c b • g b + ∑ b with ¬ wt b = η, c b • g b :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : ∑ b with wt b = η, c b • g b ∈ Submodule.span k (g '' {b | wt b = η}) :=
    Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_image_of_mem g (Finset.mem_filter.mp hb).2))
  have h1' : ∑ b with wt b = η, c b • g b ∈ U η :=
    Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ((Finset.mem_filter.mp hb).2 ▸ hwt b)
  have h2 : ∑ b with ¬ wt b = η, c b • g b ∈ ⨆ (ν) (_ : ν ≠ η), U ν :=
    Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (wt b)
      (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hb).2 (hwt b)))
  have h3 : ∑ b with ¬ wt b = η, c b • g b ∈ U η := by
    have h4 := sub_mem hx h1'
    rwa [hsplit, add_sub_cancel_left] at h4
  rw [hsplit, Submodule.disjoint_def.mp (hU η) _ h3 h2, add_zero]
  exact h1

end Weights

section Tensor

open IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I} {n m : I → ℕ}

/-- **The triangular basis of `V(n) ⊗ V(m)`.**  Let `Ψ` be an additive involution of
`V(n) ⊗ V(m)`, semilinear for the bar involution of `ℚ(q)`, that preserves the lattice
`V_A'(n) ⊗ V_A'(m)` over `A' = ℚ[q, q⁻¹]` and sends `x ⊗ y`, for `x` of weight `n - ξ'` and `y` of
weight `m - ξ''`, to `bar x ⊗ bar y` plus tensors of weights `(n - ξ' + ν, m - ξ'' - ν)` with
`ν ≠ 0`.  Let `g` and `g'` be finite families of bar-invariant weight vectors of `V(n)` and `V(m)`
that are bases over `ℚ(q)`, span the rational forms over `A'` and the crystal lattices over the
ring `A₀` of functions regular at `0`.  Then there is a family `G` indexed by the pairs, fixed by
`Ψ`, congruent to `g ⊗ g'` modulo `q (L(n) ⊗ L(m))`, that is a basis of `V(n) ⊗ V(m)`, spans
`V_A'(n) ⊗ V_A'(m)` over `A'` and `L(n) ⊗ L(m)` over `A₀`, each member of the total weight of
its pair. -/
theorem exists_triangularBasis_tensor
    (Ψ : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m →+
      IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m)
    (hsmul : ∀ (a : RatFunc ℚ)
      (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m),
      Ψ (a • z) = ratFuncBar a • Ψ z)
    (hinv : ∀ z, Ψ (Ψ z) = z)
    (hlat : ∀ z ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        (Set.image2 (fun x y => x ⊗ₜ[RatFunc ℚ] y)
          (rationalForm C n : Set (IntegrableModule.RootForm C n))
          (rationalForm C m : Set (IntegrableModule.RootForm C m))),
      Ψ z ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        (Set.image2 (fun x y => x ⊗ₜ[RatFunc ℚ] y)
          (rationalForm C n : Set (IntegrableModule.RootForm C n))
          (rationalForm C m : Set (IntegrableModule.RootForm C m))))
    (htri : ∀ (ξ' ξ'' : I →₀ ℕ) (x : IntegrableModule.RootForm C n)
      (y : IntegrableModule.RootForm C m), x ∈ weightSpace C n ξ' → y ∈ weightSpace C m ξ'' →
      Ψ (x ⊗ₜ[RatFunc ℚ] y) -
          IntegrableModule.RootForm.bar C n x ⊗ₜ[RatFunc ℚ] IntegrableModule.RootForm.bar C m y ∈
        ⨆ ν : {ν : I →₀ ℕ // ν ≠ 0 ∧ ν ≤ ξ'}, tensorWeightSpace C n m (ξ' - ν.1) (ξ'' + ν.1))
    {β β' : Type*} [Finite β] [Finite β'] {g : β → IntegrableModule.RootForm C n}
    {g' : β' → IntegrableModule.RootForm C m}
    (hli : LinearIndependent (RatFunc ℚ) g) (hsp : Submodule.span (RatFunc ℚ) (Set.range g) = ⊤)
    (hrat : Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range g) = rationalForm C n)
    (hcl : Submodule.span Crystal.regularAtZero (Set.range g) = crystalLattice C n)
    (hwt : ∀ b, ∃ ν, g b ∈ weightSpace C n ν)
    (hbar : ∀ b, IntegrableModule.RootForm.bar C n (g b) = g b)
    (hli' : LinearIndependent (RatFunc ℚ) g')
    (hsp' : Submodule.span (RatFunc ℚ) (Set.range g') = ⊤)
    (hrat' : Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range g') = rationalForm C m)
    (hcl' : Submodule.span Crystal.regularAtZero (Set.range g') = crystalLattice C m)
    (hwt' : ∀ b, ∃ ν, g' b ∈ weightSpace C m ν)
    (hbar' : ∀ b, IntegrableModule.RootForm.bar C m (g' b) = g' b) :
    ∃ G : β × β' → IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m,
      (∀ p, Ψ (G p) = G p) ∧
      (∀ p, G p - g p.1 ⊗ₜ[RatFunc ℚ] g' p.2 ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) ∧
      Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G) =
        Submodule.span (laurentSubalgebra ℚ ℚ)
          (Set.image2 (fun x y => x ⊗ₜ[RatFunc ℚ] y)
            (rationalForm C n : Set (IntegrableModule.RootForm C n))
            (rationalForm C m : Set (IntegrableModule.RootForm C m))) ∧
      LinearIndependent (RatFunc ℚ) G ∧ Submodule.span (RatFunc ℚ) (Set.range G) = ⊤ ∧
      Submodule.span Crystal.regularAtZero (Set.range G) = tensorLattice C n m ∧
      ∀ p ξ' ξ'', g p.1 ∈ weightSpace C n ξ' → g' p.2 ∈ weightSpace C m ξ'' →
        G p ∈ tensorTotalWeightSpace C n m (ξ' + ξ'') := by
  classical
  cases nonempty_fintype β
  cases nonempty_fintype β'
  choose wt hwt using hwt
  choose wt' hwt' using hwt'
  -- the basis `t = g ⊗ g'`
  obtain ⟨t, ht⟩ : ∃ t : Module.Basis (β × β') (RatFunc ℚ)
      (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m),
      ∀ p, t p = g p.1 ⊗ₜ[RatFunc ℚ] g' p.2 := by
    refine ⟨(Module.Basis.mk hli hsp.ge).tensorProduct (Module.Basis.mk hli' hsp'.ge), ?_⟩
    rintro ⟨b, b'⟩
    rw [Module.Basis.tensorProduct_apply, Module.Basis.mk_apply, Module.Basis.mk_apply]
  have hrange : Set.range t =
      Set.image2 (fun x y => x ⊗ₜ[RatFunc ℚ] y) (Set.range g) (Set.range g') := by
    rw [Set.image2_range]
    exact congrArg Set.range (funext ht)
  -- the two lattices are spanned by `t`
  have hA : Submodule.span (laurentSubalgebra ℚ ℚ)
      (Set.image2 (fun x y => x ⊗ₜ[RatFunc ℚ] y)
        (rationalForm C n : Set (IntegrableModule.RootForm C n))
        (rationalForm C m : Set (IntegrableModule.RootForm C m))) =
      Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range t) := by
    rw [← hrat, ← hrat', span_image2_tmul_span, hrange]
  have hL : tensorLattice C n m = Submodule.span Crystal.regularAtZero (Set.range t) := by
    rw [tensorLattice, ← hcl, ← hcl', span_image2_tmul_span, hrange]
  -- the depth of a pair decreases in the height of its first weight
  obtain ⟨N, hN⟩ := Finite.exists_le fun b : β => Finsupp.degree (wt b)
  obtain ⟨d, hd⟩ : ∃ d : β × β' → ℕ, ∀ p, d p = N - Finsupp.degree (wt p.1) := ⟨_, fun _ => rfl⟩
  have hdN : ∀ p, d p ≤ N := fun p => by
    rw [hd]
    exact Nat.sub_le _ _
  have hdlt : ∀ p p' : β × β',
      d p < d p' ↔ Finsupp.degree (wt p'.1) < Finsupp.degree (wt p.1) := by
    intro p p'
    have h1 := hN p.1
    have h2 := hN p'.1
    rw [hd, hd]
    omega
  -- weight spaces in coordinates
  have hF1 : ∀ η η' : I →₀ ℕ, tensorWeightSpace C n m η η' ≤
      Submodule.span (RatFunc ℚ) (t '' {p | wt p.1 = η ∧ wt' p.2 = η'}) := by
    intro η η'
    refine tensorWeightSpace_le fun x hx y hy => ?_
    have h1 := mem_span_image_of_mem_of_iSupIndep (IntegrableModule.iSupIndep_weightSpace C n)
      hsp hwt hx
    have h2 := mem_span_image_of_mem_of_iSupIndep (IntegrableModule.iSupIndep_weightSpace C m)
      hsp' hwt' hy
    have h3 := Submodule.apply_mem_map₂ (TensorProduct.mk (RatFunc ℚ)
      (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)) h1 h2
    rw [Submodule.map₂_span_span] at h3
    refine Submodule.span_le.mpr ?_ h3
    rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(b, b'), ⟨hb, hb'⟩, ht (b, b')⟩
  -- `Ψ` is unitriangular on `t`, within each total weight
  have hF3 : ∀ p : β × β', Ψ (t p) - t p ∈ Submodule.span (RatFunc ℚ)
      (t '' {p' | wt p'.1 + wt' p'.2 = wt p.1 + wt' p.2 ∧ d p < d p'}) := by
    intro p
    have h1 := htri (wt p.1) (wt' p.2) (g p.1) (g' p.2) (hwt p.1) (hwt' p.2)
    rw [hbar, hbar', ← ht] at h1
    refine (iSup_le ?_ : (⨆ ν : {ν : I →₀ ℕ // ν ≠ 0 ∧ ν ≤ wt p.1},
      tensorWeightSpace C n m (wt p.1 - ν.1) (wt' p.2 + ν.1)) ≤ _) h1
    rintro ⟨ν, hν0, hνle⟩
    refine (hF1 (wt p.1 - ν) (wt' p.2 + ν)).trans (Submodule.span_mono (Set.image_mono ?_))
    rintro p' ⟨h2, h3⟩
    have h4 : wt p.1 - ν + ν = wt p.1 := tsub_add_cancel_of_le hνle
    refine ⟨?_, (hdlt p p').mpr ?_⟩
    · rw [h2, h3, ← add_assoc, add_right_comm, h4]
    · rw [h2]
      have h5 : Finsupp.degree (wt p.1) = Finsupp.degree (wt p.1 - ν) + Finsupp.degree ν := by
        rw [← map_add, h4]
      have h6 : Finsupp.degree ν ≠ 0 := fun h => hν0 ((Finsupp.degree_eq_zero_iff ν).mp h)
      omega
  have hK1 : ∀ p : β × β', Ψ (t p) - t p ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
      (t '' {p' | wt p'.1 + wt' p'.2 = wt p.1 + wt' p.2 ∧ d p < d p'}) := by
    intro p
    have h1 : t p ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range t) :=
      Submodule.subset_span ⟨p, rfl⟩
    have h2 : Ψ (t p) - t p ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (t '' Set.univ) := by
      rw [Set.image_univ]
      refine sub_mem ?_ h1
      rw [← hA] at h1 ⊢
      exact hlat _ h1
    rw [mem_span_image_iff_repr] at h2 ⊢
    intro p'
    refine ⟨(h2 p').1, fun hp' => ?_⟩
    by_contra h3
    exact hp' (t.mem_span_image.mp (hF3 p) (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr h3)))
  -- the triangular family in each total weight
  have hG : ∀ ξ : I →₀ ℕ, ∃ G : {p : β × β' // wt p.1 + wt' p.2 = ξ} →
      IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m,
      (∀ j, Ψ (G j) = G j) ∧
      (∀ j, G j - t j.1 ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) ∧
      ∀ j, G j - t j.1 ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        ((fun j' : {p : β × β' // wt p.1 + wt' p.2 = ξ} => t j'.1) '' {j' | d j.1 < d j'.1}) := by
    intro ξ
    refine exists_triangular_of_involutive (tensorLattice C n m) Ψ hsmul hinv
      (fun j : {p : β × β' // wt p.1 + wt' p.2 = ξ} => d j.1) (fun j => hdN j.1)
      (fun j => t j.1) (fun j => ?_) (fun j => ?_)
    · rw [ht]
      exact tmul_mem_tensorLattice (hcl ▸ Submodule.subset_span ⟨_, rfl⟩)
        (hcl' ▸ Submodule.subset_span ⟨_, rfl⟩)
    · refine Submodule.span_mono ?_ (hK1 j.1)
      rintro _ ⟨p', ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨p', h1.trans j.2⟩, h2, rfl⟩
  choose Gξ hG1 hG2 hG3 using hG
  obtain ⟨G, hGdef⟩ : ∃ G : β × β' →
      IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m,
      ∀ p, G p = Gξ (wt p.1 + wt' p.2) ⟨p, rfl⟩ := ⟨_, fun _ => rfl⟩
  have hGX : ∀ p, G p - t p ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m := fun p => by
    rw [hGdef]
    exact hG2 _ ⟨p, rfl⟩
  have hGt : ∀ p, G p - t p ∈
      Submodule.span (laurentSubalgebra ℚ ℚ) (t '' {p' | d p < d p'}) := by
    intro p
    rw [hGdef]
    refine Submodule.span_mono ?_ (hG3 _ ⟨p, rfl⟩)
    rintro _ ⟨j', hj', rfl⟩
    exact ⟨j'.1, hj', rfl⟩
  have hGt0 : ∀ p, G p - t p ∈
      Submodule.span Crystal.regularAtZero (t '' {p' | d p < d p'}) := by
    intro p
    have h1 : G p - t p ∈ Submodule.span Crystal.regularAtZero (t '' Set.univ) := by
      rw [Set.image_univ, ← hL]
      exact Crystal.X_smul_le _ (hGX p)
    have h2 := hGt p
    rw [mem_span_image_iff_repr] at h1 h2 ⊢
    exact fun p' => ⟨(h1 p').1, (h2 p').2⟩
  have htop : Submodule.span (RatFunc ℚ) (Set.range G) = ⊤ := by
    rw [span_range_eq_of_sub_mem d hdN G t fun p => Crystal.mem_span_of_mem_span_laurent (hGt p)]
    exact t.span_eq
  refine ⟨G, fun p => ?_, fun p => ?_, ?_, ?_, htop, ?_, ?_⟩
  · rw [hGdef]
    exact hG1 _ ⟨p, rfl⟩
  · rw [← ht]
    exact hGX p
  · rw [hA]
    exact span_range_eq_of_sub_mem d hdN G t hGt
  · exact linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
      (Module.finrank_eq_card_basis t).symm
  · rw [hL]
    exact span_range_eq_of_sub_mem d hdN G t hGt0
  · intro p ξ' ξ'' h1 h2
    rw [IntegrableModule.eq_of_mem_weightSpace C n (hli.ne_zero p.1) h1 (hwt p.1),
      IntegrableModule.eq_of_mem_weightSpace C m (hli'.ne_zero p.2) h2 (hwt' p.2)]
    have h3 : t p ∈ tensorTotalWeightSpace C n m (wt p.1 + wt' p.2) := by
      rw [ht]
      exact tensorWeightSpace_le_tensorTotalWeightSpace rfl
        (tmul_mem_tensorWeightSpace (hwt p.1) (hwt' p.2))
    have h4 : G p - t p ∈ tensorTotalWeightSpace C n m (wt p.1 + wt' p.2) := by
      rw [hGdef]
      refine Submodule.span_le.mpr ?_ (Crystal.mem_span_of_mem_span_laurent (hG3 _ ⟨p, rfl⟩))
      rintro _ ⟨j', -, rfl⟩
      change t j'.1 ∈ tensorTotalWeightSpace C n m (wt p.1 + wt' p.2)
      rw [ht]
      exact tensorWeightSpace_le_tensorTotalWeightSpace j'.2
        (tmul_mem_tensorWeightSpace (hwt _) (hwt' _))
    have e : G p = t p + (G p - t p) := by abel
    rw [e]
    exact add_mem h3 h4

end Tensor

end Tilting
