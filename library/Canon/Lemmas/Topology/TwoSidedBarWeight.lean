import Canon.Lemmas.Topology.TwoSidedBarBasic

/-!
# The two-sided bar construction: the weight of a point on a set of vertices

For a set `U` of `H`, the weight of a point `[b; s]` of `MulAction.TwoSidedBar H G F` on `U` is
the sum of the coordinates `s_i` over the vertices of `b` which lie in `U`. It does not depend
on the simplex through the point, and for open `U` the points of weight more than a given bound
form an open set. Hence the map of the vertices `H × F → B(H, G, F)` is an embedding.
-/

universe u

open MulOpposite Finset

namespace MulAction.TwoSidedBar

variable {H G F : Type u} [Group G] [MulAction Gᵐᵒᵖ H] [MulAction G F]

open Classical in
/-- The weight of a point of `B(H, G, F)` on a set `U` of `H`: the sum of its coordinates at
the vertices which lie in `U`. -/
noncomputable def weightIn (U : Set H) : TwoSidedBar H G F → ℝ :=
  Quot.lift (fun p => ∑ i, if vertex p.2.1 i ∈ U then p.2.2 i else 0) <| by
    rintro p q ⟨θ, h₁, h₂⟩
    change (∑ i, if vertex p.2.1 i ∈ U then p.2.2 i else 0) =
      ∑ j, if vertex q.2.1 j ∈ U then q.2.2 j else 0
    rw [h₁, h₂, ← sum_fiberwise univ θ]
    refine sum_congr rfl fun j _ => ?_
    rw [stdSimplex.map_apply]
    have : ∀ i ∈ univ.filter fun i => θ i = j,
        (if vertex (pull θ q.2.1) i ∈ U then p.2.2 i else 0) =
          if vertex q.2.1 j ∈ U then p.2.2 i else 0 := by
      intro i hi
      rw [vertex_pull, (mem_filter.1 hi).2]
    rw [sum_congr rfl this]
    split_ifs <;> simp

/-- The weight on `U` of the class of `(b, s)` is the sum of the coordinates of `s` at the vertices
of `b` which lie in `U`. -/
theorem weightIn_mk (U : Set H) [DecidablePred (· ∈ U)] {n : ℕ} (b : H × (Fin n → G) × F)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    weightIn U (mk b s) = ∑ i, if vertex b i ∈ U then s i else 0 :=
  sum_congr rfl fun i _ => by congr

/-- The weight on `U` of a point of dimension `0` is `1` or `0`, as its vertex lies in `U` or
not. -/
theorem weightIn_mk_zero (U : Set H) [DecidablePred (· ∈ U)] (h : H) (gs : Fin 0 → G) (x : F) :
    weightIn U (mk (h, gs, x) (stdSimplex.vertex 0)) = if h ∈ U then 1 else 0 := by
  rw [weightIn_mk, Fin.sum_univ_one]
  have : vertex (h, gs, x) 0 = h := by
    change op (Fin.partialProd gs 0) • h = h
    rw [Fin.partialProd_zero, op_one, one_smul]
  rw [this]
  simp

/-- The weight on `U` of a translate of a point is the weight of the point on the preimage of
`U` under the translation. -/
theorem weightIn_smul {Γ : Type*} [SMul Γ H] [SMulCommClass Γ Gᵐᵒᵖ H] (γ : Γ) (U : Set H)
    (p : TwoSidedBar H G F) : weightIn U (γ • p) = weightIn ((γ • ·) ⁻¹' U) p := by
  classical
  obtain ⟨n, b, s, rfl⟩ := exists_mk p
  rw [smul_mk, weightIn_mk, weightIn_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [vertex_smul]
  rfl

section Open

variable [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace F] [ContinuousMul G]
  [ContinuousSMul Gᵐᵒᵖ H]

omit [MulAction G F] in
/-- The vertices of a simplex depend continuously on the simplex. -/
theorem continuous_vertex {n : ℕ} (i : Fin (n + 1)) :
    Continuous fun b : H × (Fin n → G) × F => vertex b i :=
  (continuous_op.comp ((continuous_apply i).comp (Fin.continuous_partialProd.comp
    (continuous_fst.comp continuous_snd)))).smul continuous_fst

/-- For an open set `U` of `H`, the points of `B(H, G, F)` whose weight on `U` is more than a
given bound form an open set. -/
theorem isOpen_setOf_lt_weightIn {U : Set H} (hU : IsOpen U) (c : ℝ) :
    IsOpen {p : TwoSidedBar H G F | c < weightIn U p} := by
  classical
  refine isOpen_coinduced.2 (TopologicalSpace.compactlyGenerated_le_self _
    (isOpen_sigma_iff.2 fun n => isOpen_iff_mem_nhds.2 ?_))
  rintro ⟨b₀, s₀⟩ h₀
  change c < weightIn U (mk b₀ s₀) at h₀
  rw [weightIn_mk] at h₀
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin (n + 1)), A = univ.filter fun i => vertex b₀ i ∈ U :=
    ⟨_, rfl⟩
  have h₁ : ∀ i ∈ A, ∀ᶠ q : (H × (Fin n → G) × F) × stdSimplex ℝ (Fin (n + 1)) in
      nhds (b₀, s₀), vertex q.1 i ∈ U := by
    intro i hi
    rw [hA, mem_filter] at hi
    exact ((continuous_vertex i).comp continuous_fst).continuousAt.eventually
      (hU.mem_nhds hi.2)
  have h₂ : ∀ᶠ q : (H × (Fin n → G) × F) × stdSimplex ℝ (Fin (n + 1)) in nhds (b₀, s₀),
      c < ∑ i ∈ A, q.2 i := by
    have hc : Continuous fun q : (H × (Fin n → G) × F) × stdSimplex ℝ (Fin (n + 1)) =>
        ∑ i ∈ A, q.2 i :=
      continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    change c < ∑ i ∈ A, s₀ i
    rwa [hA, sum_filter]
  filter_upwards [(Filter.eventually_all_finset A).2 h₁, h₂] with q hq₁ hq₂
  change c < weightIn U (mk q.1 q.2)
  rw [weightIn_mk]
  refine hq₂.trans_le ?_
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.2 ⟨mem_univ i, hq₁ i hi⟩)
    fun i _ _ => stdSimplex.zero_le q.2 i

end Open

end MulAction.TwoSidedBar
