/-
The chains in the proofs about stellar moves as oriented chains.
-/
import Canon.Bridge.Proofs.Stellar.ChainsStar
import Canon.Bridge.Proofs.Stellar.TopChain
import Canon.Published3.SimplicialComplex.OrientedChain

/-!
# Subdivided chains and fundamental cycles in the proofs about stellar moves

The proofs about stellar moves work with alternating functions on tuples of vertices.  Their
subdivision of a chain at an edge is the official subdivision map, and the cycle that they build
from an orientation of a triangulation is the official fundamental cycle.

## Main results

* `Published3.Links.StarChain.starChain_eq_stellarChain`: the subdivided chains agree.
* `Published3.Links.StarChain.eq_topChain_iff`: the cycle of an orientation is the only fundamental
  cycle for this orientation.
-/

open Function Equiv Canon.Stellar

namespace Published3.Links.StarChain

section Star

variable {U : Type*} [DecidableEq U] {m : ℕ} {u v : U}

/-- Subdividing a chain at an edge is additive. -/
theorem starChain_add (w : U) (c d : (Fin (m + 1) → U) →₀ ℤ) :
    starChain u v w (c + d) = starChain u v w c + starChain u v w d := by
  simp only [starChain, Finsupp.filter_add, push_add]
  abel

/-- **Subdivided chains.**  On a chain of simplices, which are listed without repetitions, the
subdivision at the edge `uv` with the new vertex `w` is the official subdivision map. -/
theorem starChain_eq_stellarChain (huv : u ≠ v) (w : U) {c : (Fin (m + 1) → U) →₀ ℤ}
    (hc : ∀ s ∈ c.support, Injective s) :
    starChain u v w c = stellarChain {u, v} w m c := by
  conv_lhs => rw [← Finsupp.sum_single c]
  refine (map_finsuppSum (AddMonoidHom.mk' _ (starChain_add (u := u) (v := v) w)) c _).trans ?_
  rw [stellarChain, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun s hs => ?_
  change starChain u v w (Finsupp.single s (c s)) = _
  let p : (Fin (m + 1) → U) → Prop := fun t => {u, v} ⊆ Finset.univ.image t
  by_cases h : {u, v} ⊆ Finset.univ.image s
  · have h₁ : (Finsupp.single s (c s)).filter (fun t => ¬ p t) = 0 :=
      Finsupp.filter_single_of_neg _ (not_not.2 h)
    have h₂ : (Finsupp.single s (c s)).filter p = Finsupp.single s (c s) :=
      Finsupp.filter_single_of_pos _ h
    have h' := h
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image,
      Finset.mem_univ, true_and] at h'
    obtain ⟨⟨i, rfl⟩, j, rfl⟩ := h'
    have hs' := hc s hs
    have hupd : ∀ k, update id (s k) w ∘ s = update s k w := fun k => by
      ext l
      rcases eq_or_ne l k with rfl | hl
      · simp
      · simp [hl, hs'.ne hl]
    have hfil : (Finset.univ.filter fun k => s k ∈ ({s i, s j} : Finset U)) = {i, j} := by
      ext k
      simp [hs'.eq_iff]
    rw [starChain, h₁, h₂, push, push, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hupd,
      hupd, if_pos h, hfil, Finset.sum_pair fun e => huv (congrArg s e), smul_add, zero_add,
      Finsupp.smul_single_one, Finsupp.smul_single_one]
  · have h₁ : (Finsupp.single s (c s)).filter (fun t => ¬ p t) = Finsupp.single s (c s) :=
      Finsupp.filter_single_of_pos _ h
    have h₂ : (Finsupp.single s (c s)).filter p = 0 := Finsupp.filter_single_of_neg _ h
    rw [starChain, h₁, h₂, push_zero, push_zero, if_neg h, add_zero, add_zero,
      Finsupp.smul_single_one]

end Star

section Triangulation

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}

/-- The cycle of an orientation lives on the orderings of the top simplices. -/
theorem exists_of_topChain_ne_zero {o : T.Orientation n} {s : Fin (n + 1) → Fin T.numVertices}
    (hs : topChain o s ≠ 0) : ∃ (t : T.Simplex n) (π : Perm (Fin (n + 1))), t.vertex ∘ π = s := by
  simp only [topChain, Finsupp.finsetSum_apply] at hs
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact ⟨t, π, by_contra fun e => hπ (Finsupp.single_eq_of_ne (Ne.symm e))⟩

/-- The orderings of the top simplices that an orientation makes positive: the permutation that
brings the vertices into their order has the sign of the simplex. -/
def positive (o : T.Orientation n) : Set (Fin (n + 1) → Fin T.numVertices) :=
  {s | ∃ (t : T.Simplex n) (π : Perm (Fin (n + 1))), t.vertex ∘ π = s ∧ Perm.sign π = o.sign t}

/-- The cycle of an orientation is a fundamental cycle. -/
theorem isFundamentalCycle_topChain (o : T.Orientation n) :
    IsFundamentalCycle T.complex.toPreAbstractSimplicialComplex (positive o) (topChain o) := by
  refine ⟨⟨⟨fun s hs => ?_, fun s π => ?_⟩, ?_⟩, fun s hs => ?_⟩
  · obtain ⟨t, π, rfl⟩ := exists_of_topChain_ne_zero hs
    exact ⟨t.vertex.injective.comp π.injective, (image_vertex_comp t π).symm ▸ t.2.1⟩
  · by_cases h : ∃ (t : T.Simplex n) (ρ : Perm (Fin (n + 1))), t.vertex ∘ ρ = s
    · obtain ⟨t, ρ, rfl⟩ := h
      rw [comp_assoc, ← Perm.coe_mul, topChain_vertex_comp, topChain_vertex_comp, map_mul,
        Units.val_mul]
      ring
    · have h0 : topChain o s = 0 := by_contra fun e => h (exists_of_topChain_ne_zero e)
      have h1 : topChain o (s ∘ π) = 0 := by
        by_contra e
        obtain ⟨t, ρ, hρ⟩ := exists_of_topChain_ne_zero e
        refine h ⟨t, ρ * π⁻¹, ?_⟩
        rw [Perm.coe_mul, ← comp_assoc, hρ, comp_assoc, ← Perm.coe_mul, mul_inv_cancel,
          Perm.coe_one, comp_id]
      rw [h0, h1, mul_zero]
  · by_cases hn : n = 0
    · rw [orientedBoundary, if_pos hn, LinearMap.zero_apply]
    · rw [orientedBoundary, if_neg hn]
      exact (isCycle_topChain hn o).mapDomain_tail
  · obtain ⟨t, π, rfl⟩ := exists_vertex_comp_eq hs.1 hs.2
    have hP : t.vertex ∘ π ∈ positive o ↔ Perm.sign π = o.sign t := by
      refine ⟨?_, fun h => ⟨t, π, rfl, h⟩⟩
      rintro ⟨t', π', h, h'⟩
      obtain ⟨rfl, rfl⟩ := vertex_comp_inj h
      exact h'
    rw [topChain_vertex_comp]
    simp only [hP]
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;>
      rcases Int.units_eq_one_or (o.sign t) with h' | h' <;> simp [h, h']

/-- **Fundamental cycles.**  The cycle of an orientation of a triangulation is the fundamental cycle
for this orientation, and it is the only one. -/
theorem eq_topChain_iff (o : T.Orientation n) (c : (Fin (n + 1) → Fin T.numVertices) →₀ ℤ) :
    c = topChain o ↔
      IsFundamentalCycle T.complex.toPreAbstractSimplicialComplex (positive o) c := by
  refine ⟨fun h => h ▸ isFundamentalCycle_topChain o, fun h => Finsupp.ext fun s => ?_⟩
  have h' := isFundamentalCycle_topChain o
  by_cases hs : IsSimplexOrdering T.complex.toPreAbstractSimplicialComplex s
  · rw [h.2 s hs, h'.2 s hs]
  · rw [by_contra fun e => hs (h.1.1.1 s e), by_contra fun e => hs (h'.1.1.1 s e)]

end Triangulation

end Published3.Links.StarChain
