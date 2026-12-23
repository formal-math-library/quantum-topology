import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EdgeWedge

/-!
# Edges off the set of a cochain

Numbers on the halves of dual edges that are the values of a cochain without coboundary off a set
have a potential round an edge whose open star misses the set, so the weighted triangles have
coefficient zero at such an edge.

## Main results

* `Canon.edgeCoefficient_eq_zero_of_notMem`
-/

noncomputable section

open Finset

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A cochain without coboundary in a set is additive on the segments of a simplex whose triangle
lies in the set. -/
theorem evalChain_simplexSegment_add {g : SingularSimplex X 1 → ℤ} {U : Set X}
    (hg : ∀ w ∈ chainsWithin U 2, evalChain g (singularBoundary X 1 w) = 0) {n : ℕ}
    (σ : SingularSimplex X n) (p q r : ClosedSimplex n)
    (hU : ∀ s, σ (affineSimplex ![p, q, r] s) ∈ U) :
    g (simplexSegment σ p r) = g (simplexSegment σ p q) + g (simplexSegment σ q r) := by
  have hmem : affinePiece σ ![p, q, r] ∈ chainsWithin U 2 := toChain_mem_chainsOf (by
    rintro _ ⟨s, rfl⟩
    exact hU s)
  have h := hg _ hmem
  rw [singularBoundary_affinePiece, Fin.sum_univ_three,
    show ![p, q, r] ∘ (0 : Fin 3).succAbove = ![q, r] from funext fun l ↦ by fin_cases l <;> rfl,
    show ![p, q, r] ∘ (1 : Fin 3).succAbove = ![p, r] from funext fun l ↦ by fin_cases l <;> rfl,
    show ![p, q, r] ∘ (2 : Fin 3).succAbove = ![p, q] from funext fun l ↦ by fin_cases l <;> rfl,
    map_add, map_add, map_zsmul, map_zsmul, map_zsmul, affinePiece, affinePiece, affinePiece,
    evalChain_toChain, evalChain_toChain, evalChain_toChain] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, smul_eq_mul] at h
  simp only [simplexSegment]
  linarith

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq E] {n : ι → ℤ}
  {φ : ι → Fin 4 → κ} {φ' : κ → Fin 3 → E} {e : E} {σ : ι → SingularSimplex X 3}
  {ρ : κ → SingularSimplex X 2} {u : ι → Fin 2 → Fin 4}

/-- At an edge whose open star misses the set off which the cochain has no coboundary the
coefficient of the weighted triangles vanishes. -/
theorem edgeCoefficient_eq_zero_of_notMem (hσ : ∀ t k, (σ t).face k = ρ (φ t k))
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if φ t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hdd : ∀ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) *
      ∑ j : Fin 3, (if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) = 0)
    (hu : ∀ t k j, φ' (φ t k) j = e → k.succAbove ∘ j.succAbove = u t) {K : Set X}
    {g : SingularSimplex X 1 → ℤ}
    (hg : ∀ w ∈ chainsWithin Kᶜ 2, evalChain g (singularBoundary X 1 w) = 0)
    (hoff : ∀ t k j z, φ' (φ t k) j = e → (∀ i, 0 < z (u t i)) → σ t z ∉ K) :
    edgeCoefficient φ' (faceCoefficient n φ fun t k ↦ g (centreEdge (σ t) k)) e = 0 := by
  classical
  let m : ι → ClosedSimplex 3 := fun t ↦ stdSimplex.map (u t) stdSimplex.barycenter
  let c : ∀ F, ClosedSimplex 2 := fun F ↦ if h : ∃ j, φ' F j = e then
    stdSimplex.map h.choose.succAbove stdSimplex.barycenter else stdSimplex.barycenter
  refine edgeCoefficient_eq_zero hcyc hdd
    (fun t ↦ g (simplexSegment (σ t) (m t) stdSimplex.barycenter))
    (fun F ↦ g (simplexSegment (ρ F) (c F) stdSimplex.barycenter)) fun t k hj ↦ ?_
  obtain ⟨j, hj⟩ := hj
  have h' : ∃ j, φ' (φ t k) j = e := ⟨j, hj⟩
  have hface : g (simplexSegment (ρ (φ t k)) (c (φ t k)) stdSimplex.barycenter) =
      g (simplexSegment (σ t) (m t) (facetBarycentre k)) := by
    rw [← hσ, simplexSegment_face]
    congr 2
    rw [← map_eq_affineSimplex, show c (φ t k) = stdSimplex.map h'.choose.succAbove
      stdSimplex.barycenter from dif_pos h', ← stdSimplexMap_edgeMap hu h'.choose_spec]
  have hbary : ∀ {r : ℕ} (l : Fin (r + 1)), (0 : ℝ) < (stdSimplex.barycenter : ClosedSimplex r) l :=
    fun l ↦ by
      show (0 : ℝ) < (stdSimplex.barycenter : ClosedSimplex _).val l
      rw [stdSimplex.barycenter_apply]
      positivity
  have hpos : ∀ i, 0 < m t (u t i) ∧ 0 < facetBarycentre k (u t i) := fun i ↦ by
    refine ⟨stdSimplexMap_apply_pos hbary i, ?_⟩
    rw [show facetBarycentre k = affineSimplex (simplexVertex ∘ k.succAbove)
        stdSimplex.barycenter from
      rfl, ← map_eq_affineSimplex, ← hu t k j hj]
    exact stdSimplexMap_apply_pos hbary _
  rw [hface, eq_sub_iff_add_eq, add_comm]
  refine (evalChain_simplexSegment_add hg (σ t) (m t) (facetBarycentre k) stdSimplex.barycenter
    fun s ↦ hoff t k j _ hj fun i ↦ ?_).symm
  rw [affineSimplex_apply, Fin.sum_univ_three]
  have hs : ∀ l, (0 : ℝ) ≤ s l := fun l ↦ s.2.1 l
  have hsum : s 0 + s 1 + s 2 = 1 := (Fin.sum_univ_three _).symm.trans (stdSimplex.sum_eq_one s)
  have hb := hbary (r := 3) (u t i)
  show 0 < s 0 * m t (u t i) + s 1 * facetBarycentre k (u t i) +
    s 2 * (stdSimplex.barycenter : ClosedSimplex 3) (u t i)
  rcases (hs 2).eq_or_lt with h2 | h2
  · rcases (hs 1).eq_or_lt with h1 | h1
    · rw [show s 0 = 1 by linarith, ← h1, ← h2]
      linarith [(hpos i).1]
    · nlinarith [mul_pos h1 (hpos i).2, mul_nonneg (hs 0) (hpos i).1.le]
  · nlinarith [mul_pos h2 hb, mul_nonneg (hs 0) (hpos i).1.le, mul_nonneg (hs 1) (hpos i).2.le]

end Canon

end
