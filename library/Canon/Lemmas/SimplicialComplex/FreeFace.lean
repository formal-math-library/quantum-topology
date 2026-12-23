/-
Simplicial cycles vanish on simplices with a free face.
-/
import Canon.Lemmas.SimplicialComplex.ChainOrderIso
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Cycles, free faces and complexes of dimension zero

Let `A` be an abstract simplicial complex with totally ordered vertices.

* `AbstractSimplicialComplex.apply_eq_zero_of_free_face`: a `(q + 1)`-cycle has coefficient `0`
  on every `(q + 1)`-simplex one of whose faces lies in no other `(q + 1)`-simplex.
* `AbstractSimplicialComplex.eq_zero_of_d_eq_zero_of_subsingleton`: if `A` has at most one
  `(q + 1)`-simplex, its only `(q + 1)`-cycle is `0`.
* `AbstractSimplicialComplex.cycleClass_zero_eq_zero_iff`: if `A` has no `1`-simplex, a
  `0`-chain whose homology class vanishes is `0`.
-/

universe u

open Finset AlgebraicTopology

namespace AbstractSimplicialComplex

variable {V : Type u} [LinearOrder V] {A : AbstractSimplicialComplex V}

/-- Deleting different vertices of a simplex gives different faces. -/
theorem Simplex.deleteVertex_injective {q : ℕ} (s : A.Simplex (q + 1)) :
    Function.Injective s.deleteVertex := by
  intro m m' h
  have hv : (s.deleteVertex m).vertices = (s.deleteVertex m').vertices := congrArg _ h
  change s.vertices.erase (s.vertex m) = s.vertices.erase (s.vertex m') at hv
  by_contra hne
  have hmem : s.vertex m' ∈ s.vertices.erase (s.vertex m) :=
    mem_erase.2 ⟨fun h' => hne (s.vertex.injective h').symm, s.vertex_mem m'⟩
  rw [hv] at hmem
  exact (mem_erase.1 hmem).1 rfl

/-- A `(q + 1)`-cycle has coefficient `0` on a `(q + 1)`-simplex `s` with a free face: a face
which is a face of no other `(q + 1)`-simplex. -/
theorem apply_eq_zero_of_free_face {q : ℕ} (c : A.Simplex (q + 1) →₀ ℤ)
    (hc : ((A.simplicialChainComplex ℤ).d (q + 1) q).hom c = 0) (s : A.Simplex (q + 1))
    (m : Fin (q + 2))
    (hfree : ∀ (s' : A.Simplex (q + 1)) (m' : Fin (q + 2)),
      s'.deleteVertex m' = s.deleteVertex m → s' = s) : c s = 0 := by
  classical
  have hc' : simplicialBoundaryMap A ℤ q c = 0 := by
    rw [← d_hom_succ]
    exact hc
  have key : (Finsupp.lapply (s.deleteVertex m)).comp (simplicialBoundaryMap A ℤ q) =
      ((-1) ^ (m : ℕ) : ℤ) • Finsupp.lapply s := by
    refine Finsupp.lhom_ext fun s' r => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.lapply_apply,
      simplicialBoundaryMap, Finsupp.linearCombination_single, Finsupp.smul_apply,
      Finsupp.finsetSum_apply]
    by_cases hs : s' = s
    · subst hs
      rw [Finset.sum_eq_single m (fun m' _ hm' => by
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne
            (fun h => hm' (s'.deleteVertex_injective h).symm), smul_zero])
        (fun h => absurd (mem_univ m) h), Finsupp.smul_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_same]
      simp only [smul_eq_mul, mul_one]
      ring
    · rw [Finset.sum_eq_zero (fun m' _ => by
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne
            (fun h => hs (hfree s' m' h.symm)), smul_zero]),
        Finsupp.single_eq_of_ne (fun h => hs h.symm), smul_zero, smul_zero]
  have h0 := congrArg (fun f : (A.Simplex (q + 1) →₀ ℤ) →ₗ[ℤ] ℤ => f c) key
  simp only [LinearMap.comp_apply, hc', map_zero, LinearMap.smul_apply, Finsupp.lapply_apply,
    smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- If `A` has at most one `(q + 1)`-simplex, its only `(q + 1)`-cycle is `0`: the boundary of
a simplex does not vanish. -/
theorem eq_zero_of_d_eq_zero_of_subsingleton {q : ℕ} [Subsingleton (A.Simplex (q + 1))]
    (c : A.Simplex (q + 1) →₀ ℤ)
    (hc : ((A.simplicialChainComplex ℤ).d (q + 1) q).hom c = 0) : c = 0 :=
  Finsupp.ext fun s => apply_eq_zero_of_free_face c hc s 0 fun s' _ _ => Subsingleton.elim s' s

/-- If `A` has no `1`-simplex, a `0`-chain whose homology class vanishes is `0`. -/
theorem cycleClass_zero_eq_zero_iff [IsEmpty (A.Simplex 1)] (c : A.Simplex 0 →₀ ℤ) :
    cycleClass ℤ (A.simplicialChainComplex ℤ) 0 c = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact cycleClass_zero ℤ 0⟩
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ 0 _ (isCycle_zero ℤ _) h
  let y' : A.Simplex 1 →₀ ℤ := y
  have hy0 : y' = 0 := Finsupp.ext fun t => isEmptyElim t
  have hy' : y = 0 := hy0
  rw [← hy, hy']
  exact map_zero _

end AbstractSimplicialComplex
