import Canon.CobordismProgram.Descent.Proofs.Sharp
import Canon.Lemmas.StableMappingClass.Recon.Transfer.Integral

/-!
# Kan fibrations with surface fibres

The fibre over a vertex of a simplex of the base includes into the simplices over the simplex by
an isomorphism in homology when the map is a Kan fibration. So a Kan fibration whose fibres over
the vertices have the homology above degree one of an oriented closed surface, detected by one
class of degree two, is a surface fibration.

## Main results

* `StableMappingClass.FibreTransfer.isSurfaceFibration_of_fibration`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex)
open CobordismProgram.Descent

noncomputable section

namespace StableMappingClass.FibreTransfer

variable {k : Type u} [Field k] {E B : SSet.{u}}

/-- The simplices over a simplex form the base change along it. -/
theorem over_eq_complex (p : E ⟶ B) {n : ℕ} (σ : B _⦋n⦌) :
    over p σ = baseChange.complex (SSet.yonedaEquiv.symm σ) p :=
  rfl

/-- Chains in a subcomplex that are cycles are images of cycles of it. -/
theorem exists_isCycle_of_mem_supp {X : SSet.{u}} (A : X.Subcomplex) {j : ℕ}
    {c : Chains k X (j + 1)} (hc : c ∈ supp A (j + 1)) (hcyc : chainBoundary j c = 0) :
    ∃ z : Chains k A.toSSet (j + 1), IsCycle z ∧ chainMap A.ι (j + 1) z = c := by
  obtain ⟨z, -, hz⟩ := exists_chainMap_eq A.ι ⊤ (c := c)
    (by rw [SSet.Subcomplex.image_top]; exact fun x hx => ⟨⟨x, hc hx⟩, rfl⟩)
  refine ⟨z, isCycle_succ_iff.2 ?_, hz⟩
  refine Finsupp.mapDomain_injective (fun a b h => Subtype.ext h) ?_
  change chainMap A.ι j (chainBoundary j z) = chainMap A.ι j 0
  rw [chainMap_chainBoundary, hz, hcyc, map_zero]

/-- The chains of a subcomplex are supported on it. -/
theorem chainMap_ι_mem_supp {X : SSet.{u}} (A : X.Subcomplex) {j : ℕ} (z : Chains k A.toSSet j) :
    chainMap A.ι j z ∈ supp A j :=
  chainMap_mem_supp A.ι (A := ⊤) (fun s _ => s.2) (fun _ _ => trivial)

variable {p : E ⟶ B} [Fibration p]

/-- A cycle over a simplex is homologous over it to one pushed from the fibre over a vertex. -/
theorem exists_push_homologous {n : ℕ} (σ : B _⦋n⦌) (v : ⦋0⦌ ⟶ ⦋n⦌) {j : ℕ}
    {c : Chains k (E ⊗ Δ[n] : SSet.{u}) (j + 1)} (hc : c ∈ supp (over p σ) (j + 1))
    (hcyc : chainBoundary j c = 0) :
    ∃ z ∈ supp (over p (B.map v.op σ)) (j + 1), chainBoundary j z = 0 ∧
      ∃ d ∈ supp (over p σ) (j + 2),
        c - chainMap (push E v) (j + 1) z = chainBoundary (j + 1) d := by
  let s : Δ[n] ⟶ B := SSet.yonedaEquiv.symm σ
  have hiso := isHomologyIso_of_isWeakEquivalence (k := k)
    (isSharp_of_fibration p s (SSet.stdSimplex.map v))
  rw [over_eq_complex] at hc
  simp only [over_eq_complex p σ]
  obtain ⟨c', hc', rfl⟩ := exists_isCycle_of_mem_supp _ hc hcyc
  obtain ⟨z, hz, d, hd⟩ := hiso.1 (j + 1) c' hc'
  refine ⟨chainMap (baseChange.complex (SSet.stdSimplex.map v ≫ s) p).ι (j + 1) z, ?_, ?_,
    chainMap (baseChange.complex s p).ι (j + 2) d, chainMap_ι_mem_supp _ d, ?_⟩
  · rw [over_eq_complex, show SSet.yonedaEquiv.symm (B.map v.op σ) =
      SSet.stdSimplex.map v ≫ s from (SSet.yonedaEquiv_symm_naturality_left v σ).symm]
    exact chainMap_ι_mem_supp _ z
  · rw [← chainMap_chainBoundary, isCycle_succ_iff.1 hz, map_zero]
  · have hι : (baseChange.complex (SSet.stdSimplex.map v ≫ s) p).ι ≫ push E v =
        reindex (SSet.stdSimplex.map v) rfl p ≫ (baseChange.complex s p).ι :=
      (SSet.Subcomplex.lift_ι _ _).symm
    refine Eq.trans ?_ ((congrArg (chainMap (baseChange.complex s p).ι (j + 1)) hd).trans
      (chainMap_chainBoundary _ _ d))
    rw [← chainMap_comp, hι, chainMap_comp]
    exact (map_sub _ _ _).symm

/-- **A Kan fibration with surface fibres is a surface fibration**: over every vertex the cycles of
degree at least three bound, those of degree two bound when the class `e` has value zero on them,
and some has the value one. -/
theorem isSurfaceFibration_of_fibration {e : E _⦋2⦌ → k} (he : SSet.coboundary e = 0)
    (hfill : ∀ (v : B _⦋0⦌) {j : ℕ}, ∀ c ∈ supp (k := k) (over p v) (j + 3),
      chainBoundary (j + 2) c = 0 →
        ∃ d ∈ supp (over p v) (j + 4), chainBoundary (j + 3) d = c)
    (htwo : ∀ v : B _⦋0⦌, ∀ c ∈ supp (over p v) 2, chainBoundary 1 c = 0 →
      Finsupp.linearCombination k (lift e) c = 0 →
        ∃ d ∈ supp (over p v) 3, chainBoundary 2 d = c)
    (hone : ∀ v : B _⦋0⦌, ∃ c ∈ supp (over p v) 2,
      chainBoundary 1 c = 0 ∧ Finsupp.linearCombination k (lift e) c = 1) :
    IsSurfaceFibration p e where
  cocycle := he
  exists_cycle := hone
  fill := by
    intro n σ j c hc hcyc
    obtain ⟨z, hz, hzc, d, hd, hcd⟩ :=
      exists_push_homologous σ (SimplexCategory.const _ _ 0) hc hcyc
    obtain ⟨w, hw, rfl⟩ := hfill _ z hz hzc
    exact ⟨d + chainMap (push E _) (j + 4) w, Submodule.add_mem _ hd (push_mem_over p _ σ hw),
      by rw [map_add, ← hcd, ← chainMap_chainBoundary, sub_add_cancel]⟩
  fill_two := by
    intro n σ c hc hcyc hval
    obtain ⟨z, hz, hzc, d, hd, hcd⟩ :=
      exists_push_homologous σ (SimplexCategory.const _ _ 0) hc hcyc
    have hzero : Finsupp.linearCombination k (lift e) z = 0 := by
      have h := congrArg (Finsupp.linearCombination k (lift e)) hcd
      rw [map_sub, value_push, hval, ← value_coboundary, he,
        show lift (0 : E _⦋_⦌ → k) = 0 from rfl, Finsupp.linearCombination_zero,
        LinearMap.zero_apply, zero_sub, neg_eq_zero] at h
      exact h
    obtain ⟨w, hw, rfl⟩ := htwo _ z hz hzc hzero
    exact ⟨d + chainMap (push E _) 3 w, Submodule.add_mem _ hd (push_mem_over p _ σ hw),
      by rw [map_add, ← hcd, ← chainMap_chainBoundary, sub_add_cancel]⟩

end StableMappingClass.FibreTransfer
