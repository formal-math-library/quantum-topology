import Canon.Lemmas.LambdaLattice.Shift
import Canon.Lemmas.Subfactor.Gap.Dual
import Canon.Lemmas.SmallIndexSubfactors.Foundations.IsoInvariance

/-!
# The dual of the dual

The 2-shift of a λ-lattice carries it onto the algebras two steps up, so the lattice is
isomorphic to the dual of its dual, and has the same weighted principal graph. What is proved of
the pair of a lattice and its dual then holds with the two graphs exchanged.

## Main results

* `SmallIndexSubfactors.exists_starAlgEquiv_dual_dual`, `SmallIndexSubfactors.isomorphic_dual_dual`:
  the isomorphism.
* `SmallIndexSubfactors.exists_wgraph_dual_dual_equiv`: the weighted graphs agree.
-/

open LambdaLattice

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The 2-shift as an isomorphism of a λ-lattice with the dual of its dual. -/
theorem exists_starAlgEquiv_dual_dual : ∃ φ : 𝔄 ≃⋆ₐ[ℂ] L.dual.dualCarrier,
    (∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L.dual.dual.alg i j) ∧
      (∀ j, φ (L.e j) = L.dual.dual.e j) ∧ (∀ x, L.dual.dual.tr (φ x) = L.tr x) ∧
      ∀ x, (((φ x : L.dual.dualCarrier) : L.dualCarrier) : 𝔄) = L.shift x := by
  have h1 : ∀ x, L.shift x ∈ L.dualCarrier := fun x => by
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    exact ⟨n + 2, L.alg_mono 2 (n + 2) 1 (n + 2) (by omega) le_rfl (shift_mem hn)⟩
  let f₁ : 𝔄 →⋆ₐ[ℂ] L.dualCarrier := L.shiftHom.codRestrict L.dualCarrier h1
  have h2 : ∀ x, f₁ x ∈ L.dual.dualCarrier := fun x => by
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    exact ⟨n + 1, (shift_mem hn : L.shift x ∈ L.alg 2 (n + 2))⟩
  let f : 𝔄 →⋆ₐ[ℂ] L.dual.dualCarrier := f₁.codRestrict L.dual.dualCarrier h2
  have hf : ∀ x, (((f x : L.dual.dualCarrier) : L.dualCarrier) : 𝔄) = L.shift x := fun _ => rfl
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => shift_injective (L := L) ?_, ?_⟩
    · rw [← hf, ← hf, h]
    · rintro ⟨y, n, hy⟩
      obtain ⟨x, -, hx⟩ := exists_shift_eq (L := L) (i := 0) (j := n)
        (L.alg_mono 2 (n + 1) 2 (n + 2) le_rfl (by omega)
          (hy : ((y : L.dualCarrier) : 𝔄) ∈ L.alg 2 (n + 1)))
      exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
  refine ⟨StarAlgEquiv.ofBijective f hbij, fun i j x => ?_, fun j => ?_, fun x => ?_, hf⟩
  · exact (shift_mem_iff (L := L)).symm
  · change f (L.e j) = L.dual.dual.e j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [L.e_zero, L.dual.dual.e_zero, map_zero]
    · refine Subtype.ext (Subtype.ext ?_)
      rw [hf, L.dual.dual_e hj, L.dual_e (show 1 ≤ j + 1 by omega)]
      exact shift_e hj
  · change L.tr (((f x : L.dual.dualCarrier) : L.dualCarrier) : 𝔄) = L.tr x
    rw [hf, tr_shift]

/-- A λ-lattice is isomorphic to the dual of its dual. -/
theorem isomorphic_dual_dual : L.Isomorphic L.dual.dual :=
  let ⟨φ, hφ, he, htr, _⟩ := exists_starAlgEquiv_dual_dual L
  ⟨φ, hφ, he, htr⟩

/-- A λ-lattice and the dual of its dual have the same weighted principal graph. -/
theorem exists_wgraph_dual_dual_equiv :
    ∃ σ : L.PrincipalVertex ≃ L.dual.dual.PrincipalVertex,
      σ L.wgraph.base = L.dual.dual.wgraph.base ∧
      ∀ v, L.dual.dual.wgraph.depth (σ v) = L.wgraph.depth v ∧
        L.dual.dual.wgraph.wt (σ v) = L.wgraph.wt v ∧
        ∀ w, L.dual.dual.wgraph.adj (σ v) (σ w) = L.wgraph.adj v w :=
  exists_wgraph_equiv (isomorphic_dual_dual L)

end SmallIndexSubfactors
