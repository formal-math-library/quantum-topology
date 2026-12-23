import Canon.Lemmas.QuantumGroup.KMatrix.OppositionInvolution
import Canon.Lemmas.QuantumInvariant.Relabel

/-!
# The quantum invariant of a link and the names of the simple roots

A bijection of the index sets that carries one Cartan datum to another carries the quantum
invariant of a coloured framed link along.  For an automorphism of the Dynkin diagram this is a
symmetry of the invariant.  The longest element `w₀` of the Weyl group gives such an automorphism,
so a link whose components carry the modules of the weights `-w₀ μ` has the same invariant as with
the modules of the weights `μ`.

## Main results

* `QuantumInvariant.IsLinkValue.relabel`: renaming the simple roots.
* `QuantumInvariant.IsLinkValue.neg_weightWord`: the symmetry `μ ↦ -w₀ μ`.
-/

noncomputable section

open scoped Manifold
open QuantumGroup

namespace QuantumInvariant.IsLinkValue

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {C : CartanDatum I}
  {C' : CartanDatum J} {f : J ≃ I} {K : Type*} [Field K] {s : Kˣ} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {wt : Fin m → I → ℤ} {x : K}

/-- The quantum invariant does not depend on the names of the simple roots. -/
theorem relabel (h : CartanDatum.IsRelabelled C C' f) (hx : IsLinkValue C s L wt x) :
    IsLinkValue C' s L (fun a => wt a ∘ f) x := by
  obtain ⟨hs, n, w, e, hw, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩ := hx
  refine ⟨hs, n, w, e, hw, N, h.relabelModule ρ, fun a => col a ∘ f, h.isHighestWeightSum ρ hρ,
    fun c => (hcol c).imp fun _ ha => congrArg (· ∘ f) ha, w₀.map f.symm,
    (h.isLongestWord_iff _).2 (by simpa using hw₀), ?_⟩
  rw [h.braiding_eq, List.map_map, Equiv.self_comp_symm, List.map_id, h.braidValue_eq]
  simp only [f.surjective.injective_comp_right.eq_iff]

/-- The quantum invariant is the same when all weights `μ` are replaced by `-w₀ μ`, where `w₀` is
the longest element of the Weyl group. -/
theorem neg_weightWord {w₀ : List I} (hw₀ : C.IsLongestWord w₀) (hx : IsLinkValue C s L wt x) :
    IsLinkValue C s L (fun a => -C.weightWord w₀ (wt a)) x := by
  obtain ⟨τ, hτ, -⟩ :=
    CartanDatum.existsUnique_isOppositionInvolution (CartanDatum.IsLongestWord.isFiniteType C hw₀)
  have h := hτ.isFormAutomorphism
  have e : ∀ a, -C.weightWord w₀ (wt a) = wt a ∘ τ := fun a => by
    rw [hτ.weightWord_eq hw₀, neg_neg]
  simp only [e]
  exact relabel ⟨fun i j => (h.cartan_apply i j).symm, fun i => (h.d_apply i).symm⟩ hx

end QuantumInvariant.IsLinkValue

end
