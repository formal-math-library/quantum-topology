/-
Cycles as alternating chains and as oriented chains without boundary.
-/
import Canon.Bridge.Proofs.Stellar.Chains
import Canon.Published3.SimplicialComplex.OrientedChain

/-!
# Simplicial cycles

`Canon.Stellar.IsCycle` describes the cycles of a complex by the exchange of two vertices and by the
push-forward of a chain along forgetting the first vertex.  These are the cycles among the oriented
chains, except that in dimension `0` the sum of the coefficients has to vanish too.

## Main results

* `Published3.Links.OrientedCycle.isCycle_iff`
* `Published3.Links.OrientedCycle.isCycle_zero_iff`
-/

namespace Published3.Links.OrientedCycle

variable {V : Type*} {m : ℕ}

/-- A chain changes sign under every exchange of two vertices exactly when every permutation of the
vertices acts by its sign. -/
theorem alternating_iff (c : (Fin (m + 1) → V) →₀ ℤ) :
    (∀ i j, i ≠ j → c.mapDomain (· ∘ Equiv.swap i j) = -c) ↔
      ∀ v, ∀ π : Equiv.Perm (Fin (m + 1)), c (v ∘ π) = Equiv.Perm.sign π * c v := by
  have hinv : ∀ i j : Fin (m + 1), Function.Injective fun t : Fin (m + 1) → V =>
      t ∘ Equiv.swap i j := fun i j => (Equiv.swap i j).surjective.injective_comp_right
  constructor
  · intro h v π
    induction π using Equiv.Perm.swap_induction_on' with
    | one => simp
    | mul_swap π i j hij ih =>
      have h' := DFunLike.congr_fun (h i j hij) (v ∘ π ∘ Equiv.swap i j)
      rw [← Function.comp_assoc, Finsupp.mapDomain_apply (hinv i j), ih, Finsupp.neg_apply] at h'
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, map_mul, Equiv.Perm.sign_swap hij]
      push_cast
      rw [mul_neg_one, neg_mul]
      exact (neg_eq_iff_eq_neg.2 h').symm
  · intro h i j hij
    ext v
    have hv : v = (v ∘ Equiv.swap i j) ∘ Equiv.swap i j := by
      rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self]
      rfl
    conv_lhs => rw [hv]
    rw [Finsupp.mapDomain_apply (hinv i j), h, Equiv.Perm.sign_swap hij]
    simp

variable [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- The cycles of the proofs on a complex are its oriented chains whose push-forward along
forgetting the first vertex vanishes. -/
theorem isCycle_iff_mem_orientedChains (c : (Fin (m + 1) → V) →₀ ℤ) :
    Canon.Stellar.IsCycle K.faces c ↔ c ∈ orientedChains K m ∧ c.mapDomain Fin.tail = 0 := by
  constructor
  · intro h
    exact ⟨⟨fun v hv => ⟨h.injective_of_mem_support (Finsupp.mem_support_iff.2 hv),
      h.image_mem v (Finsupp.mem_support_iff.2 hv)⟩, (alternating_iff c).1 h.mapDomain_swap⟩,
      h.mapDomain_tail⟩
  · rintro ⟨h, h0⟩
    exact ⟨(alternating_iff c).2 h.2, h0, fun v hv => (h.1 v (Finsupp.mem_support_iff.1 hv)).2⟩

/-- **Simplicial cycles.**  In positive dimension the cycles of the proofs on a complex are its
oriented cycles. -/
theorem isCycle_iff (c : (Fin (m + 2) → V) →₀ ℤ) :
    Canon.Stellar.IsCycle K.faces c ↔ IsOrientedCycle K (m + 1) c := by
  rw [isCycle_iff_mem_orientedChains, IsOrientedCycle, orientedBoundary, if_neg m.succ_ne_zero]
  rfl

/-- In dimension `0` the cycles of the proofs are the oriented cycles whose coefficients add up to
zero. -/
theorem isCycle_zero_iff (c : (Fin 1 → V) →₀ ℤ) :
    Canon.Stellar.IsCycle K.faces c ↔ IsOrientedCycle K 0 c ∧ (c.sum fun _ k => k) = 0 := by
  rw [isCycle_iff_mem_orientedChains, IsOrientedCycle, orientedBoundary, if_pos rfl]
  refine ⟨fun h => ⟨⟨h.1, rfl⟩, ?_⟩, fun h => ⟨h.1.1, ?_⟩⟩
  · have h' := congrArg (fun d => d.sum fun _ k => k) h.2
    simpa [Finsupp.sum_mapDomain_index] using h'
  · refine Finsupp.unique_ext ?_
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.zero_apply, ← h.2]
    exact Finsupp.sum_congr fun v _ => by rw [Subsingleton.elim (Fin.tail v) default,
      Finsupp.single_eq_same]

end Published3.Links.OrientedCycle
