/-
The facets of a permutohedron and the parameters of chains.
-/
import Canon.Lemmas.HomotopyCoherent.Chain
import Canon.Lemmas.HomotopyCoherent.HocolimReduce
import Canon.Lemmas.StatementNotions.KhovanovFlow.ChainExists

/-!
# The facets of a permutohedron and the parameters of chains

The point of a sequence of non-identity morphisms with parameters less than `1` lies in a facet of
the permutohedron exactly when one of the parameters is `0`.

## Main results

* `StatementNotions.KhovanovFlow.exists_chainPoint_comp_eq`: the points with a parameter `0`.
* `StatementNotions.KhovanovFlow.exists_slack_eq_zero_iff`: the criterion for the facets.
-/

open CategoryTheory Finset Burnside HomotopyCoherentDiagram

namespace StatementNotions.KhovanovFlow

variable {n : ℕ} {u v w : Cube n}

/-- The composite of a nonempty sequence of non-identity morphisms drops a coordinate. -/
theorem dropped_nonempty_of_path (p : Quiver.Path u v) (hp : NoIdentity p) (h0 : 0 < p.length) :
    (dropped u v).Nonempty := by
  cases p with
  | nil => exact absurd h0 (lt_irrefl 0)
  | cons p f =>
    obtain ⟨i, hi⟩ := dropped_nonempty f ((noIdentity_cons p f).mp hp).2
    exact ⟨i, (mem_dropped_cons p f).mpr (Or.inr hi)⟩

/-- Two points of sequences are made up to a point of the composite sequence, with the parameter `0`
between the two. -/
theorem exists_chainPoint_comp_eq (p : Quiver.Path u v) (q : Quiver.Path v w)
    (t s : ℕ → unitInterval) (hp : 0 < p.length) : ∃ τ : ℕ → unitInterval,
      (∀ j, j + 1 < p.length → τ j = t j) ∧ τ (p.length - 1) = 0 ∧ (∀ j, τ (p.length + j) = s j) ∧
      chainPoint (p.comp q) τ =
        StatementNotions.glue (dropped u v) (dropped v w) (chainPoint p t) (chainPoint q s) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = HomotopyCoherentDiagram.glue p.length
    (Function.update t (p.length - 1) 0) s := ⟨_, rfl⟩
  have h₁ : ∀ j, j + 1 < p.length → τ j = t j := fun j hj => by
    rw [hτ, glue_of_lt _ _ (by omega), Function.update_of_ne (by omega)]
  have h₂ : τ (p.length - 1) = 0 := by
    rw [hτ, glue_of_lt _ _ (by omega), Function.update_self]
  have h₃ : ∀ j, τ (p.length + j) = s j := fun j => by rw [hτ, glue_add]
  refine ⟨τ, h₁, h₂, h₃, ?_⟩
  rw [chainPoint_comp_of_zero p q τ hp h₂, chainPoint_congr p h₁,
    show shift p.length τ = s from funext h₃]

/-- **The point of a sequence lies in a facet of the permutohedron exactly when a parameter is
zero**, for a sequence of non-identity morphisms with parameters less than `1` between them. -/
theorem exists_slack_eq_zero_iff (p : Quiver.Path u v) (t : ℕ → unitInterval) (hp : NoIdentity p)
    (ht : ∀ j, j + 1 < p.length → t j ≠ 1) :
    (∃ T ⊂ dropped u v, T.Nonempty ∧ slack (chainPoint p t) T = 0) ↔
      ∃ j, j + 1 < p.length ∧ t j = 0 := by
  constructor
  · rintro ⟨T, hT, hne, h⟩
    obtain ⟨w, f, g, rfl⟩ := exists_dropped_eq (composePath p) hT.subset
    obtain ⟨y, hy, z, hz, hyz⟩ := exists_glue_eq (disjoint_dropped u w v)
      (by rw [dropped_union_dropped f g]; exact chainPoint_mem_permutohedron p t) h
    obtain ⟨q, s, hq, hs, rfl⟩ := exists_chainPoint_eq f hy
    obtain ⟨r, s', hr, hs', rfl⟩ := exists_chainPoint_eq g hz
    have hq0 : 0 < q.length := by
      refine Nat.pos_of_ne_zero fun h0 => hT.2 ?_
      obtain rfl := Quiver.Path.eq_of_length_zero q h0
      exact subset_rfl
    have hr0 : 0 < r.length := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      obtain rfl := Quiver.Path.eq_of_length_zero r h0
      rw [dropped_self] at hne
      exact not_nonempty_empty hne
    obtain ⟨τ, h₁, h₂, h₃, h₄⟩ := exists_chainPoint_comp_eq q r s s' hq0
    have h₅ := eq_of_chainPoint_eq p (q.comp r) t τ hp ((noIdentity_comp q r).mpr ⟨hq, hr⟩) ht
      (fun j hj => ?_) (hyz.symm.trans h₄.symm)
    · obtain ⟨rfl, h₅⟩ := h₅
      rw [Quiver.Path.length_comp] at h₅ ⊢
      exact ⟨q.length - 1, by omega, (h₅ _ (by omega)).trans h₂⟩
    · rw [Quiver.Path.length_comp] at hj
      rcases lt_trichotomy (j + 1) q.length with hj' | hj' | hj'
      · rw [h₁ j hj']
        exact hs j hj'
      · rw [show j = q.length - 1 by omega, h₂]
        exact zero_ne_one
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hj')
        rw [h₃]
        exact hs' i (by omega)
  · rintro ⟨j, hj, htj⟩
    obtain ⟨x, y, p, f, q, rfl, rfl⟩ := exists_eq_cons_comp p j (by omega)
    rw [Quiver.Path.length_comp, Quiver.Path.length_cons] at hj
    rw [noIdentity_comp] at hp
    have hsub := dropped_union_dropped (composePath (p.cons f)) (composePath q)
    refine ⟨dropped y v, ⟨hsub ▸ subset_union_right, fun hle => ?_⟩,
      dropped_nonempty_of_path q hp.2 (by omega), ?_⟩
    · obtain ⟨i, hi⟩ := dropped_nonempty_of_path (p.cons f) hp.1 (Nat.succ_pos _)
      exact notMem_dropped_of_mem hi (hle (hsub ▸ mem_union_left _ hi))
    · rw [chainPoint_comp_of_zero (p.cons f) q t (Nat.succ_pos _) htj]
      exact slack_glue (disjoint_dropped u y v) (chainPoint_mem_permutohedron q _)

end StatementNotions.KhovanovFlow
