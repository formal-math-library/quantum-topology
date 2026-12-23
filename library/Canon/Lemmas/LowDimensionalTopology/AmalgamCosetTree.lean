/-
The Bass-Serre tree of an amalgam of two subgroups.
-/
import Canon.Lemmas.GroupTheory.AmalgamTree
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Parent
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The tree of an amalgam of two subgroups

When a group is the amalgam of two subgroups, their cosets, joined when they meet, form a tree on
which the group acts without inversions, and the elements that fix an edge are conjugate into the
amalgamated subgroup.

Route: the rank of `Subgroup.exists_rank_of_amalgam` gives each coset its neighbour towards the
root, so the graph is that of a parent map.

## Main results

* `LowDimensionalTopology.exists_tree_of_amalgam`
-/

open Monoid Monoid.PushoutI
open Symplectic.GromovCompactness (IsRootedBy parentGraph)

namespace LowDimensionalTopology

variable {A : Type*} [Group A] {C : Subgroup A} {S : Bool → Subgroup A} (hC : ∀ i, C ≤ S i)
  (Φ : PushoutI (fun i => Subgroup.inclusion (hC i)) →* A) (hΦ : ∀ i (x : S i), Φ (of i x) = x)
  (hbij : Function.Bijective Φ)

include hΦ hbij

/-- **The tree of an amalgam.** -/
theorem exists_tree_of_amalgam :
    ∃ T : SimpleGraph ((A ⧸ S true) ⊕ (A ⧸ S false)), T.IsTree ∧
      (∀ (g : A) ⦃u v⦄, T.Adj u v → T.Adj (g • u) (g • v)) ∧
      (∀ (g : A) ⦃u v⦄, T.Adj u v → g • u ≠ v) ∧
      ∀ ⦃u v⦄, T.Adj u v → ∃ x : A, ∀ g : A, g • u = u → g • v = v → x⁻¹ * g * x ∈ C := by
  classical
  obtain ⟨r₁, r₂, hroot, hr₂, hne, hlow₁, hlow₂⟩ :=
    Subgroup.exists_rank_of_amalgam hC Φ hΦ hbij
  let root : (A ⧸ S true) ⊕ (A ⧸ S false) := Sum.inl ((1 : A) : A ⧸ S true)
  let parent : (A ⧸ S true) ⊕ (A ⧸ S false) → (A ⧸ S true) ⊕ (A ⧸ S false) := Sum.elim
    (fun c => if h : r₁ c ≠ 0 then Sum.inr (hlow₁ c h).choose else root)
    fun c => Sum.inl (hlow₂ c).choose
  have hrooted : IsRootedBy parent root (Sum.elim r₁ r₂) := by
    rintro (c | c) hc
    · have h : r₁ c ≠ 0 := fun h => hc (congrArg Sum.inl ((hroot c).1 h))
      simp only [parent, Sum.elim_inl, dif_pos h, Sum.elim_inr]
      exact (hlow₁ c h).choose_spec.1.2
    · exact (hlow₂ c).choose_spec.1.2
  have key : ∀ u v, (parentGraph parent root).Adj u v ↔ ∃ x : A,
      u = Sum.inl (x : A ⧸ S true) ∧ v = Sum.inr (x : A ⧸ S false) ∨
        u = Sum.inr (x : A ⧸ S false) ∧ v = Sum.inl (x : A ⧸ S true) := by
    have down : ∀ u, u ≠ root → ∃ x : A,
        u = Sum.inl (x : A ⧸ S true) ∧ parent u = Sum.inr (x : A ⧸ S false) ∨
          u = Sum.inr (x : A ⧸ S false) ∧ parent u = Sum.inl (x : A ⧸ S true) := by
      rintro (c | c) hc
      · have h : r₁ c ≠ 0 := fun h => hc (congrArg Sum.inl ((hroot c).1 h))
        obtain ⟨⟨x, hxc, hx⟩, -⟩ := (hlow₁ c h).choose_spec.1
        refine ⟨x, .inl ⟨by rw [hxc], ?_⟩⟩
        simp only [parent, Sum.elim_inl, dif_pos h]
        rw [hx]
      · obtain ⟨⟨x, hxc, hx⟩, -⟩ := (hlow₂ c).choose_spec.1
        refine ⟨x, .inr ⟨by rw [hxc], ?_⟩⟩
        simp only [parent, Sum.elim_inr]
        rw [hx]
    intro u v
    constructor
    · intro h
      rcases hrooted.adj_iff.1 h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact down u hu
      · obtain ⟨x, hx⟩ := down v hv
        exact ⟨x, hx.symm.imp And.symm And.symm⟩
    · rintro ⟨x, hx⟩
      have hedge : (parentGraph parent root).Adj (Sum.inl (x : A ⧸ S true))
          (Sum.inr (x : A ⧸ S false)) := by
        rcases (hne x).lt_or_gt with hlt | hlt
        · refine hrooted.adj_iff.2 (.inr ⟨by simp [root], ?_⟩)
          simp only [parent, Sum.elim_inr]
          exact congrArg Sum.inl
            ((hlow₂ _).choose_spec.2 _ ⟨⟨x, rfl, rfl⟩, hlt⟩).symm
        · have h : r₁ (x : A ⧸ S true) ≠ 0 := by omega
          refine hrooted.adj_iff.2 (.inl ⟨fun e => h ((hroot _).2 (Sum.inl_injective e)), ?_⟩)
          simp only [parent, Sum.elim_inl, dif_pos h]
          exact congrArg Sum.inr
            ((hlow₁ _ h).choose_spec.2 _ ⟨⟨x, rfl, rfl⟩, hlt⟩).symm
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hedge, hedge.symm]
  have hstab : ∀ (x g : A), g • (x : A ⧸ S true) = x → g • (x : A ⧸ S false) = x →
      x⁻¹ * g * x ∈ C := by
    intro x g h1 h2
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, ← mul_assoc] at h1 h2
    exact (Subgroup.inf_eq_of_amalgam hC Φ hΦ hbij).le ⟨h1, h2⟩
  refine ⟨_, hrooted.isTree, fun g u v h => (key _ _).2 ?_, fun g u v h => ?_, fun u v h => ?_⟩
  · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (key u v).1 h
    exacts [⟨g * x, .inl ⟨rfl, rfl⟩⟩, ⟨g * x, .inr ⟨rfl, rfl⟩⟩]
  · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (key u v).1 h <;> simp
  · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (key u v).1 h
    · exact ⟨x, fun g hu hv => hstab x g (Sum.inl_injective hu) (Sum.inr_injective hv)⟩
    · exact ⟨x, fun g hu hv => hstab x g (Sum.inl_injective hv) (Sum.inr_injective hu)⟩

end LowDimensionalTopology
