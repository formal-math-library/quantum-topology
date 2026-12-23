/-
The orthogonal lines along the chain of a node.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Chain
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.QuotientLine

/-!
# The lines along a chain

A node and the node above it give a line: its curvature is the class of the node above less that
of the node.  The lines along the chain of a node are orthogonal to one another and to the node,
and together with the node they span the block.

* `HodgeRiemann.Configuration.IsValid.optBundle`, `HodgeRiemann.Configuration.IsValid.nodeStep`
* `HodgeRiemann.Configuration.IsValid.inner_chainLine_eq_zero`
* `HodgeRiemann.Configuration.IsValid.block_le_sup_chainLine`
* `HodgeRiemann.Configuration.IsValid.lowStep`
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

/-- The sub bundle of an optional node, the block for `none`. -/
def IsValid.optBundle (h : c.IsValid) (hn : c.IsNested) (v : V) :
    Option (Fin c.numNodes) → EchelonBundle h hn
  | none => h.blockBundle hn v
  | some s => h.nodeBundle hn s

theorem IsValid.space_optBundle (h : c.IsValid) (hn : c.IsNested) (v : V)
    (o : Option (Fin c.numNodes)) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    (h.optBundle hn v o).space σ u = c.space σ.1 (h.chartParam σ u) v o := by
  cases o <;> rfl

theorem IsValid.coords_optBundle (h : c.IsValid) (hn : c.IsNested) (v : V)
    (o : Option (Fin c.numNodes)) (σ : c.PickIndex) :
    (h.optBundle hn v o).coords σ = c.upSet σ.1 v o := by
  cases o <;> rfl

theorem IsValid.rank_optBundle_up [Nonempty c.PickIndex] (h : c.IsValid) (hn : c.IsNested)
    (r : Fin c.numNodes) :
    (h.optBundle hn (c.nodeBlock r) (c.up r)).rank = c.kernelCard r + 1 := by
  obtain ⟨σ⟩ := ‹Nonempty c.PickIndex›
  have h1 := Fintype.card_congr ((h.optBundle hn (c.nodeBlock r) (c.up r)).numbering σ)
  rw [Fintype.card_fin, Fintype.card_coe, h.coords_optBundle,
    ← Finset.card_erase_add_one (Finset.mem_sdiff.1 (σ.2 r)).1, ← kernel_eq] at h1
  have h2 := h.card_kernel σ.1 r σ.2
  rw [h1, kernelCard]
  omega

/-- The step from a node to the node above it. -/
def IsValid.nodeStep [Nonempty c.PickIndex] (h : c.IsValid) (hn : c.IsNested)
    (r : Fin c.numNodes) : EchelonBundle.Step h hn where
  inner := h.nodeBundle hn r
  outer := h.optBundle hn (c.nodeBlock r) (c.up r)
  coords_subset σ := by
    rw [h.coords_optBundle]
    change c.kernel σ.1 r ⊆ _
    rw [kernel_eq]
    exact Finset.erase_subset _ _
  space_le σ u := by
    rw [h.space_optBundle]
    exact space_le_up σ.2 r
  rank_eq := h.rank_optBundle_up hn r

/-- The curvature of the line of a node. -/
theorem IsValid.curvature_nodeStep_line [Nonempty c.PickIndex] (h : c.IsValid) (hn : c.IsNested)
    (r : Fin c.numNodes) :
    (h.nodeStep hn r).line.curvature =
      (h.optBundle hn (c.nodeBlock r) (c.up r)).curvature - (h.nodeLine hn r).curvature :=
  (EchelonBundle.Step.curvature_line _).trans rfl

/-- A node lies in every node of its chain. -/
theorem IsValid.space_le_of_mem_chain (h : c.IsValid) (hn : c.IsNested) (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) : ∀ r : Fin c.numNodes, ∀ a ∈ c.chain r,
      (h.nodeBundle hn r).space σ u ≤ (h.nodeBundle hn a).space σ u := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    intro a ha
    rw [chain_eq, mem_insert] at ha
    obtain rfl | ha := ha
    · exact le_rfl
    · rcases hu : c.up r with _ | s
      · simp [hu, optChain] at ha
      · rw [hu] at ha
        refine le_trans ?_ (ih s (c.up_lt r s hu) a ha)
        have h1 := space_le_up (z := h.chartParam σ u) σ.2 r
        rw [hu] at h1
        exact h1

/-- The lines along the chain of a node are orthogonal. -/
theorem IsValid.inner_chainLine_eq_zero [Nonempty c.PickIndex] (h : c.IsValid) (hn : c.IsNested)
    (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) : ∀ r : Fin c.numNodes,
      ∀ a ∈ c.chain r, ∀ b ∈ c.chain r, a ≠ b →
        ⟪(h.nodeStep hn a).line.vec σ u, (h.nodeStep hn b).line.vec σ u⟫_ℂ = 0 := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    have htop : ∀ b ∈ c.optChain (c.up r),
        ⟪(h.nodeStep hn r).line.vec σ u, (h.nodeStep hn b).line.vec σ u⟫_ℂ = 0 := by
      intro b hb
      refine EchelonBundle.Step.inner_line_eq_zero _ _ σ u ?_
      rcases hu : c.up r with _ | s
      · simp [hu, optChain] at hb
      · rw [hu] at hb
        change (h.optBundle hn (c.nodeBlock r) (c.up r)).space σ u ≤ _
        rw [hu]
        exact h.space_le_of_mem_chain hn σ u s b hb
    intro a ha b hb hab
    rw [chain_eq, mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact htop b hb
    · exact inner_eq_zero_symm.1 (htop a ha)
    · rcases hu : c.up r with _ | s
      · simp [hu, optChain] at ha
      · rw [hu] at ha hb
        exact ih s (c.up_lt r s hu) a ha b hb hab

/-- A node and the lines along its chain span the block. -/
theorem IsValid.block_le_sup_chainLine [Nonempty c.PickIndex] (h : c.IsValid) (hn : c.IsNested)
    (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) : ∀ r : Fin c.numNodes,
      (h.blockBundle hn (c.nodeBlock r)).space σ u ≤ (h.nodeBundle hn r).space σ u ⊔
        Submodule.span ℂ ((fun a => (h.nodeStep hn a).lineVec σ u) '' (c.chain r : Set _)) := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    have hstep : (h.optBundle hn (c.nodeBlock r) (c.up r)).space σ u ≤
        (h.nodeBundle hn r).space σ u ⊔ Submodule.span ℂ
          ((fun a => (h.nodeStep hn a).lineVec σ u) '' (c.chain r : Set _)) :=
      ((h.nodeStep hn r).space_le_sup_line σ u).trans (sup_le_sup le_rfl (Submodule.span_mono
        (Set.singleton_subset_iff.2 ⟨r, by simp [chain_eq], rfl⟩)))
    rcases hu : c.up r with _ | s
    · rw [hu] at hstep
      exact hstep
    · rw [hu] at hstep
      have hb := h.up_block r s hu
      refine (hb ▸ ih s (c.up_lt r s hu)).trans (sup_le hstep ?_)
      refine le_trans (Submodule.span_mono (Set.image_mono fun a ha => ?_)) le_sup_right
      rw [SetLike.mem_coe] at ha ⊢
      rw [chain_eq c r, hu]
      exact mem_insert_of_mem ha

/-- The step from the node below a node to the node. -/
def IsValid.lowStep [Nonempty c.PickIndex] (h : c.IsValid) (hn : c.IsNested) {r s : Fin c.numNodes}
    (hl : c.low r = some s) : EchelonBundle.Step h hn where
  inner := h.nodeBundle hn s
  outer := h.nodeBundle hn r
  coords_subset σ := by
    have h1 := lowSet_subset_kernel h σ.2 r
    rw [hl] at h1
    exact h1
  space_le σ u := by
    have h1 := lowSpace_le (z := h.chartParam σ u) h hn σ.2 r
    rw [hl] at h1
    exact h1
  rank_eq := by
    obtain ⟨σ⟩ := ‹Nonempty c.PickIndex›
    change c.kernelCard r = c.kernelCard s + 1
    have h1 := h.card_kernel σ.1 s σ.2
    have h2 := h.codim_low r s hl
    rw [kernelCard, kernelCard, h.low_block r s hl] at *
    omega

/-- The line of a node off the node below it is orthogonal to the lines of the chain of the
node. -/
theorem IsValid.inner_lowStep_chainLine_eq_zero [Nonempty c.PickIndex] (h : c.IsValid)
    (hn : c.IsNested) {r s : Fin c.numNodes} (hl : c.low r = some s) (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) {a : Fin c.numNodes} (ha : a ∈ c.chain r) :
    ⟪(h.lowStep hn hl).line.vec σ u, (h.nodeStep hn a).line.vec σ u⟫_ℂ = 0 :=
  EchelonBundle.Step.inner_line_eq_zero _ _ σ u (h.space_le_of_mem_chain hn σ u r a ha)

/-- The node below a node, the line of the node off it and the lines of the chain of the node
span the block. -/
theorem IsValid.block_le_sup_lowStep [Nonempty c.PickIndex] (h : c.IsValid) (hn : c.IsNested)
    {r s : Fin c.numNodes} (hl : c.low r = some s) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    (h.blockBundle hn (c.nodeBlock r)).space σ u ≤ (h.nodeBundle hn s).space σ u ⊔
      Submodule.span ℂ {(h.lowStep hn hl).lineVec σ u} ⊔
        Submodule.span ℂ ((fun a => (h.nodeStep hn a).lineVec σ u) '' (c.chain r : Set _)) :=
  (h.block_le_sup_chainLine hn σ u r).trans
    (sup_le_sup ((h.lowStep hn hl).space_le_sup_line σ u) le_rfl)

end HodgeRiemann.Configuration
