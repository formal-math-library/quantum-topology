/-
The spans of the lines of chains and their completions.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.ChainLines

/-!
# The spans of the lines of chains

The lines of the chain of a node lie in the block and are orthogonal to the node, so two such
families with the same node have the same span.  The nodes with zero `low` of a block form one
chain, and a last node that is a line completes it to a basis.

* `HodgeRiemann.span_eq_span_of_orthogonal`: families orthogonal to one space.
* `HodgeRiemann.Configuration.IsValid.endStep`: the last line.
* `HodgeRiemann.Configuration.IsValid.mem_chain_of_low_eq_none`: one chain in every block.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace HodgeRiemann

theorem hermitianPair_span {X : Type*} [Fintype X] {y : X → ℂ} {T : Set (X → ℂ)}
    (h : ∀ t ∈ T, hermitianPair y t = 0) {x : X → ℂ} (hx : x ∈ Submodule.span ℂ T) :
    hermitianPair y x = 0 := by
  induction hx using Submodule.span_induction with
  | mem t ht => exact h t ht
  | zero => simp [hermitianPair]
  | add a b _ _ ha hb =>
    rw [show hermitianPair y (a + b) = hermitianPair y a + hermitianPair y b by
      simp [hermitianPair, mul_add, Finset.sum_add_distrib], ha, hb, add_zero]
  | smul r a _ ha =>
    rw [show hermitianPair y (r • a) = r * hermitianPair y a by
      simp [hermitianPair, Finset.mul_sum, mul_left_comm], ha, mul_zero]

/-- Sets of vectors inside a space and orthogonal to a subspace that span the space with it have
the same span. -/
theorem span_eq_span_of_orthogonal {X : Type*} [Fintype X] {S B : Submodule ℂ (X → ℂ)}
    {T T' : Set (X → ℂ)} (hT : T ⊆ B) (hT' : T' ⊆ B)
    (ho : ∀ y ∈ S, ∀ t ∈ T, hermitianPair y t = 0)
    (ho' : ∀ y ∈ S, ∀ t ∈ T', hermitianPair y t = 0)
    (hs : B ≤ S ⊔ Submodule.span ℂ T) (hs' : B ≤ S ⊔ Submodule.span ℂ T') :
    Submodule.span ℂ T = Submodule.span ℂ T' := by
  have key : ∀ {T T' : Set (X → ℂ)}, T ⊆ B → (∀ y ∈ S, ∀ t ∈ T, hermitianPair y t = 0) →
      (∀ y ∈ S, ∀ t ∈ T', hermitianPair y t = 0) → B ≤ S ⊔ Submodule.span ℂ T' →
      Submodule.span ℂ T ≤ Submodule.span ℂ T' := by
    intro T T' hT ho ho' hs x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (hs (Submodule.span_le.2 hT hx))
    have h1 := hermitianPair_span (ho p hp) hx
    have h2 := hermitianPair_span (ho' p hp) hq
    have h3 : hermitianPair p p = 0 := by
      have : hermitianPair p (p + q) = hermitianPair p p + hermitianPair p q := by
        simp [hermitianPair, mul_add, Finset.sum_add_distrib]
      rwa [h1, h2, add_zero, eq_comm] at this
    have hp0 : p = 0 := by
      by_contra hne
      exact (sumNormSq_pos hne).ne'
        (Complex.ofReal_eq_zero.1 ((hermitianPair_self p).symm.trans h3))
    rwa [hp0, zero_add]
  exact le_antisymm (key hT ho ho' hs') (key hT' ho' ho hs)

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

theorem optChain_up_subset (r : Fin c.numNodes) : c.optChain (c.up r) ⊆ c.chain r := by
  rw [chain_eq]
  exact subset_insert _ _

theorem IsValid.nodeBlock_of_mem_chain (h : c.IsValid) :
    ∀ r : Fin c.numNodes, ∀ a ∈ c.chain r, c.nodeBlock a = c.nodeBlock r := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    intro a ha
    rw [chain_eq, mem_insert] at ha
    obtain rfl | ha := ha
    · rfl
    · rcases hu : c.up r with _ | s
      · simp [hu, optChain] at ha
      · rw [hu] at ha
        rw [ih s (c.up_lt r s hu) a ha, h.up_block r s hu]

theorem chain_subset_of_mem : ∀ e r : Fin c.numNodes, r ∈ c.chain e → c.chain r ⊆ c.chain e := by
  intro e
  induction e using WellFoundedLT.induction with
  | _ e ih =>
    intro r hr
    rw [chain_eq, mem_insert] at hr
    obtain rfl | hr := hr
    · exact subset_rfl
    · rcases hu : c.up e with _ | t
      · simp [hu, optChain] at hr
      · rw [hu] at hr
        refine (ih t (c.up_lt e t hu) r hr).trans fun a ha => optChain_up_subset e ?_
        simpa [hu, optChain] using ha

theorem IsValid.card_chain (h : c.IsValid) (r : Fin c.numNodes) : #(c.chain r) = c.codim r := by
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    rw [chain_eq, card_insert_of_notMem (c.notMem_optChain_up r), h.codim_up r]
    rcases hu : c.up r with _ | s
    · simp [optChain]
    · simp [optChain, ih s (c.up_lt r s hu)]

/-- The nodes with zero `low` of a block form one chain. -/
theorem IsValid.mem_chain_of_low_eq_none (h : c.IsValid) :
    ∀ e : Fin c.numNodes, c.low e = none → ∀ r, c.low r = none →
      c.nodeBlock r = c.nodeBlock e → c.codim r ≤ c.codim e → r ∈ c.chain e := by
  suffices key : ∀ n, ∀ e r : Fin c.numNodes, c.codim e = n → c.low e = none → c.low r = none →
      c.nodeBlock r = c.nodeBlock e → c.codim r ≤ c.codim e → r ∈ c.chain e from
    fun e he r hr hb hle => key _ e r rfl he hr hb hle
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e r hn he hr hb hle
    rw [chain_eq]
    have hce := h.codim_up e
    rcases eq_or_lt_of_le hle with heq | hlt
    · refine mem_insert.2 (Or.inl (h.eq_of_low_eq_none r e hr he hb ?_))
      have hcr := h.codim_up r
      rcases hur : c.up r with _ | s <;> rcases hue : c.up e with _ | t <;>
        simp only [hur, hue, Option.map_none, Option.map_some, Option.getD_none,
          Option.getD_some] at hcr hce
      · rfl
      · have h2 := h.codim_up t
        omega
      · have h2 := h.codim_up s
        omega
      · have hs := h.low_eq_none r s hur hr
        have ht := h.low_eq_none e t hue he
        have hbs : c.nodeBlock s = c.nodeBlock t := by
          rw [h.up_block r s hur, h.up_block e t hue, hb]
        have h1 := ih (c.codim t) (by omega) t s rfl ht hs hbs (by omega)
        have h2 := ih (c.codim s) (by omega) s t rfl hs ht hbs.symm (by omega)
        exact congrArg some (le_antisymm (c.le_of_mem_chain t s h1) (c.le_of_mem_chain s t h2))
    · rcases hu : c.up e with _ | t
      · simp only [hu, Option.map_none, Option.getD_none] at hce
        have h2 := h.codim_up r
        omega
      · simp only [hu, Option.map_some, Option.getD_some] at hce
        refine mem_insert.2 (Or.inr ?_)
        exact ih (c.codim t) (by omega) t r rfl (h.low_eq_none e t hu he) hr
          (by rw [hb, h.up_block e t hu]) (by omega)

section

variable (h : c.IsValid) (hn : c.IsNested) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)

/-- A node is inside its block. -/
theorem IsValid.space_le_block : ∀ r : Fin c.numNodes,
    (h.nodeBundle hn r).space σ u ≤ (h.blockBundle hn (c.nodeBlock r)).space σ u := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    have hle : (h.nodeBundle hn r).space σ u ≤
        (h.optBundle hn (c.nodeBlock r) (c.up r)).space σ u := by
      rw [h.space_optBundle]
      exact space_le_up σ.2 r
    rcases hu : c.up r with _ | s
    · rwa [hu] at hle
    · rw [hu] at hle
      rw [← h.up_block r s hu]
      exact hle.trans (ih s (c.up_lt r s hu))

theorem IsValid.lineVec_mem_block [Nonempty c.PickIndex] (r : Fin c.numNodes) :
    (h.nodeStep hn r).lineVec σ u ∈ (h.blockBundle hn (c.nodeBlock r)).space σ u := by
  have hm := (h.nodeStep hn r).lineVec_mem σ u
  change _ ∈ (h.optBundle hn (c.nodeBlock r) (c.up r)).space σ u at hm
  rcases hu : c.up r with _ | s
  · rwa [hu] at hm
  · rw [hu] at hm
    rw [← h.up_block r s hu]
    exact h.space_le_block hn σ u s hm

/-- The lines of a chain are orthogonal to the node. -/
theorem IsValid.hermitianPair_chainLine [Nonempty c.PickIndex] {r a : Fin c.numNodes}
    (ha : a ∈ c.chain r) {y : X → ℂ} (hy : y ∈ (h.nodeBundle hn r).space σ u) :
    hermitianPair y ((h.nodeStep hn a).lineVec σ u) = 0 :=
  (h.nodeStep hn a).hermitianPair_lineVec σ u (h.space_le_of_mem_chain hn σ u r a ha hy)

theorem IsValid.image_chain_subset_block [Nonempty c.PickIndex] (r : Fin c.numNodes) :
    (fun a => (h.nodeStep hn a).lineVec σ u) '' (c.chain r : Set _) ⊆
      ((h.blockBundle hn (c.nodeBlock r)).space σ u : Set (X → ℂ)) := by
  rintro _ ⟨a, ha, rfl⟩
  exact h.nodeBlock_of_mem_chain r a ha ▸ h.lineVec_mem_block hn σ u a

end

/-- The zero space in a node that is a line. -/
def IsValid.endStep (h : c.IsValid) (hn : c.IsNested) {r : Fin c.numNodes}
    (hr : c.kernelCard r = 1) : EchelonBundle.Step h hn where
  inner := h.zeroBundle hn
  outer := h.nodeBundle hn r
  coords_subset _ := Finset.empty_subset _
  space_le _ _ := echelonSpace_le fun a ha => absurd ha (Finset.notMem_empty a)
  rank_eq := hr

end Configuration

end HodgeRiemann
