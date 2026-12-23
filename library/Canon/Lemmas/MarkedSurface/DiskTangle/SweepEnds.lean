/-
The sweep of an arc across a lens whose corners nothing of the rest of the diagram enters.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonChart
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonModel
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonMove
import Canon.Lemmas.MarkedSurface.DiskTangle.InnermostLoop
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.MarkedSurface.DiskTangle.RoomExists
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide

/-!
# Sweeping an arc across a lens: the case of free corners

A state sum `N` on the curve diagrams of a space with marked points does not change when an arc
`α` of a diagram is swept across a lens `B` to the arc `β`, if the rest `K₀` of the diagram
crosses the two arcs transversally and does not enter the lens at its two corners.  The proof is
an induction on the numbers of crossings of `K₀` inside the lens (resolved by the skein
relation), of loops of `K₀` inside the lens (an innermost one is removed, at the price of the
factor `-2` on both sides) and of points of `K₀` on the boundary of the lens: an outermost arc of
`K₀` with both ends on the same side is removed by a bigon move, and when every arc of `K₀` in
the lens joins `α` to `β` the two diagrams are ambient isotopic.

## Main results

* `MarkedSurface.IsStateSum.sweep_of_ends`: the sweep, for a lens with room.
* `MarkedSurface.IsStateSum.sweep_of_inter_subset`: the sweep across a lens that the rest of the
  diagram meets at most in its corners.
-/

open Topology Metric Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {N : Set S → StateModule M}

omit [T2Space S] in
/-- A sweep is rebuilt from a tangle in the lens with the same corners and a new first arc. -/
private theorem IsSweep.of_isDiskTangle {B B' K₀ K₁ α α' β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) (hT : IsDiskTangle M B' (α' ∪ β) K₁ {a, b}) (hB' : B' ⊆ B)
    (hα' : Jordan.IsArc α' a b) (hinter : α' ∩ β = {a, b})
    (hl : IsCurveDiagram M (K₁ ∪ α')) (hr : IsCurveDiagram M (K₁ ∪ β)) :
    IsSweep M B' K₁ α' β a b where
  disk := hT.disk
  isOpen := hT.isOpen
  marked := (inter_subset_inter_left _ hB').trans h.marked
  left := hα'
  right := h.right
  inter := hinter
  closed := hT.closed
  crosses := by
    intro x hx hxa hxb
    exact hT.crosses x hx (by simp [hxa, hxb])
  diagram_left := hl
  diagram_right := hr

omit [T2Space S] in
/-- The first arc of a sweep misses the interior of the lens. -/
private theorem IsSweep.left_inter_interior {B K₀ α β : Set S} {a b : S}
    (_h : IsSweep M B K₀ α β a b) : α ∩ (B \ (α ∪ β)) = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_sdiff, mem_union, mem_empty_iff_false, iff_false, not_and]
  exact fun hx _ hn => hn (Or.inl hx)

omit [T2Space S] in
/-- The second arc of a sweep misses the interior of the lens. -/
private theorem IsSweep.right_inter_interior {B K₀ α β : Set S} {a b : S}
    (_h : IsSweep M B K₀ α β a b) : β ∩ (B \ (α ∪ β)) = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_sdiff, mem_union, mem_empty_iff_false, iff_false, not_and]
  exact fun hx _ hn => hn (Or.inr hx)

/-- The bigon step: an arc of `K₀` in the lens with both end points on `α` off the corners
gives a smaller sweep with the same value on the side of `α`. -/
private theorem IsSweep.exists_bigon_step (hN : IsStateSum M N) (hM : M.Finite)
    {D C B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) (hD : IsRoom M D C B (α ∪ β) {a, b})
    (hc : tangleCrossings M B (α ∪ β) K₀ = ∅) (hl : tangleLoops M B (α ∪ β) K₀ = ∅)
    {σ₀ : Set S} {u₀ v₀ : S} (hσ₀ : Jordan.IsArc σ₀ u₀ v₀) (hσ₀K : σ₀ ⊆ K₀ ∩ B)
    (hσ₀Γ : σ₀ ∩ (α ∪ β) = {u₀, v₀}) (hu₀ : u₀ ∈ α \ {a, b}) (hv₀ : v₀ ∈ α \ {a, b}) :
    ∃ α' B' : Set S, IsSweep M B' K₀ α' β a b ∧ IsRoom M D C B' (α' ∪ β) {a, b} ∧ B' ⊆ B ∧
      tangleCrossings M B' (α' ∪ β) K₀ = ∅ ∧ tangleLoops M B' (α' ∪ β) K₀ = ∅ ∧
      (K₀ ∩ (α' ∪ β)).ncard < (K₀ ∩ (α ∪ β)).ncard ∧ N (K₀ ∪ α) = N (K₀ ∪ α') := by
  classical
  have hT := h.isDiskTangle
  have haβ : a ∈ β := h.right.left_mem
  have hbβ : b ∈ β := h.right.right_mem
  have hu₀β : u₀ ∉ β := fun hu =>
    hu₀.2 (h.inter ▸ (⟨hu₀.1, hu⟩ : u₀ ∈ α ∩ β))
  have hv₀β : v₀ ∉ β := fun hv =>
    hv₀.2 (h.inter ▸ (⟨hv₀.1, hv⟩ : v₀ ∈ α ∩ β))
  -- the two discs cut off by `σ₀`
  obtain ⟨Γ₁, Γ₂, E₁, E₂, hΓ₁, hΓ₂, hΓu, hΓi, hE₁, hE₂, hEu, hEi, -, -⟩ :=
    h.disk.exists_isDisk_of_crosscut h.isOpen hσ₀ (fun x hx => (hσ₀K hx).2) hσ₀Γ
  -- the main step, for the side that misses `β`
  have key : ∀ Γ₀ Γ₀' E₀ E₀' : Set S, Jordan.IsArc Γ₀ u₀ v₀ → Γ₀ ∪ Γ₀' = α ∪ β →
      Γ₀ ∩ Γ₀' = {u₀, v₀} → IsDisk E₀ (σ₀ ∪ Γ₀) → IsDisk E₀' (σ₀ ∪ Γ₀') → E₀ ∪ E₀' = B →
      E₀ ∩ E₀' = σ₀ → β ∩ Γ₀ = ∅ →
      ∃ α' B' : Set S, IsSweep M B' K₀ α' β a b ∧ IsRoom M D C B' (α' ∪ β) {a, b} ∧ B' ⊆ B ∧
        tangleCrossings M B' (α' ∪ β) K₀ = ∅ ∧ tangleLoops M B' (α' ∪ β) K₀ = ∅ ∧
        (K₀ ∩ (α' ∪ β)).ncard < (K₀ ∩ (α ∪ β)).ncard ∧ N (K₀ ∪ α) = N (K₀ ∪ α') := by
    intro Γ₀ Γ₀' E₀ E₀' hΓ₀ hu hi hE₀ hE₀' hEu' hEi' hβΓ₀
    have hΓ₀Γ : Γ₀ ⊆ α ∪ β := hu ▸ subset_union_left
    have hΓ₀α : Γ₀ ⊆ α \ {a, b} := by
      intro x hx
      have hxβ : x ∉ β := fun hxβ => (hβΓ₀ ▸ (⟨hxβ, hx⟩ : x ∈ β ∩ Γ₀) : x ∈ (∅ : Set S))
      refine ⟨(hΓ₀Γ hx).resolve_right hxβ, ?_⟩
      rintro (rfl | rfl)
      · exact hxβ haβ
      · exact hxβ hbβ
    have hE₀B : E₀ ⊆ B := hEu' ▸ subset_union_left
    -- the corners are not in `E₀`
    have hcorner : ∀ c ∈ β, c ≠ u₀ → c ≠ v₀ → c ∉ E₀ := by
      intro c hcβ hcu hcv hcE
      have hcΓ₀ : c ∉ Γ₀ := fun hc' => (hβΓ₀ ▸ (⟨hcβ, hc'⟩ : c ∈ β ∩ Γ₀) : c ∈ (∅ : Set S))
      have hcΓ₀' : c ∈ Γ₀' := by
        have : c ∈ Γ₀ ∪ Γ₀' := hu ▸ (Or.inr hcβ : c ∈ α ∪ β)
        exact this.resolve_left hcΓ₀
      have hcE' : c ∈ E₀' := hE₀'.circle_subset_disc (Or.inr hcΓ₀')
      have hcσ : c ∈ σ₀ := hEi' ▸ (⟨hcE, hcE'⟩ : c ∈ E₀ ∩ E₀')
      have : c ∈ ({u₀, v₀} : Set S) := hσ₀Γ ▸ (⟨hcσ, Or.inr hcβ⟩ : c ∈ σ₀ ∩ (α ∪ β))
      rcases this with rfl | rfl
      · exact hcu rfl
      · exact hcv rfl
    have haE₀ : a ∉ E₀ := hcorner a haβ (fun e => hu₀β (e ▸ haβ)) (fun e => hv₀β (e ▸ haβ))
    have hbE₀ : b ∉ E₀ := hcorner b hbβ (fun e => hu₀β (e ▸ hbβ)) (fun e => hv₀β (e ▸ hbβ))
    have hE₀F : E₀ ∩ {a, b} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      rintro hx (rfl | rfl)
      · exact haE₀ hx
      · exact hbE₀ hx
    have hE₀M : E₀ ∩ M = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx hxM
      rcases h.marked ⟨hE₀B hx, hxM⟩ with rfl | rfl
      · exact haE₀ hx
      · exact hbE₀ hx
    -- an outermost arc
    obtain ⟨σ, Γ₁', E, u, v, hσ, hσK, hσΓ, hΓ₁', hΓ₁'sub, hE, hEE₀, hKE⟩ :=
      hT.exists_outermost_of
        (fun hT' hc' hl' hF' hx' hxF' _ => hT'.exists_isArc_of_mem hc' hl' hF' hx' hxF')
        hc hl hσ₀ hσ₀K hσ₀Γ hΓ₀ hΓ₀Γ hE₀ hE₀B hE₀F hE₀M
    have hEB : E ⊆ B := hEE₀.trans hE₀B
    have hEM : E ∩ M = ∅ := by
      rw [← subset_empty_iff, ← hE₀M]
      exact inter_subset_inter_left _ hEE₀
    have hΓ₁'α : Γ₁' ⊆ α \ {a, b} := hΓ₁'sub.trans hΓ₀α
    -- the bigon move
    have hσKB : σ ⊆ K₀ ∩ B := fun x hx => ⟨(hσK hx).1, hE₀B (hσK hx).2⟩
    have hΓ₁'Γ : Γ₁' ⊆ (α ∪ β) \ {a, b} := fun x hx => ⟨Or.inl (hΓ₁'α hx).1, (hΓ₁'α hx).2⟩
    obtain ⟨Γ', B', A', hT', hD', hB'B, hint, -, hA'Γ', hdiff, hKΓ', harc, -, hdiag, hval⟩ :=
      hT.exists_bigon_move_of_chart_of_model hD (subset_union_left : α ⊆ α ∪ β) h.diagram_left
        ⟨βᶜ, h.right.isClosed.isOpen_compl,
          fun x hx hxβ => (hΓ₁'α hx).2 (h.inter ▸ (⟨(hΓ₁'α hx).1, hxβ⟩ : x ∈ α ∩ β)),
          fun x hx => hx.1.resolve_right hx.2⟩
        hσ hσKB hσΓ hΓ₁' hE hEB
        (fun U hU hEU => hT.exists_bigon_chart hM hD hc hσ hσKB hσΓ hΓ₁' hΓ₁'Γ hE hEB hEM hKE hU hEU)
        (fun K K' e he hM' hout hK hK' hd hd' =>
          hN.eq_of_bigon_chart e he hM' hout hK hK' hd hd')
    have hA' : Jordan.IsArc A' a b := harc a b h.left
    -- the new boundary circle
    have hβsub : β \ {a, b} ⊆ Γ' \ A' := by
      rw [hdiff]
      intro x hx
      refine ⟨Or.inr hx.1, fun hxα => hx.2 (h.inter ▸ (⟨hxα, hx.1⟩ : x ∈ α ∩ β))⟩
    have hΓ'eq : Γ' = A' ∪ β := by
      apply Subset.antisymm
      · intro x hx
        by_cases hxA : x ∈ A'
        · exact Or.inl hxA
        · have : x ∈ (α ∪ β) \ α := hdiff ▸ (⟨hx, hxA⟩ : x ∈ Γ' \ A')
          exact Or.inr (this.1.resolve_left this.2)
      · rintro x (hx | hx)
        · exact hA'Γ' hx
        · by_cases hxab : x ∈ ({a, b} : Set S)
          · rcases hxab with rfl | rfl
            · exact hA'Γ' hA'.left_mem
            · exact hA'Γ' hA'.right_mem
          · exact (hβsub ⟨hx, hxab⟩).1
    have hinter : A' ∩ β = {a, b} := by
      apply Subset.antisymm
      · rintro x ⟨hxA, hxβ⟩
        by_contra hxab
        exact (hβsub ⟨hxβ, hxab⟩).2 hxA
      · rintro x (rfl | rfl)
        · exact ⟨hA'.left_mem, haβ⟩
        · exact ⟨hA'.right_mem, hbβ⟩
    subst hΓ'eq
    have hS' : IsSweep M B' K₀ A' β a b :=
      h.of_isDiskTangle hT' hB'B hA' hinter hdiag h.diagram_right
    refine ⟨A', B', hS', hD', hB'B, ?_, ?_, ?_, hval⟩
    · rw [← subset_empty_iff, ← hc]
      exact fun x hx => ⟨hint hx.1, hx.2⟩
    · rw [← subset_empty_iff, ← hl]
      exact fun J hJ => ⟨hJ.1, fun x hx => ⟨(hJ.2.1 hx).1, hint (hJ.2.1 hx).2⟩, hJ.2.2⟩
    · rw [hKΓ']
      have hu : u ∈ K₀ ∩ (α ∪ β) := by
        have hu' : u ∈ σ ∩ (α ∪ β) := hσΓ ▸ (Or.inl rfl : u ∈ ({u, v} : Set S))
        exact ⟨(hσK hu'.1).1, hu'.2⟩
      exact ncard_lt_ncard (sdiff_ssubset_left_iff.mpr ⟨u, hu, Or.inl rfl⟩) hT.finite_inter
  -- `β` is connected and misses the common end points, so it lies on one side
  have hβ₁₂ : β ∩ Γ₁ = ∅ ∨ β ∩ Γ₂ = ∅ := by
    by_contra hcon
    rw [not_or, ← Ne, ← Ne, ← nonempty_iff_ne_empty, ← nonempty_iff_ne_empty] at hcon
    have hpre := isPreconnected_closed_iff.mp h.right.isPreconnected Γ₁ Γ₂ hΓ₁.isClosed
      hΓ₂.isClosed (hΓu ▸ subset_union_right) hcon.1 hcon.2
    obtain ⟨x, hxβ, hx⟩ := hpre
    rw [hΓi] at hx
    rcases hx with rfl | rfl
    · exact hu₀β hxβ
    · exact hv₀β hxβ
  rcases hβ₁₂ with h1 | h2
  · exact key Γ₁ Γ₂ E₁ E₂ hΓ₁ hΓu hΓi hE₁ hE₂ hEu hEi h1
  · exact key Γ₂ Γ₁ E₂ E₁ hΓ₂ (by rw [union_comm]; exact hΓu) (by rw [inter_comm]; exact hΓi)
      hE₂ hE₁ (by rw [union_comm]; exact hEu) (by rw [inter_comm]; exact hEi) h2

/-- The sweep with free corners when `K₀` has neither crossings nor loops inside the lens:
induction on the number of points of `K₀` on the boundary of the lens. -/
private theorem IsStateSum.sweep_of_ends_aux₀ (hN : IsStateSum M N) (hM : M.Finite)
    {D C : Set S} {a b : S} :
    ∀ (n : ℕ) (B K₀ α β : Set S), IsSweep M B K₀ α β a b → IsRoom M D C B (α ∪ β) {a, b} →
      (∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) → (∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) →
      tangleCrossings M B (α ∪ β) K₀ = ∅ → tangleLoops M B (α ∪ β) K₀ = ∅ →
      (K₀ ∩ (α ∪ β)).ncard = n → N (K₀ ∪ α) = N (K₀ ∪ β) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B K₀ α β h hD ha hb hc hl hn
    have hsub : ∀ {B' : Set S} {c : S}, B' ⊆ B → (∃ U ∈ 𝓝 c, K₀ ∩ B ∩ U ⊆ {c}) →
        ∃ U ∈ 𝓝 c, K₀ ∩ B' ∩ U ⊆ {c} := by
      rintro B' c hB' ⟨U, hU, hUs⟩
      exact ⟨U, hU, fun y hy => hUs ⟨⟨hy.1.1, hB' hy.1.2⟩, hy.2⟩⟩
    by_cases hα : ∃ (σ : Set S) (u v : S), Jordan.IsArc σ u v ∧ σ ⊆ K₀ ∩ B ∧
        σ ∩ (α ∪ β) = {u, v} ∧ u ∈ α \ {a, b} ∧ v ∈ α \ {a, b}
    · obtain ⟨σ, u, v, hσ, hσK, hσΓ, hu, hv⟩ := hα
      obtain ⟨α', B', hS', hD', hB'B, hc', hl', hlt, hval⟩ :=
        h.exists_bigon_step hN hM hD hc hl hσ hσK hσΓ hu hv
      rw [hval]
      exact ih _ (hn ▸ hlt) B' K₀ α' β hS' hD' (hsub hB'B ha) (hsub hB'B hb) hc' hl' rfl
    by_cases hβ : ∃ (σ : Set S) (u v : S), Jordan.IsArc σ u v ∧ σ ⊆ K₀ ∩ B ∧
        σ ∩ (α ∪ β) = {u, v} ∧ u ∈ β \ {a, b} ∧ v ∈ β \ {a, b}
    · obtain ⟨σ, u, v, hσ, hσK, hσΓ, hu, hv⟩ := hβ
      have hD₂ : IsRoom M D C B (β ∪ α) {a, b} := by rw [union_comm]; exact hD
      have hc₂ : tangleCrossings M B (β ∪ α) K₀ = ∅ := by rw [union_comm]; exact hc
      have hl₂ : tangleLoops M B (β ∪ α) K₀ = ∅ := by rw [union_comm]; exact hl
      obtain ⟨β', B', hS', hD', hB'B, hc', hl', hlt, hval⟩ :=
        h.symm.exists_bigon_step hN hM hD₂ hc₂ hl₂ hσ hσK (by rw [union_comm]; exact hσΓ)
          hu hv
      rw [hval]
      have hlt' : (K₀ ∩ (β' ∪ α)).ncard < n := by
        rw [← hn, union_comm α β]
        exact hlt
      exact (ih _ hlt' B' K₀ β' α hS' hD' (hsub hB'B ha) (hsub hB'B hb) hc' hl' rfl).symm
    · -- every arc joins `α` to `β`: slide
      have hT := h.isDiskTangle
      refine hN.isotopy _ _ h.diagram_left h.diagram_right (h.ambientIsotopic hD hc ?_)
      intro x hx hxa hxb
      have hF : ∀ c ∈ ({a, b} : Set S), ∃ U ∈ 𝓝 c, K₀ ∩ B ∩ U ⊆ {c} := by
        rintro c (rfl | rfl)
        exacts [ha, hb]
      have hxF : x ∉ ({a, b} : Set S) := by
        rintro (rfl | rfl)
        exacts [hxa rfl, hxb rfl]
      rcases hT.exists_isArc_of_mem hc hl hF hx hxF with
        ⟨σ, u, v, hσ, hxσ, hσK, hσΓM, huF, hvF⟩ | ⟨J, q, -, -, hJK, hJM⟩
      · have huσ : u ∈ σ ∩ ((α ∪ β) ∪ M) := hσΓM ▸ (Or.inl rfl : u ∈ ({u, v} : Set S))
        have hvσ : v ∈ σ ∩ ((α ∪ β) ∪ M) := hσΓM ▸ (Or.inr rfl : v ∈ ({u, v} : Set S))
        have huΓ : u ∈ α ∪ β :=
          huσ.2.resolve_right fun huM => huF (h.marked ⟨(hσK huσ.1).2, huM⟩)
        have hvΓ : v ∈ α ∪ β :=
          hvσ.2.resolve_right fun hvM => hvF (h.marked ⟨(hσK hvσ.1).2, hvM⟩)
        have hσΓ : σ ∩ (α ∪ β) = {u, v} := by
          apply Subset.antisymm
          · intro y hy
            exact hσΓM ▸ (⟨hy.1, Or.inl hy.2⟩ : y ∈ σ ∩ ((α ∪ β) ∪ M))
          · rintro y (rfl | rfl)
            exacts [⟨huσ.1, huΓ⟩, ⟨hvσ.1, hvΓ⟩]
        rcases huΓ with huα | huβ <;> rcases hvΓ with hvα | hvβ
        · exact absurd ⟨σ, u, v, hσ, hσK, hσΓ, ⟨huα, huF⟩, ⟨hvα, hvF⟩⟩ hα
        · exact ⟨σ, u, v, hσ, hxσ, hσK, hσΓ, ⟨huα, huF⟩, ⟨hvβ, hvF⟩⟩
        · exact ⟨σ, v, u, hσ.symm, hxσ, hσK, by rw [pair_comm]; exact hσΓ, ⟨hvα, hvF⟩,
            ⟨huβ, huF⟩⟩
        · exact absurd ⟨σ, u, v, hσ, hσK, hσΓ, ⟨huβ, huF⟩, ⟨hvβ, hvF⟩⟩ hβ
      · exfalso
        have hq : q ∈ J ∩ M := hJM ▸ (rfl : q ∈ ({q} : Set S))
        have hqB := (hJK hq.1).2
        rcases h.marked ⟨hqB.1, hq.2⟩ with rfl | rfl
        · exact hqB.2 (Or.inl h.left.left_mem)
        · exact hqB.2 (Or.inl h.left.right_mem)

/-- The sweep with free corners when `K₀` has no crossing inside the lens: induction on the
number of loops of `K₀` inside the lens. -/
private theorem IsStateSum.sweep_of_ends_aux₁ (hN : IsStateSum M N) (hM : M.Finite)
    {D C : Set S} {a b : S} :
    ∀ (ℓ : ℕ) (B K₀ α β : Set S), IsSweep M B K₀ α β a b → IsRoom M D C B (α ∪ β) {a, b} →
      (∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) → (∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) →
      tangleCrossings M B (α ∪ β) K₀ = ∅ → (tangleLoops M B (α ∪ β) K₀).ncard = ℓ →
      N (K₀ ∪ α) = N (K₀ ∪ β) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro B K₀ α β h hD ha hb hc hℓ
    have hT := h.isDiskTangle
    by_cases hl : tangleLoops M B (α ∪ β) K₀ = ∅
    · exact hN.sweep_of_ends_aux₀ hM _ B K₀ α β h hD ha hb hc hl rfl
    · obtain ⟨J, E, hJ, hE, hEB, hKE, hT₁, hc₁, hlt, hdiag⟩ :=
        hT.exists_innermost_loop hc (nonempty_iff_ne_empty.mpr hl)
      have hEM : E ∩ M = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hx hxM
        have hxB := hEB hx
        rcases h.marked ⟨hxB.1, hxM⟩ with rfl | rfl
        · exact hxB.2 (Or.inl h.left.left_mem)
        · exact hxB.2 (Or.inl h.left.right_mem)
      have hKE' : K₀ ∩ E = J := hKE (by rw [inter_assoc, hEM, inter_empty])
      have hJK : J ⊆ K₀ := fun x hx => (hJ.2.1 hx).1
      have hloop : ∀ A : Set S, A ∩ (B \ (α ∪ β)) = ∅ → IsCurveDiagram M (K₀ ∪ A) →
          N (K₀ ∪ A) = (-2 : ℤ) • N (K₀ \ J ∪ A) := by
        intro A hA hAd
        refine hN.loop _ _ hAd (hdiag A hA hAd) ⟨E, J, hE, ?_, ?_, hEM, empty_inter _⟩
        · ext x
          constructor
          · rintro (hx | hx)
            · by_cases hxJ : x ∈ J
              · exact Or.inr hxJ
              · exact Or.inl (Or.inl ⟨hx, hxJ⟩)
            · exact Or.inl (Or.inr hx)
          · rintro ((hx | hx) | hx)
            · exact Or.inl hx.1
            · exact Or.inr hx
            · exact Or.inl (hJK hx)
        · ext x
          simp only [mem_inter_iff, mem_union, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
          rintro hxE (hx | hx)
          · exact hx.2 (hKE' ▸ (⟨hx.1, hxE⟩ : x ∈ K₀ ∩ E))
          · exact (hA ▸ (⟨hx, hEB hxE⟩ : x ∈ A ∩ (B \ (α ∪ β))) : x ∈ (∅ : Set S))
      have hAα := h.left_inter_interior
      have hAβ := h.right_inter_interior
      have hS₁ : IsSweep M B (K₀ \ J) α β a b :=
        h.of_isDiskTangle hT₁ Subset.rfl h.left h.inter (hdiag α hAα h.diagram_left)
          (hdiag β hAβ h.diagram_right)
      have hcor : ∀ {c : S}, (∃ U ∈ 𝓝 c, K₀ ∩ B ∩ U ⊆ {c}) →
          ∃ U ∈ 𝓝 c, K₀ \ J ∩ B ∩ U ⊆ {c} := by
        rintro c ⟨U, hU, hUs⟩
        exact ⟨U, hU, fun y hy => hUs ⟨⟨hy.1.1.1, hy.1.2⟩, hy.2⟩⟩
      rw [hloop α hAα h.diagram_left, hloop β hAβ h.diagram_right,
        ih _ (hℓ ▸ hlt) B (K₀ \ J) α β hS₁ hD (hcor ha) (hcor hb) hc₁ rfl]

/-- **The sweep with free corners.**  A state sum does not change when the arc `α` of a diagram is swept to the arc `β` across a lens `B` with room, the
rest `K₀` of the diagram crossing the two arcs transversally, if `K₀` does not enter the lens at
its two corners `a`, `b`.  Induction on the number of crossings of `K₀` inside the lens. -/
theorem IsStateSum.sweep_of_ends (hN : IsStateSum M N) (hM : M.Finite) {D C B K₀ α β : Set S}
    {a b : S} (h : IsSweep M B K₀ α β a b) (hD : IsRoom M D C B (α ∪ β) {a, b})
    (ha : ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) (hb : ∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) :
    N (K₀ ∪ α) = N (K₀ ∪ β) := by
  suffices H : ∀ (c : ℕ) (K₀ : Set S), IsSweep M B K₀ α β a b →
      (∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) → (∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) →
      (tangleCrossings M B (α ∪ β) K₀).ncard = c → N (K₀ ∪ α) = N (K₀ ∪ β) from
    H _ K₀ h ha hb rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K₀ h ha hb hc
    have hT := h.isDiskTangle
    by_cases hc0 : tangleCrossings M B (α ∪ β) K₀ = ∅
    · exact hN.sweep_of_ends_aux₁ hM _ B K₀ α β h hD ha hb hc0 rfl
    · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hc0
      obtain ⟨K₁, K₂, Q, hQ, hQB, h₁, h₂, hT₁, hT₂, hlt₁, hlt₂, hres⟩ :=
        hT.exists_resolution hM.isClosed hx
      have hAα := h.left_inter_interior
      have hAβ := h.right_inter_interior
      obtain ⟨hdα₁, hdα₂, hresα⟩ := hres α hAα h.diagram_left
      obtain ⟨hdβ₁, hdβ₂, hresβ⟩ := hres β hAβ h.diagram_right
      have hS₁ : IsSweep M B K₁ α β a b :=
        h.of_isDiskTangle hT₁ Subset.rfl h.left h.inter hdα₁ hdβ₁
      have hS₂ : IsSweep M B K₂ α β a b :=
        h.of_isDiskTangle hT₂ Subset.rfl h.left h.inter hdα₂ hdβ₂
      have hcor : ∀ (K' : Set S) (c : S), K' \ Q = K₀ \ Q → c ∈ α ∪ β →
          (∃ U ∈ 𝓝 c, K₀ ∩ B ∩ U ⊆ {c}) → ∃ U ∈ 𝓝 c, K' ∩ B ∩ U ⊆ {c} := by
        rintro K' c hK' hcΓ ⟨U, hU, hUs⟩
        refine ⟨U ∩ Qᶜ, Filter.inter_mem hU
          (hQ.isClosed.isOpen_compl.mem_nhds fun hcQ => (hQB hcQ).2 hcΓ), ?_⟩
        rintro y ⟨⟨hyK', hyB⟩, hyU, hyQ⟩
        have hy : y ∈ K₀ \ Q := hK' ▸ (⟨hyK', hyQ⟩ : y ∈ K' \ Q)
        exact hUs ⟨⟨hy.1, hyB⟩, hyU⟩
      have haΓ : a ∈ α ∪ β := Or.inl h.left.left_mem
      have hbΓ : b ∈ α ∪ β := Or.inl h.left.right_mem
      rw [hN.resolution _ _ _ _ h.diagram_left hdα₁ hdα₂ hresα,
        hN.resolution _ _ _ _ h.diagram_right hdβ₁ hdβ₂ hresβ,
        ih _ (hc ▸ hlt₁) K₁ hS₁ (hcor K₁ a h₁ haΓ ha) (hcor K₁ b h₁ hbΓ hb) rfl,
        ih _ (hc ▸ hlt₂) K₂ hS₂ (hcor K₂ a h₂ haΓ ha) (hcor K₂ b h₂ hbΓ hb) rfl]

/-- **The sweep across an empty lens.**  A state sum does not change when the arc `α` of a
diagram is swept to the arc `β` across a lens that the rest `K₀` of the diagram meets at most in
its two corners: the two diagrams are ambient isotopic. -/
theorem IsStateSum.sweep_of_inter_subset (hN : IsStateSum M N) (hM : M.Finite)
    {B K₀ α β : Set S} {a b : S} (h : IsSweep M B K₀ α β a b) (hKB : K₀ ∩ B ⊆ {a, b}) :
    N (K₀ ∪ α) = N (K₀ ∪ β) := by
  obtain ⟨D, C, hD⟩ := h.exists_isRoom hM
  refine hN.isotopy _ _ h.diagram_left h.diagram_right (h.ambientIsotopic hD ?_ ?_)
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxB, -, hx⟩
    have hxK : x ∈ K₀ := hx.mem_of_zero_mem (Or.inl Complex.zero_re)
    rcases hKB ⟨hxK, hxB.1⟩ with rfl | rfl
    · exact hxB.2 (Or.inl h.left.left_mem)
    · exact hxB.2 (Or.inl h.left.right_mem)
  · intro x hx hxa hxb
    rcases hKB hx with rfl | rfl
    exacts [absurd rfl hxa, absurd rfl hxb]

end MarkedSurface
