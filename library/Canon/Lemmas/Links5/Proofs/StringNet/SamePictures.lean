/-
Graphs that are equal up to their numbering and their parameters have the same pictures.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr
import Canon.Lemmas.Links5.Proofs.StringNet.Occurs

/-!
# Graphs with the same pictures

The part of a graph in a disc is a sliced picture. Graphs that are equal up to the numbering of
their vertices and edges and up to the parameters of the edges have the same pictures.

## Main results

* `Links5.StringNet.presents_of_agreeOutside`: the pictures of one graph are those of the other.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (GraphData)
open BordismPresentation.StringNets (exists_germ_extension)
open Canon.StringNet (SlicedNet unitSquare)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] {D D' : GraphData C S}

/-- A graph has the pictures of each graph that is equal up to the numbering and the parameters. -/
theorem presents_of_agreeOutside
    (hD' : ∀ {e e' : Fin D'.numEdges} {τ τ' : ℝ}, τ ∈ Ioo (0 : ℝ) 1 → τ' ∈ Icc (0 : ℝ) 1 →
      D'.edge e τ = D'.edge e' τ' → e' = e ∧ τ' = τ) (ha : D.AgreeOutside D' ∅) {h : ℂ → S}
    {L : List (C × Bool)} {N : SlicedNet C L} (hN : (topData D).Presents h N) :
    (topData D').Presents h N := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun s hs => ?_, fun e t ht het => ?_, fun w hw => ?_, fun v hv => ?_⟩
  · obtain ⟨e, φ, hc, hφ, hφc, hφm, he⟩ := hN.segment s hs
    obtain ⟨e', ψ, hc', hψ, hψc, hψm, he'⟩ := ha.1.1 e _ (hφm h0) _ (hφm h1) (hφ h0 h1 one_pos)
      fun _ _ => notMem_empty _
    have hm : MapsTo φ (Icc 0 1) (Icc (φ 0) (φ 1)) := fun t ht =>
      ⟨hφ.monotoneOn h0 ht ht.1, hφ.monotoneOn ht h1 ht.2⟩
    exact ⟨e', ψ ∘ φ, hc.trans hc'.symm, hψ.comp hφ hm, hψc.comp hφc hm, hψm.comp hm, fun t ht =>
      (he' _ (hm ht)).trans (he t ht)⟩
  · obtain ⟨e', ψ, -, -, -, hψm, he'⟩ := ha.2.1 e 0 h0 1 h1 one_pos fun _ _ => notMem_empty _
    have := hN.edge_mem e' (ψ t) (hψm ht)
    rw [show (topData D).edge e' (ψ t) = (topData D').edge e t from he' t ht] at this
    exact this het
  · obtain ⟨v, hv, he, hc, hl⟩ := hN.vertex w hw
    obtain ⟨v', hv', he', hc', hg⟩ := (occursOutside_topData ha.1).2 v (notMem_empty _)
    refine ⟨v', hv'.trans hv, he'.symm.trans he, ?_, fun i => ?_⟩
    · rw [← hc', Category.assoc, eqToHom_trans]
      exact hc
    obtain ⟨a, φ, hai, ⟨hac, hφ, hφc, hφm, hφe⟩, hφ0⟩ := hl i
    obtain ⟨a', hai', ε, hε, ψ, hψ0, -, hψc, hψm, hψg⟩ := hg i a hai
    obtain ⟨hcol, hside⟩ : D.colour a.1 = D'.colour a'.1 ∧ a.2 = a'.2 := by
      have := congrArg (·[i.1]?) he'
      simp only [List.getElem?_map, hai, hai'] at this
      exact Prod.ext_iff.1 (Option.some.inj this)
    obtain ⟨e, β⟩ := a
    obtain ⟨e', β'⟩ := a'
    obtain rfl : β = β' := hside
    have hlt := hφ h0 h1 one_pos
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, φ 0 ≤ φ t ∧ φ t ≤ φ 1 := fun t ht =>
      ⟨hφ.monotoneOn h0 ht ht.1, hφ.monotoneOn ht h1 ht.2⟩
    cases β with
    | true =>
      have hφ0 : φ 0 = 0 := hφ0
      obtain ⟨χ, χ0, hχ, hχc, hχm, hχe⟩ := exists_germ_extension hD' ha.1 (a := (e, true))
        (a' := (e', true)) rfl ⟨hφ0 ▸ hlt, (hφm h1).2⟩ (fun _ _ => notMem_empty _) hε hψ0 hψc hψm
        hψg
      have hm' : MapsTo φ (Icc 0 1) (Icc 0 (φ 1)) := fun t ht => ⟨hφ0 ▸ (hm t ht).1, (hm t ht).2⟩
      exact ⟨(e', true), χ ∘ φ, hai', ⟨hac.trans hcol, hχ.comp hφ hm', hχc.comp hφc hm',
        hχm.comp hm', fun t ht => (hχe _ (hm' ht)).trans (hφe t ht)⟩, by simp [hφ0, χ0]⟩
    | false =>
      have hφ1 : φ 1 = 1 := hφ0
      obtain ⟨χ, χ0, hχ, hχc, hχm, hχe⟩ := exists_germ_extension hD' ha.1 (a := (e, false))
        (a' := (e', false)) rfl (r := 1 - φ 0) ⟨sub_pos.2 (hφ1 ▸ hlt), sub_le_self _ (hφm h0).1⟩
        (fun _ _ => notMem_empty _) hε hψ0 hψc hψm hψg
      have hm' : MapsTo (fun t => 1 - φ t) (Icc 0 1) (Icc 0 (1 - φ 0)) := fun t ht =>
        ⟨sub_nonneg.2 (hφ1 ▸ (hm t ht).2), sub_le_sub_left (hm t ht).1 1⟩
      refine ⟨(e', false), fun t => 1 - χ (1 - φ t), hai', ⟨hac.trans hcol, fun x hx y hy hxy => ?_,
        continuousOn_const.sub (hχc.comp (continuousOn_const.sub hφc) hm'), fun t ht => ?_,
        fun t ht => (hχe _ (hm' ht)).trans ((congrArg (D.edge e) (sub_sub_cancel 1 (φ t))).trans
          (hφe t ht))⟩, by simp [hφ1, χ0]⟩
      · exact sub_lt_sub_left (hχ (hm' hy) (hm' hx) (sub_lt_sub_left (hφ hx hy hxy) 1)) 1
      · exact ⟨sub_nonneg.2 (hχm (hm' ht)).2, sub_le_self _ (hχm (hm' ht)).1⟩
  · obtain ⟨v', hv', -⟩ := ha.2.2 v (notMem_empty _)
    obtain ⟨w, hw, hwv⟩ := hN.vertex_mem v' (mem_of_eq_of_mem hv' hv)
    exact ⟨w, hw, hv'.symm.trans hwv⟩

end Links5.StringNet

end
