/-
Controlled extensions over unions of compact sets.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Controlled.Remainder

/-!
# Controlled extensions over unions

If extensions are controlled near every point of an open set, then they are controlled over all
its compact subsets: a controlled flow of one piece leaves an isotopy which is again short and
which has a margin around the old fixed set and around the piece.

## Main results

* `Topology.ControlledOn.union`: two pieces.
* `Topology.controlledExtensionIn_of_local`: finitely many pieces.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

open PartialFamily

variable {Y : ConicallySmoothStratifiedSpace}

/-- **Controlled extensions glue.** -/
theorem ControlledOn.union {P P' Q O₁ O₀ : Set Y.carrier} (hP' : ControlledOn Y P' O₁)
    (hQ : ControlledOn Y Q O₁) (hP : IsCompact P) (hP'c : IsCompact P') (hPP' : P ⊆ interior P')
    (hQc : IsCompact Q) (hO₁c : IsCompact (closure O₁))
    (hO₀ : IsOpen O₀) (hO₁₀ : closure O₁ ⊆ O₀) : ControlledOn Y (P ∪ Q) O₀ := by
  intro Vρ hρ Vε hε
  obtain ⟨Vρ', hρ', hrem⟩ := exists_margin_remainder hO₁c hO₀ hO₁₀ hρ
  obtain ⟨W, hW, hWε⟩ := exists_nhdsSet_diagonal_comp hO₁c hε
  have hPm : Pᶜ ×ˢ univ ∪ univ ×ˢ interior P' ∈ 𝓝ˢ (diagonal Y.carrier) :=
    ((hP.isClosed.isOpen_compl.prod isOpen_univ).union
      (isOpen_univ.prod isOpen_interior)).mem_nhdsSet.2 (by
        rintro ⟨y, y'⟩ (rfl : y = y')
        exact (em (y ∈ P)).symm.imp (⟨·, trivial⟩) fun hy => ⟨trivial, hPP' hy⟩)
  obtain ⟨V₂, hV₂, hsolQ⟩ := hQ _ (inter_mem hρ' hPm) W hW
  obtain ⟨Vδ, hδ, hflowP⟩ := hrem P' hP'c hP' (W ∩ V₂) (inter_mem hW hV₂)
  refine ⟨Vδ, hδ, fun E _ _ _ H U C A hH hU hsh hC hCU hA hHA hm => ?_⟩
  obtain ⟨U', Φ, hU', hCU', hΦ, hΦW, hR₀, hRsh, hR, hmR⟩ :=
    hflowP E H U C A hH hU hsh hC (hCU.trans (prod_mono_right (subset_univ _))) hA hHA hm
  have hPP : P ⊆ P' := hPP'.trans interior_subset
  have hCP : C ∩ univ ×ˢ P ⊆ U' ×ˢ P' := fun z hz => ⟨(hCU' hz.1).1, hPP hz.2.2⟩
  obtain ⟨Ψ, hΨ, hΨW⟩ := hsolQ E (H.clamp.remainder Φ) U' (C ∩ univ ×ˢ Q) (A ∪ C ∩ univ ×ˢ P)
    hR₀ hU' (hRsh.mono subset_rfl subset_rfl inter_subset_right)
    (hC.inter_right (isClosed_univ.prod hQc.isClosed)) (fun z hz => ⟨(hCU' hz.1).1, hz.2.2⟩)
    (hA.union (hC.isClosed.inter (isClosed_univ.prod hP.isClosed)))
    (hR.mono (union_subset_union subset_rfl hCP)) (by
      rintro z (hz | hz) hzU y hy hzy
      · exact hmR z hz hzU y hy hzy.1
      · exact (hR (z.1, y) (Or.inr ⟨hzU, interior_subset
          (hzy.2.resolve_left fun h => h.1 hz.2.2).2⟩)).mono fun w hw τ _ => (hw τ).2)
  obtain ⟨Ψ', hΨ', hΨ'ε⟩ := Solves.exists_union_controlled (subset_closure.trans hO₁₀) hε hWε
    { hΦ with exact_near := fun z hz => hΦ.exact_near z ⟨hz.1, trivial, hPP hz.2.2⟩ }
    (fun w => (hΦW w).1) hΨ hΨW
  refine ⟨Ψ', hΨ'.mono (fun z hz => ?_) subset_rfl subset_rfl, hΨ'ε⟩
  exact (hCU hz).2.imp (fun h => ⟨hz, trivial, h⟩) fun h => ⟨hz, trivial, h⟩

/-- **From local control to control over compact sets.** -/
theorem controlledExtensionIn_of_local {O : Set Y.carrier}
    (h : ∀ y ∈ O, ∃ N ∈ 𝓝 y, ∀ C₀ O₀ : Set Y.carrier, IsCompact C₀ → IsOpen O₀ → C₀ ⊆ O₀ →
      IsCompact (closure O₀) → closure O₀ ⊆ N → ControlledOn Y C₀ O₀) :
    ControlledExtensionIn Y O := by
  classical
  have := Y.weaklyLocallyCompactSpace
  choose! N hN hctrl using h
  intro C₀ O₀ hC₀ hO₀ hCO _ hO₀O
  suffices hind : ∀ u : Finset Y.carrier, ↑u ⊆ O → ∀ C' O' : Set Y.carrier, IsCompact C' →
      IsOpen O' → C' ⊆ O' → C' ⊆ (⋃ y ∈ u, interior (N y)) → ControlledOn Y C' O' by
    obtain ⟨u, hu, hcov⟩ := hC₀.elim_nhds_subcover (fun y => interior (N y))
      fun y hy => interior_mem_nhds.2 (hN y (hO₀O (subset_closure (hCO hy))))
    exact hind u (fun y hy => hO₀O (subset_closure (hCO (hu y hy)))) C₀ O₀ hC₀ hO₀ hCO hcov
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro _ C' O' _ _ _ hsub
    rw [subset_empty_iff.1 (hsub.trans (by simp))]
    exact controlledOn_empty O'
  | insert a u ha ih =>
    intro hu C' O' hC' hO' hC'O' hsub
    rw [Finset.coe_insert, insert_subset_iff] at hu
    rw [Finset.set_biUnion_insert] at hsub
    obtain ⟨P, Q, hP, hQ, hPa, hQu, rfl⟩ := hC'.binary_compact_cover isOpen_interior
      (isOpen_biUnion fun y _ => isOpen_interior) hsub
    obtain ⟨O₁, hO₁, hsubO₁, hO₁O', hO₁c⟩ :=
      exists_open_between_and_isCompact_closure hC' hO' hC'O'
    obtain ⟨O₂, hO₂, hPO₂, hO₂sub, hO₂c⟩ := exists_open_between_and_isCompact_closure hP
      (hO₁.inter (isOpen_interior (s := N a)))
      fun y hy => ⟨hsubO₁ (Or.inl hy), hPa hy⟩
    obtain ⟨P', hP', hPP', hP'O₂⟩ := exists_compact_between hP hO₂ hPO₂
    exact ((hctrl a hu.1 P' O₂ hP' hO₂ hP'O₂ hO₂c
      (hO₂sub.trans (inter_subset_right.trans interior_subset))).mono subset_rfl
        (subset_closure.trans (hO₂sub.trans inter_subset_left))).union
      (ih hu.2 Q O₁ hQ hO₁ (fun y hy => hsubO₁ (Or.inr hy)) hQu) hP hP' hPP' hQ hO₁c hO'
      hO₁O'

end Topology
