/-
Totally branched completions as manifolds.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.FlatTubes
import Canon.Lemmas.TopManifold.Boundary

/-!
# Totally branched completions are manifolds

The completion of a totally branched covering with finitely many sheets along a proper
two-dimensional submanifold `Z` of a compact topological four-manifold is a compact topological
four-manifold.  Its boundary lies over the boundary, and the branch set is again a proper
submanifold.

## Main results

* `FarTopology.CG.compactSpace_completion`: compactness.
* `FarTopology.CG.IsTotallyBranched.isTopologicalManifold`: the completion is a manifold.
* `FarTopology.CG.IsTotallyBranched.mem_boundary_iff`: its boundary.
-/

open Set Metric Topology Function CassonGordon TopManifold Filter

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : Type} [TopologicalSpace E]
  {p : E → ↥Zᶜ}

/-- Over a closed set the open part of the completion is the covering. -/
theorem isOpenEmbedding_cover (hZ : IsClosed Z) (hp : IsCoveringMap p) :
    IsLocalHomeomorph fun a : E => (p a : X) :=
  hZ.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hp.isLocalHomeomorph

/-- **Compactness.**  The completion of a covering with finite fibres of the complement of a
closed set of a compact Hausdorff space is compact. -/
theorem compactSpace_completion [CompactSpace X] [T2Space X] (hZ : IsClosed Z)
    (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y})) : CompactSpace (Completion p) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun u _ => ?_⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (u.map Completion.proj) (by simp)
  rw [Ultrafilter.coe_map] at hx
  by_cases hxZ : x ∈ Z
  · refine ⟨Completion.ofBranch ⟨x, hxZ⟩, mem_univ _, ?_⟩
    rw [Completion.nhds_ofBranch]
    exact Filter.map_le_iff_le_comap.1 hx
  · obtain ⟨U, hxU, hUo, -, H, hH⟩ := (hp ⟨x, hxZ⟩).2
    obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.1 hUo
    obtain ⟨K, hKx, hKW, hK⟩ := local_compact_nhds
      ((hWo.inter hZ.isOpen_compl).mem_nhds ⟨(hWU.symm ▸ hxU : (⟨x, hxZ⟩ : ↥Zᶜ) ∈
        Subtype.val ⁻¹' W), hxZ⟩)
    have : Finite ↥(p ⁻¹' {⟨x, hxZ⟩}) := hfin _
    let K' : Set U := (fun z : U => (z.1 : X)) ⁻¹' K
    have hK' : IsCompact K' := by
      refine IsEmbedding.isCompact_iff
        (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) |>.2 ?_
      convert hK using 1
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · exact ⟨⟨⟨z, (hKW hz).2⟩, by rw [← hWU]; exact (hKW hz).1⟩, hz, rfl⟩
    have hcpt : IsCompact (Completion.ofCover (p := p) '' ((fun b => (p b : X)) ⁻¹' K)) := by
      refine IsCompact.image ?_ (Completion.isOpenEmbedding_ofCover hp.continuous).continuous
      have h := ((hK'.prod isCompact_univ).image H.symm.continuous).image continuous_subtype_val
      convert h using 1
      ext b
      constructor
      · intro hb
        have hbU : p b ∈ U := by rw [← hWU]; exact (hKW hb).1
        refine ⟨⟨b, hbU⟩, ⟨H ⟨b, hbU⟩, ⟨?_, mem_univ _⟩, H.symm_apply_apply _⟩, rfl⟩
        show ((H ⟨b, hbU⟩).1.1 : X) ∈ K
        rw [hH]
        exact hb
      · rintro ⟨_, ⟨⟨z, i⟩, ⟨hz, -⟩, rfl⟩, rfl⟩
        show (p (H.symm (z, i)).1 : X) ∈ K
        rw [← hH (H.symm (z, i)), H.apply_symm_apply]
        exact hz
    have hmem : Completion.ofCover (p := p) '' ((fun b => (p b : X)) ⁻¹' K) ∈ u := by
      refine mem_of_superset
        (inter_mem (hx hKx) (hx (hZ.isOpen_compl.mem_nhds hxZ))) fun v hv => ?_
      obtain ⟨b, rfl⟩ := Completion.exists_ofCover_of_proj_notMem (u := v) hv.2
      exact ⟨b, hv.1, rfl⟩
    obtain ⟨v, -, hv⟩ := hcpt.ultrafilter_le_nhds u (le_principal_iff.2 hmem)
    exact ⟨v, mem_univ _, hv⟩

/-- Off the branch set a point of the completion has the charts of its image. -/
theorem exists_chart_ofCover {H : Type} [TopologicalSpace H] (hZ : IsClosed Z)
    (hp : IsCoveringMap p) (a : E) (Φ : OpenPartialHomeomorph X H) (hΦ : (p a : X) ∈ Φ.source) :
    ∃ Φ' : OpenPartialHomeomorph (Completion p) H, Completion.ofCover a ∈ Φ'.source ∧
      Φ' (Completion.ofCover a) = Φ (p a) := by
  obtain ⟨e, ha, he⟩ := isOpenEmbedding_cover hZ hp a
  have : Nonempty E := ⟨a⟩
  have hι := Completion.isOpenEmbedding_ofCover (p := p) hp.continuous
  have hinv : (hι.toOpenPartialHomeomorph _).symm (Completion.ofCover a) = a :=
    (hι.toOpenPartialHomeomorph _).left_inv (mem_univ a)
  have hea : e a = (p a : X) := by rw [← he]
  refine ⟨(hι.toOpenPartialHomeomorph _).symm.trans (e.trans Φ), ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage, hinv, hea]
    exact ⟨mem_range_self a, ha, hΦ⟩
  · simp only [OpenPartialHomeomorph.coe_trans, comp_apply, hinv, hea]

variable {T : E ≃ₜ E} {n : ℕ}

/-- Every point of the completion has a chart of the kind of its image. -/
theorem IsTotallyBranched.exists_chart_iff (h : IsTotallyBranched p T) (hp : IsCoveringMap p)
    (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) (hX : IsTopologicalManifold 4 X)
    (hS : IsProperSubmanifold 4 2 Z) (v : Completion p) :
    (Completion.proj v ∈ boundary 4 X ∧ ∃ Φ : OpenPartialHomeomorph (Completion p)
        (EuclideanHalfSpace 4), v ∈ Φ.source ∧ (Φ v).1 0 = 0) ∨
      (Completion.proj v ∉ boundary 4 X ∧ ∃ Φ : OpenPartialHomeomorph (Completion p)
        (EuclideanSpace ℝ (Fin 4)), v ∈ Φ.source) := by
  rcases Completion.exists_eq v with ⟨a, rfl⟩ | ⟨z, rfl⟩
  · rcases hX.2.2 (p a) with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
    · obtain ⟨Φ', hΦ', -⟩ := exists_chart_ofCover hS.2.1 hp a Φ hΦ
      exact Or.inr ⟨notMem_boundary_of_mem_source Φ hΦ, Φ', hΦ'⟩
    · obtain ⟨Φ', hΦ', h'⟩ := exists_chart_ofCover hS.2.1 hp a Φ hΦ
      exact Or.inl ⟨⟨Φ, hΦ, h0⟩, Φ', hΦ', by rw [h']; exact h0⟩
  · rcases hS.2.2 z z.2 with hf | hb
    · obtain ⟨Φ, hΦ, -⟩ := h.hasFlatChartAt hp hn hcard z hf
      exact Or.inr ⟨notMem_boundary_of_mem_source _ hf.choose_spec.1, Φ, hΦ⟩
    · obtain ⟨-, Φ, hΦ, h0, -⟩ := h.hasBoundaryChartAt hp hn hcard z hb
      obtain ⟨-, Ψ, hΨ, hΨ0, -⟩ := hb
      exact Or.inl ⟨⟨Ψ, hΨ, hΨ0⟩, Φ, hΦ, h0⟩

/-- **The boundary of the completion lies over the boundary.** -/
theorem IsTotallyBranched.mem_boundary_iff (h : IsTotallyBranched p T) (hp : IsCoveringMap p)
    (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) (hX : IsTopologicalManifold 4 X)
    (hS : IsProperSubmanifold 4 2 Z) (v : Completion p) :
    v ∈ boundary 4 (Completion p) ↔ Completion.proj v ∈ boundary 4 X := by
  rcases h.exists_chart_iff hp hn hcard hX hS v with ⟨hv, Φ, hΦ, h0⟩ | ⟨hv, Φ, hΦ⟩
  · exact iff_of_true ⟨Φ, hΦ, h0⟩ hv
  · exact iff_of_false (notMem_boundary_of_mem_source Φ hΦ) hv

/-- **The completion is a compact manifold.** -/
theorem IsTotallyBranched.isTopologicalManifold [CompactSpace X] (h : IsTotallyBranched p T)
    (hp : IsCoveringMap p) (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n)
    (hX : IsTopologicalManifold 4 X) (hS : IsProperSubmanifold 4 2 Z) :
    IsTopologicalManifold 4 (Completion p) := by
  have := hX.2.1
  have := hX.1
  have : T2Space E := hp.t2Space
  have : T2Space (Completion p) := Completion.t2Space
  have : CompactSpace (Completion p) := compactSpace_completion hS.2.1 hp fun y =>
    (Nat.card_pos_iff.1 (hcard y ▸ hn)).2
  have hloc : ∀ v : Completion p, ∃ U : Set (Completion p), IsOpen U ∧ v ∈ U ∧
      SecondCountableTopology U := fun v => by
    rcases h.exists_chart_iff hp hn hcard hX hS v with ⟨-, Φ, hΦ, -⟩ | ⟨-, Φ, hΦ⟩
    · have : SecondCountableTopology (EuclideanHalfSpace 4) :=
        TopologicalSpace.Subtype.secondCountableTopology _
      exact ⟨_, Φ.open_source, hΦ,
        Φ.toHomeomorphSourceTarget.isInducing.secondCountableTopology⟩
    · exact ⟨_, Φ.open_source, hΦ,
        Φ.toHomeomorphSourceTarget.isInducing.secondCountableTopology⟩
  choose U hUo hUv hUs using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun v _ => mem_iUnion.2 ⟨v, hUv v⟩
  have : SecondCountableTopology (Completion p) :=
    TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun v : ↥t => U v)
      (fun v => hUo v) (eq_univ_of_forall fun v => by
        obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.1 (ht (mem_univ v))
        exact mem_iUnion.2 ⟨⟨w, hw⟩, hvw⟩)
  refine ⟨inferInstance, inferInstance, fun v => ?_⟩
  rcases h.exists_chart_iff hp hn hcard hX hS v with ⟨-, Φ, hΦ, h0⟩ | ⟨-, Φ, hΦ⟩
  · exact Or.inr ⟨inferInstance, Φ, hΦ, h0⟩
  · exact Or.inl ⟨Φ, hΦ⟩

end FarTopology.CG
