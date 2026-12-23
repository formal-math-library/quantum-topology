/-
From local extensions of short isotopies to extensions over compact sets.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Scale

/-!
# Short isotopies over compact sets

If short isotopies extend near each point, then so they do over every compact set: a flow of one
piece leaves an isotopy over the next, again short for short time.

## Main definitions

* `Topology.LocallyExtendable Y O`: short isotopies extend near every point over `O`, uniformly
  in compact sets of parameters.

## Main results

* `Topology.LocallyExtendable.exists_short_solution`, `.exists_short_flows`.
-/

open Set Filter

noncomputable section

namespace Topology

open PartialFamily

/-- Short isotopies extend near every point over `O`: for a compact set `K` of parameters and a
point `y`, near which the isotopies are defined at time zero, there is a product neighbourhood of
`K × {y}` on whose compact subsets every isotopy is solved inside `W` for a short time. -/
def LocallyExtendable (Y : ConicallySmoothStratifiedSpace) (O : Set Y.carrier) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (K : Set E)
    (y : Y.carrier) (W S : Set (E × Y.carrier)), IsCompact K → IsOpen W → IsOpen S →
    W ⊆ univ ×ˢ O → (∀ e ∈ K, (e, y) ∈ W ∩ S) →
      ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ N ∈ 𝓝 y,
        ∀ (H : PartialFamily (ℝ × E) Y) (C A : Set (E × Y.carrier)),
          H.StartsAtId → S ⊆ H.sourceAtZero → IsCompact C → C ⊆ U ×ˢ N → IsClosed A →
            H.FixedNear A → ∃ T ∈ Ioc (0 : ℝ) 1, ∃ Ψ, (H.scale T).Solves Ψ C W A

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : ConicallySmoothStratifiedSpace} {O : Set Y.carrier}

/-- Near every point short isotopies have flows. -/
theorem LocallyExtendable.exists_flows_nhds (hO : LocallyExtendable Y O) {z : E × Y.carrier}
    {W S : Set (E × Y.carrier)} (hW : IsOpen W) (hS : IsOpen S) (hWO : W ⊆ univ ×ˢ O)
    (hz : z ∈ W ∩ S) :
    ∃ N ∈ 𝓝 z, ∀ (H : PartialFamily (ℝ × E) Y) (C A : Set (E × Y.carrier)), H.StartsAtId →
      S ⊆ H.sourceAtZero → IsCompact C → C ⊆ N → IsClosed A → H.FixedNear A →
        ∃ T ∈ Ioc (0 : ℝ) 1, ∃ Φ, (H.scale T).Flows Φ C W A := by
  obtain ⟨U, hU, hKU, N, hN, hUN⟩ := hO (ℝ × E) (Icc (0 : ℝ) 1 ×ˢ {z.1}) z.2
    ((fun w => (w.1.2, w.2)) ⁻¹' W) ((fun w => (w.1.2, w.2)) ⁻¹' S)
    (isCompact_Icc.prod isCompact_singleton) (hW.preimage (by fun_prop))
    (hS.preimage (by fun_prop)) (fun w hw => ⟨trivial, (hWO hw).2⟩) (by
      rintro ⟨σ, e⟩ ⟨-, rfl⟩
      exact hz)
  have hev : ∀ᶠ e in 𝓝 z.1, ∀ σ ∈ Icc (0 : ℝ) 1, (σ, e) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ hσ => ?_
    have hc : Tendsto (fun q : E × ℝ => (q.2, q.1)) (𝓝 (z.1, σ)) (𝓝 (σ, z.1)) :=
      continuous_swap.tendsto' _ _ rfl
    exact hc (hU.mem_nhds (hKU ⟨hσ, rfl⟩))
  refine ⟨_, prod_mem_nhds hev hN, fun H C A hH hSH hC hCN hA hHA => ?_⟩
  obtain ⟨T, hT, Φ, hΦ⟩ := hUN H.mulTime (timeProd C) ((fun w => (w.1.2, w.2)) ⁻¹' A)
    hH.mulTime (fun w hw => by
      simpa [PartialFamily.mulTime, sourceAtZero, mem_pullback_source] using hSH hw)
    (isCompact_timeProd hC) (by
      rintro _ ⟨⟨σ, w⟩, ⟨hσ, hw⟩, rfl⟩
      exact ⟨(hCN hw).1 σ hσ, (hCN hw).2⟩)
    (hA.preimage (by fun_prop)) hHA.mulTime
  refine ⟨T, hT, Φ, Solves.flows (hH.scale T) (hΦ.congr (fun w => ?_) fun w _ => ?_)⟩
  · simp [PartialFamily.mulTime, mem_pullback_source, mul_assoc]
  · simp [PartialFamily.mulTime, mul_assoc]

/-- Over a compact set short isotopies extend. -/
theorem LocallyExtendable.exists_short_solution (hO : LocallyExtendable Y O)
    {W : Set (E × Y.carrier)} (hW : IsOpen W) (hWO : W ⊆ univ ×ˢ O)
    {H : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId) {C : Set (E × Y.carrier)}
    (hC : IsCompact C) (hCW : C ⊆ W ∩ H.sourceAtZero) {A : Set (E × Y.carrier)}
    (hA : IsClosed A) (hHA : H.FixedNear A) :
    ∃ T ∈ Ioc (0 : ℝ) 1, ∃ Ψ, (H.scale T).Solves Ψ C W A := by
  classical
  choose! N hN hflows using fun z (hz : z ∈ C) =>
    hO.exists_flows_nhds hW H.isOpen_sourceAtZero hWO (hCW hz)
  obtain ⟨t, ht, hcov⟩ := hC.elim_nhds_subcover (fun z => interior (N z))
    fun z hz => interior_mem_nhds.2 (hN z hz)
  obtain ⟨P, hP, hPN, hPC⟩ := hC.finite_compact_cover t (fun z => interior (N z))
    (fun z _ => isOpen_interior) hcov
  suffices hind : ∀ u ⊆ t, ∀ (G : PartialFamily (ℝ × E) Y) (B : Set (E × Y.carrier)),
      G.StartsAtId → H.sourceAtZero ⊆ G.sourceAtZero → IsClosed B → G.FixedNear B →
      ∃ T ∈ Ioc (0 : ℝ) 1, ∃ Ψ, (G.scale T).Solves Ψ (⋃ z ∈ u, P z) W B by
    rw [hPC]
    exact hind t subset_rfl H A hH subset_rfl hA hHA
  intro u
  induction u using Finset.induction_on with
  | empty =>
    exact fun _ G B _ _ _ _ => ⟨1, ⟨one_pos, le_rfl⟩, PartialFamily.refl E Y, by
      simpa using solves_empty (G.scale 1) W B⟩
  | insert a u ha ih =>
    intro hu G B hG hGS hB hGB
    obtain ⟨T, hT, Φ, hΦ⟩ := hflows a (ht a (hu (Finset.mem_insert_self a u))) G (P a) B hG hGS
      (hP a) ((hPN a).trans interior_subset) hB hGB
    let R := (G.scale T).trans Φ.symm
    have hS : H.sourceAtZero ⊆ R.clamp.sourceAtZero := fun w hw => by
      show ((Real.smoothTransition 0, w.1), w.2) ∈ R.source
      rw [Real.smoothTransition.zero]
      exact mem_trans_source.2
        ⟨(sourceAtZero_scale G T).superset (hGS hw), hΦ.isMove.mem_target _⟩
    obtain ⟨T', hT', Ψ, hΨ⟩ := ih ((Finset.subset_insert a u).trans hu) R.clamp (B ∪ P a)
      ((hG.scale T).trans_symm hΦ.startsAtId hΦ.isMove).clamp hS (hB.union (hP a).isClosed)
      (hΦ.fixedNear_remainder (hGB.scale T))
    set β := Real.smoothTransition T'
    have hβ : 0 < β := Real.smoothTransition.pos_of_pos hT'.1
    have hβ1 : β ≤ 1 := Real.smoothTransition.le_one T'
    refine ⟨T * β, ⟨mul_pos hT.1 hβ, mul_le_one₀ hT.2 hβ.le hβ1⟩,
      Ψ.trans ((Φ.scale β).pullback (fun e => (1, e)) (contDiff_atTime 1)), ?_⟩
    rw [Finset.set_biUnion_insert]
    have h := Solves.union (Ψ := Ψ) (C₂ := ⋃ z ∈ u, P z) (hΦ.scale hβ hβ1)
      (hΨ.of_endTime (fun w hw => ?_) fun e he => ?_)
    · exact h.congr (fun w => by simp [mul_assoc]) fun w _ => by simp [mul_assoc]
    · simp only [mem_scale_source, mem_clamp_source, mul_one] at hw
      obtain ⟨h1, -⟩ := mem_trans_source.1 hw
      have h1' : ((1, w.1), w.2) ∈ ((G.scale T).scale β).source := by
        simpa [mul_one] using h1
      refine ⟨mem_trans_source.2 ⟨h1', hΦ.isMove.mem_target _⟩, ?_⟩
      rw [fn_trans h1', scale_fn (R.clamp), clamp_fn, mul_one, fn_trans h1, scale_fn (G.scale T),
        mul_one]
      show Φ.symm.fn ((β * 1, w.1), _) = Φ.symm.fn ((β, w.1), _)
      rw [mul_one]
    · refine (TrivialAt.clamp (fun τ y hy => ?_)).scale T'
      obtain ⟨h1, -⟩ := mem_trans_source.1 hy
      have h1' : ((τ / β, e), y) ∈ ((G.scale T).scale β).source := by
        simpa [mul_div_cancel₀ τ hβ.ne'] using h1
      have h3 := he (τ / β) y (mem_trans_source.2 ⟨h1', hΦ.isMove.mem_target _⟩)
      rw [fn_trans h1'] at h3
      rw [fn_trans h1]
      simpa [PartialFamily.scale, symm_pullback, mul_div_cancel₀ τ hβ.ne'] using h3

/-- Over a compact set short isotopies have flows. -/
theorem LocallyExtendable.exists_short_flows (hO : LocallyExtendable Y O)
    {W : Set (E × Y.carrier)} (hW : IsOpen W) (hWO : W ⊆ univ ×ˢ O)
    {H : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId) {C : Set (E × Y.carrier)}
    (hC : IsCompact C) (hCW : C ⊆ W ∩ H.sourceAtZero) {A : Set (E × Y.carrier)}
    (hA : IsClosed A) (hHA : H.FixedNear A) :
    ∃ T ∈ Ioc (0 : ℝ) 1, ∃ Φ, (H.scale T).Flows Φ C W A := by
  obtain ⟨T, hT, Φ, hΦ⟩ := hO.exists_short_solution (E := ℝ × E)
    (W := (fun w => (w.1.2, w.2)) ⁻¹' W) (hW.preimage (by fun_prop))
    (fun w hw => ⟨trivial, (hWO hw).2⟩) hH.mulTime (isCompact_timeProd hC) (by
      rintro _ ⟨⟨σ, z⟩, ⟨-, hz⟩, rfl⟩
      refine ⟨(hCW hz).1, ?_⟩
      simpa [PartialFamily.mulTime, sourceAtZero, mem_pullback_source] using (hCW hz).2)
    (hA.preimage (f := fun w : (ℝ × E) × Y.carrier => (w.1.2, w.2)) (by fun_prop)) hHA.mulTime
  refine ⟨T, hT, Φ, Solves.flows (hH.scale T) (hΦ.congr (fun w => ?_) fun w _ => ?_)⟩
  · simp [PartialFamily.mulTime, mem_pullback_source, mul_assoc]
  · simp [PartialFamily.mulTime, mul_assoc]

end Topology
