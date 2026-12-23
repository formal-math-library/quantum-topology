import Canon.Other.Proofs.Lemmas.Manifold.BandRetraction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Topology.CollaredComplement

/-!
# Discs retreat into the children of an injective sheet

When the open sheet is injective on fundamental groups into the open piece, so is what is left of
the open piece off the sheet, as the sheet has a band. A disc there lies in a cut of some width,
which retracts along a flow onto the cut of any greater admissible width. So discs retreat from
the piece into each child.

## Main results

* `Canon.Sutured.Piece.IsSheet.discsRetreat_sdiff`
* `Canon.Sutured.Piece.IsChild.discsRetreat`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P P' : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- If the open sheet is injective on fundamental groups into the open piece, discs retreat from
the open piece into what is left of it off the sheet. -/
theorem IsSheet.discsRetreat_sdiff (hφ : P.IsSheet φ)
    (hinj : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) :
    Chartwise.DiscsRetreat {x | 0 < P.height x} {x | 0 < P.height x ∧ φ x ≠ 1} := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  have hX : IsOpen {x | 0 < P.height x} :=
    isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous
  let L : Set {x | 0 < P.height x} := {z | φ z = 1}
  have hL : IsClosed L :=
    isClosed_eq (hφ.contMDiff.continuous.comp continuous_subtype_val) continuous_const
  -- the loops of the sheet
  let ψ : L ≃ₜ {y | 0 < P.height y ∧ φ y = 1} :=
    { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  have hL' : ∀ x : L, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(L, {x | 0 < P.height x})) x) := fun x => by
    rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C(L, {x | 0 < P.height x})) =
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})).comp (ψ : C(L, _)) from rfl]
    intro p q h
    simp only [fundamentalGroup_map_comp_apply] at h
    exact (fundamentalGroup_map_bijective_of_homeomorph ψ x).1 (hinj _ h)
  -- the band
  let Ω : Set (L × ℝ) := {q | q.2 ∈ Ioo (-1 : ℝ) 1}
  let B : Ω ≃ₜ {l // l ∈ P.sheet φ ∧ 0 < P.height l} × Ioo (-1 : ℝ) 1 :=
    { toFun := fun q => (⟨q.1.1.1.1, ⟨le_of_lt q.1.1.1.2, q.1.1.2⟩, q.1.1.1.2⟩, ⟨q.1.2, q.2⟩)
      invFun := fun p => ⟨(⟨⟨p.1.1, p.1.2.2⟩, p.1.2.1.2⟩, p.2.1), p.2.2⟩
      left_inv := fun q => rfl
      right_inv := fun p => rfl }
  have hpos : ∀ p, 0 < P.height (C.sheetBand p) := fun ⟨l, s⟩ => by
    rcases lt_or_ge (P.height l.1) C.depth with h | h
    · exact (C.height_sheetBand_eq l s h).symm ▸ l.2.2
    · linarith [C.depth_le_height_sheetBand l s h, C.depth_pos]
  let k : Ω → {x | 0 < P.height x} := fun q => ⟨C.sheetBand (B q), hpos _⟩
  have hk : IsOpenEmbedding k :=
    .of_comp _ hX.isOpenEmbedding_subtypeVal (C.isOpenEmbedding_sheetBand.comp B.isOpenEmbedding)
  refine Chartwise.discsRetreat_of_isPi1Injective (G := Lᶜ) ?_ ?_
  · ext y
    exact ⟨fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩, fun ⟨z, hz, he⟩ => he ▸ ⟨z.2, hz⟩⟩
  · exact fun x => injective_map_compl_of_collar hL
      (exists_simplyConnected_subtype hX fun y _ O hO => exists_simplyConnected_nhds y O hO) hL'
      (isOpen_Ioo.preimage continuous_snd) (fun s => show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
      (fun q hq r hr => show r * q.2 ∈ Ioo (-1 : ℝ) 1 from abs_lt.1 <| by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans_lt (abs_lt.2 hq))
      hk (fun s => Subtype.ext (C.sheetBand_zero _)) x

omit [SigmaCompactSpace N] in
/-- Discs retreat into a child from what is left of the open piece off the sheet. -/
theorem IsChildOfWidth.discsRetreat_sdiff (hφ : P.IsSheet φ) (hc : P.IsChildOfWidth φ ε P') :
    Chartwise.DiscsRetreat {x | 0 < P.height x ∧ φ x ≠ 1} P'.side := by
  intro f hf hfO hfS
  obtain ⟨x₀, -, hside⟩ := hc.2.1
  have hone : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hh := P.isCompactSide.contMDiff.continuous
  have hg : Continuous fun x => cutGauge φ x * P.height x :=
    ((contMDiff_cutGauge hφ.contMDiff).continuous).mul hh
  -- the disc lies in a cut of smaller width
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) (hg.comp_continuousOn hf)
  set δ := min (cutGauge φ (f z₀) * P.height (f z₀)) ε
  have hδ : δ ∈ Ioc 0 ε := by
    refine ⟨lt_min (mul_pos ?_ (hfO hz₀).1) hc.1.1, min_le_right _ _⟩
    exact Complex.normSq_pos.2 (sub_ne_zero.2 (hfO hz₀).2)
  have hlow : ∀ z ∈ closedBall (0 : ℂ) 1, δ - ε ≤ P.cutHeight φ ε (f z) := fun z hz => by
    have : δ ≤ cutGauge φ (f z) * P.height (f z) := (min_le_left _ _).trans (hmin hz)
    simp only [cutHeight]
    linarith
  -- which retracts onto the cut of the width of the child
  set u := P.cutHeight φ ε
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := contMDiff_cutHeight hφ.contMDiff ε
  have hC : IsCompact {x | u x ∈ Icc (δ - ε) 0} :=
    (hc.1.2 δ hδ).1.isCompact.of_isClosed_subset (isClosed_Icc.preimage hu.continuous)
      fun x hx => show 0 ≤ P.cutHeight φ δ x by
        have h : δ - ε ≤ cutGauge φ x * P.height x - ε := hx.1
        simp only [cutHeight]
        linarith
  have hreg : ∀ x, u x ∈ Icc (δ - ε) 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0 := fun x hx hd => by
    have hsub : ∀ y, P.cutHeight φ (ε + u x) y = u y + -u x := fun y => by
      simp only [u, cutHeight]; ring
    refine (hc.1.2 (ε + u x) ⟨by linarith [hx.1, hδ.1], by linarith [hx.2]⟩).1.regular x
      (by rw [hsub, add_neg_cancel]) ?_
    have h := ((hasFDerivAt_id (u x)).add_const (-u x)).hasMFDerivAt.comp x
      ((hu x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    rw [show P.cutHeight φ (ε + u x) = fun y => u y + -u x from funext hsub]
    exact (h.mfderiv.trans (ContinuousLinearMap.id_comp _)).trans hd
  obtain ⟨ρ, hρ, hρb, hρid⟩ := exists_retraction_of_regularBand hu hC hreg
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, ρ (f z) = f z := fun z hz =>
    hρid _ (hc.cutHeight_nonneg (hfS hz))
  refine ⟨ρ ∘ f, hρ.comp_continuousOn hf, fun z hz => ?_, hrim⟩
  have hsubset : (ρ ∘ f) '' closedBall 0 1 ⊆ {x | 0 ≤ u x} := by
    rintro _ ⟨w, hw, rfl⟩
    exact hρb _ (hlow w hw)
  rw [hside, connectedComponentIn_eq (show f 1 ∈ _ from hside ▸ hfS hone)]
  exact ((convex_closedBall _ _).isPreconnected.image _
    (hρ.comp_continuousOn hf)).subset_connectedComponentIn
      ⟨1, sphere_subset_closedBall hone, hrim 1 hone⟩ hsubset (mem_image_of_mem _ hz)

/-- If the open sheet is injective on fundamental groups into the open piece, discs retreat from
the piece into each child, whatever its width. -/
theorem IsChild.discsRetreat (hφ : P.IsSheet φ)
    (hinj : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hc : P.IsChild φ P') : Chartwise.DiscsRetreat P.side P'.side := by
  obtain ⟨ε, hc⟩ := hc
  have hne : P'.side ⊆ {x | 0 < P.height x ∧ φ x ≠ 1} := fun x hx => by
    have h : 0 < cutGauge φ x * P.height x := by
      have := hc.cutHeight_nonneg hx
      simp only [cutHeight, mem_ofPred_eq] at this
      linarith [hc.1.1]
    have hg : cutGauge φ x ≠ 0 := left_ne_zero_of_mul h.ne'
    exact ⟨pos_of_mul_pos_right h (Complex.normSq_nonneg _),
      fun h1 => hg (by simp [cutGauge, h1])⟩
  have hsub : P'.side ⊆ {x | 0 < P.height x} := fun x hx => (hne hx).1
  have hr : Chartwise.DiscsRetreat {x | 0 < P.height x} P'.side :=
    (hφ.discsRetreat_sdiff hinj).trans (hc.discsRetreat_sdiff hφ) hne
  obtain ⟨δ, hδ, hs⟩ := P.isCompactSide.exists_shrink
  obtain ⟨G, F, hF, hG, -⟩ := hs δ hδ.le le_rfl
  exact hr.of_pushes hsub subset_rfl
    ⟨fun q => ⟨F (q.1, q.2), (show 0 ≤ P.height q.2 from q.2.2).trans (hF _ _)⟩,
      (F.continuous.comp (by fun_prop)).subtype_mk _⟩
    (fun x => Subtype.ext (F.apply_zero _)) (fun x => show 0 < P.height (F (1, x)) from
      F.apply_one (x : N) ▸ hδ.trans_le ((hG x).2 x.2))
    (fun t x hx => (show 0 < P.height x from hx).trans_le (hF _ _))
    ⟨Prod.snd, by fun_prop⟩ (fun x => rfl) fun x => x.2

end Canon.Sutured.Piece

end
