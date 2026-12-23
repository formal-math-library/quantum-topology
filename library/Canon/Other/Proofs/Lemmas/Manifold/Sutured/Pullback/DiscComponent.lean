import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.DiscAbove

/-!
# No disc of the sheet above a small height has its rim in the plus part

When no leaf is bad, the children of small width are taut and the minus part of the edge is not
empty, no component of the sheet above a small height is a disc with rim in the open plus part.

## Main results

* `Canon.Sutured.CutCollar.exists_forall_not_isPlusDisc`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

namespace CutCollar.Bounds

variable {C : CutCollar P φ} {B : C.Bounds}

/-- The sheet above a fine height is locally connected. -/
theorem IsFine.locallyConnectedSpace_sheetAbove {c ε : ℝ} (hB : B.IsFine c ε) (hφ : P.IsSheet φ) :
    LocallyConnectedSpace (P.sheetAbove φ c) := by
  have hL := hB.isLevelPart_above hφ
  obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_levelPart hL.isCompactSide hL.contMDiff
    hL.isOpen hL.eq hL.isCompact hL.regular hL.transverse
  have hloc := hM.locallyPathConnectedSpace
  obtain ⟨E, -, -⟩ := hB.exists_copy_sign hφ (a := -1) (by norm_num)
  set A : Set (P.cutAbove φ c ε) := {z | 0 < -1 * P.cutSign φ z.1}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_const.mul
    ((Piece.contMDiff_cutSign (P := P) hφ.contMDiff).continuous.comp continuous_subtype_val))
  have : LocallyConnectedSpace (P.cutAbove φ c ε) :=
    show LocallyConnectedSpace {z | P.cutHeight φ ε z = 0 ∧ c ≤ P.height z} from inferInstance
  have : LocallyConnectedSpace A := hA.locallyConnectedSpace
  let e : A ≃ₜ {z // z ∈ P.cutAbove φ c ε ∧ 0 < -1 * P.cutSign φ z} :=
    { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e.trans E).symm.isOpenEmbedding.locallyConnectedSpace

/-- Over the discs of the sheet above a fine height with rim in the open plus part the suture
function is bounded below on the rim. -/
theorem IsFine.exists_pos_le_sign {c ε : ℝ} (hB : B.IsFine c ε) (hφ : P.IsSheet φ) :
    ∃ μ > (0 : ℝ), ∀ y, C.IsPlusDisc c y → ∀ (l : P.rim φ) (t : Ioo (-1 : ℝ) 1),
      C.depth * t.1 = c →
      C.collar ((⟨l.1, l.2.1⟩ : P.edge), t) ∈ connectedComponentIn (P.sheetAbove φ c) y →
      μ ≤ P.sign l.1 := by
  have hc := hB.height_pos
  have hdepth := C.depth_pos
  let tc : Ioo (-1 : ℝ) 1 := ⟨c / C.depth, by linarith [div_pos hc hdepth],
    (div_lt_one hdepth).2 (by linarith [hB.four_mul_height_le])⟩
  have htc : C.depth * tc.1 = c := mul_div_cancel₀ _ hdepth.ne'
  let col : P.rim φ → P.sheetAbove φ c := fun l =>
    ⟨C.collar ((⟨l.1, l.2.1⟩ : P.edge), tc),
      C.collar_mem_sheet l.2.2 (div_pos hc hdepth).le, by rw [C.height_collar, htc]⟩
  have hcol : Continuous col :=
    (C.isOpenEmbedding_collar.continuous.comp (by fun_prop)).subtype_mk _
  have hrimc : CompactSpace (P.rim φ) := compactSpace_rim hφ
  have := hB.locallyConnectedSpace_sheetAbove hφ
  set L : Set (P.rim φ) := {l | C.IsPlusDisc c (col l).1}
  have hL : IsClosed L := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro l hl
    refine mem_of_superset ((isOpen_connectedComponent.preimage hcol).mem_nhds
      mem_connectedComponent) fun l' hl' hg => hl (hg.of_mem ?_)
    have h : (col l').1 ∈ connectedComponentIn (P.sheetAbove φ c) (col l).1 := by
      rw [connectedComponentIn_eq_image (col l).2]
      exact mem_image_of_mem _ hl'
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn (col l).2
  have hcover : ∀ y, C.IsPlusDisc c y → ∀ (l : P.rim φ) (t : Ioo (-1 : ℝ) 1), C.depth * t.1 = c →
      C.collar ((⟨l.1, l.2.1⟩ : P.edge), t) ∈ connectedComponentIn (P.sheetAbove φ c) y →
      l ∈ L := fun y hy l t ht hl => by
    obtain rfl : t = tc := Subtype.ext (mul_left_cancel₀ hdepth.ne' (ht.trans htc.symm))
    exact hy.of_mem hl
  rcases L.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, fun y hy l t ht hl => absurd (hcover y hy l t ht hl) (h0 ▸ id)⟩
  obtain ⟨l₀, hl₀, hmin⟩ := hL.isCompact.exists_isMinOn hne
    (P.continuous_sign.comp continuous_subtype_val).continuousOn
  exact ⟨P.sign l₀.1, hl₀.2 l₀ tc htc (mem_connectedComponentIn (col l₀).2),
    fun y hy l t ht hl => hmin (hcover y hy l t ht hl)⟩

end CutCollar.Bounds

/-- Above all small heights no disc of the sheet has its rim in the open plus part, when no leaf
is bad, the children of small width are taut and the minus part is not empty. -/
theorem CutCollar.exists_forall_not_isPlusDisc (C : CutCollar P φ)
    (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hleaf : P.HasNoBadLeaf φ)
    (ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Q, P.IsChildOfWidth φ δ Q → Q.IsTaut)
    (hne : P.rMinus.Nonempty) : ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioc 0 c₀, ∀ y, ¬ C.IsPlusDisc c y := by
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c₀, hc₀, hfine⟩ := B.exists_isFine hφ
  refine ⟨c₀, hc₀, fun c hc y => ?_⟩
  obtain ⟨ε₀, hε₀, hε⟩ := hfine c hc
  obtain ⟨μ, hμ, hsign⟩ := (hε ε₀ ⟨hε₀, le_rfl⟩).exists_pos_le_sign hφ
  have hw := C.width_pos
  have hsmall : (0 : ℝ) < μ * C.width ^ 3 / 8 := by positivity
  obtain ⟨δ, ⟨hδt, hδ⟩⟩ :=
    (ht.and (Ioc_mem_nhdsGT (lt_min hε₀ hsmall))).exists
  have hδ' := le_min_iff.1 hδ.2
  refine (hε δ ⟨hδ.1, hδ'.1⟩).not_isPlusDisc hN hφ hleaf (fun y hy l t ht' hl => ?_) hδt hne
  refine lt_of_lt_of_le ?_ (hsign y hy l t ht' hl)
  rw [div_lt_iff₀ (by positivity)]
  linarith [hδ'.2, mul_pos hμ (pow_pos hw 3)]

end Canon.Sutured

end
