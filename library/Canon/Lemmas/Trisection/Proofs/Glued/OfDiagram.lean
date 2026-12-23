/-
A manifold of a diagram is glued from the diagram.
-/
import Canon.Lemmas.Manifold.Orientation.Prod.Basic
import Canon.Lemmas.Trisection.Proofs.Glued.Push
import Canon.Lemmas.Trisection.Proofs.Glued.Shrink
import Canon.Lemmas.Trisection.Proofs.Glued.Spread

/-!
# A manifold of a diagram is glued from the diagram

The pieces of a diagram are pushed off its thickened faces.  What they leave is the thickened
surface with the three thickened handlebodies.

## Main results

* `HandleCalculus.IsDiagramTube.exists_isGluedFrom`.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {h : Fin 3 → E3 × ℝ → X.carrier}
  {κ : Fin 3 → T.surface.carrier × ℝ → E3} {piece : Fin 3 → Set X.carrier}

private theorem fin_three_ne : ∀ c d : Fin 3, c ≠ d → d = c + 1 ∨ c = d + 1 := by decide

/-- A point of a thickened face over the triangle is on its side. -/
theorem IsSpread.handle_eq {ρ : ℝ} (hs : IsSpread T X Φ h κ piece ρ) {c : Fin 3} {y : E3} {t : ℝ}
    (hy : y ∈ Manifold3.smoothHandlebody T.genus) (ht : t ∈ Icc (-1 : ℝ) 1) {x : T.surface.carrier}
    {w : E2} (hw : w ∈ triangle) (e : h c (y, t) = Φ (x, w)) :
    above c w = 0 ∧ along c w = t ∧ y = κ c (x, 0) := by
  have h1 := (mem_halfStrip_iff_above c w).1
    ((hs.mem_handle_iff c x w (Or.inl hw)).1 ⟨(y, t), ⟨hy, ht⟩, e⟩)
  have h0 : above c w = 0 := le_antisymm ((mem_triangle_iff_above w).1 hw c) h1.1
  have h2 := hs.attach c x (above c w) (along c w) h1.1 (by rw [h0]; norm_num) h1.2
  rw [stripPoint_above_along, h0] at h2
  have h3 := hs.injOn_handle c (show (y, t) ∈ _ from ⟨hy, ht⟩)
    (show (κ c (x, 0), along c w) ∈ _ from ⟨(hs.collar_mem_iff c x 0).2 le_rfl, abs_le.1 h1.2⟩)
    (e.trans h2.symm)
  exact ⟨h0, (Prod.ext_iff.1 h3).2.symm, (Prod.ext_iff.1 h3).1⟩

/-- Two thickened faces meet in the ends of their intervals. -/
theorem IsSpread.handle_eq_handle {ρ : ℝ} (hs : IsSpread T X Φ h κ piece ρ) {c d : Fin 3}
    (hcd : c ≠ d) {y y' : E3} {t t' : ℝ} (hy : y ∈ Manifold3.smoothHandlebody T.genus)
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (hy' : y' ∈ Manifold3.smoothHandlebody T.genus) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (e : h c (y, t) = h d (y', t')) :
    (d = c + 1 ∧ t = 1 ∧ t' = -1) ∨ (c = d + 1 ∧ t = -1 ∧ t' = 1) := by
  obtain ⟨⟨x, w⟩, ⟨-, hw⟩, hp⟩ :=
    hs.inter_handle c d hcd ⟨⟨(y, t), ⟨hy, ht⟩, rfl⟩, ⟨(y', t'), ⟨hy', ht'⟩, e.symm⟩⟩
  obtain ⟨h1, h2, -⟩ := hs.handle_eq hy ht hw hp.symm
  obtain ⟨h3, h4, -⟩ := hs.handle_eq hy' ht' hw (e.symm.trans hp.symm)
  rcases fin_three_ne c d hcd with rfl | rfl
  · have h5 := above_add_one c w
    have h6 := above_succ_add_one c w
    exact Or.inl ⟨rfl, by linarith, by linarith⟩
  · have h5 := above_add_one d w
    have h6 := above_succ_add_one d w
    exact Or.inr ⟨rfl, by linarith, by linarith⟩

/-- The thickened faces that bound two different pieces have disjoint tops. -/
theorem IsSpread.disjoint_tops {ρ : ℝ} (hs : IsSpread T X Φ h κ piece ρ) {c d : Fin 3}
    (hcd : c ≠ d) : Disjoint (h c '' (Manifold3.smoothHandlebody T.genus ×ˢ {1}) ∪
        h (c + 1) '' (Manifold3.smoothHandlebody T.genus ×ˢ {-1}))
      (h d '' (Manifold3.smoothHandlebody T.genus ×ˢ {1}) ∪
        h (d + 1) '' (Manifold3.smoothHandlebody T.genus ×ˢ {-1})) := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have h2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have key : ∀ a b : Fin 3, a ≠ b + 1 → ∀ y ∈ Manifold3.smoothHandlebody T.genus,
      ∀ y' ∈ Manifold3.smoothHandlebody T.genus, h a (y, 1) = h (b + 1) (y', -1) → a = b := by
    intro a b hab y hy y' hy' e
    rcases hs.handle_eq_handle hab hy h1 hy' h2 e with h3 | h3
    · exact (add_right_cancel h3.1).symm
    · linarith [h3.2.1]
  have key' : ∀ a b : Fin 3, a = b + 1 → ∀ y ∈ Manifold3.smoothHandlebody T.genus,
      ∀ y' ∈ Manifold3.smoothHandlebody T.genus, h a (y, 1) ≠ h (b + 1) (y', -1) := by
    rintro _ b rfl y hy y' hy' e
    have h3 := hs.injOn_handle (b + 1) (show (y, (1 : ℝ)) ∈ _ from ⟨hy, h1⟩)
      (show (y', (-1 : ℝ)) ∈ _ from ⟨hy', h2⟩) e
    linarith [(Prod.ext_iff.1 h3).2]
  refine disjoint_left.2 ?_
  rintro p (⟨⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩ | ⟨⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩)
    (⟨⟨y', t'⟩, ⟨hy', rfl⟩, e⟩ | ⟨⟨y', t'⟩, ⟨hy', rfl⟩, e⟩)
  · rcases hs.handle_eq_handle hcd.symm hy' h1 hy h1 e with h3 | h3 <;> linarith [h3.2.1, h3.2.2]
  · by_cases hc : c = d + 1
    · exact key' c d hc y hy y' hy' e.symm
    · exact hcd (key c d hc y hy y' hy' e.symm)
  · by_cases hd : d = c + 1
    · exact key' d c hd y' hy' y hy e
    · exact hcd (key d c hd y' hy' y hy e).symm
  · rcases hs.handle_eq_handle (fun he => hcd (add_right_cancel he).symm) hy' h2 hy h2 e with
      h3 | h3 <;> linarith [h3.2.1, h3.2.2]

/-- The plane is shrunk to a disc without a change of orientation. -/
theorem preserves_shrink_smul {r : ℝ} (hr : 0 < r) :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      fun w : E2 => shrink 1 (r • w) := by
  have hd : ∀ w : E2, HasFDerivAt (fun w : E2 => r • w) (r • ContinuousLinearMap.id ℝ E2) w :=
    fun w => (hasFDerivAt_id w).const_smul r
  refine fun w => (preserves_shrink one_pos _).comp
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    ((isLocalDiffeomorph_shrink one_pos _).mdifferentiableAt (by simp))
    (hd w).differentiableAt.mdifferentiableAt
  rw [(hd w).fderiv]
  simp [ContinuousLinearMap.det, hr]

/-- The shrunk plane keeps the angles. -/
theorem exists_shrink_smul_polar {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ∃ b, 0 ≤ b ∧ b < 1 ∧ ∀ θ, shrink 1 (r • Trisection.polar a θ) = Trisection.polar b θ := by
  have h : ∀ θ, shrink 1 (r • Trisection.polar a θ) =
      Trisection.polar (1 * (√(1 + (r * a) ^ 2))⁻¹ * (r * a)) θ := fun θ => by
    rw [smul_polar, shrink_polar (by positivity)]
  refine ⟨_, by positivity, ?_, h⟩
  have h1 := norm_shrink_lt one_pos (r • Trisection.polar a 0)
  rwa [h, norm_polar (by positivity)] at h1

/-- The sides of the triangle run from `-1` to `1`. -/
theorem stripPoint_zero_mem_triangle (c : Fin 3) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    stripPoint c 0 t ∈ triangle := by
  refine (mem_triangle_iff_above _).2 fun d => ?_
  obtain hd | hd | hd : d = c ∨ d = c + 1 ∨ d = c + 2 := by decide +revert
  all_goals rw [hd]
  all_goals linarith [ht.1, ht.2, above_stripPoint c 0 t, along_stripPoint c 0 t,
    above_add_one c (stripPoint c 0 t), above_succ_add_one c (stripPoint c 0 t),
    above_add_two_add_one c (stripPoint c 0 t)]

/-- **A manifold of a diagram is glued from the diagram.** -/
theorem IsDiagramTube.exists_isGluedFrom (h : IsDiagramTube T X Φ piece) :
    ∃ Φ' g f κ e, IsGluedFrom T X Φ' g f κ e := by
  have := h.compactSpace
  obtain ⟨r, hr, g, κ, hs, hbelt⟩ := h.exists_isSpread
  set Φ' : T.surface.carrier × E2 → X.carrier := fun q => Φ (q.1, shrink 1 (r • q.2))
  choose F δ hδ hF hFr hFΦ using hs.exists_push
  choose f₀ e₀ hc hi himg hl hel hei hem hfe using h.pieceMap
  set H := Manifold3.smoothHandlebody T.genus
  set m : E2 → E2 := fun w => shrink 1 (r • w)
  have hml : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ m := fun w =>
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E2)
      (Units.mk0 r hr.ne')).toDiffeomorph.isLocalDiffeomorph w).comp _ _
        (isLocalDiffeomorph_shrink one_pos _)
  have hm : ∀ w : E2, ∃ a : ℝ, 0 < a ∧ m w = a • w := fun w =>
    ⟨_, mul_pos (show 0 < 1 * (√(1 + ‖r • w‖ ^ 2))⁻¹ by positivity) hr, by
      simp only [m, shrink, smul_smul]⟩
  have hm0 : m 0 = 0 := by simp [m, shrink]
  have hmd : ∀ w ∈ Trisection.halfDisc, m w ∈ Trisection.halfDisc := fun w hw => by
    obtain ⟨a, ha, hw'⟩ := hm w
    refine ⟨norm_shrink_lt one_pos _, ?_⟩
    rw [hw']
    exact mul_nonneg ha.le hw.2
  have hmi : Injective m := (isOpenEmbedding_shrink one_pos).injective.comp
    (smul_right_injective E2 hr.ne')
  set R := Φ' '' (univ ×ˢ triangle) ∪ ⋃ d, g d '' (H ×ˢ Icc (-1) 1)
  have htop : ∀ c, g c '' (H ×ˢ {1}) ∪ g (c + 1) '' (H ×ˢ {-1}) ⊆ ⋃ d, g d '' (H ×ˢ Icc (-1) 1) :=
    fun c => union_subset
      ((image_mono (prod_mono_right (by simp))).trans (subset_iUnion (fun d => g d '' _) c))
      ((image_mono (prod_mono_right (by simp))).trans (subset_iUnion (fun d => g d '' _) (c + 1)))
  have hmodel : ∀ c, (F c ∘ f₀ c) '' Trisection.model (T.k c) = piece c \ R ∪
      (g c '' (H ×ˢ {1}) ∪ g (c + 1) '' (H ×ˢ {-1})) := fun c => by
    rw [image_comp, himg, hF]
  have hfront : ∀ c, (F c ∘ f₀ c) '' frontier (Trisection.model (T.k c)) =
      g c '' (H ×ˢ {1}) ∪ g (c + 1) '' (H ×ˢ {-1}) := fun c => by
    have hK := Model.isCompact_model (T.k c)
    rw [image_comp, ← hFr, (hs.isClosed_piece c).frontier_eq, hK.isClosed.frontier_eq, ← himg]
    refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.1, rfl⟩, fun hn => hq.2 ((mem_interior_image_iff hK (hc c) (hi c) hq.1).1 hn)⟩
    · rintro _ ⟨⟨q, hq, rfl⟩, hn⟩
      exact ⟨q, ⟨hq, fun h' => hn ((mem_interior_image_iff hK (hc c) (hi c) hq).2 h')⟩, rfl⟩
  refine ⟨Φ', g, fun c => F c ∘ f₀ c, κ, fun c q => e₀ c (q.1, m q.2), ?_⟩
  refine
    { isOpenEmbedding := hs.isOpenEmbedding
      isLocalDiffeomorph := hs.isLocalDiffeomorph
      preserves := ?_
      isLocalDiffeomorphOn_handle := hs.isLocalDiffeomorphOn_handle
      injOn_handle := hs.injOn_handle
      isLocalDiffeomorph_collar := hs.isLocalDiffeomorph_collar
      injective_collar := hs.injective_collar
      collar_mem_iff := hs.collar_mem_iff
      range_collar := hs.range_collar
      belt := hbelt
      attach := hs.attach
      continuousOn_model := fun c => (F c).continuous.comp_continuousOn (hc c)
      injOn_model := fun c => (F c).injective.comp_injOn (hi c)
      isLocalDiffeomorphOn_model := fun c => ?_
      isLocalDiffeomorphOn_corner := fun c => ?_
      injOn_corner := fun c => ?_
      corner_mem := fun c x w hw => ?_
      apply_corner := ?_
      image_frontier := hfront
      inter_surface := fun c => ?_
      inter_handle := hs.inter_handle
      inter_rest := fun c => ?_
      disjoint_model := fun c d hcd => ?_
      iUnion_eq := ?_ }
  · have h1 : (T.surface.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves
        (T.surface.orientation.prod (Manifold.Orientation.euclidean 2)) (Prod.map id m) :=
      Manifold.Orientation.Preserves.prodMap (fun x => T.surface.orientation.preservesAt_id x)
        (preserves_shrink_smul hr) mdifferentiable_id (hml.contMDiff.mdifferentiable (by simp))
    exact fun q => (h.preserves _).comp (h1 q)
      ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap ((hml _).mdifferentiableAt (by simp)))
  · have he : (fun q : T.surface.carrier × E2 => e₀ c (q.1, m q.2)) '' (univ ×ˢ {0}) =
        e₀ c '' (univ ×ˢ {0}) := by
      refine image_congr ?_
      rintro ⟨x, w⟩ ⟨-, rfl : w = 0⟩
      exact congrArg (fun v => e₀ c (x, v)) hm0
    rw [he]
    exact fun q => (hl c q).comp _ _ ((F c).isLocalDiffeomorph _)
  · exact fun q => ((Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).isLocalDiffeomorph.prodMap hml
      q.1).comp _ _ (hel c ⟨(q.1.1, m q.1.2), trivial, hmd _ q.2.2⟩)
  · rintro ⟨x, v⟩ ⟨-, hv⟩ ⟨x', v'⟩ ⟨-, hv'⟩ e
    have h1 : (x, m v) = (x', m v') := hei c (show (x, m v) ∈ univ ×ˢ Trisection.halfDisc from
      ⟨trivial, hmd v hv⟩) (show (x', m v') ∈ univ ×ˢ Trisection.halfDisc from
      ⟨trivial, hmd v' hv'⟩) e
    exact Prod.ext (Prod.ext_iff.1 h1).1 (hmi (Prod.ext_iff.1 h1).2)
  · refine ⟨(hem c x _ (hmd w hw)).1, (hem c x _ (hmd w hw)).2.trans ?_⟩
    obtain ⟨a, ha, hw'⟩ := hm w
    simp [hw', ha.ne']
  · obtain ⟨ρ, hρ, hρδ⟩ : ∃ ρ > 0, ∀ c, ρ ≤ δ c := by
      obtain ⟨c, hc⟩ := Finite.exists_min δ
      exact ⟨δ c, hδ c, hc⟩
    refine ⟨ρ, hρ, fun c x a θ ha haρ hθ hθ' => ?_⟩
    obtain ⟨b, hb, hb', hm'⟩ := exists_shrink_smul_polar hr ha
    have h1 := hfe c x b θ hb hb' hθ hθ'
    have h2 : F c (Φ' (x, Trisection.polar a (2 * π * (c : ℝ) / 3 + 2 * θ / 3))) =
        Φ' (x, vertex c + Trisection.polar a (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) := by
      refine hFΦ c x _ ⟨a, _, ha, by linarith, by linarith, rfl⟩ ?_
      exact (norm_polar ha _).trans_lt (haρ.trans_le (hρδ c))
    refine Eq.trans (congrArg (F c) ?_) h2
    show f₀ c (e₀ c (x, m (Trisection.polar a θ))) = _
    rw [show m (Trisection.polar a θ) = _ from hm' θ, h1, ← hm']
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩, ⟨x, w⟩, ⟨-, hw⟩, e⟩
      refine ⟨(y, t), ⟨?_, ht⟩, rfl⟩
      rw [(hs.handle_eq hy ht hw e.symm).2.2, ← hs.range_collar c]
      exact mem_range_self x
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      obtain ⟨x, rfl⟩ := (hs.range_collar c).ge hy
      exact ⟨⟨_, ⟨(hs.collar_mem_iff c x 0).2 le_rfl, ht⟩, rfl⟩, (x, stripPoint c 0 t),
        ⟨trivial, stripPoint_zero_mem_triangle c ht⟩,
        (hs.attach c x 0 t le_rfl one_pos (abs_le.2 ht)).symm⟩
  · rw [hmodel, hfront, union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_left.2 ((htop c).trans subset_union_right)]
  · have hsep : ∀ c d, c ≠ d → piece c ∩ piece d ⊆ R := fun c d hcd => by
      have hf : ∀ b, piece (b + 2) ∩ piece b ⊆ R := fun b => (hs.inter_piece b).trans
        (union_subset ((subset_iUnion (fun d => g d '' _) b).trans subset_union_right)
          subset_union_left)
      obtain hd | hd : d = c + 2 ∨ c = d + 2 := by decide +revert
      · rw [hd, inter_comm]
        exact hf c
      · rw [hd]
        exact hf d
    show Disjoint ((F c ∘ f₀ c) '' _) ((F d ∘ f₀ d) '' _)
    rw [hmodel, hmodel]
    exact .union_left
      (.union_right (disjoint_left.2 fun p hp hp' => hp.2 (hsep c d hcd ⟨hp.1, hp'.1⟩))
        (disjoint_left.2 fun p hp hp' => hp.2 (Or.inr (htop d hp'))))
      (.union_right (disjoint_left.2 fun p hp hp' => hp'.2 (Or.inr (htop c hp)))
        (hs.disjoint_tops hcd))
  · refine eq_univ_of_forall fun p => ?_
    by_cases hp : p ∈ R
    · exact hp.imp_right fun hp => iUnion_mono (fun d => subset_union_left) hp
    · obtain ⟨c, hc⟩ := mem_iUnion.1 (hs.iUnion_piece.ge (mem_univ p))
      exact Or.inr (mem_iUnion.2 ⟨c, Or.inr ((hmodel c).ge (Or.inl ⟨hc, hp⟩))⟩)

end HandleCalculus

end
