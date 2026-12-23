import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.PushBack
import Canon.Other.Proofs.Lemmas.Topology.SidedPart

/-!
# Pockets at the bottoms of the boxes of slides

Along a line `re = const` of the bottom of a box, and near the finger along `im = const` too, the
sheet is constant. So a pocket that comes to the bottom between a place `e` and just beyond the
finger comes there to the bottom of a ray, a point of the discs.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.disjoint_closure_column`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P}
  {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}

/-- A pocket that comes to the kept bottoms of the boxes comes there to the discs. -/
theorem IsSlid.disjoint_closure_column (h : S.IsSlid F₂ G σ ψ φ) (hφ : P.IsSheet φ)
    (hne : ∀ b, (S.slopes b).Nonempty) {e : S.Index → ℝ}
    (he : ∀ b, e b ∈ Icc 1 (S.shift b 0 - 1 / 4)) {z : N} {s τ : ℝ} {R : Set N}
    (hR : F₂.IsPocket φ z s τ R)
    (hd : Disjoint (closure R ∩ discSet P F₂.core F₂.disc) (S.column e ∩ P.edge)) :
    Disjoint (closure R) (S.column e ∩ P.edge) := by
  refine disjoint_left.2 fun x hx ⟨hxcol, hx0⟩ => ?_
  obtain ⟨b, p, ⟨hp, hpe, hpY⟩, rfl⟩ := mem_iUnion.1 hxcol
  have hc := S.isSlideChart b
  have hp0 : p.2 = 0 := (hc.isLevelChart.eq_zero_iff p (hc.box_subset hp)).1 hx0
  set f := S.chart b
  set L := S.shift b 0
  obtain ⟨he1, heL⟩ := he b
  have hΛ : L ≤ S.len b - 1 := (hc.profile_mem 0).1.2
  set B : Set (ℂ × ℝ) :=
    {q | q.1.re ∈ Icc (e b) (L + 1 / 2) ∧ |q.1.im| ≤ 3 ∧ q.2 = 0}
  have hbox : B ⊆ slideBox (S.len b) := fun q hq =>
    ⟨abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1, by simp [hq.2.2]⟩
  have hcol : ∀ q ∈ B, f q ∈ S.column e ∩ P.edge := fun q hq =>
    ⟨mem_iUnion.2 ⟨b, q, ⟨hbox hq, hq.1.1, hq.1.2⟩, rfl⟩,
      (hc.isLevelChart.eq_zero_iff q (hc.box_subset (hbox hq))).2 hq.2.2⟩
  -- where the sheet is constant the pocket spreads
  have hspread : ∀ C ⊆ B, IsPreconnected C → (∀ q ∈ C, φ (f q) = 1 → ∀ q' ∈ C, φ (f q') = 1) →
      (∃ q ∈ C, f q ∈ closure R) → ∀ q ∈ C, f q ∈ closure R := by
    intro C hC hCp hconst ⟨q₀, hq₀, hq₀R⟩
    have hCc : ContinuousOn f C := f.continuousOn.mono ((hC.trans hbox).trans hc.box_subset)
    refine fun q hq => ((hCp.image f hCc).mem_iff_of_eventually (fun y hy => ?_)
      (mem_image_of_mem f hq) (mem_image_of_mem f hq₀)).2 hq₀R
    obtain ⟨q₁, hq₁, rfl⟩ := hy
    by_cases hyR : f q₁ ∈ closure R
    swap
    · exact mem_of_superset
        (mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hyR))
        fun w hw => iff_of_false hw hyR
    obtain ⟨hcol₁, hedge₁⟩ := hcol q₁ (hC hq₁)
    have hnd : f q₁ ∉ discSet P F₂.core F₂.disc := fun hd₁ =>
      disjoint_left.1 hd ⟨hyR, hd₁⟩ ⟨hcol₁, hedge₁⟩
    have hnK : f q₁ ∉ closure (F₂.openPiece φ z) := fun hK => hnd <|
      closure_minimal (fun w hw => (F₂.openPiece_subset φ z hw).1)
        F₂.isCompact_discSet.isClosed hK
    by_cases h1 : φ (f q₁) = 1
    · refine ((eventually_nhdsWithin_of_eventually_nhds (hR.eventually_mem_closure_sheet hφ
        h.isTransversal hyR h1 hnK)).and self_mem_nhdsWithin).mono
          fun w hw => iff_of_true (hw.1.2 ?_) hyR
      obtain ⟨q', hq', rfl⟩ := hw.2
      rw [hconst q₁ hq₁ h1 q' hq', Complex.one_im, mul_zero]
      exact ⟨(hcol q' (hC hq')).2.ge, le_rfl⟩
    · refine ((eventually_nhdsWithin_of_eventually_nhds (hR.eventually_mem_closure_edge hφ hyR
        hedge₁ h1 hnK)).and self_mem_nhdsWithin).mono fun w hw => iff_of_true (hw.1.2 ?_) hyR
      obtain ⟨q', hq', rfl⟩ := hw.2
      exact (hcol q' (hC hq')).2.ge
  have hsheet : ∀ q ∈ B, φ (f q) = 1 ↔ S.sheet b (0, q.1.re) = 0 := fun q hq => by
    rw [hc.sheet_iff q (hbox hq) hq.2.2.ge, hq.2.2]
  -- along `im = const` to the left of the finger
  set y := min p.1.re (L - 1 / 4)
  have hy : e b ≤ y ∧ y ≤ L - 1 / 4 ∧ y ≤ p.1.re :=
    ⟨le_min hpe heL, min_le_right _ _, min_le_left _ _⟩
  have h1 : f ((y : ℂ) + p.1.im * Complex.I, (0 : ℝ)) ∈ closure R := by
    refine hspread ((fun u : ℝ => ((u : ℂ) + p.1.im * Complex.I, (0 : ℝ))) '' Icc y p.1.re)
      ?_ (isPreconnected_Icc.image _ (by fun_prop)) ?_
      ⟨p, ⟨p.1.re, right_mem_Icc.2 hy.2.2, Prod.ext (Complex.re_add_im _) hp0.symm⟩, hx⟩
      _ (mem_image_of_mem _ (left_mem_Icc.2 hy.2.2))
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨by simp; exact ⟨hy.1.trans hu.1, by linarith [hu.2]⟩, by simpa using hp.2.1, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩ hu1 _ ⟨v, hv, rfl⟩
      rcases le_or_gt p.1.re (L - 1 / 4) with hle | hlt
      · have : y = p.1.re := min_eq_left hle
        rwa [show v = u by linarith [hu.1, hu.2, hv.1, hv.2]]
      · have : y = L - 1 / 4 := min_eq_right hlt.le
        exact absurd ((hsheet _ ⟨by simp; exact ⟨hy.1.trans hu.1, by linarith [hu.2]⟩,
          by simpa using hp.2.1, rfl⟩).1 hu1)
          (hc.clear 0 ⟨le_rfl, zero_le_one⟩ _ (abs_le.2 ⟨by simp; linarith [hu.1],
            by simp; linarith [hu.2]⟩)).1
  -- along the line `re = y` to the bottom of a ray
  obtain ⟨m, hm⟩ := hne b
  obtain ⟨ht0, ht1, htm⟩ := hc.norm_ray_mem (m := m)
  obtain ⟨hm0, -⟩ := hc.slopes m hm
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' (show ‖S.shape b ⟨-m, 1⟩‖⁻¹ ≤ 2 by linarith)
    (f := fun t => (slidRay (S.shift b) m (t, 0)).1.re)
    (Complex.continuous_re.comp (continuous_fst.comp ((continuous_slidRay
      hc.contDiff_profile.continuous m).comp (by fun_prop)))).continuousOn
    (show y ∈ Icc (slidRay (S.shift b) m (2, 0)).1.re _ from
      ⟨by rw [slidRay_of_two_le le_rfl]; dsimp; linarith, by
        simp [slidRay, smoothTransition.one_of_one_le
          (show (1 : ℝ) ≤ 2 - ‖S.shape b ⟨-m, 1⟩‖⁻¹ by linarith)]
        linarith⟩)
  have hst : (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m :=
    ⟨⟨ht.1, by linarith [ht.2]⟩, le_rfl, zero_le_one⟩
  have hline : ∀ u ∈ Icc (-3 : ℝ) 3, ((y : ℂ) + u * Complex.I, (0 : ℝ)) ∈ B := fun u hu =>
    ⟨by simpa using ⟨hy.1, by linarith [hy.2.1]⟩, by simpa using abs_le.2 hu, rfl⟩
  have h2 : f ((y : ℂ) + t * Complex.I, (0 : ℝ)) ∈ closure R :=
    hspread ((fun u : ℝ => ((y : ℂ) + u * Complex.I, (0 : ℝ))) '' Icc (-3) 3)
      (image_subset_iff.2 hline) (isPreconnected_Icc.image _ (by fun_prop))
      (by
        rintro _ ⟨u, hu, rfl⟩ hu1 _ ⟨v, hv, rfl⟩
        rw [hsheet _ (hline v hv)]
        simpa using (hsheet _ (hline u hu)).1 hu1)
      ⟨_, mem_image_of_mem _ (abs_le.1 hp.2.1), h1⟩ _
      (mem_image_of_mem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hpt : S.point b m (t, 0) = f ((y : ℂ) + t * Complex.I, (0 : ℝ)) :=
    congrArg f (Prod.ext (Complex.ext (by simpa using hty) (by simp [slidRay])) rfl)
  exact disjoint_left.1 hd ⟨hpt ▸ h2, h.point_mem hm hst⟩
    (hpt ▸ hcol _ (hline t ⟨by linarith [ht.1], by linarith [ht.2]⟩))

end Canon.Sutured.Frame.Slides

end
