/-
Controlled extensions along a Euclidean factor.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Controlled.Remainder
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Basic
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Glue

/-!
# Controlled extensions along a Euclidean factor

On the part of a Euclidean factor suppose that the coordinate tells apart the points of
non-positive height.  If extensions are controlled where the height is positive, then a flow
leaves an isotopy which stands still on a band of small heights.  By injectivity nothing crosses
the band, so the isotopy below it, continued by the identity, is short along the factor, and short
extension along the factor solves it by a move which is short in the space: below a small height
coordinate and point are nearly the same.

## Main results

* `Topology.EuclideanFactor.exists_tube`, `Topology.EuclideanFactor.exists_diagonal_tube`.
* `Topology.EuclideanFactor.ShortExtension.controlledExtensionIn`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

open PartialFamily

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Y : ConicallySmoothStratifiedSpace} {P : EuclideanFactor V Y}

namespace EuclideanFactor

variable [ProperSpace V]

/-- The coordinate tells apart the points of non-positive height. -/
def SeparatesBottom (P : EuclideanFactor V Y) : Prop :=
  InjOn P.coord (P.domain ∩ P.height ⁻¹' Iic 0)

/-- Over a compact set of coordinates, points of small height with close coordinates are close. -/
theorem exists_diagonal_tube (h₀ : P.SeparatesBottom) {B : Set V} (hB : IsCompact B)
    {W : Set (Y.carrier × Y.carrier)} (hW : W ∈ 𝓝ˢ (diagonal Y.carrier)) :
    ∃ γ > 0, ∀ y ∈ P.domain, ∀ y' ∈ P.domain, P.coord y ∈ B →
      dist (P.coord y') (P.coord y) < γ → P.height y < γ → P.height y' < γ → (y, y') ∈ W := by
  set L := {y | y ∈ P.domain ∧ P.coord y ∈ Metric.cthickening 1 B ∧ P.height y ≤ 1}
  have hL : IsCompact L := P.isCompact_block _ hB.cthickening 1
  let f : Y.carrier × Y.carrier → ℝ := fun q =>
    max (dist (P.coord q.2) (P.coord q.1)) (max (P.height q.1) (P.height q.2))
  have hsub : MapsTo Prod.fst (L ×ˢ L) P.domain ∧ MapsTo Prod.snd (L ×ˢ L) P.domain :=
    ⟨fun q hq => hq.1.1, fun q hq => hq.2.1⟩
  have hf : ContinuousOn f (L ×ˢ L) :=
    (continuous_dist.comp_continuousOn
      ((P.continuousOn_coord.comp continuousOn_snd hsub.2).prodMk
        (P.continuousOn_coord.comp continuousOn_fst hsub.1))).sup
      ((P.continuousOn_height.comp continuousOn_fst hsub.1).sup
        (P.continuousOn_height.comp continuousOn_snd hsub.2))
  obtain ⟨b, hb, hbf⟩ := ((hL.prod hL).inter_right isOpen_interior.isClosed_compl).exists_forall_le'
    (hf.mono inter_subset_left) (a := 0) (s := L ×ˢ L ∩ (interior W)ᶜ) fun q hq => by
      by_contra h
      simp only [f, not_lt, max_le_iff] at h
      refine hq.2 (subset_interior_iff_mem_nhdsSet.2 hW ?_)
      exact h₀ ⟨hq.1.1.1, h.2.1⟩ ⟨hq.1.2.1, h.2.2⟩ (dist_le_zero.1 h.1).symm
  refine ⟨min 1 b, lt_min one_pos hb, fun y hy y' hy' hyB hd h h' => ?_⟩
  simp only [lt_min_iff] at hd h h'
  by_contra hW'
  have hq : (y, y') ∈ L ×ˢ L ∩ (interior W)ᶜ :=
    ⟨⟨⟨hy, Metric.self_subset_cthickening B hyB, h.1.le⟩,
      hy', Metric.mem_cthickening_of_dist_le _ _ _ _ hyB hd.1.le, h'.1.le⟩,
      fun hi => hW' (interior_subset hi)⟩
  exact absurd (hbf _ hq) (not_le.2 (max_lt hd.2 (max_lt h.2 h'.2)))

/-- An open set around a compact set of the part has in it a tube over a neighbourhood of the
coordinates of the bottom points of the compact set, and the compact set has low points only over
a compact set of these coordinates. -/
theorem exists_tube (h₀ : P.SeparatesBottom) {C₀ O₁ : Set Y.carrier} (hC₀ : IsCompact C₀)
    (hC : C₀ ⊆ P.domain) (hO₁ : IsOpen O₁) (hCO : C₀ ⊆ O₁) :
    ∃ (B CT : Set V), IsOpen B ∧ IsCompact (closure B) ∧ IsCompact CT ∧ CT ⊆ B ∧ ∃ η > 0,
      (∀ y ∈ P.domain, P.coord y ∈ closure B → P.height y ≤ η → y ∈ O₁) ∧
      ∀ y ∈ C₀, P.height y ≤ η → P.coord y ∈ CT := by
  have hcl : IsClosed (C₀ ∩ P.height ⁻¹' Iic 0) :=
    (P.continuousOn_height.mono hC).preimage_isClosed_of_isClosed hC₀.isClosed isClosed_Iic
  set K := P.coord '' (C₀ ∩ P.height ⁻¹' Iic 0)
  have hK : IsCompact K := (hC₀.of_isClosed_subset hcl inter_subset_left).image_of_continuousOn
    (P.continuousOn_coord.mono (inter_subset_left.trans hC))
  obtain ⟨L, hL, hCL⟩ := exists_compact_superset hK
  set Z := P.coord '' ({y | y ∈ P.domain ∧ P.coord y ∈ L ∧ P.height y ≤ 0} \ O₁)
  have hZ : IsCompact Z := ((P.isCompact_block L hL 0).diff hO₁).image_of_continuousOn
    (P.continuousOn_coord.mono fun y hy => hy.1.1)
  obtain ⟨B, hB, hCB, hBG, hBc⟩ := exists_open_between_and_isCompact_closure hK
    (isOpen_interior.sdiff hZ.isClosed) (U := interior L \ Z) (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨hCL ⟨y, hy, rfl⟩, ?_⟩
      rintro ⟨y', ⟨⟨hy'd, -, hy'h⟩, hy'O⟩, hyy⟩
      exact hy'O (h₀ ⟨hy'd, hy'h⟩ ⟨hC hy.1, hy.2⟩ hyy ▸ hCO hy.1))
  obtain ⟨CT, hCT, hKT, hCTB⟩ := exists_compact_between hK hB hCB
  obtain ⟨a, ha, hfa⟩ := ((P.isCompact_block _ hBc 1).diff hO₁).exists_forall_le'
    (P.continuousOn_height.mono fun y hy => hy.1.1) (a := 0) fun y hy => by
      by_contra h
      exact (hBG hy.1.2.1).2
        ⟨y, ⟨⟨hy.1.1, interior_subset (hBG hy.1.2.1).1, not_lt.1 h⟩, hy.2⟩, rfl⟩
  obtain ⟨b, hb, hfb⟩ := (hC₀.of_isClosed_subset
    ((P.continuousOn_coord.mono hC).preimage_isClosed_of_isClosed hC₀.isClosed
      (isOpen_interior (s := CT)).isClosed_compl) inter_subset_left).exists_forall_le'
    (P.continuousOn_height.mono (inter_subset_left.trans hC)) (a := 0) fun y hy => by
      by_contra h
      exact hy.2 (hKT ⟨y, ⟨hy.1, not_lt.1 h⟩, rfl⟩)
  obtain ⟨η, hη, hηab⟩ := exists_between (lt_min one_pos (lt_min ha hb))
  simp only [lt_min_iff] at hηab
  refine ⟨B, CT, hB, hBc, hCT, hCTB, η, hη, fun y hy hyB hyη => ?_, fun y hy hyη => ?_⟩
  · by_contra hyO
    exact absurd (hfa y ⟨⟨hy, hyB, hyη.trans hηab.1.le⟩, hyO⟩)
      (not_le.2 (hyη.trans_lt hηab.2.1))
  · by_contra hyT
    exact absurd (hfb y ⟨hy, fun h => hyT (interior_subset h)⟩)
      (not_le.2 (hyη.trans_lt hηab.2.2))

omit [ProperSpace V] in
/-- Near the diagonal, the partners of the points of a compact low set are in the part, low and
with close coordinates. -/
theorem exists_nhdsSet_diagonal_short {K : Set Y.carrier} (hK : IsCompact K) (hKP : K ⊆ P.domain)
    {δ h : ℝ} (hδ : 0 < δ) (hKh : ∀ y ∈ K, P.height y < h) :
    ∃ W ∈ 𝓝ˢ (diagonal Y.carrier), ∀ y y', (y, y') ∈ W → y ∈ K →
      y' ∈ P.domain ∧ dist (P.coord y') (P.coord y) < δ ∧ P.height y' < h := by
  refine ⟨Kᶜ ×ˢ univ ∪ P.domain ×ˢ P.domain ∩
    (fun q : Y.carrier × Y.carrier => (dist (P.coord q.2) (P.coord q.1), P.height q.2)) ⁻¹'
      (Iio δ ×ˢ Iio h), ?_, fun y y' hW hy => ?_⟩
  · refine IsOpen.mem_nhdsSet (((hK.isClosed.isOpen_compl.prod isOpen_univ).union
      (((continuous_dist.comp_continuousOn
        ((P.continuousOn_coord.comp (s := P.domain ×ˢ P.domain) continuousOn_snd
          fun q hq => hq.2).prodMk
        (P.continuousOn_coord.comp continuousOn_fst fun q hq => hq.1))).prodMk
        (P.continuousOn_height.comp continuousOn_snd fun q hq => hq.2)).isOpen_inter_preimage
          (P.isOpen_domain.prod P.isOpen_domain) (isOpen_Iio.prod isOpen_Iio)))) |>.2 ?_
    rintro ⟨y, y'⟩ (rfl : y = y')
    by_cases hy : y ∈ K
    · exact Or.inr ⟨⟨hKP hy, hKP hy⟩, by simpa using hδ, hKh y hy⟩
    · exact Or.inl ⟨hy, trivial⟩
  · obtain ⟨⟨-, hy'⟩, h1, h2⟩ := hW.resolve_left fun h => h.1 hy
    exact ⟨hy', h1, h2⟩

/-- **Short extension along a factor gives controlled extensions on its part**, if they are
controlled where the height is positive. -/
theorem ShortExtension.controlledExtensionIn (hT : P.ShortExtension) (h₀ : P.SeparatesBottom)
    (hoff : ControlledExtensionIn Y (P.domain ∩ P.height ⁻¹' Ioi 0)) :
    ControlledExtensionIn Y P.domain := by
  intro C₀ O₀ hC₀ hO₀ hCO _ hO₀P Vρ hρ Vε hε
  have hC₀P : C₀ ⊆ P.domain := hCO.trans (subset_closure.trans hO₀P)
  have := Y.weaklyLocallyCompactSpace
  obtain ⟨O₁, hO₁, hCO₁, hO₁₀, hO₁c⟩ :=
    exists_open_between_and_isCompact_closure hC₀ hO₀ hCO
  obtain ⟨B, CT, hB, hBc, hCT, hCTB, η₀, hη₀, htube, hlow⟩ := exists_tube h₀ hC₀ hC₀P hO₁ hCO₁
  obtain ⟨Vρ', hρ', hrem⟩ := exists_margin_remainder hO₁c hO₀ hO₁₀ hρ
  obtain ⟨W, hW, hWε⟩ := exists_nhdsSet_diagonal_comp hO₁c hε
  obtain ⟨γ, hγ, hnear⟩ := exists_diagonal_tube h₀ hBc (inter_mem hW hρ')
  set η := min η₀ γ with hη_def
  have hη : 0 < η := lt_min hη₀ hγ
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  have hηγ : η ≤ γ := min_le_right _ _
  obtain ⟨δ, hδ, hshort⟩ := hT CT B (η / 4) (η / 3) γ γ hCT hB hCTB (by linarith) hγ hγ
  -- the band and what lies above it
  set band := {y | y ∈ P.domain ∧ P.coord y ∈ closure B ∧ P.height y ≤ η₀}
  have hband₀ : IsCompact band := P.isCompact_block _ hBc η₀
  have hbP : band ∪ C₀ ⊆ P.domain := union_subset (fun y hy => hy.1) hC₀P
  set P' := (band ∪ C₀) ∩ P.height ⁻¹' Ici (η / 4)
  have hP'c : IsCompact P' := (hband₀.union hC₀).of_isClosed_subset
    ((P.continuousOn_height.mono hbP).preimage_isClosed_of_isClosed
      (hband₀.union hC₀).isClosed isClosed_Ici) inter_subset_left
  obtain ⟨O₂, hO₂, hP'O₂, hO₂sub, hO₂c⟩ := exists_open_between_and_isCompact_closure hP'c
    (hO₁.inter (P.continuousOn_height.isOpen_inter_preimage P.isOpen_domain isOpen_Ioi))
    (U := O₁ ∩ (P.domain ∩ P.height ⁻¹' Ioi 0)) (fun y hy =>
      ⟨hy.1.elim (fun h => htube y h.1 h.2.1 h.2.2) (fun h => hCO₁ h), hbP hy.1,
        lt_of_lt_of_le (show (0 : ℝ) < η / 4 by linarith) (mem_Ici.1 hy.2)⟩)
  have hP' : ControlledOn Y P' O₁ :=
    (hoff P' O₂ hP'c hO₂ hP'O₂ hO₂c (hO₂sub.trans inter_subset_right)).mono subset_rfl
      (subset_closure.trans (hO₂sub.trans inter_subset_left))
  obtain ⟨V₂, hV₂, hV₂sh⟩ := exists_nhdsSet_diagonal_short (P := P) (h := η)
    (P.isCompact_block _ hBc (η / 2)) (fun y hy => hy.1) hδ
    fun y hy => hy.2.2.trans_lt (by linarith)
  obtain ⟨Vδ, hVδ, hflow⟩ := hrem P' hP'c hP' (W ∩ V₂) (inter_mem hW hV₂)
  refine ⟨Vδ, hVδ, fun E _ _ _ H U C A hH hU hsh hC hCU hA hHA hm => ?_⟩
  obtain ⟨U', Φ, hU', hCU', hΦ, hΦW, hR₀, hRsh, hR, hmR⟩ :=
    hflow E H U C A hH hU hsh hC (hCU.trans (prod_mono_right (subset_univ _))) hA hHA hm
  set R := H.clamp.remainder Φ
  -- nothing crosses the band
  have hband : ∀ e ∈ U', ∀ y ∈ band, η / 4 ≤ P.height y → ∀ τ : ℝ,
      ((τ, e), y) ∈ R.source ∧ R.fn ((τ, e), y) = y := fun e he y hy hy' =>
    (hR (e, y) (Or.inr ⟨he, Or.inl hy, hy'⟩)).self_of_nhds
  set S : Set ((ℝ × E) × Y.carrier) :=
    (R.source ∩ (univ ×ˢ U') ×ˢ (P.over B ∩ P.height ⁻¹' Iio (η / 2))) ∩
      R.fn ⁻¹' (P.domain ∩ P.height ⁻¹' Iio η₀)
  set D : Set ((ℝ × E) × Y.carrier) := univ ×ˢ (P.over B ∩ P.height ⁻¹' Ioi (η / 4))
  have hover : IsOpen (P.over B ∩ P.height ⁻¹' Ioi (η / 4)) :=
    (P.continuousOn_height.mono inter_subset_left).isOpen_inter_preimage
      (P.isOpen_over hB) isOpen_Ioi
  have hS : IsOpen S := (R.continuousOn_fn.mono inter_subset_left).isOpen_inter_preimage
    (R.open_source.inter ((isOpen_univ.prod hU').prod (P.isOpen_below hB _)))
    (P.continuousOn_height.isOpen_inter_preimage P.isOpen_domain isOpen_Iio)
  have hSD : ∀ z ∈ S, z ∈ D → R.fn z = z.2 := fun z hz hz' =>
    (hband z.1.2 hz.1.2.1.2 z.2 ⟨hz'.2.1.1, subset_closure hz'.2.1.2,
      le_of_lt (lt_of_lt_of_le (mem_Iio.1 hz.1.2.2.2) (by linarith))⟩
      (mem_Ioi.1 hz'.2.2).le z.1.1).2
  have hcross : ∀ z ∈ S, (z.1, R.fn z) ∈ D → R.fn z = z.2 := fun z hz hz' => by
    obtain ⟨h1, h2⟩ := hband z.1.2 hz.1.2.1.2 (R.fn z) ⟨hz.2.1, subset_closure hz'.2.1.2,
      (mem_Iio.1 hz.2.2).le⟩ (mem_Ioi.1 hz'.2.2).le z.1.1
    exact R.eq_of_fn_eq (e := z.1) h1 hz.1.1 h2
  obtain ⟨G, hGs, -, hG⟩ := exists_glue (fun b : Bool => cond b R (PartialFamily.refl _ _))
    (fun b => cond b S D) (fun b => by cases b; exacts [isOpen_univ.prod hover, hS])
    (fun b => by cases b; exacts [subset_univ _, fun z hz => hz.1.1])
    (fun b b' z hz => by
      cases b <;> cases b'
      exacts [rfl, (hSD z hz.2 hz.1).symm, hSD z hz.1 hz.2, rfl])
    (fun b b' e y y' hy hy' h => by
      cases b <;> cases b' <;> simp only [cond_true, cond_false, refl_fn] at hy hy' h
      · exact h
      · exact (h.trans (hcross _ hy' (show (e, R.fn (e, y')) ∈ D by rwa [← h])) :)
      · exact ((hcross _ hy (show (e, R.fn (e, y)) ∈ D by rwa [h])).symm.trans h :)
      · exact R.eq_of_fn_eq hy.1.1 hy'.1.1 h)
  have hGS : ∀ z ∈ S, z ∈ G.source ∧ G.fn z = R.fn z := fun z hz =>
    ⟨hGs ▸ mem_iUnion.2 ⟨true, hz⟩, hG true hz⟩
  have hGD : ∀ z ∈ D, z ∈ G.source ∧ G.fn z = z.2 := fun z hz =>
    ⟨hGs ▸ mem_iUnion.2 ⟨false, hz⟩, hG false hz⟩
  have hGcases : ∀ z ∈ G.source, z ∈ S ∨ z ∈ D := fun z hz => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hGs ▸ hz)
    cases b
    exacts [Or.inr hb, Or.inl hb]
  have hlowS : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e ∈ U', ∀ y ∈ P.over B, P.height y < η / 2 →
      ((τ, e), y) ∈ S ∧ dist (P.coord (R.fn ((τ, e), y))) (P.coord y) < δ := by
    intro τ hτ e he y hy hyη
    obtain ⟨hs, hsh'⟩ := hRsh e he y (htube y hy.1 (subset_closure hy.2)
      (hyη.le.trans (by linarith))) τ hτ
    obtain ⟨h1, h2, h3⟩ := hV₂sh _ _ hsh'.2 ⟨hy.1, subset_closure hy.2, hyη.le⟩
    exact ⟨⟨⟨hs, ⟨trivial, he⟩, hy, hyη⟩, h1, h3.trans_le hηη₀⟩, h2⟩
  have hlowD : ∀ (τ : ℝ) (e : E), ∀ y ∈ P.over B, η / 2 ≤ P.height y → ((τ, e), y) ∈ D :=
    fun τ e y hy hyη => ⟨trivial, hy, lt_of_lt_of_le (by linarith) hyη⟩
  -- the old fixed set read in the coordinate
  set low := {y | y ∈ P.domain ∧ P.coord y ∈ closure B ∧ P.height y ≤ η / 3}
  set A₀ : Set (E × V) := (fun z => (z.1, P.coord z.2)) '' (A ∩ univ ×ˢ low)
  have hGshort : P.IsShortIsotopy G U' B A₀ (η / 4) γ δ := by
    refine ⟨fun e y hy => ?_, fun τ hτ e he y hy => ?_, fun τ hτ e he y hy => ?_,
      fun τ hτ e he y hy => ?_, fun τ hτ e he y hy hyh => ?_, ?_⟩
    · rcases hGcases _ hy with h | h
      · rw [(hGS _ h).2]
        exact hR₀ e y h.1.1
      · exact (hGD _ h).2
    · rcases lt_or_ge (P.height y) (η / 2) with h | h
      exacts [(hGS _ (hlowS τ hτ e he y hy h).1).1, (hGD _ (hlowD τ e y hy h)).1]
    · rcases lt_or_ge (P.height y) (η / 2) with h | h
      · rw [(hGS _ (hlowS τ hτ e he y hy h).1).2]
        exact (hlowS τ hτ e he y hy h).1.2.1
      · rw [(hGD _ (hlowD τ e y hy h)).2]
        exact hy.1
    · rcases lt_or_ge (P.height y) (η / 2) with h | h
      · rw [(hGS _ (hlowS τ hτ e he y hy h).1).2]
        exact (hlowS τ hτ e he y hy h).2
      · rw [(hGD _ (hlowD τ e y hy h)).2]
        simpa using hδ
    · rcases lt_or_ge (P.height y) (η / 2) with h | h
      · rw [(hGS _ (hlowS τ hτ e he y hy h).1).2]
        exact (hband e he y ⟨hy.1, subset_closure hy.2, by linarith⟩ hyh τ).2
      · exact (hGD _ (hlowD τ e y hy h)).2
    · rintro _ ⟨⟨e, a⟩, ⟨haA, -, had, haB, hah⟩, rfl⟩ he y hy hay
      rcases lt_or_ge (η / 4) (P.height y) with h | h
      · filter_upwards [(continuous_snd.tendsto (e, y)).eventually
          (hover.mem_nhds ⟨hy, h⟩)] with w hw τ _
        exact (hGD ((τ, w.1), w.2) ⟨trivial, hw⟩).2
      · have hya : (a, y) ∈ Vρ' :=
          (hnear a had y hy.1 haB hay (by linarith) (by linarith)).2
        filter_upwards [hmR (e, a) haA he y
          (htube y hy.1 (subset_closure hy.2) (by linarith)) hya,
          (hU'.prod (P.isOpen_below hB (η / 2))).mem_nhds
            (show (e, y) ∈ U' ×ˢ (P.over B ∩ P.height ⁻¹' Iio (η / 2)) from
              ⟨he, hy, show P.height y < η / 2 by linarith⟩)] with w hw hw' τ hτ
        rw [(hGS _ (hlowS τ hτ w.1 hw'.1 w.2 hw'.2.1 hw'.2.2).1).2]
        exact hw τ hτ
  obtain ⟨Ψ, hΨ, hΨγ⟩ := hshort E G U' (Prod.fst '' C) A₀ hU' (hC.image continuous_fst)
    (by rintro _ ⟨z, hz, rfl⟩; exact (hCU' hz).1) hGshort
  have hout : ∀ z : E × Y.carrier, z.2 ∉ low → Ψ.fn z = z.2 := fun z hz =>
    hΨ.eq_self z fun h => hz ⟨h.2.1.1, subset_closure h.2.1.2, le_of_lt h.2.2⟩
  have hlowc : IsClosed low := (P.isCompact_block _ hBc (η / 3)).isClosed
  -- the two parts
  set P₁ := C₀ ∩ P.height ⁻¹' Ici (η / 2)
  have hP₁P' : P₁ ⊆ P' := fun y hy => ⟨Or.inr hy.1, le_trans (show η / 4 ≤ η / 2 by linarith) (mem_Ici.1 hy.2)⟩
  have hΨR : R.Solves Ψ (C ∩ univ ×ˢ (C₀ ∩ P.height ⁻¹' Iic (η / 2))) (univ ×ˢ O₁)
      (A ∪ C ∩ univ ×ˢ P₁) := by
    refine ⟨hΨ.isMove, fun z hz => ?_, fun z hz => hout z fun h => hz ⟨trivial, ?_⟩,
      fun z hz => ?_, fun e he y => hΨ.trivial e (fun τ y' hy' => ?_) y⟩
    · obtain ⟨hzC, -, hz₀, hzη⟩ := hz
      have hzη₀ : P.height z.2 ≤ η₀ := le_trans hzη (by linarith)
      filter_upwards [hΨ.exact_near z ⟨⟨z, hzC, rfl⟩, hC₀P hz₀, hlow _ hz₀ hzη₀⟩,
        (hU'.prod (P.isOpen_below hB η)).mem_nhds
          (show z ∈ U' ×ˢ (P.over B ∩ P.height ⁻¹' Iio η) from
            ⟨(hCU' hzC).1, ⟨hC₀P hz₀, hCTB (hlow _ hz₀ hzη₀)⟩,
              show P.height z.2 < η from lt_of_le_of_lt hzη (by linarith)⟩)] with w hw hw'
      rcases hGcases _ hw.1 with h | h
      · exact ⟨h.1.1, hw.2.trans (hGS _ h).2⟩
      · obtain ⟨hs, hfix⟩ := hband w.1 hw'.1 w.2 ⟨hw'.2.1.1, subset_closure hw'.2.1.2,
          le_of_lt (lt_of_lt_of_le hw'.2.2 hηη₀)⟩ (mem_Ioi.1 h.2.2).le 1
        exact ⟨hs, hw.2.trans ((hGD _ h).2.trans hfix.symm)⟩
    · exact htube _ h.1 h.2.1 (h.2.2.trans (by linarith))
    · by_cases hzl : z.2 ∈ low
      · refine hΨ.fixed z ⟨hzl.1, ?_⟩
        rcases hz with hz | hz
        · exact ⟨z, ⟨hz, trivial, hzl⟩, rfl⟩
        · exact absurd hzl.2.2 (not_le.2 (lt_of_lt_of_le (by linarith) (mem_Ici.1 hz.2.2.2)))
      · filter_upwards [(continuous_snd.tendsto z).eventually
          (hlowc.isOpen_compl.mem_nhds hzl)] with w hw
        exact hout w hw
    · rcases hGcases _ hy' with h | h
      · exact (hGS _ h).2.trans (he τ y' h.1.1)
      · exact (hGD _ h).2
  have hΨW : ∀ z, (z.2, Ψ.fn z) ∈ W := fun z => by
    by_cases hz : z ∈ univ ×ˢ (P.over B ∩ P.height ⁻¹' Iio (η / 3))
    · obtain ⟨-, h', h''⟩ := (hΨ.isMove.mk_fn_mem_iff hΨ.eq_self z).2 hz
      exact (hnear z.2 hz.2.1.1 _ h'.1 (subset_closure hz.2.1.2) (hΨγ z.1 z.2 hz.2.1.1)
        (lt_of_lt_of_le (mem_Iio.1 hz.2.2) (by linarith))
        (lt_of_lt_of_le (mem_Iio.1 h'') (by linarith))).1
    · rw [hΨ.eq_self z hz]
      exact subset_of_mem_nhdsSet hW rfl
  obtain ⟨Ψ', hΨ', hΨ'ε⟩ := Solves.exists_union_controlled (subset_closure.trans hO₁₀) hε hWε
    { hΦ with exact_near := fun z hz => hΦ.exact_near z ⟨hz.1, trivial, hP₁P' hz.2.2⟩ }
    (fun w => (hΦW w).1) hΨR hΨW
  refine ⟨Ψ', hΨ'.mono (fun z hz => ?_) subset_rfl subset_rfl, hΨ'ε⟩
  rcases le_total (η / 2) (P.height z.2) with h | h
  · exact Or.inl ⟨hz, trivial, (hCU hz).2, h⟩
  · exact Or.inr ⟨hz, trivial, (hCU hz).2, h⟩

end EuclideanFactor

end Topology
