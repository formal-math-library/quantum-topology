/-
Straightening an end of a framed arc at a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Ends
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Straightening an end of an arc

An end of a generalized framed arc is brought into straight position in a chart centred at its
puncture.  First the band is narrowed, so that the direction of its velocity hardly varies along
the end, then it is interpolated with the straight band by a slow cut-off inside a box around the
end which the rest of the link does not meet.

## Main statements

* `Skein.RogerYang.Straighten.IsArcParam.comp_map`: an arc in other parameters.
* `Skein.RogerYang.Straighten.IsArcParam.endCoords_deriv`: an end in a chart.
* `Skein.RogerYang.Straighten.exists_family_of_coords`: changing ends of a family of arcs in a
  chart, inside boxes from `Skein.RogerYang.Straighten.exists_box`.
* `Skein.RogerYang.Straighten.exists_family_straighten`: the straightening of a family of ends
  whose velocities have nearly constant directions.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {v : Sbar} {A : ℝ × ℝ → Sbar × ℝ}

theorem uniqueDiffOn_bandRect : UniqueDiffOn ℝ bandRect :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

theorem endRect_subset_bandRect {δ : ℝ} (hδ : δ ≤ 1) : endRect δ ⊆ bandRect :=
  endRect_mono hδ

theorem zero_mk_mem_endRect {δ s : ℝ} (hδ : 0 ≤ δ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((0 : ℝ), s) ∈ endRect δ :=
  ⟨⟨le_rfl, hδ⟩, hs⟩

/-- An arc composed with a change of parameters which has injective differential and maps ends
to ends, upwards, is an arc. -/
theorem IsArcParam.comp_map (hA : IsArcParam V A) {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hmaps : MapsTo φ bandRect bandRect) (hinj : InjOn φ bandRect)
    (hd : ∀ p ∈ bandRect, Function.Injective (fderiv ℝ φ p))
    (hend : ∀ p ∈ bandRect, ((φ p).1 = 0 ∨ (φ p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1))
    (hfst : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, (φ (t, s)).1 = (φ (t, 0)).1)
    (hmono : ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (φ (t, s)).2) (Icc (-1) 1)) :
    IsArcParam V (A ∘ φ) := by
  have hmem : ∀ {t s : ℝ}, t ∈ ({0, 1} : Set ℝ) → s ∈ Icc (-1 : ℝ) 1 →
      (φ (t, s)).1 ∈ ({0, 1} : Set ℝ) ∧ (φ (t, s)).2 ∈ Icc (-1 : ℝ) 1 := fun {t s} ht hs => by
    have hp : ((t, s) : ℝ × ℝ) ∈ bandRect := by
      rcases ht with rfl | rfl
      exacts [⟨⟨le_rfl, zero_le_one⟩, hs⟩, ⟨⟨zero_le_one, le_rfl⟩, hs⟩]
    refine ⟨?_, (hmaps hp).2⟩
    rcases (hend _ hp).2 ht with h | h
    exacts [Or.inl h, Or.inr h]
  refine ⟨hA.contMDiffOn.comp hφ.contMDiff.contMDiffOn hmaps, fun p hp => ?_,
    hA.injOn.comp hinj hmaps, fun p hp => (hA.mem_iff _ (hmaps hp)).trans (hend p hp),
    fun t ht s hs => ?_, fun t ht s hs s' hs' hlt => ?_⟩
  · have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ bandRect p :=
      ((hφ.differentiable (by simp)) p).mdifferentiableAt.mdifferentiableWithinAt
    rw [mfderivWithin_comp p ((hA.contMDiffOn.mdifferentiableOn (by simp)) _ (hmaps hp)) h1 hmaps
      (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt]
    refine (hA.injective_mfderivWithin _ (hmaps hp)).comp ?_
    rw [mfderivWithin_eq_fderivWithin,
      fderivWithin_eq_fderiv (uniqueDiffOn_bandRect p hp) (hφ.differentiable (by simp) p)]
    exact hd p hp
  · obtain ⟨h1, h2⟩ := hmem ht hs
    obtain ⟨h3, h4⟩ := hmem ht (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    have e1 := hA.vertical _ h1 _ h2
    have e2 := hA.vertical _ h3 _ h4
    simp only [Function.comp_apply]
    rw [e1, e2, hfst t ht s]
  · obtain ⟨h1, h2⟩ := hmem ht hs
    obtain ⟨h3, h4⟩ := hmem ht hs'
    have e : φ (t, s') = ((φ (t, s)).1, (φ (t, s')).2) :=
      Prod.ext ((hfst t ht s').trans (hfst t ht s).symm) rfl
    have := hA.strictMonoOn _ h1 h2 h4 (hmono t ht hs hs' hlt)
    simp only [Function.comp_apply]
    rwa [e]

/-- An arc run through backwards is an arc. -/
theorem IsArcParam.comp_endFlip (hA : IsArcParam V A) (e : Bool) :
    IsArcParam V (A ∘ endFlip e) := by
  cases e
  · exact hA
  · refine hA.comp_map (contDiff_endFlip _) (mapsTo_endFlip _)
      (Function.LeftInverse.injective (endFlip_endFlip true)).injOn (fun p _ => ?_) (fun p _ => ?_)
      (fun t _ s => rfl) fun t _ s _ s' _ h => h
    · have h : HasFDerivAt (endFlip true)
          ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
      rw [h.fderiv]
      intro x y hxy
      simpa [Prod.ext_iff] using hxy
    · simp only [endFlip]
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith

/-- A narrowed arc is an arc. -/
theorem IsArcParam.comp_narrow (hA : IsArcParam V A) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    IsArcParam V (A ∘ fun p : ℝ × ℝ => (p.1, l * p.2)) := by
  have hφ : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => (p.1, l * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (l • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p =>
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul l)
  refine hA.comp_map (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)) ?_ ?_ (fun p _ => ?_)
    (fun p _ => Iff.rfl) (fun t _ s => rfl) fun t _ s _ s' _ h => mul_lt_mul_of_pos_left h hl
  · rintro ⟨t, s⟩ ⟨ht, hs⟩
    refine ⟨ht, ?_⟩
    constructor <;> nlinarith [hs.1, hs.2]
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (mul_left_cancel₀ hl.ne' e.2)
  · rw [(hφ p).fderiv]
    intro x y hxy
    simpa [Prod.ext_iff, hl.ne'] using hxy

/-- The product of the inverse chart with the identity of the heights. -/
theorem IsEndChart.contMDiffOn_prodMap_symm (hχ : IsEndChart V χ v) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map χ.symm (id : ℝ → ℝ))
      (χ.target ×ˢ univ) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hχ.contMDiffOn_symm.prodMap contMDiffOn_id

/-- The inverse chart times the identity has injective differential. -/
theorem IsEndChart.injective_mfderiv_prodMap_symm (hχ : IsEndChart V χ v) {q : ℂ × ℝ}
    (hq : q.1 ∈ χ.target) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ.symm (id : ℝ → ℝ)) q) := by
  have ho : IsOpen (χ.target ×ˢ (univ : Set ℝ)) := χ.open_target.prod isOpen_univ
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ.symm (id : ℝ → ℝ)) q :=
    (hχ.contMDiffOn_prodMap_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      (ho.mem_nhds ⟨hq, mem_univ _⟩)
  have h2' : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ (Prod.map χ (id : ℝ → ℝ))
      (χ.source ×ˢ univ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hχ.contMDiffOn.prodMap contMDiffOn_id
  have h2 : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) (Prod.map χ (id : ℝ → ℝ))
      (Prod.map χ.symm (id : ℝ → ℝ) q) :=
    (h2'.mdifferentiableOn (by simp)).mdifferentiableAt
      ((χ.open_source.prod isOpen_univ).mem_nhds ⟨χ.map_target hq, mem_univ _⟩)
  have h3 := mfderiv_comp q h2 h1
  have h4 : (Prod.map χ (id : ℝ → ℝ) ∘ Prod.map χ.symm (id : ℝ → ℝ)) =ᶠ[𝓝 q] id :=
    eventually_of_mem (ho.mem_nhds ⟨hq, mem_univ _⟩) fun x hx =>
      Prod.ext (χ.right_inv hx.1) rfl
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  intro x y hxy
  have h5 := congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) (Prod.map χ (id : ℝ → ℝ))
    (Prod.map χ.symm (id : ℝ → ℝ) q)) hxy
  have e : ∀ x, mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) (Prod.map χ (id : ℝ → ℝ))
      (Prod.map χ.symm (id : ℝ → ℝ) q)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ.symm (id : ℝ → ℝ)) q x) = x :=
    fun x => (DFunLike.congr_fun h3 x).symm
  rwa [e x, e y] at h5

/-- A band written in a chart has the differential of its coordinates followed by the one of the
inverse chart. -/
theorem IsEndChart.mfderivWithin_prodMap_symm (hχ : IsEndChart V χ v) {F : ℝ × ℝ → ℂ × ℝ}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hS : UniqueDiffWithinAt ℝ S p)
    (hF : DifferentiableWithinAt ℝ F S p) (hp : (F p).1 ∈ χ.target) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ.symm (id : ℝ → ℝ) ∘ F) S p =
      (mfderiv 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ.symm (id : ℝ → ℝ)) (F p)).comp
        (fderivWithin ℝ F S p) := by
  have ho : IsOpen (χ.target ×ˢ (univ : Set ℝ)) := χ.open_target.prod isOpen_univ
  have h1 := (hχ.contMDiffOn_prodMap_symm.mdifferentiableOn (by simp)).mdifferentiableAt
    (x := F p) (ho.mem_nhds ⟨hp, mem_univ _⟩)
  rw [mfderiv_comp_mfderivWithin p h1 hF.mdifferentiableWithinAt hS.uniqueMDiffWithinAt,
    mfderivWithin_eq_fderivWithin]
  rfl

/-- Near an end the rectangle is the end rectangle. -/
theorem eventuallyEq_endRect_bandRect {δ : ℝ} (hδ : δ ≤ 1) {p : ℝ × ℝ} (hp : p.1 < δ) :
    endRect δ =ᶠ[𝓝 p] bandRect := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hp)] with q hq
  exact propext ⟨fun h => endRect_subset_bandRect hδ h, fun h => ⟨⟨h.1.1, le_of_lt hq⟩, h.2⟩⟩

/-- At an end of an arc in a chart centred at its puncture the height increases and the horizontal
velocity is not zero. -/
theorem IsArcParam.endCoords_deriv (hA : IsArcParam V A) (hχ : IsEndChart V χ (A (0, 0)).1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsrc : ∀ p ∈ endRect δ, (A p).1 ∈ χ.source) :
    (∀ s ∈ Icc (-1 : ℝ) 1, 0 < fderivWithin ℝ (fun p => (A p).2) (endRect δ) (0, s) (0, 1)) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1,
        fderivWithin ℝ (fun p => χ (A p).1) (endRect δ) (0, s) (1, 0) ≠ 0 := by
  have hA' := hA.contMDiffOn.mono (endRect_subset_bandRect hδ1)
  have hz : ContDiffOn ℝ ∞ (fun p => χ (A p).1) (endRect δ) :=
    contMDiffOn_iff_contDiffOn.1
      (hχ.contMDiffOn.comp (contMDiff_fst.comp_contMDiffOn hA') hsrc)
  have hh : ContDiffOn ℝ ∞ (fun p => (A p).2) (endRect δ) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hA')
  have hz0 : ∀ s ∈ Icc (-1 : ℝ) 1, χ (A (0, s)).1 = 0 := fun s hs => by
    rw [hA.vertical 0 (by simp) s hs, hχ.map_self]
  have hmain : ∀ s ∈ Icc (-1 : ℝ) 1,
      0 < fderivWithin ℝ (fun p => (A p).2) (endRect δ) (0, s) (0, 1) ∧
      fderivWithin ℝ (fun p => χ (A p).1) (endRect δ) (0, s) (1, 0) ≠ 0 := by
    intro s hs
    have hp : ((0 : ℝ), s) ∈ endRect δ := zero_mk_mem_endRect hδ.le hs
    have hpB : ((0 : ℝ), s) ∈ bandRect := zero_mk_mem_endRect zero_le_one hs
    set z' := fderivWithin ℝ (fun p => χ (A p).1) (endRect δ) (0, s)
    set h' := fderivWithin ℝ (fun p => (A p).2) (endRect δ) (0, s)
    have hzd : HasFDerivWithinAt (fun p => χ (A p).1) z' (endRect δ) (0, s) :=
      (hz.differentiableOn (by simp) _ hp).hasFDerivWithinAt
    have hhd : HasFDerivWithinAt (fun p => (A p).2) h' (endRect δ) (0, s) :=
      (hh.differentiableOn (by simp) _ hp).hasFDerivWithinAt
    -- the coordinates have injective differential
    have hinjF : ∀ x, z' x = 0 → h' x = 0 → x = 0 := by
      have hF : DifferentiableWithinAt ℝ (fun p => (χ (A p).1, (A p).2)) (endRect δ) (0, s) :=
        (hzd.prodMk hhd).differentiableWithinAt
      have hU := uniqueDiffOn_endRect hδ (0, s) hp
      have e1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A bandRect (0, s) =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
            (Prod.map χ.symm (id : ℝ → ℝ) ∘ fun p => (χ (A p).1, (A p).2)) (endRect δ) (0, s) := by
        rw [← mfderivWithin_congr_set (eventuallyEq_endRect_bandRect hδ1 (by exact hδ))]
        exact mfderivWithin_congr (fun q hq => Prod.ext (χ.left_inv (hsrc q hq)).symm rfl)
          (Prod.ext (χ.left_inv (hsrc _ hp)).symm rfl)
      rw [hχ.mfderivWithin_prodMap_symm hU hF (χ.map_source (hsrc _ hp))] at e1
      have hinj := hA.injective_mfderivWithin _ hpB
      rw [e1] at hinj
      intro x hx1 hx2
      have hG : fderivWithin ℝ (fun p => (χ (A p).1, (A p).2)) (endRect δ) (0, s) x = 0 := by
        rw [(hzd.prodMk hhd).fderivWithin hU]
        exact Prod.ext hx1 hx2
      refine hinj ?_
      exact congrArg (fun y => mfderiv 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Prod.map χ.symm (id : ℝ → ℝ)) (χ (A (0, s)).1, (A (0, s)).2) y)
        (hG.trans (map_zero (fderivWithin ℝ (fun p => (χ (A p).1, (A p).2)) (endRect δ) (0, s))).symm)
    have hz01 : z' (0, 1) = 0 := by
      have h1 : HasDerivWithinAt (fun σ => χ (A (0, σ)).1) (z' (0, 1)) (Icc (-1) 1) s :=
        hzd.comp_hasDerivWithinAt s
          ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)).hasDerivWithinAt
          fun τ hτ => zero_mk_mem_endRect hδ.le hτ
      have h2 : HasDerivWithinAt (fun σ => χ (A (0, σ)).1) (0 : ℂ) (Icc (-1) 1) s :=
        (hasDerivWithinAt_const s (Icc (-1 : ℝ) 1) (0 : ℂ)).congr (fun σ hσ => hz0 σ hσ)
          (hz0 _ hs)
      exact ((uniqueDiffOn_Icc (by norm_num)) s hs).eq_deriv (s := Icc (-1 : ℝ) 1) h1 h2
    have hpos : 0 < h' (0, 1) := by
      refine lt_of_le_of_ne ?_ fun h0 => ?_
      · have h1 : HasDerivWithinAt (fun σ => (A (0, σ)).2) (h' (0, 1)) (Icc (-1) 1) s :=
          hhd.comp_hasDerivWithinAt s
            ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)).hasDerivWithinAt
            fun τ hτ => zero_mk_mem_endRect hδ.le hτ
        rw [← h1.derivWithin ((uniqueDiffOn_Icc (by norm_num)) s hs)]
        exact (hA.strictMonoOn 0 (by simp)).monotoneOn.derivWithin_nonneg
      · exact one_ne_zero (congrArg Prod.snd (hinjF _ hz01 h0.symm) : (1 : ℝ) = 0)
    refine ⟨hpos, fun h10 => ?_⟩
    have e : h' (0, 1) • ((1, 0) : ℝ × ℝ) - h' (1, 0) • ((0, 1) : ℝ × ℝ) = 0 := by
      refine hinjF _ ?_ ?_
      · rw [map_sub, map_smul, map_smul, h10, hz01, smul_zero, smul_zero, sub_zero]
      · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have e' := congrArg Prod.fst e
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, sub_zero,
      Prod.fst_zero] at e'
    exact hpos.ne' e'
  exact ⟨fun s hs => (hmain s hs).1, fun s hs => (hmain s hs).2⟩

variable [T2Space Sbar]

/-- Segments of the line over a puncture which a compact family of sets and the far parts of a
family of bands miss have boxes of one size around them, in the chart, which they miss. -/
theorem exists_box (hχ : IsEndChart V χ v) {A : ℝ → ℝ × ℝ → Sbar × ℝ}
    (hA : ContinuousOn (fun q : ℝ × ℝ × ℝ => A q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect))
    {K : ℝ → Set (Sbar × ℝ)}
    (hK : IsCompact {q : ℝ × Sbar × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ K q.1}) {δ₁ : ℝ}
    {lo hi : ℝ → ℝ} (hlo : ContinuousOn lo (Icc 0 1)) (hhi : ContinuousOn hi (Icc 0 1))
    (hlh : ∀ τ ∈ Icc (0 : ℝ) 1, lo τ ≤ hi τ)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (lo τ) (hi τ), (v, y) ∉ K τ ∧
      ∀ q ∈ bandRect, δ₁ ≤ q.1 → A τ q ≠ (v, y)) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (z : ℂ) (y : ℝ), ‖z‖ < r →
      y ∈ Ioo (lo τ - ε) (hi τ + ε) → z ∈ χ.target ∧ (χ.symm z, y) ∉ K τ ∧
        ∀ q ∈ bandRect, δ₁ ≤ q.1 → A τ q ≠ (χ.symm z, y) := by
  set I := Icc (0 : ℝ) 1
  set K' : Set (ℝ × Sbar × ℝ) := {q : ℝ × Sbar × ℝ | q.1 ∈ I ∧ q.2 ∈ K q.1} ∪
    (fun q : ℝ × ℝ × ℝ => (q.1, A q.1 q.2)) '' (I ×ˢ (bandRect ∩ {p | δ₁ ≤ p.1}))
  have hfar : IsCompact (bandRect ∩ {p | δ₁ ≤ p.1}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const continuous_fst)
  have hK' : IsCompact K' := hK.union ((isCompact_Icc.prod hfar).image_of_continuousOn
    (continuous_fst.continuousOn.prodMk (hA.mono (prod_mono le_rfl inter_subset_left))))
  set W : Set (ℝ × ℂ × ℝ) :=
    {q | q.2.1 ∈ χ.target ∧ (q.1, χ.symm q.2.1, q.2.2) ∉ K'}
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun q : ℝ × ℂ × ℝ => (q.1, χ.symm q.2.1, q.2.2))
        {q | q.2.1 ∈ χ.target} :=
      continuous_fst.continuousOn.prodMk ((χ.continuousOn_symm.comp
        (continuous_fst.comp continuous_snd).continuousOn fun q hq => hq).prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
    exact hc.isOpen_inter_preimage (χ.open_target.preimage (continuous_fst.comp continuous_snd))
      hK'.isClosed.isOpen_compl
  set T : Set (ℝ × ℂ × ℝ) := (fun q : ℝ × ℝ => (q.1, (0 : ℂ),
    lo q.1 + q.2 * (hi q.1 - lo q.1))) '' (I ×ˢ I)
  have hT : IsCompact T := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => lo q.1) (I ×ˢ I) :=
      hlo.comp continuous_fst.continuousOn fun q hq => hq.1
    have h2 : ContinuousOn (fun q : ℝ × ℝ => hi q.1) (I ×ˢ I) :=
      hhi.comp continuous_fst.continuousOn fun q hq => hq.1
    exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (continuous_fst.continuousOn.prodMk (continuousOn_const.prodMk
        (h1.add (continuous_snd.continuousOn.mul (h2.sub h1)))))
  have h0t : (0 : ℂ) ∈ χ.target := hχ.map_self ▸ χ.map_source hχ.mem_source
  have hTW : T ⊆ W := by
    rintro _ ⟨⟨τ, l⟩, ⟨hτ, hl⟩, rfl⟩
    refine ⟨h0t, ?_⟩
    rw [← hχ.map_self, χ.left_inv hχ.mem_source]
    have hy : lo τ + l * (hi τ - lo τ) ∈ Icc (lo τ) (hi τ) := by
      have h1 := mul_nonneg hl.1 (sub_nonneg.2 (hlh τ hτ))
      have h2 := mul_le_of_le_one_left (sub_nonneg.2 (hlh τ hτ)) hl.2
      constructor <;> linarith
    rintro (hmem | ⟨⟨τ', q⟩, ⟨-, hq, hqt⟩, hqe⟩)
    · exact (hseg τ hτ _ hy).1 hmem.2
    · obtain ⟨rfl, hqe⟩ := Prod.mk.injEq .. ▸ hqe
      exact (hseg τ' hτ _ hy).2 q hq hqt hqe
  obtain ⟨η, hη, hsub⟩ := hT.exists_thickening_subset_open hW hTW
  refine ⟨η, η, hη, hη, fun τ hτ z y hz hy => ?_⟩
  obtain ⟨l, hl, hly⟩ : ∃ l ∈ I, |y - (lo τ + l * (hi τ - lo τ))| < η := by
    rcases le_or_gt y (lo τ) with h | h
    · exact ⟨0, left_mem_Icc.2 zero_le_one, abs_lt.2 ⟨by linarith [hy.1], by linarith⟩⟩
    rcases le_or_gt y (hi τ) with h' | h'
    · have hd : 0 < hi τ - lo τ := by linarith
      refine ⟨(y - lo τ) / (hi τ - lo τ), ⟨div_nonneg (by linarith) hd.le,
        (div_le_one hd).2 (by linarith)⟩, ?_⟩
      rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel, sub_self, abs_zero]
      exact hη
    · exact ⟨1, right_mem_Icc.2 zero_le_one, abs_lt.2 ⟨by linarith, by linarith [hy.2]⟩⟩
  have hmem : ((τ, z, y) : ℝ × ℂ × ℝ) ∈ W := hsub (Metric.mem_thickening_iff.2
    ⟨_, mem_image_of_mem _ (show (τ, l) ∈ I ×ˢ I from ⟨hτ, hl⟩), by
      simp only [Prod.dist_eq, dist_self, dist_zero_right, Real.dist_eq]
      exact max_lt hη (max_lt hz hly)⟩)
  exact ⟨hmem.1, fun h => hmem.2 (Or.inl ⟨hτ, h⟩), fun q hq hqt e =>
    hmem.2 (Or.inr ⟨(τ, q), ⟨hτ, hq, hqt⟩, Prod.ext rfl e⟩)⟩

omit [T2Space Sbar] in
/-- **Changing an end of an arc in a chart.**  A family of coordinates which, from `σ` on, are
those of the arc and for `t ≤ σ` stay in a box missed by a compact set and by the far part of the
arc gives a family of arcs which miss the compact set. -/
theorem exists_family_of_coords {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} {A : P → ℝ × ℝ → Sbar × ℝ} (hA : ∀ u ∈ U, IsArcParam V (A u))
    (hAsm : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : P × ℝ × ℝ => A q.1 q.2) (U ×ˢ bandRect))
    (hχ : IsEndChart V χ v) (hv : ∀ u ∈ U, (A u (0, 0)).1 = v) {δ δ₁ σ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2))
    (hσ : σ < δ₁) (hσ0 : 0 ≤ σ) (hδ₁le : δ₁ ≤ δ) (hsrc : ∀ u ∈ U, ∀ p ∈ endRect δ, (A u p).1 ∈ χ.source)
    {K : P → Set (Sbar × ℝ)} (hAK : ∀ u ∈ U, Disjoint (A u '' bandRect) (K u))
    {F : P → ℝ × ℝ → ℂ × ℝ}
    (hFsm : ContDiffOn ℝ ∞ (fun p : P × ℝ × ℝ => F p.1 p.2) (U ×ˢ endRect δ))
    (hθ : ∀ u ∈ U, ∀ p, σ ≤ p.1 → p ∈ endRect δ → F u p = (χ (A u p).1, (A u p).2))
    (hbox : ∀ u ∈ U, ∀ p ∈ endRect δ₁, p.1 ≤ σ → (F u p).1 ∈ χ.target ∧
      Prod.map χ.symm (id : ℝ → ℝ) (F u p) ∉ K u ∧
      ∀ q ∈ bandRect, δ₁ ≤ q.1 → A u q ≠ Prod.map χ.symm (id : ℝ → ℝ) (F u p))
    (hF : ∀ u ∈ U, InjOn (F u) (endRect δ₁) ∧
      (∀ p ∈ endRect δ₁, Function.Injective (fderivWithin ℝ (F u) (endRect δ) p)) ∧
      (∀ p ∈ endRect δ₁, (F u p).1 = 0 ↔ p.1 = 0) ∧
      StrictMonoOn (fun s => (F u (0, s)).2) (Icc (-1) 1)) :
    ∃ 𝒜 : P → ℝ × ℝ → Sbar × ℝ,
      ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : P × ℝ × ℝ => 𝒜 p.1 p.2)
        (U ×ˢ bandRect) ∧
      (∀ u ∈ U, IsArcParam V (𝒜 u) ∧ Disjoint (𝒜 u '' bandRect) (K u)) ∧
      (∀ u p, δ₁ ≤ p.1 → 𝒜 u p = A u p) ∧
      ∀ u ∈ U, ∀ p ∈ bandRect, p.1 < δ₁ →
        (F u p).1 ∈ χ.target ∧ 𝒜 u p = Prod.map χ.symm (id : ℝ → ℝ) (F u p) := by
  have hδ1 : δ ≤ 1 := hδ.2.trans (by norm_num)
  have hδ₁0 : 0 < δ₁ := hσ0.trans_lt hσ
  let 𝒜 : P → ℝ × ℝ → Sbar × ℝ := fun u p =>
    if p.1 < δ₁ then Prod.map χ.symm (id : ℝ → ℝ) (F u p) else A u p
  have hR : endRect δ₁ ⊆ endRect δ := endRect_mono hδ₁le
  have hδ₁1 : δ₁ ≤ 1 / 2 := hδ₁le.trans hδ.2
  have htgt : ∀ u ∈ U, ∀ p ∈ endRect δ₁, (F u p).1 ∈ χ.target := fun u hu p hp => by
    rcases le_or_gt p.1 σ with h | h
    · exact (hbox u hu p hp h).1
    · rw [hθ u hu p h.le (hR hp)]
      exact χ.map_source (hsrc u hu p (hR hp))
  have hA_eq : ∀ u ∈ U, ∀ p, p ∈ bandRect → σ ≤ p.1 → 𝒜 u p = A u p := by
    intro u hu p hp hpσ
    simp only [𝒜]
    split_ifs with h
    · have hp' : p ∈ endRect δ := ⟨⟨hp.1.1, (le_of_lt h).trans hδ₁le⟩, hp.2⟩
      rw [hθ u hu p hpσ hp']
      exact Prod.ext (χ.left_inv (hsrc u hu p hp')) rfl
    · rfl
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ bandRect → p.1 < δ₁ → p ∈ endRect δ₁ :=
    fun hp h => ⟨⟨hp.1.1, h.le⟩, hp.2⟩
  -- a point of the changed band is a point of the box or of the old band away from it
  have hcase : ∀ u ∈ U, ∀ p ∈ bandRect,
      (p.1 < δ₁ ∧ 𝒜 u p ∉ K u ∧ ∀ q ∈ bandRect, δ₁ ≤ q.1 → A u q ≠ 𝒜 u p) ∨
        (σ ≤ p.1 ∧ 𝒜 u p = A u p) := by
    intro u hu p hp
    rcases lt_or_ge p.1 σ with h | h
    · refine Or.inl ⟨h.trans hσ, ?_⟩
      simp only [𝒜, if_pos (h.trans hσ)]
      exact (hbox u hu p (hmem hp (h.trans hσ)) h.le).2
    · exact Or.inr ⟨h, hA_eq u hu p hp h⟩
  have hsm : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : P × ℝ × ℝ => 𝒜 p.1 p.2) (U ×ˢ bandRect) := by
    rintro ⟨u, p⟩ ⟨hu, hp⟩
    rcases lt_or_ge p.1 δ₁ with h | h
    · have hS : {q : P × ℝ × ℝ | q.2.1 < δ₁} ∈ 𝓝 (u, p) :=
        (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds h
      refine (contMDiffWithinAt_inter hS).1 ((ContMDiffOn.congr
        (f := fun q : P × ℝ × ℝ => Prod.map χ.symm (id : ℝ → ℝ) (F q.1 q.2)) ?_ fun q hq => ?_)
        (u, p) ⟨⟨hu, hp⟩, h⟩)
      · exact hχ.contMDiffOn_prodMap_symm.comp (t := χ.target ×ˢ univ) (hFsm.mono fun q hq =>
          ⟨hq.1.1, hR (hmem hq.1.2 hq.2)⟩).contMDiffOn fun q hq =>
          ⟨htgt q.1 hq.1.1 q.2 (hmem hq.1.2 hq.2), trivial⟩
      · simp only [𝒜]
        rw [if_pos (show q.2.1 < δ₁ from hq.2)]
    · have hS : {q : P × ℝ × ℝ | σ < q.2.1} ∈ 𝓝 (u, p) :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds
          (hσ.trans_le h)
      refine (contMDiffWithinAt_inter hS).1 ((ContMDiffOn.congr
        (f := fun q : P × ℝ × ℝ => A q.1 q.2) ?_ fun q hq => ?_) (u, p)
        ⟨⟨hu, hp⟩, hσ.trans_le h⟩)
      · exact hAsm.mono fun q hq => hq.1
      · exact hA_eq q.1 hq.1.1 q.2 hq.1.2 (le_of_lt hq.2)
  have harc : ∀ u ∈ U, IsArcParam V (𝒜 u) := by
    intro u hu
    obtain ⟨hFinj, hFimm, hFzero, hFmono⟩ := hF u hu
    have hend0 : ∀ s ∈ Icc (-1 : ℝ) 1, 𝒜 u (0, s) = (v, (F u (0, s)).2) := fun s hs => by
      have hp := zero_mk_mem_endRect (δ := δ₁) hδ₁0.le hs
      simp only [𝒜, if_pos hδ₁0]
      refine Prod.ext ?_ rfl
      change χ.symm (F u (0, s)).1 = v
      rw [(hFzero _ hp).2 rfl, ← hχ.map_self, χ.left_inv hχ.mem_source]
    have hend1 : ∀ s ∈ Icc (-1 : ℝ) 1, 𝒜 u (1, s) = A u (1, s) := fun s _ => by
      simp only [𝒜, if_neg (show ¬ (1 : ℝ) < δ₁ by linarith)]
    refine ⟨hsm.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun p hp => ⟨hu, hp⟩, fun p hp => ?_, ?_, fun p hp => ?_, ?_, ?_⟩
    · rcases lt_or_ge p.1 δ₁ with h | h
      · have he : 𝒜 u =ᶠ[𝓝[bandRect] p] Prod.map χ.symm (id : ℝ → ℝ) ∘ F u := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_fst continuous_const).mem_nhds h)] with q hq
          simp only [𝒜, Function.comp_apply]
          rw [if_pos hq]
        rw [he.mfderivWithin_eq_of_mem hp,
          ← mfderivWithin_congr_set (eventuallyEq_endRect_bandRect hδ1 (h.trans_le hδ₁le))]
        have hFd : DifferentiableWithinAt ℝ (F u) (endRect δ) p :=
          ((hFsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
            fun q hq => ⟨hu, hq⟩).differentiableOn (by simp)) p (hR (hmem hp h))
        rw [hχ.mfderivWithin_prodMap_symm
          (uniqueDiffOn_endRect hδ.1 p (hR (hmem hp h))) hFd (htgt u hu p (hmem hp h))]
        exact (hχ.injective_mfderiv_prodMap_symm (htgt u hu p (hmem hp h))).comp
          (hFimm p (hmem hp h))
      · have he : 𝒜 u =ᶠ[𝓝[bandRect] p] A u := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const continuous_fst).mem_nhds (hσ.trans_le h))] with q hqB hq
          exact hA_eq u hu q hqB (le_of_lt hq)
        rw [he.mfderivWithin_eq_of_mem hp]
        exact (hA u hu).injective_mfderivWithin p hp
    · intro p hp q hq e
      wlog hpq : p.1 ≤ q.1 generalizing p q with HW
      · exact (HW hq hp e.symm (le_of_not_ge hpq)).symm
      rcases lt_or_ge q.1 δ₁ with h | h
      · refine hFinj (hmem hp (hpq.trans_lt h)) (hmem hq h) ?_
        simp only [𝒜, if_pos (hpq.trans_lt h), if_pos h] at e
        exact Prod.ext (χ.symm.injOn (htgt u hu p (hmem hp (hpq.trans_lt h))) (htgt u hu q (hmem hq h))
          (congrArg Prod.fst e)) (congrArg Prod.snd e :)
      · have e2 : 𝒜 u q = A u q := hA_eq u hu q hq (hσ.le.trans h)
        rcases hcase u hu p hp with ⟨-, -, hn⟩ | ⟨-, e1⟩
        · exact absurd (e.trans e2).symm (hn q hq h)
        · exact (hA u hu).injOn hp hq (e1 ▸ e2 ▸ e)
    · rcases lt_or_ge p.1 δ₁ with h | h
      · have hp1 : p.1 ≠ 1 := (h.trans_le (hδ₁1.trans (by norm_num))).ne
        simp only [hp1, or_false, 𝒜, if_pos h]
        refine ⟨fun hV => (hFzero p (hmem hp h)).1 ?_, fun h0 => ?_⟩
        · have h1 : χ.symm (F u p).1 = v := hχ.inter_subset ⟨χ.map_target (htgt u hu p (hmem hp h)), hV⟩
          rw [← χ.right_inv (htgt u hu p (hmem hp h)), h1, hχ.map_self]
        · change χ.symm (F u p).1 ∈ V
          rw [(hFzero p (hmem hp h)).2 h0, ← hχ.map_self,
            χ.left_inv hχ.mem_source]
          rw [← hv u hu]
          exact ((hA u hu).mem_iff (0, 0) (zero_mk_mem_endRect zero_le_one (by norm_num))).2 (Or.inl rfl)
      · rw [hA_eq u hu p hp (hσ.le.trans h)]
        exact (hA u hu).mem_iff p hp
    · intro t ht s hs
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      rcases ht with rfl | rfl
      · rw [hend0 s hs, hend0 0 h0]
      · rw [hend1 s hs, hend1 0 h0]
        exact (hA u hu).vertical 1 (by simp) s hs
    · intro t ht
      rcases ht with rfl | rfl
      · exact hFmono.congr fun s hs => (congrArg Prod.snd (hend0 s hs)).symm
      · exact ((hA u hu).strictMonoOn 1 (by simp)).congr fun s hs =>
          (congrArg Prod.snd (hend1 s hs)).symm
  refine ⟨𝒜, hsm, fun u hu => ⟨harc u hu, ?_⟩, fun u p hp => ?_, fun u hu p hp h => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hK₁
    rcases hcase u hu p hp with ⟨-, hn, -⟩ | ⟨-, e1⟩
    · exact hn hK₁
    · exact disjoint_left.1 (hAK u hu) ⟨p, hp, e1.symm⟩ hK₁
  · simp only [𝒜, if_neg (not_lt.2 hp)]
  · exact ⟨htgt u hu p (hmem hp h), if_pos h⟩

/-- **Straightening a family of ends.**  For a family of arcs on `[0, 1]` whose velocities at an
end have nearly constant directions, the ends are straightened by one family of arcs in the amount
`q.1` and the time `q.2`.  It agrees with the arcs away from the ends, misses a compact family of
sets which they miss, and leaves an end which is straight already as it is. -/
theorem exists_family_straighten {A : ℝ → ℝ × ℝ → Sbar × ℝ}
    (hA : ∀ τ ∈ Icc (0 : ℝ) 1, IsArcParam V (A τ))
    (hAsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect))
    (hχ : IsEndChart V χ v) (hv : ∀ τ ∈ Icc (0 : ℝ) 1, (A τ (0, 0)).1 = v) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2))
    (hsrc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ endRect δ, (A τ p).1 ∈ χ.source)
    (hh0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 < fderivWithin ℝ (fun p => (A τ p).2) (endRect δ) (0, s) (0, 1))
    {ζ : ℝ → ℂ} (hζc : ContDiffOn ℝ ∞ ζ (Icc 0 1)) (hζ : ∀ τ ∈ Icc (0 : ℝ) 1, ζ τ ≠ 0)
    (hdir : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖fderivWithin ℝ (fun p => χ (A τ p).1) (endRect δ) (0, s) (1, 0) - ζ τ‖ ≤ ‖ζ τ‖ / 4)
    {K : ℝ → Set (Sbar × ℝ)}
    (hK : IsCompact {q : ℝ × Sbar × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ K q.1})
    (hAK : ∀ τ ∈ Icc (0 : ℝ) 1, Disjoint (A τ '' bandRect) (K τ)) :
    let m : ℝ → ℝ := fun τ => ((A τ (0, 1)).2 + (A τ (0, -1)).2) / 2
    let w : ℝ → ℝ := fun τ => ((A τ (0, 1)).2 - (A τ (0, -1)).2) / 2
    ∃ 𝒜 : ℝ × ℝ → ℝ × ℝ → Sbar × ℝ,
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : (ℝ × ℝ) × ℝ × ℝ => 𝒜 p.1 p.2) ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ bandRect) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, 𝒜 (0, τ) p = A τ p) ∧
      (∀ u, ∀ τ ∈ Icc (0 : ℝ) 1,
        IsArcParam V (𝒜 (u, τ)) ∧ Disjoint (𝒜 (u, τ) '' bandRect) (K τ)) ∧
      (∀ q p, δ ≤ p.1 → 𝒜 q p = A q.2 p) ∧
      (∀ u, ∀ τ ∈ Icc (0 : ℝ) 1, (∀ p ∈ endRect δ, straightFst (ζ τ) p ∈ χ.target ∧
          A τ p = (χ.symm (straightFst (ζ τ) p), straightSnd (m τ) (w τ) p)) →
        ∀ p ∈ bandRect, 𝒜 (u, τ) p = A τ p) ∧
      ∃ δ' ∈ Ioc (0 : ℝ) δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        IsStraightEnd χ (𝒜 (1, τ)) δ' (ζ τ) (m τ) (w τ) := by
  intro m w
  let θ : ℝ → ℝ := Real.smoothTransition
  have hδ1 : δ ≤ 1 := hδ.2.trans (by norm_num)
  have hθI : ∀ x, θ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hθc : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  have hsub : Icc (0 : ℝ) 1 ×ˢ endRect δ ⊆ Icc (0 : ℝ) 1 ×ˢ bandRect :=
    prod_mono le_rfl (endRect_subset_bandRect hδ1)
  have hz : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => χ (A q.1 q.2).1) (Icc (0 : ℝ) 1 ×ˢ endRect δ) :=
    contMDiffOn_iff_contDiffOn.1 (hχ.contMDiffOn.comp
      (contMDiff_fst.comp_contMDiffOn (hAsm.mono hsub)) fun q hq => hsrc _ hq.1 _ hq.2)
  have hh : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (A q.1 q.2).2) (Icc (0 : ℝ) 1 ×ˢ endRect δ) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (hAsm.mono hsub))
  have hv' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (A τ (0, s)).1 = v := fun τ hτ s hs =>
    ((hA τ hτ).vertical 0 (by simp) s hs).trans (hv τ hτ)
  obtain ⟨hw, δ₁, hδ₁, hfam⟩ := exists_cutoff_straighten hδ.1 hz hh
    (fun τ hτ s hs => by rw [hv' τ hτ s hs, hχ.map_self]) hh0 hζc.continuousOn hζ hdir
  have hend : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
      ContDiffOn ℝ ∞ (fun τ => (A τ (0, s)).2) (Icc 0 1) := fun {s} hs =>
    hh.comp (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), s)))).contDiffOn fun τ hτ =>
      ⟨hτ, zero_mk_mem_endRect hδ.1.le hs⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  have hle : ∀ τ ∈ Icc (0 : ℝ) 1, (A τ (0, -1)).2 ≤ (A τ (0, 1)).2 := fun τ hτ => by
    linarith [show 0 < ((A τ (0, 1)).2 - (A τ (0, -1)).2) / 2 from hw τ hτ]
  obtain ⟨r, ε, hr, hε, hout⟩ := exists_box hχ hAsm.continuousOn hK (δ₁ := δ₁)
    (hend hm1).continuousOn (hend hp1).continuousOn hle (fun τ hτ y hy => by
      obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        ((continuous_snd.comp_continuousOn (hA τ hτ).contMDiffOn.continuousOn).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => zero_mk_mem_endRect zero_le_one hs) hy
      have hp := zero_mk_mem_endRect (δ := 1) zero_le_one hs
      have e : A τ (0, s) = (v, y) := Prod.ext (hv' τ hτ s hs) hsy
      refine ⟨fun h => disjoint_left.1 (hAK τ hτ) ⟨_, hp, e⟩ h, fun q hq hqt he => ?_⟩
      rw [(hA τ hτ).injOn hq hp (he.trans e.symm)] at hqt
      exact absurd (show δ₁ ≤ 0 from hqt) (not_le.2 hδ₁.1))
  obtain ⟨σ, δ₂, κ, hδ₂, hσ, hκ, hκ1, hκ0, hκF⟩ := hfam hr hε
  let F : ℝ × ℝ → ℝ × ℝ → ℂ × ℝ := fun q p =>
    (blend (fun t => θ q.1 * κ t) (fun p => χ (A q.2 p).1) (straightFst (ζ q.2)) p,
      blend (fun t => θ q.1 * κ t) (fun p => (A q.2 p).2)
        (straightSnd (m q.2) (w q.2)) p)
  set U : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  have hF := fun (q : ℝ × ℝ) (hq : q ∈ U) => hκF q.2 hq.2 (θ q.1) (hθI q.1)
  have hpull : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.2, q.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.2, q.2)) (U ×ˢ endRect δ)
      (Icc (0 : ℝ) 1 ×ˢ endRect δ) := fun q hq => ⟨hq.1.2, hq.2⟩
  have hk : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ => θ q.1.1 * κ q.2.1 :=
    (hθc.comp (contDiff_fst.comp contDiff_fst)).mul (hκ.comp (contDiff_fst.comp contDiff_snd))
  have htime : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E},
      ContDiffOn ℝ ∞ f (Icc 0 1) →
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ × ℝ => f (q.1.2)) (U ×ˢ endRect δ) :=
    fun {E} _ _ f hf => hf.comp (contDiff_snd.comp contDiff_fst).contDiffOn fun q hq => hq.1.2
  have hzq := hz.comp hpull.contDiffOn hmaps
  have hhq := hh.comp hpull.contDiffOn hmaps
  obtain ⟨𝒜, hsm, harc, hfar, hnear⟩ := exists_family_of_coords
    (U := U) (A := fun q : ℝ × ℝ => A q.2) (fun q hq => hA _ hq.2)
    (hAsm.comp hpull.contMDiff.contMDiffOn fun q hq => ⟨hq.1.2, hq.2⟩) hχ (fun q hq => hv _ hq.2)
    hδ hσ (hδ₂.1.trans hδ₂.2).le hδ₁.2 (fun q hq => hsrc _ hq.2)
    (K := fun q => K q.2) (fun q hq => hAK _ hq.2) (F := F)
    ((hzq.add (hk.contDiffOn.smul
        (((contDiff_fst.comp contDiff_snd).contDiffOn.smul (htime hζc)).sub hzq))).prodMk
      (hhq.add (hk.contDiffOn.smul (((htime (((hend hp1).add (hend hm1)).div_const 2)).add
        ((htime (((hend hp1).sub (hend hm1)).div_const 2)).mul
          (contDiff_snd.comp contDiff_snd).contDiffOn)).sub hhq))))
    (fun q _ p hp _ => by simp [F, blend, hκ0 _ hp])
    (fun q hq p hp hpσ => by
      obtain ⟨h1, h2⟩ := (hF q hq).2.2.2.2 p ⟨⟨hp.1.1, hpσ⟩, hp.2⟩
      exact hout _ hq.2 _ _ h1 h2)
    (fun q hq => ⟨(hF q hq).1, (hF q hq).2.1, (hF q hq).2.2.1, (hF q hq).2.2.2.1⟩)
  have hstay : ∀ q ∈ U, ∀ p ∈ bandRect,
      (p.1 < δ₁ → F q p = (χ (A q.2 p).1, (A q.2 p).2)) → 𝒜 q p = A q.2 p := by
    intro q hq p hp he
    rcases lt_or_ge p.1 δ₁ with h | h
    · rw [(hnear q hq p hp h).2, he h]
      exact Prod.ext (χ.left_inv (hsrc _ hq.2 p ⟨⟨hp.1.1, h.le.trans hδ₁.2⟩, hp.2⟩)) rfl
    · exact hfar q p h
  refine ⟨𝒜, hsm, fun τ hτ p hp => hstay (0, τ) ⟨trivial, hτ⟩ p hp fun _ => ?_,
    fun u τ hτ => harc (u, τ) ⟨trivial, hτ⟩, fun q p hp => hfar q p (hδ₁.2.trans hp),
    fun u τ hτ hst p hp => hstay (u, τ) ⟨trivial, hτ⟩ p hp fun hlt => ?_,
    δ₂, ⟨hδ₂.1, by linarith [hδ₂.2, hδ₁.2]⟩,
    fun τ hτ => ⟨⟨hδ₂.1, ?_⟩, hζ _ hτ, hw _ hτ, fun p hp => ?_⟩⟩
  · simp [F, blend, θ, Real.smoothTransition.zero]
  · obtain ⟨h1, h2⟩ := hst p ⟨⟨hp.1.1, hlt.le.trans hδ₁.2⟩, hp.2⟩
    simp [F, blend, h2, χ.right_inv h1]
  · linarith [hδ₂.2, hδ₁.2, hδ.2]
  · have hp1 : p.1 < δ₁ := hp.1.2.trans_lt (hδ₂.2.trans hσ)
    obtain ⟨h1, h2⟩ :=
      hnear (1, τ) ⟨trivial, hτ⟩ p ⟨⟨hp.1.1, by linarith [hδ₁.2, hδ.2]⟩, hp.2⟩ hp1
    have e : F (1, τ) p = (straightFst (ζ τ) p, straightSnd (m τ) (w τ) p) := by
      simp [F, blend, θ, Real.smoothTransition.one, hκ1 _ hp.1.2]
    rw [e] at h1 h2
    exact ⟨h1, h2.trans rfl⟩

end Skein.RogerYang.Straighten
