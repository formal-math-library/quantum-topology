/-
Ribbons over curves of the strip: boundary tangles of the thickened bigon over arbitrary curves.
-/
import Canon.Lemmas.Skein.BigonArcs

/-!
# Ribbons over curves of the strip

The parallel arcs of `Canon.Lemmas.Skein.BigonArcs` run over horizontal segments of the strip
`[0, 1] × ℝ`.  This file gives the stated tangles of the thickened strip whose components are
vertical bands over arbitrary smooth curves `t ↦ (X t, Y t)` of the strip, with a height
function `H`: these are needed to move the ends of arcs along the edges and to exchange heights.

## Main definitions and results

* `Skein.Bigon.stripCurve X Y`: the curve of the strip with coordinate functions `X` and `Y`.
* `Skein.Bigon.ribbonBand X Y H`: the vertical band of half-width `1 / 4` over it at the
  height `H`.
* `Skein.Bigon.IsRibbonFamily X Y H`: the curves and heights are the middle lines of the ribbons
  of a boundary tangle; `Skein.Bigon.IsRibbonFamily.isTangleParam` proves that they are.
* `Skein.Bigon.ribbonTangle X Y H h σ`: the stated tangle of the ribbons, with its points
  (`Skein.Bigon.mem_ribbonTangle_bands`) and the points of its ends
  (`Skein.Bigon.mem_ribbonTangle_ends`).
* `Skein.Bigon.isotopic_ribbonTangle`: a smooth family of ribbon families is an isotopy.
* `Skein.Bigon.isRibbonFamily_level`, `Skein.Bigon.levelTangle_eq_ribbonTangle`: parallel arcs
  are ribbons over horizontal segments.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The curve of the strip `[0, 1] × ℝ` with the coordinate functions `X` and `Y`; the first
coordinate is projected to `[0, 1]`. -/
def stripCurve (X Y : ℝ → ℝ) (t : ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one (X t), Y t)

/-- The vertical band of half-width `1 / 4` over the curve `t ↦ (X t, Y t)` of the strip, with
its middle line at the height `H t`. -/
def ribbonBand (X Y H : ℝ → ℝ) : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  verticalBand (stripCurve X Y) H (1 / 4)

/-- The curves `t ↦ (X j t, Y j t)`, `0 ≤ t ≤ 1`, with the height functions `H j`, are the middle
lines of the ribbons of a boundary tangle of the thickened strip: they are smooth with nonzero
velocity, they lie in the strip and meet its two edges exactly at their end points, where two of
them cross (or one crosses itself) the heights differ by more than `1 / 2`, and the heights of
two distinct end points on the same edge differ by more than `1 / 2`. -/
structure IsRibbonFamily {m : ℕ} (X Y H : Fin m → ℝ → ℝ) : Prop where
  contDiffOn_fst : ∀ j, ContDiffOn ℝ ∞ (X j) (Icc 0 1)
  contDiffOn_snd : ∀ j, ContDiffOn ℝ ∞ (Y j) (Icc 0 1)
  contDiffOn_height : ∀ j, ContDiffOn ℝ ∞ (H j) (Icc 0 1)
  mem_Icc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, X j t ∈ Icc (0 : ℝ) 1
  boundary_iff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (X j t = 0 ∨ X j t = 1) ↔ (t = 0 ∨ t = 1)
  velocity : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    (∃ d, d ≠ 0 ∧ HasDerivWithinAt (X j) d (Icc 0 1) t) ∨
      (∃ d, d ≠ 0 ∧ HasDerivWithinAt (Y j) d (Icc 0 1) t)
  separated : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, X j t = X j' t' →
    Y j t = Y j' t' → (j = j' ∧ t = t') ∨ 1 / 2 < |H j t - H j' t'|
  ends_separated : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), X j t = X j' t' →
    (j = j' ∧ t = t') ∨ 1 / 2 < |H j t - H j' t'|

/-- The first coordinate of a point of a curve of the strip, where the first coordinate function
has its value in `[0, 1]`. -/
theorem stripCurve_fst_coe {X : ℝ → ℝ} (Y : ℝ → ℝ) {t : ℝ} (h : X t ∈ Icc (0 : ℝ) 1) :
    ((stripCurve X Y t).1 : ℝ) = X t := by
  simp [stripCurve, projIcc_of_mem zero_le_one h]

/-- A curve of the strip is smooth on `[0, 1]` when its coordinate functions are and the first
one has its values in `[0, 1]`. -/
theorem contMDiffOn_stripCurve {X Y : ℝ → ℝ} (hX : ContDiffOn ℝ ∞ X (Icc 0 1))
    (hY : ContDiffOn ℝ ∞ Y (Icc 0 1)) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, X t ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (stripCurve X Y) (Icc 0 1) :=
  (contMDiffOn_projIcc.comp hX.contMDiffOn hmem).prodMk hY.contMDiffOn

/-- A smooth curve of the strip has nonzero velocity at a time of `[0, 1]` where one of its
coordinate functions has a nonzero derivative. -/
theorem mfderivWithin_stripCurve_ne_zero {X Y : ℝ → ℝ} (hX : ContDiffOn ℝ ∞ X (Icc 0 1))
    (hY : ContDiffOn ℝ ∞ Y (Icc 0 1)) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, X t ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : (∃ d, d ≠ 0 ∧ HasDerivWithinAt X d (Icc 0 1) t) ∨
      (∃ d, d ≠ 0 ∧ HasDerivWithinAt Y d (Icc 0 1) t)) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (stripCurve X Y) (Icc 0 1) t ≠ 0 := by
  have hγ := ((contMDiffOn_stripCurve hX hY hmem).mdifferentiableOn (by simp)) t ht
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  rcases hv with ⟨d, hd, hder⟩ | ⟨d, hd, hder⟩
  · have hπ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := d) ((hπ.mdifferentiable (by simp)) _)
      hγ hu ?_ hd
    exact hder.congr (fun s hs => stripCurve_fst_coe Y (hmem s hs))
      (stripCurve_fst_coe Y (hmem t ht))
  · have hπ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Icc (0 : ℝ) 1 × ℝ => p.2) := contMDiff_snd
    exact Manifold.mfderivWithin_ne_zero_of_comp (c := d) ((hπ.mdifferentiable (by simp)) _)
      hγ hu hder hd

variable {m : ℕ} {L : Type*}

/-- Ribbons over curves of the strip form a boundary tangle. -/
theorem IsRibbonFamily.isTangleParam {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c
      (fun j => ribbonBand (X j) (Y j) (H j)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hfst : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ((stripCurve (X j) (Y j) t).1 : ℝ) = X j t :=
    fun j t ht => stripCurve_fst_coe _ (h.mem_Icc j t ht)
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (stripCurve (X j) (Y j) t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔
        t = 0 ∨ t = 1) := by
    intro j t ht
    rw [mem_boundary_strip_iff, hfst j t ht]
    exact h.boundary_iff j t ht
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    exacts [h0, h1]
  have hval : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), X j t = 0 ∨ X j t = 1 := fun j t ht =>
    (h.boundary_iff j t (hend t ht)).2 ht
  show IsTangleParam _ _ c (fun j => verticalBand (stripCurve (X j) (Y j)) (H j) (1 / 4))
  refine isTangleParam_verticalArcs (γ := fun j : Fin m => stripCurve (X j) (Y j))
    (η := H) (r := fun _ => 1 / 4) (isBandFamily_fin_zero _ c) ?_
    (fun j => contMDiffOn_stripCurve (h.contDiffOn_fst j) (h.contDiffOn_snd j) (h.mem_Icc j))
    (fun j t ht => mfderivWithin_stripCurve_ne_zero (h.contDiffOn_fst j) (h.contDiffOn_snd j)
      (h.mem_Icc j) ht (h.velocity j t ht))
    h.contDiffOn_height (fun _ => by norm_num) ?_ hbd ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j j' t ht t' ht' e
    have e1 : X j t = X j' t' := by
      rw [← hfst j t ht, ← hfst j' t' ht', e]
    have e2 : Y j t = Y j' t' := congrArg Prod.snd e
    rcases h.separated j j' t ht t' ht' e1 e2 with hh | hh
    · exact Or.inl hh
    · right
      norm_num
      exact hh
  · intro j
    exact ⟨(hbd j 0 h0).2 (Or.inl rfl), (hbd j 1 h1).2 (Or.inr rfl)⟩
  · intro j j' t ht t' ht' e
    by_cases hx : X j t = X j' t'
    · rcases h.ends_separated j j' t ht t' ht' hx with hh | hh
      · exact Or.inl hh
      · right
        norm_num
        exact hh
    · exfalso
      rcases hval j t ht with a | a <;> rcases hval j' t' ht' with b | b
      · exact hx (a.trans b.symm)
      · exact connectedComponentIn_boundary_ne ((hfst j t (hend t ht)).trans a)
          ((hfst j' t' (hend t' ht')).trans b) e
      · exact connectedComponentIn_boundary_ne ((hfst j' t' (hend t' ht')).trans b)
          ((hfst j t (hend t ht)).trans a) e.symm
      · exact hx (a.trans b.symm)

/-- The stated tangle of the ribbons over the curves `t ↦ (X j t, Y j t)` at the heights `H j`,
with the label `σ j false` on the end `t = 0` and `σ j true` on the end `t = 1` of the `j`-th
ribbon. -/
def ribbonTangle (X Y H : Fin m → ℝ → ℝ) (h : IsRibbonFamily X Y H) (σ : Fin m → Bool → L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) (fun j => ribbonBand (X j) (Y j) (H j)),
      bandEnds (fun j => ribbonBand (X j) (Y j) (H j)) σ),
    ⟨0, m, fun i => i.elim0, _, σ, h.isTangleParam _, rfl, rfl⟩⟩

/-- The points of the ribbons. -/
theorem mem_ribbonTangle_bands {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (σ : Fin m → Bool → L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (ribbonTangle X Y H h σ).1.1 ↔
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, (q.1.1 : ℝ) = X j t ∧ q.1.2 = Y j t ∧ |q.2 - H j t| ≤ 1 / 4 := by
  show q ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (fun j => ribbonBand (X j) (Y j) (H j)) ↔ _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion]
  refine exists_congr fun j => ?_
  rw [ribbonBand, image_verticalBand_bandRect _ _ (by norm_num : (0 : ℝ) < 1 / 4)]
  constructor
  · rintro ⟨t, ht, e, hq⟩
    refine ⟨t, ht, ?_, ?_, hq⟩
    · rw [e]
      exact stripCurve_fst_coe _ (h.mem_Icc j t ht)
    · rw [e]
      rfl
  · rintro ⟨t, ht, e1, e2, hq⟩
    refine ⟨t, ht, Prod.ext (Subtype.ext ?_) e2, hq⟩
    rw [e1]
    exact (stripCurve_fst_coe _ (h.mem_Icc j t ht)).symm

/-- The points of the ends of the ribbons with the label `l`. -/
theorem mem_ribbonTangle_ends {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (σ : Fin m → Bool → L) (l : L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (ribbonTangle X Y H h σ).1.2 l ↔
      ∃ j, (σ j false = l ∧ (q.1.1 : ℝ) = X j 0 ∧ q.1.2 = Y j 0 ∧ |q.2 - H j 0| ≤ 1 / 4) ∨
        (σ j true = l ∧ (q.1.1 : ℝ) = X j 1 ∧ q.1.2 = Y j 1 ∧ |q.2 - H j 1| ≤ 1 / 4) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ (j : Fin m) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((∃ s ∈ Icc (-1 : ℝ) 1, ribbonBand (X j) (Y j) (H j) (t, s) = q) ↔
        (q.1.1 : ℝ) = X j t ∧ q.1.2 = Y j t ∧ |q.2 - H j t| ≤ 1 / 4) := by
    intro j t ht
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨stripCurve_fst_coe _ (h.mem_Icc j t ht), rfl, ?_⟩
      simp only [ribbonBand, verticalBand_apply, add_sub_cancel_left, abs_mul]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_of_le_one_right (by norm_num) (abs_le.2 hs)
    · rintro ⟨e1, e2, hq⟩
      rw [abs_le] at hq
      refine ⟨(q.2 - H j t) * 4, ⟨by linarith [hq.1], by linarith [hq.2]⟩,
        Prod.ext (Prod.ext (Subtype.ext ?_) e2.symm) ?_⟩
      · rw [e1]
        exact stripCurve_fst_coe _ (h.mem_Icc j t ht)
      · simp only [ribbonBand, verticalBand_apply]
        ring
  show q ∈ bandEnds (fun j => ribbonBand (X j) (Y j) (H j)) σ l ↔ _
  constructor
  · rintro ⟨j, s, hs, ⟨hσ, e⟩ | ⟨hσ, e⟩⟩
    · exact ⟨j, Or.inl ⟨hσ, (key j 0 h0).1 ⟨s, hs, e⟩⟩⟩
    · exact ⟨j, Or.inr ⟨hσ, (key j 1 h1).1 ⟨s, hs, e⟩⟩⟩
  · rintro ⟨j, ⟨hσ, e⟩ | ⟨hσ, e⟩⟩
    · obtain ⟨s, hs, e'⟩ := (key j 0 h0).2 e
      exact ⟨j, s, hs, Or.inl ⟨hσ, e'⟩⟩
    · obtain ⟨s, hs, e'⟩ := (key j 1 h1).2 e
      exact ⟨j, s, hs, Or.inr ⟨hσ, e'⟩⟩

/-- A family of ribbons depending smoothly on a parameter `u ∈ [0, 1]`, which is a family of
ribbons of a tangle for each `u`, is an isotopy between its two ends. -/
theorem isotopic_ribbonTangle {X Y H : ℝ → Fin m → ℝ → ℝ}
    (hX : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hY : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hH : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => H p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRibbonFamily (X u) (Y u) (H u)) (σ : Fin m → Bool → L) :
    (ribbonTangle (X 0) (Y 0) (H 0) (h 0 (left_mem_Icc.2 zero_le_one)) σ).IsotopicB
      (ribbonTangle (X 1) (Y 1) (H 1) (h 1 (right_mem_Icc.2 zero_le_one)) σ) := by
  have hs01 : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨0, m, fun _ i => i.elim0,
    fun u j => ribbonBand (X (Real.smoothTransition u) j) (Y (Real.smoothTransition u) j)
      (H (Real.smoothTransition u) j), σ, ⟨fun i => i.elim0, fun j => ?_⟩,
    fun u _ => (h _ (hs01 u)).isTangleParam _, ?_, ?_⟩
  · have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2.1)) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
    have hmaps : MapsTo (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2.1))
        (univ ×ˢ bandRect) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      fun p hp => ⟨hs01 p.1, hp.2.1⟩
    have hXc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => X (Real.smoothTransition p.1) j p.2.1)
        (univ ×ˢ bandRect) := (hX j).comp hmap.contDiffOn hmaps
    have hYc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Y (Real.smoothTransition p.1) j p.2.1)
        (univ ×ˢ bandRect) := (hY j).comp hmap.contDiffOn hmaps
    have hHc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => H (Real.smoothTransition p.1) j p.2.1)
        (univ ×ˢ bandRect) := (hH j).comp hmap.contDiffOn hmaps
    have hproj : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
        (fun p : ℝ × ℝ × ℝ =>
          projIcc (0 : ℝ) 1 zero_le_one (X (Real.smoothTransition p.1) j p.2.1))
        (univ ×ˢ bandRect) :=
      contMDiffOn_projIcc.comp hXc.contMDiffOn
        fun p hp => (h _ (hs01 p.1)).mem_Icc j p.2.1 hp.2.1
    have hht : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ × ℝ => H (Real.smoothTransition p.1) j p.2.1 + 1 / 4 * p.2.2)
        (univ ×ˢ bandRect) :=
      hHc.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn
    exact (hproj.prodMk hYc.contMDiffOn).prodMk hht.contMDiffOn
  · show _ = (bandSystemSet (fun i : Fin 0 => i.elim0) (fun j =>
      ribbonBand (X (Real.smoothTransition 0) j) (Y (Real.smoothTransition 0) j)
        (H (Real.smoothTransition 0) j)), bandEnds (fun j =>
      ribbonBand (X (Real.smoothTransition 0) j) (Y (Real.smoothTransition 0) j)
        (H (Real.smoothTransition 0) j)) σ)
    rw [Real.smoothTransition.zero]
    rfl
  · show _ = (bandSystemSet (fun i : Fin 0 => i.elim0) (fun j =>
      ribbonBand (X (Real.smoothTransition 1) j) (Y (Real.smoothTransition 1) j)
        (H (Real.smoothTransition 1) j)), bandEnds (fun j =>
      ribbonBand (X (Real.smoothTransition 1) j) (Y (Real.smoothTransition 1) j)
        (H (Real.smoothTransition 1) j)) σ)
    rw [Real.smoothTransition.one]
    rfl

/-- Parallel arcs are ribbons over horizontal segments. -/
theorem isRibbonFamily_level {y hl hr : Fin m → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|) :
    IsRibbonFamily (fun _ t => t) (fun j _ => y j) (fun j t => hl j + (hr j - hl j) * t) where
  contDiffOn_fst := fun _ => contDiffOn_id
  contDiffOn_snd := fun _ => contDiffOn_const
  contDiffOn_height := fun j => ContDiff.contDiffOn (by fun_prop)
  mem_Icc := fun _ _ ht => ht
  boundary_iff := fun _ _ _ => Iff.rfl
  velocity := fun _ t _ => Or.inl ⟨1, one_ne_zero, hasDerivWithinAt_id t _⟩
  separated := fun j j' t _ t' _ e1 e2 => Or.inl ⟨hy e2, e1⟩
  ends_separated := by
    intro j j' t ht t' ht' e
    have e' : t = t' := e
    subst e'
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, rfl⟩
    · right
      rcases ht with rfl | rfl
      · have := hL j j' hj
        simp only [mul_zero, add_zero]
        linarith
      · have := hR j j' hj
        simp only [mul_one, add_sub_cancel]
        linarith

/-- The stated tangle of parallel arcs as a tangle of ribbons. -/
theorem levelTangle_eq_ribbonTangle {y hl hr : Fin m → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (σ : Fin m → Bool → L) :
    levelTangle y hl hr hy hL hR σ =
      ribbonTangle _ _ _ (isRibbonFamily_level hy hL hR) σ :=
  Subtype.ext rfl

end Bigon

end Skein
