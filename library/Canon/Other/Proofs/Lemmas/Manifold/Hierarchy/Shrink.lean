import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Mathlib.Topology.Homotopy.Basic

/-!
# Shrinking a compact side

A compact side is pushed by a homeomorphism of the ambient manifold onto the side at a small
height, upwards along its slab.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_shrink`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- The push of the height `0` to the height `μ` with support in `[-3/4, 3/4]`. -/
private def slide (μ t : ℝ) : ℝ :=
  t + μ * max 0 (1 - 4 / 3 * |t|)

/-- The inverse of the push. -/
private def unslide (μ s : ℝ) : ℝ :=
  s - μ * max 0 (min ((1 + 4 / 3 * s) / (1 + 4 / 3 * μ)) ((1 - 4 / 3 * s) / (1 - 4 / 3 * μ)))

private theorem slide_strictMono {μ : ℝ} (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1 / 2) :
    StrictMono (slide μ) := by
  intro a b hab
  have h := abs_max_sub_max_le_abs (1 - 4 / 3 * |a|) (1 - 4 / 3 * |b|) 0
  rw [max_comm (1 - 4 / 3 * |a|) 0, max_comm (1 - 4 / 3 * |b|) 0] at h
  have h' := abs_abs_sub_abs_le_abs_sub b a
  rw [show 1 - 4 / 3 * |a| - (1 - 4 / 3 * |b|) = 4 / 3 * (|b| - |a|) by ring, abs_mul,
    abs_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)] at h
  rw [abs_of_pos (sub_pos.2 hab)] at h'
  have := le_abs_self (max 0 (1 - 4 / 3 * |a|) - max 0 (1 - 4 / 3 * |b|))
  simp only [slide]
  nlinarith

private theorem slide_unslide {μ : ℝ} (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1 / 2) (s : ℝ) :
    slide μ (unslide μ s) = s := by
  have hA : 0 < 1 + 4 / 3 * μ := by linarith
  have hB : 0 < 1 - 4 / 3 * μ := by linarith
  simp only [slide, unslide]
  set P := (1 + 4 / 3 * s) / (1 + 4 / 3 * μ)
  set Q := (1 - 4 / 3 * s) / (1 - 4 / 3 * μ)
  have hP : P * (1 + 4 / 3 * μ) = 1 + 4 / 3 * s := div_mul_cancel₀ _ hA.ne'
  have hQ : Q * (1 - 4 / 3 * μ) = 1 - 4 / 3 * s := div_mul_cancel₀ _ hB.ne'
  set m := max 0 (min P Q) with hm
  suffices max 0 (1 - 4 / 3 * |s - μ * m|) = m by rw [this]; ring
  rcases le_total (min P Q) 0 with hn | hp
  · rw [hm, max_eq_left hn, mul_zero, sub_zero, max_eq_left]
    rcases min_le_iff.1 hn with h | h <;> rcases abs_cases s with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;>
      rw [hs] <;> nlinarith
  · obtain ⟨hP0, hQ0⟩ := le_min_iff.1 hp
    rcases le_total P Q with h | h
    · rw [hm, min_eq_left h, max_eq_right hP0]
      have : s - μ * P ≤ 0 := by nlinarith
      rw [abs_of_nonpos this, max_eq_right (by nlinarith)]
      nlinarith
    · rw [hm, min_eq_right h, max_eq_right hQ0]
      have : 0 ≤ s - μ * Q := by nlinarith
      rw [abs_of_nonneg this, max_eq_right (by nlinarith)]
      nlinarith

private theorem unslide_slide {μ : ℝ} (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1 / 2) (t : ℝ) :
    unslide μ (slide μ t) = t :=
  (slide_strictMono h₀ h₁).injective (slide_unslide h₀ h₁ _)

private theorem slide_eq_self {μ t : ℝ} (ht : 3 / 4 ≤ |t|) : slide μ t = t := by
  rw [slide, max_eq_left (by linarith), mul_zero, add_zero]

private theorem le_slide {μ : ℝ} (h₀ : 0 ≤ μ) (t : ℝ) : t ≤ slide μ t :=
  le_add_of_nonneg_right (mul_nonneg h₀ (le_max_left _ _))

private theorem slide_mem_Ioo {μ t : ℝ} (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1 / 2) :
    slide μ t ∈ Ioo (-1 : ℝ) 1 ↔ t ∈ Ioo (-1 : ℝ) 1 := by
  have h := slide_strictMono h₀ h₁
  have e₁ : slide μ 1 = 1 := slide_eq_self (by norm_num)
  have e₂ : slide μ (-1) = -1 := slide_eq_self (by norm_num)
  exact ⟨fun ht => ⟨h.lt_iff_lt.1 (by rw [e₂]; exact ht.1), h.lt_iff_lt.1 (by rw [e₁]; exact ht.2)⟩,
    fun ht => ⟨e₂ ▸ h ht.1, e₁ ▸ h ht.2⟩⟩

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

namespace Chartwise

/-- At each small height there is a homeomorphism carrying the side onto the side at that height,
homotopic to the identity without lowering the function. -/
theorem IsCompactSide.exists_shrink (hh : IsCompactSide h) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 ≤ ε → ε ≤ δ → ∃ (e : N ≃ₜ N)
      (F : ContinuousMap.Homotopy (ContinuousMap.id N) (e : C(N, N))),
      (∀ v x, h x ≤ h (F (v, x))) ∧ (∀ x, ε ≤ h (e x) ↔ 0 ≤ h x) ∧
        ∀ x, ε < h (e x) ↔ 0 < h x := by
  obtain ⟨a, c, ha, hc, hct, hc0⟩ := hh.exists_slab
  have hzc : {x | h x = 0} ⊆ range c := fun x hx => ⟨(⟨x, hx⟩, _), hc0 ⟨x, hx⟩⟩
  obtain ⟨δ, hδ, hside⟩ := hh.exists_pos_sub hc.isOpen_range hzc
  refine ⟨min δ (a / 2), lt_min hδ (half_pos ha), fun ε hε hεδ => ?_⟩
  obtain ⟨-, hnear⟩ := hside ε hε (hεδ.trans (min_le_left _ _))
  have hl₀ : 0 ≤ ε / a := div_nonneg hε ha.le
  have hl₁ : ε / a ≤ 1 / 2 := by
    rw [div_le_iff₀ ha]
    linarith [hεδ.trans (min_le_right δ (a / 2))]
  have hv₀ : ∀ v : I, 0 ≤ (v : ℝ) * (ε / a) := fun v => mul_nonneg v.2.1 hl₀
  have hv₁ : ∀ v : I, (v : ℝ) * (ε / a) ≤ 1 / 2 := fun v =>
    (mul_le_of_le_one_left hl₀ v.2.2).trans hl₁
  let r : I × ({x | h x = 0} × Ioo (-1 : ℝ) 1) ≃ₜ I × ({x | h x = 0} × Ioo (-1 : ℝ) 1) :=
    { toFun := fun p => (p.1, p.2.1, ⟨slide (p.1 * (ε / a)) p.2.2,
        (slide_mem_Ioo (hv₀ _) (hv₁ _)).2 p.2.2.2⟩)
      invFun := fun p => (p.1, p.2.1, ⟨unslide (p.1 * (ε / a)) p.2.2,
        (slide_mem_Ioo (hv₀ p.1) (hv₁ p.1)).1 (by
          rw [slide_unslide (hv₀ _) (hv₁ _)]; exact p.2.2.2)⟩)
      left_inv := fun p => Prod.ext rfl (Prod.ext rfl (Subtype.ext
        (unslide_slide (hv₀ _) (hv₁ _) _)))
      right_inv := fun p => Prod.ext rfl (Prod.ext rfl (Subtype.ext
        (slide_unslide (hv₀ _) (hv₁ _) _)))
      continuous_toFun := by unfold slide; fun_prop
      continuous_invFun := by
        refine continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (Continuous.subtype_mk ?_ _))
        unfold unslide
        fun_prop (disch := intro p; nlinarith [hv₀ p.1, hv₁ p.1]) }
  have hS : CompactSpace {x | h x = 0} := isCompact_iff_compactSpace.1 hh.isCompact_zeros
  let K : Set (I × ({x | h x = 0} × Ioo (-1 : ℝ) 1)) :=
    univ ×ˢ (univ ×ˢ (Subtype.val ⁻¹' Icc (-3 / 4) (3 / 4)))
  have hK : IsCompact K := isCompact_univ.prod (isCompact_univ.prod
    (Subtype.isCompact_iff.2 ((Subtype.image_preimage_val _ _).symm ▸ by
      rw [inter_eq_right.2 (Icc_subset_Ioo (by norm_num) (by norm_num))]; exact isCompact_Icc)))
  have hrK : ∀ p ∉ K, r p = p := fun p hp => Prod.ext rfl (Prod.ext rfl (Subtype.ext
    (slide_eq_self (le_of_not_gt fun hlt => hp ⟨mem_univ _, mem_univ _,
      by rw [mem_preimage, mem_Icc]; constructor <;> linarith [abs_lt.1 hlt]⟩))))
  obtain ⟨ψ, hψ, hψK⟩ := exists_homeomorph_extend (IsOpenEmbedding.id.prodMap hc) r hK hrK
  have hout : ∀ v, ∀ x ∉ range c, ψ (v, x) = (v, x) := fun v x hx => hψK _ <| by
    rintro ⟨p, -, hp⟩
    exact hx ⟨p.2, congrArg Prod.snd hp⟩
  have hin : ∀ v s t, ψ (v, c (s, t)) =
      (v, c (s, ⟨slide (v * (ε / a)) t, (slide_mem_Ioo (hv₀ v) (hv₁ v)).2 t.2⟩)) :=
    fun v s t => hψ (v, s, t)
  have hfst : ∀ p, (ψ p).1 = p.1 := fun ⟨v, x⟩ => by
    by_cases hx : x ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := hx
      rw [hin]
    · rw [hout v x hx]
  have hfst' : ∀ p, (ψ.symm p).1 = p.1 := fun p => by
    rw [← hfst (ψ.symm p), ψ.apply_symm_apply]
  let e : N ≃ₜ N :=
    { toFun := fun x => (ψ (1, x)).2
      invFun := fun x => (ψ.symm (1, x)).2
      left_inv := fun x => by
        show (ψ.symm (1, (ψ (1, x)).2)).2 = x
        rw [show ((1 : I), (ψ (1, x)).2) = ψ (1, x) from Prod.ext (hfst (1, x)).symm rfl,
          ψ.symm_apply_apply]
      right_inv := fun x => by
        show (ψ (1, (ψ.symm (1, x)).2)).2 = x
        rw [show ((1 : I), (ψ.symm (1, x)).2) = ψ.symm (1, x) from
          Prod.ext (hfst' (1, x)).symm rfl, ψ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let F : ContinuousMap.Homotopy (ContinuousMap.id N) (e : C(N, N)) :=
    { toFun := fun p => (ψ p).2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by
        show (ψ (0, x)).2 = x
        by_cases hx : x ∈ range c
        · obtain ⟨⟨s, t⟩, rfl⟩ := hx
          rw [hin]
          simp [slide]
        · rw [hout 0 x hx]
      map_one_left := fun x => rfl }
  refine ⟨e, F, fun v x => ?_, fun x => ?_, fun x => ?_⟩
  · show h x ≤ h (ψ (v, x)).2
    by_cases hx : x ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := hx
      rw [hin, hct, hct]
      exact mul_le_mul_of_nonneg_left (le_slide (hv₀ v) _) ha.le
    · rw [hout v x hx]
  · show ε ≤ h (ψ (1, x)).2 ↔ _
    by_cases hx : x ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := hx
      rw [hin, hct, hct, mul_nonneg_iff_of_pos_left ha, ← div_le_iff₀' ha]
      have h0 : slide (ε / a) 0 = ε / a := by simp [slide]
      simpa [h0] using (slide_strictMono hl₀ hl₁).le_iff_le (a := 0) (b := (t : ℝ))
    · rw [hout 1 x hx]
      exact ⟨hε.trans, fun h0 => le_of_not_gt fun hlt => hx (hnear ⟨h0, hlt.le⟩)⟩
  · show ε < h (ψ (1, x)).2 ↔ _
    by_cases hx : x ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := hx
      rw [hin, hct, hct, mul_pos_iff_of_pos_left ha, ← div_lt_iff₀' ha]
      have h0 : slide (ε / a) 0 = ε / a := by simp [slide]
      simpa [h0] using (slide_strictMono hl₀ hl₁).lt_iff_lt (a := 0) (b := (t : ℝ))
    · rw [hout 1 x hx]
      exact ⟨hε.trans_lt, fun h0 => lt_of_not_ge fun hle => hx (hnear ⟨h0.le, hle⟩)⟩

end Chartwise

end Canon
