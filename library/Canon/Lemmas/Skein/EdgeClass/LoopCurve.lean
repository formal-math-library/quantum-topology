/-
Bands over a loop at a marked point: their classes along a change of the loop.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.TangleParamOpens
import Canon.Lemmas.Skein.VerticalArcHeight
import Canon.Lemmas.Skein.VerticalArcOrder
import Canon.Lemmas.Skein.VerticalArcParam

/-!
# Loops at a marked point and their bands

A simple loop at a marked point carries, for every pair of distinct heights of its two ends, a
band with vertical framing.  Its class depends on the order of the heights only; it does not
change along a smooth family of such loops, nor under a change of the parameter.

## Main results

* `Skein.LoopCurve.isTangleParam_band`: the band at affine heights;
* `Skein.LoopCurve.class_eq_band`: every band over the loop has the class of an affine one;
* `Skein.LoopCurve.class_band_eq_of_family`: invariance along a family;
* `Skein.LoopCurve.class_band_comp`: invariance under a change of the parameter.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {P : Set S} {γ : ℝ → S}

/-- The curve `γ` is a simple immersed loop at a point of `P` which meets the boundary at its ends
only. -/
structure LoopCurve (I : ModelWithCorners ℝ E H) (P : Set S) (γ : ℝ → S) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1)
  immersed : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ≠ 0
  injOn : InjOn γ (Ioo 0 1)
  boundary_iff : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ I.boundary S ↔ t = 0 ∨ t = 1)
  mem : γ 0 ∈ P
  closed : γ 1 = γ 0

namespace LoopCurve

/-- The height of the point `t` of a band with end heights `h₀` and `h₁`. -/
def height (h₀ h₁ t : ℝ) : ℝ := h₀ + (h₁ - h₀) * t

/-- The heights are smooth. -/
theorem contDiff_height (h₀ h₁ : ℝ) : ContDiff ℝ ∞ (height h₀ h₁) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

/-- A loop has the boundary points at its two ends only. -/
theorem apply_ne_of_mem_Ioo (h : LoopCurve I P γ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    γ t ≠ γ 0 := fun e => by
  have hb := (h.boundary_iff 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
  rw [← e] at hb
  rcases (h.boundary_iff t (Ioo_subset_Icc_self ht)).1 hb with e | e <;>
    linarith [ht.1, ht.2]

/-- **The band of a loop** at affine heights with ends far apart is a tangle. -/
theorem isTangleParam_band (h : LoopCurve I P γ) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) :
    IsTangleParam I P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ (height h₀ h₁) 1) := by
  have hz : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => height h₀ h₁ p.1 + 1 * p.2) bandRect :=
    (((contDiff_height h₀ h₁).comp contDiff_fst).add (contDiff_const.mul contDiff_snd)).contDiffOn
  refine isTangleParam_curve_height (ζ := fun p : ℝ × ℝ => height h₀ h₁ p.1 + 1 * p.2) _
    h.smooth h.immersed hz (fun p hp => ?_) h.injOn h.boundary_iff
    ⟨h.mem, h.closed ▸ h.mem⟩ fun _ s hs s' hs' e => ?_
  · have hd : HasFDerivAt (fun p : ℝ × ℝ => height h₀ h₁ p.1 + 1 * p.2)
        ((h₁ - h₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((hasFDerivAt_fst.const_mul (h₁ - h₀)).const_add h₀).add (hasFDerivAt_snd.const_mul 1)
    rw [bandRect, hd.hasFDerivWithinAt.fderivWithin
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) p hp)]
    simp
  · simp only [height, mul_zero, mul_one, add_zero, one_mul] at e
    rcases lt_abs.1 hh with h' | h' <;> linarith [hs.1, hs.2, hs'.1, hs'.2]

/-- The class of a band over a loop depends on the order of the heights of its ends only. -/
theorem class_eq_band (h : LoopCurve I P γ) {η : ℝ → ℝ} {r : ℝ}
    (hη : IsTangleParam I P (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) (hord : 0 < (η 0 - η 1) * (h₀ - h₁)) :
    (Quot.mk _ (arcTangle hη () ()) : StatedTangle.Class I P Unit) =
      Quot.mk _ (arcTangle (h.isTangleParam_band hh) () ()) := by
  have hord' : 0 < (η 0 - η 1) * (height h₀ h₁ 0 - height h₀ h₁ 1) := by
    simpa [height] using hord
  refine class_arcTangle_verticalBand_eq_of_order hη _ (fun t ht t' ht' hne e => ?_)
    (fun _ => hord') () ()
  have key : ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases hs.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  rcases key t ht with rfl | rfl | hI <;> rcases key t' ht' with rfl | rfl | hI'
  · exact absurd rfl hne
  · exact hord'
  · exact absurd e.symm (h.apply_ne_of_mem_Ioo hI')
  · nlinarith
  · exact absurd rfl hne
  · exact absurd (e.symm.trans h.closed) (h.apply_ne_of_mem_Ioo hI')
  · exact absurd e (h.apply_ne_of_mem_Ioo hI)
  · exact absurd (e.trans h.closed) (h.apply_ne_of_mem_Ioo hI)
  · exact absurd (h.injOn hI hI' e) hne

/-- **The class does not change along a family of loops.** -/
theorem class_band_eq_of_family {Γ : ℝ → ℝ → S}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => Γ p.1 p.2) (univ ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, LoopCurve I P (Γ u)) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) :
    (Quot.mk _ (arcTangle ((h 0 (left_mem_Icc.2 zero_le_one)).isTangleParam_band hh) () ()) :
        StatedTangle.Class I P Unit) =
      Quot.mk _ (arcTangle ((h 1 (right_mem_Icc.2 zero_le_one)).isTangleParam_band hh) () ()) := by
  refine Quot.sound ⟨0, 1, fun _ i => i.elim0,
    fun u _ => verticalBand (Γ u) (height h₀ h₁) 1, fun _ _ => (),
    ⟨fun i => i.elim0, fun _ => ?_⟩, fun u hu => (h u hu).isTangleParam_band hh, ?_, ?_⟩
  · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ) :=
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff
    exact (hΓ.comp hc.contMDiffOn fun p hp => ⟨mem_univ _, hp.2.1⟩).prodMk
      (((contDiff_height h₀ h₁).comp (contDiff_fst.comp contDiff_snd)).add
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).contDiffOn.contMDiffOn
  · simp [arcTangle]
  · simp [arcTangle]

/-- **The class does not change with the parameter of the loop.** -/
theorem class_band_comp (h : LoopCurve I P γ) {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ (Icc 0 1))
    (hθb : BijOn θ (Icc 0 1) (Icc 0 1)) (h0 : θ 0 = 0) (h1 : θ 1 = 1)
    (h' : LoopCurve I P (γ ∘ θ)) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) :
    (Quot.mk _ (arcTangle (h.isTangleParam_band hh) () ()) : StatedTangle.Class I P Unit) =
      Quot.mk _ (arcTangle (h'.isTangleParam_band hh) () ()) := by
  have hz : IsTangleParam I P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (γ ∘ θ) (height h₀ h₁ ∘ θ) 1) := by
    refine isTangleParam_verticalArcs (γ := fun _ => γ ∘ θ) (η := fun _ => height h₀ h₁ ∘ θ)
      (r := fun _ => 1) (isBandFamily_fin_zero _ _) ?_ (fun _ => h'.smooth) (fun _ => h'.immersed)
      (fun _ => (contDiff_height h₀ h₁).comp_contDiffOn hθ) (fun _ => one_pos)
      (fun j j' t ht t' ht' e => ?_) (fun _ => h'.boundary_iff)
      (fun _ => ⟨h'.mem, h'.closed ▸ h'.mem⟩) (fun j j' t ht t' ht' _ => ?_)
    · rw [bandSet_fin_zero]
      exact disjoint_bot_left
    · by_cases hne : t = t'
      · exact Or.inl ⟨Subsingleton.elim _ _, hne⟩
      right
      have key : ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
        rcases hs.1.eq_or_lt with h | h
        · exact Or.inl h.symm
        rcases hs.2.eq_or_lt with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨h, h'⟩)
      have hc : height h₀ h₁ (θ 0) - height h₀ h₁ (θ 1) = h₀ - h₁ := by
        rw [h0, h1]; simp [height]
      rcases key t ht with rfl | rfl | hI <;> rcases key t' ht' with rfl | rfl | hI'
      · exact absurd rfl hne
      · show 1 + 1 < |height h₀ h₁ (θ 0) - height h₀ h₁ (θ 1)|
        rw [hc]; linarith
      · exact absurd e.symm (h'.apply_ne_of_mem_Ioo hI')
      · show 1 + 1 < |height h₀ h₁ (θ 1) - height h₀ h₁ (θ 0)|
        rw [abs_sub_comm, hc]; linarith
      · exact absurd rfl hne
      · exact absurd (e.symm.trans h'.closed) (h'.apply_ne_of_mem_Ioo hI')
      · exact absurd e (h'.apply_ne_of_mem_Ioo hI)
      · exact absurd (e.trans h'.closed) (h'.apply_ne_of_mem_Ioo hI)
      · exact absurd (h'.injOn hI hI' e) hne
    · rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
      · right; simp only [Function.comp_apply, h0, h1, height]; norm_num; linarith
      · right
        simp only [Function.comp_apply, h0, h1, height]
        norm_num
        rw [abs_sub_comm] at hh
        linarith
      · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
  have hset : verticalBand γ (height h₀ h₁) 1 '' bandRect =
      verticalBand (γ ∘ θ) (height h₀ h₁ ∘ θ) 1 '' bandRect := by
    ext y
    constructor
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      obtain ⟨t', ht', rfl⟩ := hθb.surjOn ht
      exact ⟨(t', s), ⟨ht', hs⟩, rfl⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact ⟨(θ t, s), ⟨hθb.mapsTo ht, hs⟩, rfl⟩
  rw [show arcTangle (h.isTangleParam_band hh) () () = arcTangle hz () () from
    StatedTangle.ext_of_fst_eq (by rw [arcTangle_bands, arcTangle_bands, hset])]
  refine h'.class_eq_band hz hh ?_
  simp only [Function.comp_apply, h0, h1, height]
  have : h₀ - h₁ ≠ 0 := fun e => by rw [e, abs_zero] at hh; linarith
  nlinarith [mul_self_pos.2 this]

end LoopCurve

end Skein
