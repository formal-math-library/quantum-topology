/-
The collar of a germ of a tangle of the bigon is a germ.
-/
import Canon.Lemmas.Skein.BigonCollarCoords

/-!
# The collar of a germ is a germ

The collar (`Skein.Bigon.collarArc`, `Skein.Bigon.collarClosed`) of a germ of a tangle of the
thickened strip keeps the transversals at the ends, meets the boundary exactly at the ends and
carries the closed components to a germ of bands; so it is a germ of a tangle as soon as it is
immersed along the cores of the arcs and its cores are embedded.  At the time `0` the collar is
the germ itself and at the time `1` it is straight near the walls.

## Main results

* `Skein.Bigon.collarArc_apply_zero`, `Skein.Bigon.collarArc_apply_one`: the collar keeps the
  transversals at the ends.
* `Skein.Bigon.collarArc_mem_boundary_iff`: the boundary points of the collar.
* `Skein.Bigon.isBandGerm_collarClosed`: the collars of the closed components.
* `Skein.Bigon.isTangleGerm_collar`: the collar of a germ is a germ as soon as it is immersed
  along the cores and its cores are embedded.
* `Skein.Bigon.collarArc_zero`, `Skein.Bigon.collarClosed_zero`: the collar at the time `0`.
* `Skein.Bigon.isTangleGermFamily_collar_width`: paths of widths.
* `Skein.Bigon.isStraightEnded_collar`: the collar at the time `1` is straight near the walls.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

/-! ### The ends of the collar -/

/-- The squeeze undoes the slide of a point of a wall. -/
theorem squeeze_sub_mul {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (e : ℝ) :
    squeeze ϑ (e - ϑ * (1 - 2 * e)) = e := by
  have h : (1 : ℝ) + 2 * ϑ ≠ 0 := by linarith
  unfold squeeze
  field_simp
  ring

/-- The slide at the end `t = 0` is the inward direction of the wall of this end. -/
theorem collarSlide_zero (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    collarSlide a 0 = 1 - 2 * ((a (0, 0)).1.1 : ℝ) := by
  have h0 : collarShift 0 = 1 := by
    rw [collarShift_of_le (by norm_num)]
    norm_num
  have h1 : collarShift (1 - 0) = 0 := collarShift_of_ge (by norm_num)
  rw [collarSlide, h0, h1]
  ring

/-- The slide at the end `t = 1` is the inward direction of the wall of this end. -/
theorem collarSlide_one (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    collarSlide a 1 = 1 - 2 * ((a (1, 0)).1.1 : ℝ) := by
  have h0 : collarShift (1 - 1) = 1 := by
    rw [collarShift_of_le (by norm_num)]
    norm_num
  have h1 : collarShift 1 = 0 := collarShift_of_ge (by norm_num)
  rw [collarSlide, h0, h1]
  ring

/-- The collar keeps the transversal of the end `t = 0` of an arc, where the transversal lies
over the wall of the end. -/
theorem collarArc_apply_zero (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {s : ℝ}
    (hx : ((a (0, s)).1.1 : ℝ) = ((a (0, 0)).1.1 : ℝ)) : collarArc δ θ a (0, s) = a (0, s) := by
  refine coords_injective ?_
  rw [coords_collarArc δ θ a (left_mem_Icc.2 zero_le_one) s]
  have hϑ := Real.smoothTransition.nonneg (2 * θ - 1)
  refine Prod.ext ?_ ?_
  · simp only [squeezeMap, collarPre, collarParam_zero, collarSlide_zero, coords, Prod.fst_sub,
      Prod.smul_fst, smul_eq_mul, mul_one]
    rw [hx]
    exact squeeze_sub_mul hϑ _
  · simp [squeezeMap, collarPre, collarParam_zero, coords]

/-- The collar keeps the transversal of the end `t = 1` of an arc, where the transversal lies
over the wall of the end. -/
theorem collarArc_apply_one (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {s : ℝ}
    (hx : ((a (1, s)).1.1 : ℝ) = ((a (1, 0)).1.1 : ℝ)) : collarArc δ θ a (1, s) = a (1, s) := by
  refine coords_injective ?_
  rw [coords_collarArc δ θ a (right_mem_Icc.2 zero_le_one) s]
  have hϑ := Real.smoothTransition.nonneg (2 * θ - 1)
  refine Prod.ext ?_ ?_
  · simp only [squeezeMap, collarPre, collarParam_one, collarSlide_one, coords, Prod.fst_sub,
      Prod.smul_fst, smul_eq_mul, mul_one]
    rw [hx]
    exact squeeze_sub_mul hϑ _
  · simp [squeezeMap, collarPre, collarParam_one, coords]

/-- The collar keeps the transversal of an end of an arc, where the transversal lies over the
wall of the end. -/
theorem collarArc_apply_end (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {e : ℝ}
    (he : e ∈ ({0, 1} : Set ℝ)) {s : ℝ}
    (hx : ((a (e, s)).1.1 : ℝ) = ((a (e, 0)).1.1 : ℝ)) : collarArc δ θ a (e, s) = a (e, s) := by
  rcases he with rfl | rfl
  · exact collarArc_apply_zero δ θ a hx
  · exact collarArc_apply_one δ θ a hx

/-- The height of the collar of an arc is the height of the arc at the changed parameter. -/
theorem collarArc_snd (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (p : ℝ × ℝ) :
    (collarArc δ θ a p).2 = (a (collarParam δ θ p.1, p.2)).2 :=
  rfl

/-! ### The boundary -/

/-- On the half-line `t ≥ 0` the shift is `1` only at `0`. -/
theorem eq_zero_of_collarShift_eq_one {t : ℝ} (ht : 0 ≤ t) (h : collarShift t = 1) : t = 0 := by
  by_contra hne
  have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
  have h0 : collarShift 0 = 1 := by
    rw [collarShift_of_le (by norm_num)]
    norm_num
  rcases le_or_gt t (1 / 4) with h4 | h4
  · have := strictAntiOn_collarShift (show (0 : ℝ) ∈ Iic (1 / 4 : ℝ) by norm_num [mem_Iic]) h4 hpos
    rw [h, h0] at this
    exact lt_irrefl _ this
  · rw [collarShift_of_ge h4.le] at h
    norm_num at h

/-- The slide of the ends has absolute value `1` only at the two ends. -/
theorem eq_zero_or_eq_one_of_abs_collarSlide (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : |collarSlide a t| = 1) : t = 0 ∨ t = 1 := by
  have h0 := (a (0, 0)).1.1.2
  have h1 := (a (1, 0)).1.1.2
  have hs := collarShift_mem ht.1
  have hs' := collarShift_mem (t := 1 - t) (by linarith [ht.2])
  have hd0 : |1 - 2 * ((a (0, 0)).1.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [h0.2], by linarith [h0.1]⟩
  have hd1 : |1 - 2 * ((a (1, 0)).1.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
  rcases mul_eq_zero.1 (collarShift_mul_collarShift_one_sub t) with hz | hz
  · rw [collarSlide, hz, zero_mul, zero_add, abs_mul, abs_of_nonneg hs'.1] at h
    have h2 : collarShift (1 - t) = 1 := by
      have := mul_le_of_le_one_right hs'.1 hd1
      linarith [hs'.2]
    have := eq_zero_of_collarShift_eq_one (by linarith [ht.2]) h2
    exact Or.inr (by linarith)
  · rw [collarSlide, hz, zero_mul, add_zero, abs_mul, abs_of_nonneg hs.1] at h
    have h2 : collarShift t = 1 := by
      have := mul_le_of_le_one_right hs.1 hd0
      linarith [hs.2]
    exact Or.inl (eq_zero_of_collarShift_eq_one ht.1 h2)

/-- A point of the thickened strip is an interior point exactly when its first coordinate is
neither `0` nor `1`. -/
theorem isInteriorPoint_iff_coords_fst (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).IsInteriorPoint p ↔
      (coords p).1 ≠ 0 ∧ (coords p).1 ≠ 1 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  have h := mem_boundary_iff_coords_fst p
  constructor
  · intro hp
    exact not_or.1 fun hc => hp (h.2 hc)
  · intro hp hb
    exact (not_or.2 hp) (h.1 hb)

/-- **The boundary points of the collar.**  A transversal of the collar of an arc which meets
the boundary exactly at its two ends, with vertical transversals there, lies on the boundary
exactly at the two ends. -/
theorem collarArc_mem_boundary_iff {a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (a (t, s) ∈
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ↔
        t = 0 ∨ t = 1))
    (hv : ∀ e ∈ ({0, 1} : Set ℝ), ∀ s, ((a (e, s)).1.1 : ℝ) = ((a (e, 0)).1.1 : ℝ))
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (θ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    collarArc δ θ a (t, s) ∈
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ↔
        t = 0 ∨ t = 1 := by
  have hδ' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2⟩
  constructor
  · intro hmem
    rw [mem_boundary_iff_coords_fst, coords_collarArc δ θ a ht s] at hmem
    set ϑ := Real.smoothTransition (2 * θ - 1) with hϑdef
    have hϑ : 0 ≤ ϑ := Real.smoothTransition.nonneg _
    have hκ := collarParam_mem hδ' θ ht
    have hx := coords_fst_mem (a (collarParam δ θ t, s))
    have hsl := abs_le.1 (abs_collarSlide_le a ht)
    have hpre : (collarPre δ θ a (t, s)).1 = (coords (a (collarParam δ θ t, s))).1 -
        ϑ * collarSlide a t := by
      simp [collarPre, hϑdef]
    -- the point of the arc at the changed parameter is a boundary point, and the slide is full
    have key : ((coords (a (collarParam δ θ t, s))).1 = 0 ∨
        (coords (a (collarParam δ θ t, s))).1 = 1) ∧ (ϑ = 0 ∨ |collarSlide a t| = 1) := by
      rcases hmem with h0 | h1
      · have h2 : (collarPre δ θ a (t, s)).1 = -ϑ := (squeeze_eq_zero_iff hϑ).1 h0
        rw [hpre] at h2
        have h3 : ϑ * (1 - collarSlide a t) ≥ 0 := mul_nonneg hϑ (by linarith [hsl.2])
        have h4 : (coords (a (collarParam δ θ t, s))).1 = 0 := by nlinarith [hx.1]
        have h5 : ϑ * (1 - collarSlide a t) = 0 := by nlinarith [hx.1]
        refine ⟨Or.inl h4, ?_⟩
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact Or.inl h6
        · exact Or.inr (by rw [show collarSlide a t = 1 by linarith]; norm_num)
      · have h2 : (collarPre δ θ a (t, s)).1 = 1 + ϑ := (squeeze_eq_one_iff hϑ).1 h1
        rw [hpre] at h2
        have h3 : ϑ * (1 + collarSlide a t) ≥ 0 := mul_nonneg hϑ (by linarith [hsl.1])
        have h4 : (coords (a (collarParam δ θ t, s))).1 = 1 := by nlinarith [hx.2]
        have h5 : ϑ * (1 + collarSlide a t) = 0 := by nlinarith [hx.2]
        refine ⟨Or.inr h4, ?_⟩
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact Or.inl h6
        · exact Or.inr (by rw [show collarSlide a t = -1 by linarith]; norm_num)
    obtain ⟨hb, hfull⟩ := key
    rcases hfull with hz | hfull
    · -- no widening: the change of parameter is strictly increasing
      have hθ1 : θ < 1 := by
        by_contra hge
        have : ϑ = 1 := Real.smoothTransition.one_of_one_le (by linarith [not_lt.1 hge])
        rw [hz] at this
        norm_num at this
      have hmono := strictMono_collarParam_of_lt hδ hθ1
      rcases (hbd _ hκ s).1 ((mem_boundary_iff_coords_fst _).2 hb) with h0 | h1
      · exact Or.inl (hmono.injective (h0.trans (collarParam_zero δ θ).symm))
      · exact Or.inr (hmono.injective (h1.trans (collarParam_one δ θ).symm))
    · exact eq_zero_or_eq_one_of_abs_collarSlide a ht hfull
  · rintro (rfl | rfl)
    · rw [collarArc_apply_zero δ θ a (hv 0 (Or.inl rfl) s)]
      exact (hbd 0 ht s).2 (Or.inl rfl)
    · rw [collarArc_apply_one δ θ a (hv 1 (Or.inr rfl) s)]
      exact (hbd 1 ht s).2 (Or.inr rfl)

/-! ### The closed components -/

/-- The collar of a smooth closed component is smooth. -/
theorem contMDiff_collarClosed {c : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ c) (θ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (collarClosed θ c) := by
  have hC : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => (fun _ : ℝ => c) q.1 q.2 := hc.comp contDiff_snd.contMDiff
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => collarClosed θ c q.2 :=
    contMDiff_collarClosed_family (C := fun _ : ℝ => c) hC (ϑ := fun _ => θ) (υ := fun _ => 0)
      contDiff_const contDiff_const
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((0 : ℝ), p) : ℝ × ℝ × ℝ) :=
    contDiff_const.prodMk contDiff_id
  have h3 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      ((fun q : ℝ × ℝ × ℝ => collarClosed θ c q.2) ∘
        fun p : ℝ × ℝ => (((0 : ℝ), p) : ℝ × ℝ × ℝ)) := h1.comp h2.contMDiff
  exact h3

/-- The differential of the collar of a closed component is injective where the differential
of the component is. -/
theorem injective_mfderiv_collarClosed {c : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {p : ℝ × ℝ}
    (θ : ℝ)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c p)
    (hcc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (collarClosed θ c) p)
    (hinj : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c p)) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (collarClosed θ c) p) := by
  have key : ∀ f : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f p →
      (Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f p) ↔
        Function.Injective (fderiv ℝ (fun q => coords (f q)) p)) := by
    intro f hf
    have h := injective_mfderivWithin_iff_coords (D := univ) hf.mdifferentiableWithinAt
      (uniqueMDiffWithinAt_univ _)
    rwa [mfderivWithin_univ, fderivWithin_univ] at h
  have hϑ := Real.smoothTransition.nonneg (2 * θ - 1)
  have hg : DifferentiableAt ℝ (fun q => coords (c q)) p :=
    differentiableWithinAt_univ.1
      (differentiableWithinAt_coords_comp hc.mdifferentiableWithinAt)
  have heq : (fun q => coords (collarClosed θ c q)) =
      squeezeMap (Real.smoothTransition (2 * θ - 1)) ∘ fun q => coords (c q) :=
    funext fun q => coords_collarClosed θ c q
  rw [key _ hcc, heq, ((hasFDerivAt_squeezeMap _ _).comp p hg.hasFDerivAt).fderiv,
    ContinuousLinearMap.coe_comp]
  exact (squeezeLin_injective hϑ).comp ((key _ hc).1 hinj)

/-- The collars of the closed components of a germ of bands in the thickened strip are a germ
of bands. -/
theorem isBandGerm_collarClosed {n : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hc : IsBandGerm (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c) (θ : ℝ) :
    IsBandGerm (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i => collarClosed θ (c i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  have hϑ := Real.smoothTransition.nonneg (2 * θ - 1)
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (collarClosed θ (c i)) := fun i => contMDiff_collarClosed (h1 i) θ
  refine ⟨hsm, fun i s t => ?_, fun i s => ?_, fun i j s s' heq => ?_, fun i s => ?_⟩
  · simp only [collarClosed, h2 i s t]
  · exact injective_mfderiv_collarClosed θ ((h1 i).mdifferentiableAt (by simp))
      ((hsm i).mdifferentiableAt (by simp)) (h3 i s)
  · refine h4 i j s s' (coords_injective (squeezeMap_injective hϑ ?_))
    rw [← coords_collarClosed, ← coords_collarClosed]
    exact congrArg coords heq
  · rw [isInteriorPoint_iff_coords_fst, coords_collarClosed]
    obtain ⟨h0, h1'⟩ := (isInteriorPoint_iff_coords_fst _).1 (h5 i s)
    have hx := coords_fst_mem (c i (s, 0))
    constructor
    · intro hz
      have := (squeeze_eq_zero_iff hϑ).1 hz
      exact h0 (le_antisymm (by linarith) hx.1)
    · intro hz
      have := (squeeze_eq_one_iff hϑ).1 hz
      exact h1' (le_antisymm hx.2 (by linarith))

/-! ### The collar of a germ -/

/-- **The collar of a germ is a germ** as soon as it is immersed along the cores of the arcs and
its cores are embedded and pairwise disjoint. -/
theorem isTangleGerm_collar {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (θ : ℝ)
    (himm : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (collarArc δ θ (a j)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)))
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      collarArc δ θ (a j) (t, 0) = collarArc δ θ (a j') (t', 0) → j = j' ∧ t = t')
    (hne : ∀ i s j, ∀ t ∈ Icc (0 : ℝ) 1,
      collarClosed θ (c i) (s, 0) ≠ collarArc δ θ (a j) (t, 0)) :
    IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i => collarClosed θ (c i)) (fun j => collarArc δ θ (a j)) := by
  have hv : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ s,
      ((a j (e, s)).1.1 : ℝ) = ((a j (e, 0)).1.1 : ℝ) := fun j e he s =>
    congrArg (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) (h.end_vertical j e he s).1
  have hend : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ s,
      collarArc δ θ (a j) (e, s) = a j (e, s) := fun j e he s =>
    collarArc_apply_end δ θ (a j) he (hv j e he s)
  exact
    { closed := isBandGerm_collarClosed h.closed θ
      contMDiffOn := fun j => contMDiffOn_collarArc (h.contMDiffOn j) ⟨hδ.1.le, hδ.2⟩ θ
      injective_mfderivWithin := himm
      arc_injective := hinj
      closed_ne_arc := hne
      mem_boundary_iff := fun j t ht s =>
        collarArc_mem_boundary_iff (h.mem_boundary_iff j) (hv j) hδ θ ht s
      end_vertical := fun j t ht s => by
        rw [hend j t ht s, hend j t ht 0]
        exact h.end_vertical j t ht s
      end_upward := fun j t ht => by
        have : (fun s => (collarArc δ θ (a j) (t, s)).2) = fun s => (a j (t, s)).2 :=
          funext fun s => by rw [hend j t ht s]
        rw [this]
        exact h.end_upward j t ht
      end_height := fun j j' t ht t' ht' => by
        rw [hend j t ht 0, hend j' t' ht' 0]
        exact h.end_height j j' t ht t' ht' }

/-! ### The collar at the time `0` and paths of widths -/

/-- The collar of an arc at the time `0` is the arc itself. -/
theorem collarArc_zero (δ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : collarArc δ 0 a = a := by
  funext p
  have h0 : Real.smoothTransition (2 * 0 - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp only [collarArc, collarParam_time_zero, h0, zero_mul, sub_zero, squeeze_zero]
  rw [projIcc_val]

/-- The collar of a closed component at the time `0` is the component itself. -/
theorem collarClosed_zero (c : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : collarClosed 0 c = c := by
  funext p
  have h0 : Real.smoothTransition (2 * 0 - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp only [collarClosed, h0, squeeze_zero]
  rw [projIcc_val]

/-- A smooth path of widths all of whose collars are germs gives a family of germs. -/
theorem isTangleGermFamily_collar_width {n m : ℕ}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {δ : ℝ → ℝ}
    (hδ : ContDiff ℝ ∞ δ) (hpos : ∀ v, δ v ∈ Ioc (0 : ℝ) 1)
    (hg : ∀ v, IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i => collarClosed 1 (c i)) (fun j => collarArc (δ v) 1 (a j))) :
    IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun _ i => collarClosed 1 (c i)) (fun v j => collarArc (δ v) 1 (a j)) := by
  refine ⟨fun i => ?_, fun j => ?_, fun v _ => hg v⟩
  · exact (contMDiff_collarClosed (h.closed.1 i) 1).comp contDiff_snd.contMDiff
  · have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => (fun _ : ℝ => a j) q.1 q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      (h.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
    exact contMDiffOn_collarArc_family (A := fun _ : ℝ => a j) hA hδ
      (ϑ := fun _ => 1) (υ := fun _ => 0) contDiff_const contDiff_const
      fun v => ⟨(hpos v).1.le, (hpos v).2⟩

/-! ### The collar at the time `1` -/

/-- Away from the two ends the slide is less than `1 / 2` in absolute value. -/
theorem abs_collarSlide_lt_half (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {t : ℝ}
    (ht : t ∈ Ioo (1 / 8 : ℝ) (7 / 8)) : |collarSlide a t| < 1 / 2 := by
  have h0 := (a (0, 0)).1.1.2
  have h1 := (a (1, 0)).1.1.2
  have hs := collarShift_mem (t := t) (by linarith [ht.1])
  have hs' := collarShift_mem (t := 1 - t) (by linarith [ht.2])
  have hl := collarShift_lt_half ht.1
  have hl' := collarShift_lt_half (t := 1 - t) (by linarith [ht.2])
  have hd0 : |1 - 2 * ((a (0, 0)).1.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [h0.2], by linarith [h0.1]⟩
  have hd1 : |1 - 2 * ((a (1, 0)).1.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
  rcases mul_eq_zero.1 (collarShift_mul_collarShift_one_sub t) with hz | hz
  · rw [collarSlide, hz, zero_mul, zero_add, abs_mul, abs_of_nonneg hs'.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hs'.1 hd1) hl'
  · rw [collarSlide, hz, zero_mul, add_zero, abs_mul, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hs.1 hd0) hl

/-- The squeeze of the strip widened by `1`. -/
theorem squeeze_one (x : ℝ) : squeeze 1 x = (x + 1) / 3 := by
  unfold squeeze
  norm_num

/-- **The collar of a germ at the time `1` is straight near the walls.** -/
theorem isStraightEnded_collar {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {δ : ℝ}
    (_hδ : δ ∈ Ioc (0 : ℝ) 1) :
    IsStraightEnded (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) := by
  have hϑ : Real.smoothTransition (2 * 1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hvert : ∀ j, ∀ e ∈ ({0, 1} : Set ℝ), ∀ s, (a j (e, s)).1 = (a j (e, 0)).1 :=
    fun j e he s => (h.end_vertical j e he s).1
  refine ⟨fun i s => ?_, fun j => ⟨fun t ht => ?_, fun t ht s => ?_, fun t ht s => ?_⟩⟩
  · show (coords (collarClosed 1 (c i) (s, 0))).1 ∈ Ioo (1 / 6 : ℝ) (5 / 6)
    rw [coords_collarClosed, hϑ]
    have hx := coords_fst_mem (c i (s, 0))
    simp only [squeezeMap, squeeze_one]
    constructor <;> linarith [hx.1, hx.2]
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    show (coords (collarArc δ 1 (a j) (t, 0))).1 ∈ Ioo (1 / 6 : ℝ) (5 / 6)
    rw [coords_collarArc δ 1 (a j) ht' 0, hϑ]
    have hx := coords_fst_mem (a j (collarParam δ 1 t, 0))
    have hsl := abs_lt.1 (abs_collarSlide_lt_half (a j) ht)
    have hpre : (collarPre δ 1 (a j) (t, 0)).1 = (coords (a j (collarParam δ 1 t, 0))).1 -
        collarSlide (a j) t := by
      simp only [collarPre, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one]
      rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.smoothTransition.one, one_mul]
    simp only [squeezeMap, squeeze_one, hpre]
    constructor <;> linarith [hx.1, hx.2, hsl.1, hsl.2]
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hκ : collarParam δ 1 t = 0 := collarParam_time_one_of_le δ ht.2
    have hsl : collarSlide (a j) t = (1 - 4 * t) * (1 - 2 * ((a j (0, 0)).1.1 : ℝ)) := by
      rw [collarSlide, collarShift_of_le ht.2, collarShift_of_ge (by linarith [ht.2]), zero_mul,
        add_zero]
    have h00 : collarArc δ 1 (a j) (0, 0) = a j (0, 0) := collarArc_apply_zero δ 1 (a j) rfl
    have hv := hvert j 0 (Or.inl rfl) s
    refine ⟨?_, ?_, ?_⟩
    · show (coords (collarArc δ 1 (a j) (t, s))).1 =
        ((collarArc δ 1 (a j) (0, 0)).1.1 : ℝ) +
          (1 - 2 * ((collarArc δ 1 (a j) (0, 0)).1.1 : ℝ)) * (4 * t / 3)
      rw [coords_collarArc δ 1 (a j) ht' s, hϑ, h00]
      have hpre : (collarPre δ 1 (a j) (t, s)).1 = ((a j (0, 0)).1.1 : ℝ) -
          (1 - 4 * t) * (1 - 2 * ((a j (0, 0)).1.1 : ℝ)) := by
        simp only [collarPre, hκ, hsl, coords, Prod.fst_sub, Prod.smul_fst, smul_eq_mul,
          mul_one, hv]
        rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.smoothTransition.one, one_mul]
      simp only [squeezeMap, squeeze_one, hpre]
      ring
    · show (coords (collarArc δ 1 (a j) (t, s))).2.1 = (collarArc δ 1 (a j) (0, 0)).1.2
      rw [coords_collarArc δ 1 (a j) ht' s, h00]
      simp [squeezeMap, collarPre, hκ, coords, hv]
    · show (collarArc δ 1 (a j) (t, s)).2 = (collarArc δ 1 (a j) (0, s)).2
      rw [collarArc_snd, collarArc_snd, hκ, collarParam_zero]
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hκ : collarParam δ 1 t = 1 := collarParam_time_one_of_ge δ ht.1
    have hsl : collarSlide (a j) t =
        (1 - 4 * (1 - t)) * (1 - 2 * ((a j (1, 0)).1.1 : ℝ)) := by
      rw [collarSlide, collarShift_of_ge (by linarith [ht.1]),
        collarShift_of_le (t := 1 - t) (by linarith [ht.1]), zero_mul, zero_add]
    have h10 : collarArc δ 1 (a j) (1, 0) = a j (1, 0) := collarArc_apply_one δ 1 (a j) rfl
    have hv := hvert j 1 (Or.inr rfl) s
    refine ⟨?_, ?_, ?_⟩
    · show (coords (collarArc δ 1 (a j) (t, s))).1 =
        ((collarArc δ 1 (a j) (1, 0)).1.1 : ℝ) +
          (1 - 2 * ((collarArc δ 1 (a j) (1, 0)).1.1 : ℝ)) * (4 * (1 - t) / 3)
      rw [coords_collarArc δ 1 (a j) ht' s, hϑ, h10]
      have hpre : (collarPre δ 1 (a j) (t, s)).1 = ((a j (1, 0)).1.1 : ℝ) -
          (1 - 4 * (1 - t)) * (1 - 2 * ((a j (1, 0)).1.1 : ℝ)) := by
        simp only [collarPre, hκ, hsl, coords, Prod.fst_sub, Prod.smul_fst, smul_eq_mul,
          mul_one, hv]
        rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.smoothTransition.one, one_mul]
      simp only [squeezeMap, squeeze_one, hpre]
      ring
    · show (coords (collarArc δ 1 (a j) (t, s))).2.1 = (collarArc δ 1 (a j) (1, 0)).1.2
      rw [coords_collarArc δ 1 (a j) ht' s, h10]
      simp [squeezeMap, collarPre, hκ, coords, hv]
    · show (collarArc δ 1 (a j) (t, s)).2 = (collarArc δ 1 (a j) (1, s)).2
      rw [collarArc_snd, collarArc_snd, hκ, collarParam_one]

end Bigon

end Skein
