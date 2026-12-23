/-
An arc slide over a pillar in a pierced slab of `ℝ³`, and the augmentation of a relative skein
module.
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.RelatorFunctional
import Canon.Lemmas.Skein.SlabBand
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.FurtherNotions.TransverseEnds.Reparam
import Canon.Lemmas.Skein.Relative.CocoreSweep
import Canon.Lemmas.Skein.Relative.TransverseExamples
import Canon.Lemmas.Skein.HandleSquash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A slide over a pillar

In `ℝ³` let the region be the slab `|x| ≤ 4` with the open cylinder of radius `1/2` about the
third coordinate axis removed, with two framed points in the planes `x = ±4`.  The pillar, the
part of the closed cylinder inside the standard ball, is a 2-handle attached to this region, and
the flat band from one framed point to the other that passes the pillar on one side slides over
the handle to the band that passes it on the other side
(`Skein.PillarSlide.isArcSlide_band`).

When `A + A⁻¹ = 1` the relative Kauffman bracket skein module of any region has a linear
functional with the value `1` on the class of every relative framed link
(`Skein.PillarSlide.exists_augmentation`).
-/

open scoped Manifold ContDiff
open Set

namespace Skein.PillarSlide

open SlabBand

/-- The set swept out by one rectangle is the image of `[0, 1] × [-1, 1]`. -/
theorem arcSet_fin_one {W : Type*} (a : ℝ × ℝ → W) :
    arcSet (fun _ : Fin 1 => a) = a '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨-, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨(s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨0, s, t, hs.1, hs.2, abs_le.2 ht, rfl⟩

/-- The band around the graph of a smooth function `f` vanishing at `-4` and at `4` parametrises
a relative framed link with one rectangle, in every region `N` inside the slab that contains the
band and of which an open subset contains the band except for its two ends. -/
theorem isRelLinkParam_slabBand {N U : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ⊆ slab)
    (hU : IsOpen U) (hUN : U ⊆ N) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f (-4) = 0)
    (h1 : f 4 = 0)
    (hfN : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, slabBand f p ∈ N)
    (hfU : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 < p.1 → p.1 < 1 → slabBand f p ∈ U) :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N points
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => slabBand f) := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0,
    fun _ => (contDiff_slabBand hf).contMDiff.contMDiffOn,
    fun _ p hp => injective_mfderivWithin_slabBand hf hp,
    fun j j' p _ p' _ h => ⟨Subsingleton.elim j j', slabBand_injective f h⟩,
    fun i => i.elim0, fun _ p hp => ⟨hfN p hp, ?_⟩, fun _ => ⟨0, 1, fun t _ => ?_⟩,
    fun i => ⟨0, ?_⟩⟩
  · constructor
    · rintro (h | h)
      · by_contra hne
        rw [not_or] at hne
        have h0' : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hne.1)
        have h1' : p.1 < 1 := lt_of_le_of_ne hp.1.2 hne.2
        exact notMem_frontier_of_isOpen hU hUN (hfU p hp h0' h1') h
      · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
        exact h.2.elim
    · intro h
      refine Or.inl (mem_frontier_of_subset_slab hN (hfN p hp) ?_)
      rw [slabBand_apply_zero]
      rcases h with h | h <;> rw [h] <;> norm_num
  · exact ⟨slabBand_zero_left h0 t, slabBand_one_right h1 t⟩
  · fin_cases i
    · exact Or.inl ((slabBand_zero_left h0 0).trans (by rw [neg_zero]; rfl))
    · exact Or.inr (slabBand_one_right h1 0)

/-- The set swept out by no annulus and the one rectangle `slabBand f` is the closed band
around the graph of `f`. -/
theorem bandSet_union_arcSet_slabBand (f : ℝ → ℝ) :
    bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) ∪
      arcSet (fun _ : Fin 1 => slabBand f) = SlabBand.band f := by
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
    ext x
    simp [bandSet]
  rw [hb, empty_union, arcSet_fin_one, image_slabBand]
  rfl

/-- The plateau function is `1` on `[-1, 1]`. -/
theorem plateau_eq_one {x : ℝ} (h : x * x ≤ 1) : plateau x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The plateau function vanishes where `x² ≥ 2`. -/
theorem plateau_eq_zero {x : ℝ} (h : 2 ≤ x * x) : plateau x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The plateau function takes its values in `[0, 1]`. -/
theorem plateau_mem_Icc (x : ℝ) : plateau x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The plateau function is smooth. -/
theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- For `|ε| = 1`, a point of the plane at vertical distance at most `1/4` from the graph of
`ε · plateau` lies outside the closed disc of radius `1/2`. -/
theorem quarter_lt_of_abs_sub_le {ε : ℝ} (hε : |ε| = 1) {x y : ℝ}
    (h : |y - ε * plateau x| ≤ 1 / 4) : 1 / 4 < x * x + y * y := by
  rw [abs_le] at h
  by_cases hx : x * x ≤ 1
  · rw [plateau_eq_one hx, mul_one] at h
    rcases abs_eq (zero_le_one' ℝ) |>.1 hε with rfl | rfl
    · nlinarith [mul_self_nonneg x, h.1, h.2]
    · nlinarith [mul_self_nonneg x, h.1, h.2]
  · nlinarith [mul_self_nonneg y]

/-- The rescaling `pillarMap` carries the standard handle onto the pillar: the part of the
standard cylinder inside the standard ball. -/
theorem image_pillarMap_standardHandle :
    pillarMap '' standardHandle = standardBall ∩ standardCylinder := by
  rw [image_pillarMap]
  ext q
  simp only [standardHandle, standardCylinder, mem_ofPred_eq, mem_inter_iff, mem_standardBall_iff,
    pillarInv_apply_zero, pillarInv_apply_one, pillarInv_apply_two]
  rw [abs_div, abs_of_pos (zero_lt_three' ℝ), div_le_one (zero_lt_three' ℝ)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨abs_le.2 ⟨by nlinarith [mul_self_nonneg (q 1)], by nlinarith [mul_self_nonneg (q 1)]⟩,
      abs_le.2 ⟨by nlinarith [mul_self_nonneg (q 0)], by nlinarith [mul_self_nonneg (q 0)]⟩, h2⟩,
      by linarith⟩
  · rintro ⟨⟨-, -, h2⟩, h1⟩
    exact ⟨by linarith, h2⟩

/-- The rescaling `pillarMap` presents the pillar as a 2-handle attached to the pierced slab
along the circle of radius `1/2` in the plane `z = 0`. -/
theorem isHandleParam_pillar :
    IsHandleParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} pillarMap := by
  refine ⟨contDiff_pillarMap.contMDiff.contMDiffOn,
    fun p hp => ?_, (Function.LeftInverse.injective pillarInv_pillarMap).injOn,
    image_pillarMap_standardHandle.symm, ?_, ?_⟩
  · exact injective_mfderivWithin_pillarMap hp
  · rw [image_pillarMap]
    ext q
    simp only [standardCylinder, pierced, mem_ofPred_eq, mem_inter_iff, mem_standardBall_iff,
      pillarInv_apply_zero, pillarInv_apply_one, pillarInv_apply_two]
    rw [abs_div, abs_of_pos (zero_lt_three' ℝ), div_le_one (zero_lt_three' ℝ)]
    constructor
    · rintro ⟨⟨⟨-, -, h2⟩, h1⟩, -, h3⟩
      exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩
      have h0 : |q 0| ≤ 3 :=
        abs_le.2 ⟨by nlinarith [mul_self_nonneg (q 1)], by nlinarith [mul_self_nonneg (q 1)]⟩
      exact ⟨⟨⟨h0, abs_le.2 ⟨by nlinarith [mul_self_nonneg (q 0)],
        by nlinarith [mul_self_nonneg (q 0)]⟩, h2⟩, by linarith⟩, h0.trans (by norm_num),
        by linarith⟩
  · rw [image_pillarMap]
    ext q
    simp only [mem_ofPred_eq, pillarInv_apply_zero, pillarInv_apply_one, pillarInv_apply_two]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by rw [h2, zero_div]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩

/-- A real example of a 2-handle.  In `ℝ³` let the region be the slab with the open cylinder
about the third coordinate axis removed.  The pillar, the part of the closed cylinder inside the
standard ball, is a 2-handle attached to this region along the circle of radius `1/2` in the
plane `z = 0`. -/
theorem isTwoHandle_pillar :
    IsTwoHandle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} :=
  ⟨finrank_euclideanSpace_fin, pillarMap, isHandleParam_pillar⟩

/-- Inside the standard ball, the flat band around the graph of `ε · plateau` is the slide
strip. -/
theorem band_inter_standardBall (ε : ℝ) :
    SlabBand.band (fun x => ε * plateau x) ∩ standardBall = slideStrip ε ∩ standardBall :=
  band_inter_standardBall_eq _

/-- Outside the standard ball, the flat band around the graph of `ε · plateau`, `|ε| ≤ 1`, is the
straight band. -/
theorem band_diff_standardBall {ε : ℝ} (hε : |ε| ≤ 1) :
    SlabBand.band (fun x => ε * plateau x) \ standardBall =
      SlabBand.band (fun _ => 0) \ standardBall :=
  band_diff_standardBall_eq
    (fun x => by
      have hpl := plateau_mem_Icc x
      rw [abs_mul, abs_of_nonneg hpl.1]
      exact mul_le_one₀ hε hpl.1 hpl.2)
    fun x hx => by rw [plateau_eq_zero hx, mul_zero]

/-- In every region inside the slab that contains the part `|z| < 1` of the pierced slab, the
flat band around the graph of `ε · plateau`, `|ε| = 1`, which makes a detour around the cylinder,
parametrises a relative framed link. -/
theorem isRelLinkParam_band {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ⊆ slab)
    (hsub : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ pierced → |p 2| < 1 → p ∈ N) {ε : ℝ}
    (hε : |ε| = 1) :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N points
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => slabBand fun x => ε * plateau x) := by
  have hf : ContDiff ℝ ∞ fun x => ε * plateau x := contDiff_const.mul contDiff_plateau
  have hz : ∀ x : ℝ, 2 ≤ x * x → ε * plateau x = 0 := fun x hx => by
    rw [plateau_eq_zero hx, mul_zero]
  have hq : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      1 / 4 < slabBand (fun x => ε * plateau x) p 0 * slabBand (fun x => ε * plateau x) p 0 +
        slabBand (fun x => ε * plateau x) p 1 * slabBand (fun x => ε * plateau x) p 1 := by
    intro p hp
    apply quarter_lt_of_abs_sub_le hε
    rw [slabBand_apply_one, slabBand_apply_zero, add_sub_cancel_right]
    exact abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 3) |
      (|p 0| < 4 ∧ 1 / 4 < p 0 * p 0 + p 1 * p 1) ∧ |p 2| < 1} :=
    isOpen_openPierced.inter
      (isOpen_lt (continuous_abs.comp (SlabBand.continuous_apply 2)) continuous_const)
  have h2 : ∀ p : ℝ × ℝ, |slabBand (fun x => ε * plateau x) p 2| < 1 := fun p => by
    rw [slabBand_apply_two]
    norm_num
  refine isRelLinkParam_slabBand hN hU
    (fun p hp => hsub p ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩ hp.2) hf (hz _ (by norm_num))
    (hz _ (by norm_num))
    (fun p hp => hsub _ ⟨(slabBand_mem_slab_iff _ p).2 hp.1, le_of_lt (hq p hp)⟩ (h2 p))
    (fun p hp hp0 hp1 => ⟨⟨?_, hq p hp⟩, h2 p⟩)
  rw [slabBand_apply_zero, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- In every region inside the pierced slab that contains the part `|z| < 1` of it, the flat band
around the graph of `ε · plateau`, `|ε| = 1`, which makes a detour around the cylinder, is a
relative framed link. -/
theorem isRelLink_band_of_subset_pierced {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ⊆ pierced)
    (hsub : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ pierced → |p 2| < 1 → p ∈ N) {ε : ℝ}
    (hε : |ε| = 1) :
    Directed.IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N points
      (SlabBand.band fun x => ε * plateau x) :=
  ⟨0, 1, _, _, isRelLinkParam_band (hN.trans pierced_subset_slab) hsub hε,
    (bandSet_union_arcSet_slabBand _).symm⟩

/-- In the slab with the open cylinder about the third coordinate axis removed, the flat band
around the graph of `ε · plateau`, `|ε| = 1`, which makes a detour around the cylinder, is a
relative framed link. -/
theorem isRelLink_band_pierced {ε : ℝ} (hε : |ε| = 1) :
    Directed.IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced points
      (SlabBand.band fun x => ε * plateau x) :=
  isRelLink_band_of_subset_pierced subset_rfl (fun _ hp _ => hp) hε

/-- The pillar has a small neighbourhood whose closure avoids the framed points and which contains
the cube of half-width `5 / 2`. -/
theorem exists_isHandleNhd_pillar :
    ∃ U, IsHandleNhd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pillarMap U ∧
      (∀ i t, points i t ∉ closure U) ∧
      ∀ q : EuclideanSpace ℝ (Fin 3),
        |q 0| ≤ 5 / 2 → |q 1| ≤ 5 / 2 → |q 2| ≤ 5 / 2 → q ∈ U :=
  HandleSquash.exists_pillar_collar

/-- The slide of `Skein.PillarSlide.isArcSlide_band`, for bands that respect the directions of the
framed points and may touch the boundary: the sweep in the flattened ball `|x|, |y| ≤ 3`,
`|z| ≤ 3/2` takes the band once across the segment `[-3, 3]` of the axis, the cocore. -/
theorem directed_isArcSlide_band :
    Directed.IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} points
      (SlabBand.band fun x => -1 * plateau x) (SlabBand.band fun x => 1 * plateau x) := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  -- the flattening of the ball
  let ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p 0, p 1, p 2 / 2]
      invFun := fun p => !₂[p 0, p 1, 2 * p 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp [mul_div_cancel₀]
      right_inv := fun p => by ext i; fin_cases i <;> simp
      contMDiff_toFun := (contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp <;> first | exact hk _ | exact (hk _).div_const _).contMDiff
      contMDiff_invFun := (contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp <;> first | exact hk _ | exact contDiff_const.mul (hk _)).contMDiff }
  have hψ : ∀ p, ψ p = !₂[p 0, p 1, p 2 / 2] := fun p => rfl
  have hψk : ∀ p, ψ p 0 = p 0 ∧ ψ p 1 = p 1 ∧ ψ p 2 = p 2 / 2 := fun p => by
    simp [hψ]
  have hball : ∀ q, q ∈ ψ '' standardBall ↔ |q 0| ≤ 3 ∧ |q 1| ≤ 3 ∧ |q 2| ≤ 3 / 2 := by
    intro q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_standardBall_iff] at hp
      obtain ⟨e0, e1, e2⟩ := hψk p
      rw [e0, e1, e2, abs_div, abs_two]
      exact ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
    · intro h
      obtain ⟨e0, e1, e2⟩ := hψk (ψ.symm q)
      rw [ψ.apply_symm_apply] at e0 e1 e2
      refine ⟨ψ.symm q, ?_, ψ.apply_symm_apply q⟩
      rw [mem_standardBall_iff, ← e0, ← e1, show ψ.symm q 2 = 2 * q 2 by linarith, abs_mul,
        abs_two]
      exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩
  -- the ball and its flattening meet the plane `z = 0` in the same square
  have hplane : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))}, (∀ q ∈ T, q 2 = 0) →
      T ∩ ψ '' standardBall = T ∩ standardBall ∧ ψ '' (T ∩ standardBall) = T ∩ standardBall := by
    intro T hT
    refine ⟨?_, ?_⟩
    · ext q
      rw [mem_inter_iff, mem_inter_iff, hball, mem_standardBall_iff]
      refine and_congr_right fun hq => ?_
      rw [hT q hq]
      norm_num
    · refine (image_congr fun p hp => ?_).trans (image_id' _)
      ext i
      fin_cases i <;> simp [hψ, hT p hp.1]
  have hsub : pierced ∪ standardBall ∩ standardCylinder ⊆ slab :=
    union_subset pierced_subset_slab fun p hp =>
      ((mem_standardBall_iff p).1 hp.1).1.trans (by norm_num)
  have hpl : ∀ ε : ℝ, ∀ q ∈ SlabBand.band (fun x => ε * plateau x), q 2 = 0 :=
    fun ε q hq => hq.2.2
  have hst : ∀ ε : ℝ, ∀ q ∈ slideStrip ε, q 2 = 0 := fun ε q hq => hq.1
  have hm : |(-1 : ℝ)| = 1 := by norm_num
  obtain ⟨U, hU, hξU, hcU⟩ := exists_isHandleNhd_pillar
  have hcube : ψ '' centredCube (5 / 2) ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e0, e1, e2⟩ := hψk p
    refine hcU _ ?_ ?_ ?_
    · rw [e0]; exact hp 0
    · rw [e1]; exact hp 1
    · rw [e2, abs_div, abs_two]; linarith [hp 2, abs_nonneg (p 2)]
  refine isArcSlide_of_sweep (ψ := ψ) _ ⟨isTwoHandle_pillar, rfl⟩ isHandleParam_pillar
    hU (fun i t _ => hξU i t) hcube (isRelLink_band_pierced hm) (isRelLink_band_pierced abs_one)
    ψ.injective ψ.isLocalDiffeomorph ?_ ?_ ?_
    (isRelLinkParam_band hsub (fun p hp _ => Or.inl hp) hm)
    (bandSet_union_arcSet_slabBand _).symm ?_ ?_ ?_ ?_
  · refine Subset.trans ?_ (interior_maximal
      (t := {q : EuclideanSpace ℝ (Fin 3) | |q 0| < 4 ∧ |q 2| < 2}) (fun q hq => ?_) ?_)
    rotate_left
    · by_cases hc : 1 / 4 ≤ q 0 * q 0 + q 1 * q 1
      · exact Or.inl ⟨hq.1.le, hc⟩
      · refine Or.inr ⟨(mem_standardBall_iff q).2 ⟨?_, ?_, hq.2.le.trans (by norm_num)⟩,
          (not_le.1 hc).le⟩
        · exact abs_le.2
            ⟨by nlinarith [mul_self_nonneg (q 1)], by nlinarith [mul_self_nonneg (q 1)]⟩
        · exact abs_le.2
            ⟨by nlinarith [mul_self_nonneg (q 0)], by nlinarith [mul_self_nonneg (q 0)]⟩
    · exact (isOpen_lt (SlabBand.continuous_apply 0).abs continuous_const).inter
        (isOpen_lt (SlabBand.continuous_apply 2).abs continuous_const)
    · intro q hq
      rw [hball] at hq
      exact ⟨hq.1.trans_lt (by norm_num), hq.2.2.trans_lt (by norm_num)⟩
  · rintro p - ⟨z, hz, he⟩
    obtain ⟨e0, e1, -⟩ := hψk p
    rw [← he] at e0 e1
    simp [hz.1, hz.2.1] at e0 e1
    exact ⟨e0.symm, e1.symm⟩
  · exact ⟨0, by simp [standardCocore], by ext i; fin_cases i <;> simp [hψ, pillarMap]⟩
  · rw [(hplane (T := {p | p 2 = 0 ∧ p 1 = -plateau (p 0)}) fun q hq => hq.1).2]
    ext q
    rw [mem_inter_iff, hball, mem_inter_iff, mem_standardBall_iff]
    constructor
    · rintro ⟨⟨i, -⟩ | ⟨j, s, hs0, hs1, rfl⟩, h0, h1, h2⟩
      · exact i.elim0
      · exact ⟨⟨slabBand_apply_two _ _, by simp⟩, h0, h1, h2.trans (by norm_num)⟩
    · rintro ⟨⟨h2, h1⟩, h0', h1', -⟩
      have := abs_le.1 h0'
      refine ⟨Or.inr ⟨0, (q 0 + 4) / 8, by linarith, by linarith, ?_⟩, h0', h1',
        by rw [h2]; norm_num⟩
      ext i
      fin_cases i
      · simp [slabBand]
        ring
      · simp [slabBand, h1, show 8 * ((q 0 + 4) / 8) - 4 = q 0 by ring]
      · simp [slabBand, h2]
  · rw [(hplane (hpl _)).1, (hplane (hst _)).2, band_inter_standardBall]
  · rw [(hplane (hpl _)).1, (hplane (hst _)).2, band_inter_standardBall]
  · rw [← sdiff_self_inter, (hplane (hpl _)).1, sdiff_self_inter, band_diff_standardBall hm.le,
      ← band_diff_standardBall abs_one.le, ← sdiff_self_inter, ← (hplane (hpl _)).1,
      sdiff_self_inter]

/-- The band around the graph of a smooth function leaves the two planes `x = -4` and `x = 4`
transversally, in every region `N` which contains all points of the slab that are close to these
planes and at height between `-1` and `1`. -/
theorem isTransverseToBoundary_slabBand {N : Set (EuclideanSpace ℝ (Fin 3))}
    (hNs : ∀ x : EuclideanSpace ℝ (Fin 3), 3 < |x 0| → |x 0| < 4 → |x 2| < 1 → x ∈ N) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N fun _ : Fin 1 => slabBand f := by
  refine isTransverseToBoundary_of_apply_zero
    (fun _ => (contDiff_slabBand hf).contMDiff.contMDiffOn) (fun _ => slabBand_apply_zero f)
    fun _ s hs t _ => ?_
  have h3 : (3 : ℝ) < |slabBand f (s, t) 0| := by
    rw [slabBand_apply_zero]
    rcases hs with rfl | rfl <;> norm_num
  have h2 : |slabBand f (s, t) 2| < 1 := by
    rw [slabBand_apply_two]
    norm_num
  filter_upwards [(SlabBand.continuous_apply 0).abs.continuousAt.eventually_const_lt h3,
    (SlabBand.continuous_apply 2).abs.continuousAt.eventually_lt_const h2] with x hx hx'
  exact fun hx4 => hNs x hx hx4 hx'

/-- In every region that contains the part `|z| < 1` of the pierced slab, the flat band around the
graph of `ε · plateau`, which makes a detour around the cylinder, is transverse to the boundary. -/
theorem isTransverseToBoundary_band {N : Set (EuclideanSpace ℝ (Fin 3))}
    (hsub : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ pierced → |p 2| < 1 → p ∈ N) (ε : ℝ) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N
      fun _ : Fin 1 => slabBand fun x => ε * plateau x := by
  refine isTransverseToBoundary_slabBand (fun x h3 h4 h2 => hsub x ⟨h4.le, ?_⟩ h2)
    (contDiff_const.mul contDiff_plateau)
  have := abs_mul_abs_self (x 0)
  nlinarith [mul_self_nonneg (x 1)]

/-- **A slide over the pillar.**  In `ℝ³` let the region be the slab with the open cylinder about
the third coordinate axis removed, and let the handle be the pillar, attached along the circle of
radius `1/2` in the plane `z = 0`.  The band from one framed point to the other that passes the
pillar on the side `y < 0` slides over the handle to the band that passes it on the side `y > 0`. -/
theorem isArcSlide_band :
    IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} points
      (SlabBand.band fun x => -1 * plateau x) (SlabBand.band fun x => 1 * plateau x) := by
  obtain ⟨hatt, -, -, η, hη, n, m, b, a, hb, ha, hp, hL0, hL1, ⟨U, hU, hξU, hout⟩, h⟩ :=
    directed_isArcSlide_band
  have hL : ∀ {ε : ℝ}, |ε| = 1 → IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced points
      (SlabBand.band fun x => ε * plateau x) := fun hε =>
    ⟨0, 1, _, _, (isRelLinkParam_band pierced_subset_slab (fun _ hp _ => hp) hε).isRelBandSystem
      (isTransverseToBoundary_band (fun _ hp _ => hp) _), (bandSet_union_arcSet_slabBand _).symm⟩
  have hsub : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ pierced → |p 2| < 1 →
      p ∈ pierced ∪ standardBall ∩ standardCylinder := fun p hp _ => Or.inl hp
  have h0 : IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (pierced ∪ standardBall ∩ standardCylinder) points (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => slabBand fun x => -1 * plateau x) :=
    isRelLinkParam_band (union_subset pierced_subset_slab fun p hp =>
      ((mem_standardBall_iff p).1 hp.1).1.trans (by norm_num)) hsub (by norm_num)
  refine ⟨hatt, hL (by norm_num), hL abs_one, η, hη, n, m, b, a, hb, ha, fun u hu =>
    (hp u hu).isRelBandSystem ((isTransverseToBoundary_band hsub _).of_inter_subset h0 (hp u hu)
      isClosed_closure.isOpen_compl rfl hξU fun x hx => ?_), hL0, hL1, ⟨U, hU, hξU, hout⟩, h⟩
  rw [bandSet_union_arcSet_slabBand]
  exact ((hout u hu).subset ⟨hx.1, fun hU => hx.2 (subset_closure hU)⟩).1

section Augmentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
  (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ)

/-- When `A + A⁻¹ = 1` there is a linear functional on the relative skein module that takes the
value `1` on the class of every relative framed link: both skein relations have coefficient
sum zero. -/
theorem exists_augmentation (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ ε : RelSkeinModule o N ξ R A →ₗ[R] R,
      ∀ L, IsRelLink I N ξ L → ε (RelSkeinModule.mk o N ξ R A L) = 1 := by
  have hAA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hw : ∀ r ∈ relSkeinRelators o N ξ R A,
      Finsupp.linearCombination R (fun _ : RelLinkClass I N ξ => (1 : R)) r = 0 := by
    rintro r (⟨Lp, L0, Li, -, rfl⟩ | ⟨L, L', -, rfl⟩)
    · exact RelatorFunctional.linearCombination_one_triple _ _ _ hA
    · simp only [map_add, map_smul, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
      linear_combination (exp := 1) ((A : R) + ((A⁻¹ : Rˣ) : R) + 1) * hA - 2 * hAA
  refine ⟨RelatorFunctional.lift _ _ hw, fun L hL => ?_⟩
  have hmk : RelSkeinModule.mk o N ξ R A L =
      Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, hL⟩) 1) := dif_pos hL
  rw [hmk]
  exact (RelatorFunctional.lift_mk_single hw _ 1).trans (mul_one 1)

end Augmentation

end Skein.PillarSlide
