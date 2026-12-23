/-
Coordinates in which a wide neighbourhood of a solid cylinder is a twice as thick cylinder.
-/
import Canon.Lemmas.Skein.Relative.CocorePush.Radial
import Canon.Lemmas.Skein.SlabBand
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Squashing a neighbourhood of the solid cylinder

For `0 ≤ τ < 1` the radial map `Skein.HandleSquash.squash τ` of the plane fixes the closed unit
disc pointwise and carries the open disc of radius `2 / (1 - τ)` onto the open disc of radius `2`.
It is a diffeomorphism, with inverse `Skein.HandleSquash.stretch τ`.  Applied to the first two
coordinates of `ℝ³` it turns a wide coordinate neighbourhood of the solid cylinder
`D² × [-1, 1]` into a subset of the cylinder twice as thick, without moving the solid cylinder.

## Main definitions and results

* `Skein.HandleSquash.squash`, `Skein.HandleSquash.stretch`, `norm_squash_lt_two_iff`: the map
  of the plane.
* `Skein.HandleSquash.squashCoord`: the map of the plane times the line into `ℝ³`, with
  `injective_mfderiv_squashCoord` and `image_squashCoord`.
* `Skein.HandleSquash.exists_pillar_collar`: the neighbourhood of the pillar of
  `Skein.SlabBand.pillarMap` of radius `15/4` and half height `6`, read in such coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.HandleSquash

open CocorePush DiscHandle

variable {τ : ℝ}

/-- The radial squashing map of the plane. -/
def squash (τ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • grow τ ((2 * (1 - τ)) • v)

/-- The radial stretching map of the plane, inverse to the squashing map. -/
def stretch (τ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 * (1 - τ))⁻¹ • shrink τ ((2 : ℝ) • v)

/-- Stretching undoes squashing. -/
theorem stretch_squash (hτ : τ ∈ Ico (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 2)) :
    stretch τ (squash τ v) = v := by
  rw [stretch, squash, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
    shrink_grow hτ, smul_smul, inv_mul_cancel₀ (by linarith [hτ.2]), one_smul]

/-- Squashing undoes stretching. -/
theorem squash_stretch (hτ : τ ∈ Ico (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 2)) :
    squash τ (stretch τ v) = v := by
  rw [stretch, squash, smul_smul, mul_inv_cancel₀ (by linarith [hτ.2]), one_smul,
    grow_shrink hτ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

/-- The squashing map fixes the closed unit disc. -/
theorem squash_of_norm_le (hτ : τ ∈ Ico (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ ≤ 1) : squash τ v = v := by
  have h : shrink τ ((2 : ℝ) • v) = (2 * (1 - τ)) • v := by
    rw [shrink, shrinkFactor_of_le τ, smul_smul, mul_comm]
    rw [norm_smul, Real.norm_two]
    nlinarith [norm_nonneg v]
  rw [squash, ← h, grow_shrink hτ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

/-- The squashing map carries exactly the open disc of radius `2 / (1 - τ)` into that of
radius `2`. -/
theorem norm_squash_lt_two_iff (hτ : τ ∈ Ico (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖squash τ v‖ < 2 ↔ (1 - τ) * ‖v‖ < 2 := by
  have h1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have hg : ∀ x : EuclideanSpace ℝ (Fin 2), 4 ≤ ‖x‖ → grow τ x = x := fun x hx =>
    grow_of_le_norm hτ (by linarith)
  have hs : ‖squash τ v‖ = ‖grow τ ((2 * (1 - τ)) • v)‖ / 2 := by
    rw [squash, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hx : ‖(2 * (1 - τ)) • v‖ = 2 * ((1 - τ) * ‖v‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    ring
  constructor
  · intro h
    by_contra hv
    rw [not_lt] at hv
    rw [hs, hg _ (by linarith), hx] at h
    linarith
  · intro hv
    by_contra h
    rw [not_lt, hs] at h
    have hfix := shrink_grow hτ ((2 * (1 - τ)) • v)
    rw [shrink_of_le_norm τ (by linarith)] at hfix
    rw [hfix, hx] at h
    linarith

/-- The squashing map is smooth. -/
theorem contDiff_squash (hτ : τ ∈ Ico (0 : ℝ) 1) : ContDiff ℝ ∞ (squash τ) := by
  have h := (contDiff_grow_comp (P := EuclideanSpace ℝ (Fin 2)) (V := ℝ)
    (contDiff_const (c := τ)) hτ.2 fun _ => ⟨hτ.1, le_rfl⟩).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk
      ((contDiff_id (E := EuclideanSpace ℝ (Fin 2))).const_smul (2 * (1 - τ))))
  exact h.const_smul (1 / 2 : ℝ)

/-- The stretching map is smooth. -/
theorem contDiff_stretch (τ : ℝ) : ContDiff ℝ ∞ (stretch τ) := by
  have h := (contDiff_shrink_comp (P := EuclideanSpace ℝ (Fin 2)) (V := ℝ)
    (contDiff_const (c := τ))).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk
      ((contDiff_id (E := EuclideanSpace ℝ (Fin 2))).const_smul (2 : ℝ)))
  exact h.const_smul ((2 * (1 - τ))⁻¹ : ℝ)

/-- The coordinates of a point of the plane times the line in `ℝ³`, the plane squashed. -/
def squashCoord (τ : ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[squash τ q.1 0, squash τ q.1 1, q.2]

/-- The plane part of the squashed coordinates. -/
theorem planeProj_squashCoord (τ : ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    planeProj (squashCoord τ q) = squash τ q.1 :=
  planeProj_mk _ _

/-- The height part of the squashed coordinates. -/
theorem squashCoord_apply_two (τ : ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    squashCoord τ q 2 = q.2 :=
  rfl

/-- A point of `ℝ³` is given by its plane part and its height. -/
theorem ext_planeProj {p p' : EuclideanSpace ℝ (Fin 3)} (h : planeProj p = planeProj p')
    (h2 : p 2 = p' 2) : p = p' := by
  ext i
  fin_cases i
  · exact congrFun (congrArg WithLp.ofLp h) 0
  · exact congrFun (congrArg WithLp.ofLp h) 1
  · exact h2

/-- A left inverse of the squashed coordinates. -/
theorem stretch_squashCoord (hτ : τ ∈ Ico (0 : ℝ) 1) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (stretch τ (planeProj (squashCoord τ q)), squashCoord τ q 2) = q := by
  rw [planeProj_squashCoord, squashCoord_apply_two, stretch_squash hτ]

/-- The squashed coordinates fix the points over the closed unit disc. -/
theorem squashCoord_of_norm_le (hτ : τ ∈ Ico (0 : ℝ) 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖planeProj p‖ ≤ 1) : squashCoord τ (planeProj p, p 2) = p :=
  ext_planeProj (by rw [planeProj_squashCoord, squash_of_norm_le hτ hp]) rfl

/-- The squashed coordinates are smooth. -/
theorem contDiff_squashCoord (hτ : τ ∈ Ico (0 : ℝ) 1) : ContDiff ℝ ∞ (squashCoord τ) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      ((contDiff_squash hτ).comp contDiff_fst))
  · exact ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      ((contDiff_squash hτ).comp contDiff_fst))
  · exact contDiff_snd

/-- The differentials of the squashed coordinates are injective. -/
theorem injective_mfderiv_squashCoord (hτ : τ ∈ Ico (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (squashCoord τ) q) := by
  have hg : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (stretch τ (planeProj p), p 2) :=
    ((contDiff_stretch τ).comp planeProj.contDiff).prodMk
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [← mfderivWithin_univ]
  exact injective_mfderivWithin_of_leftInverse
    ((contDiff_squashCoord hτ).contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (hg.contMDiff.mdifferentiableAt (by simp)) (stretch_squashCoord hτ)
    (uniqueMDiffWithinAt_univ _)

/-- In squashed coordinates the disc of radius `2 / (1 - τ)` times a set `Z` of heights is the
disc of radius `2` times `Z`. -/
theorem image_squashCoord (hτ : τ ∈ Ico (0 : ℝ) 1) (Z : Set ℝ) :
    squashCoord τ '' {q | (1 - τ) * ‖q.1‖ < 2 ∧ q.2 ∈ Z} =
      {p | ‖planeProj p‖ < 2 ∧ p 2 ∈ Z} := by
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨by rw [planeProj_squashCoord]; exact (norm_squash_lt_two_iff hτ _).2 h1,
      by rwa [squashCoord_apply_two]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(stretch τ (planeProj p), p 2), ⟨(norm_squash_lt_two_iff hτ _).1 ?_, h2⟩,
      ext_planeProj ?_ rfl⟩
    · rwa [squash_stretch hτ]
    · rw [planeProj_squashCoord, squash_stretch hτ]

/-- The disc of radius `2` times an order-connected set of heights is convex. -/
theorem convex_wideCylinder {Z : Set ℝ} (hZ : Convex ℝ Z) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | ‖planeProj p‖ < 2 ∧ p 2 ∈ Z} := by
  have h1 : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | ‖planeProj p‖ < 2} := by
    have := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 2).linear_preimage
      planeProj.toLinearMap
    simpa [preimage] using this
  exact h1.inter (hZ.linear_preimage
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap)

/-- The plane part of a point has norm less than `r` when the sum of the squares of its two
coordinates is less than `r²`. -/
theorem norm_planeProj_lt_iff {r : ℝ} (hr : 0 < r) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖planeProj p‖ < r ↔ p 0 * p 0 + p 1 * p 1 < r * r := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hr, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, planeProj_apply_zero, planeProj_apply_one, sq, abs_mul_abs_self]

/-- The points of `ℝ³` at the distance less than `15/4` from the third axis and of height less
than `6` in absolute value form a neighbourhood of the pillar with compact closure, away from
the framed points of the slab, which in squashed coordinates extending the inverse of
`Skein.SlabBand.pillarMap` is a convex subset of the twice as thick cylinder. -/
theorem exists_pillar_collar :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), (IsOpen U ∧
      SlabBand.pillarMap '' {p | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1} ⊆ U ∧
      IsCompact (closure U) ∧
      ∃ (V : Set (EuclideanSpace ℝ (Fin 3)))
        (κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsOpen V ∧ closure U ⊆ V ∧ InjOn κ V ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ V ∧
        (∀ x ∈ V, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) κ x)) ∧
        EqOn (κ ∘ SlabBand.pillarMap) id {p | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1} ∧
        Convex ℝ (κ '' U) ∧
        κ '' U ⊆ {p | p 0 * p 0 + p 1 * p 1 < 4 ∧ |p 2| < 2}) ∧
      (∀ i t, SlabBand.points i t ∉ closure U) ∧
      ∀ q : EuclideanSpace ℝ (Fin 3),
        |q 0| ≤ 5 / 2 → |q 1| ≤ 5 / 2 → |q 2| ≤ 5 / 2 → q ∈ U := by
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | q 0 * q 0 + q 1 * q 1 < 225 / 16 ∧ |q 2| < 6}
  set σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun q => (planeProj (SlabBand.pillarInv q), SlabBand.pillarInv q 2)
  have hτ : (11 / 15 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hσ : ContDiff ℝ ∞ σ :=
    (planeProj.contDiff.comp SlabBand.contDiff_pillarInv).prodMk
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        SlabBand.contDiff_pillarInv)
  have hk : ∀ k : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q k :=
    SlabBand.continuous_apply
  have hcl : closure U ⊆ {q | (|q 0| ≤ 15 / 4 ∧ |q 1| ≤ 15 / 4) ∧ |q 2| ≤ 6} := by
    refine closure_minimal (fun q hq => ⟨⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩, hq.2.le⟩)
      (((isClosed_le (hk 0).abs continuous_const).inter
        (isClosed_le (hk 1).abs continuous_const)).inter
        (isClosed_le (hk 2).abs continuous_const)) <;>
      nlinarith [hq.1, mul_self_nonneg (q 0), mul_self_nonneg (q 1)]
  have himg : (squashCoord (11 / 15) ∘ σ) '' U =
      {p | ‖planeProj p‖ < 2 ∧ p 2 ∈ Ioo (-2 : ℝ) 2} := by
    rw [image_comp, ← image_squashCoord hτ]
    congr 1
    ext x
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · have h : ‖planeProj (SlabBand.pillarInv q)‖ < 15 / 2 := by
          rw [norm_planeProj_lt_iff (by norm_num)]
          simp
          linarith
        simp only [σ]
        linarith
      all_goals simp [σ]; linarith [abs_lt.1 hq2]
    · rintro ⟨h1, h2, h3⟩
      refine ⟨SlabBand.pillarMap !₂[x.1 0, x.1 1, x.2], ⟨?_, ?_⟩, ?_⟩
      · have h : ‖x.1‖ < 15 / 2 := by linarith
        rw [← planeProj_mk x.1 x.2, norm_planeProj_lt_iff (by norm_num)] at h
        simp at h ⊢
        linarith
      · rw [SlabBand.pillarMap_apply_two]
        exact abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩
      · simp only [σ, SlabBand.pillarInv_pillarMap, planeProj_mk]
        exact Prod.ext rfl rfl
  refine ⟨U, ⟨?_, ?_, ?_, univ, squashCoord (11 / 15) ∘ σ, isOpen_univ, subset_univ _, ?_,
    ((contDiff_squashCoord hτ).comp hσ).contMDiff.contMDiffOn, fun x _ => ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · exact (isOpen_lt (((hk 0).mul (hk 0)).add ((hk 1).mul (hk 1))) continuous_const).inter
      (isOpen_lt (hk 2).abs continuous_const)
  · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [SlabBand.pillarMap_apply_zero, SlabBand.pillarMap_apply_one]
      linarith
    · rw [SlabBand.pillarMap_apply_two, abs_mul, abs_of_pos (zero_lt_three' ℝ)]
      linarith
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 20).of_isClosed_subset
      isClosed_closure fun q hq => ?_
    obtain ⟨⟨h0, h1⟩, h2⟩ := hcl hq
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2)]
  · refine fun x _ y _ h => LeftInverse.injective SlabBand.pillarMap_pillarInv ?_
    have h' := LeftInverse.injective (g := fun p => (stretch (11 / 15) (planeProj p), p 2))
      (stretch_squashCoord hτ) h
    exact ext_planeProj (Prod.ext_iff.1 h').1 (Prod.ext_iff.1 h').2
  · rw [← mfderivWithin_univ]
    refine injective_mfderivWithin_of_leftInverse
      (g := fun p => SlabBand.pillarMap (!₂[stretch (11 / 15) (planeProj p) 0,
        stretch (11 / 15) (planeProj p) 1, p 2]))
      ((((contDiff_squashCoord hτ).comp hσ).contMDiff.mdifferentiableAt
        (by simp)).mdifferentiableWithinAt) ?_ ?_ (uniqueMDiffWithinAt_univ _)
    · refine (SlabBand.contDiff_pillarMap.comp (contDiff_piLp' 2 fun i => ?_)).contMDiff.mdifferentiableAt
        (by simp)
      have h2 := (contDiff_stretch (11 / 15)).comp
        (planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)).contDiff
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp h2
      · exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp h2
      · exact (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    · intro y
      simp only [comp_apply, planeProj_squashCoord, stretch_squash hτ, squashCoord_apply_two]
      conv_rhs => rw [← SlabBand.pillarMap_pillarInv y]
      refine congrArg SlabBand.pillarMap ?_
      exact ext_planeProj (planeProj_mk _ _) rfl
  · intro p hp
    simp only [comp_apply, σ, SlabBand.pillarInv_pillarMap, id]
    exact squashCoord_of_norm_le hτ ((norm_planeProj_le_one_iff p).2 hp.1)
  · rw [himg]
    exact convex_wideCylinder (convex_Ioo _ _)
  · rw [himg]
    intro p hp
    exact ⟨by simpa using (norm_planeProj_lt_iff two_pos p).1 hp.1 |>.trans_eq (by norm_num),
      abs_lt.2 hp.2⟩
  · intro i t hmem
    have h := (hcl hmem).1.1
    rw [SlabBand.abs_points_apply_zero] at h
    norm_num at h
  · intro q h0 h1 h2
    refine ⟨?_, h2.trans_lt (by norm_num)⟩
    nlinarith [abs_mul_abs_self (q 0), abs_mul_abs_self (q 1), abs_nonneg (q 0), abs_nonneg (q 1)]

end Skein.HandleSquash
