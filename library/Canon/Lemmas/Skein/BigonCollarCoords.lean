/-
The collar of a germ of the bigon in coordinates.
-/
import Canon.Lemmas.Skein.BigonCollarBasic
import Canon.Lemmas.Skein.BigonCollarProfile

/-!
# The collar of a germ of the bigon in coordinates

In the coordinates of the thickened strip the collar `Skein.Bigon.collarArc δ θ a` of an arc is
the squeeze of the map `Skein.Bigon.collarPre δ θ a`: the arc with the parameter changed by
`collarParam δ θ`, its ends slid out orthogonally to the walls.  The collar of a smooth family
of arcs, along smooth paths of widths, collar times and times, is a smooth family.

## Main definitions

* `Skein.Bigon.collarSlide a`: the profile of the slide of the two ends of the arc `a`.
* `Skein.Bigon.collarPre δ θ a`: the collar of the arc `a` before the squeeze, in coordinates.
* `Skein.Bigon.squeezeMap ϑ`: the squeeze of the widened strip, in coordinates.

## Main results

* `Skein.Bigon.coords_collarArc`, `Skein.Bigon.coords_collarClosed`: the coordinates of the
  collar.
* `Skein.Bigon.contMDiffOn_collarArc_family`, `Skein.Bigon.contMDiff_collarClosed_family`: the
  collar of a smooth family is a smooth family.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The profile of the slide of the two ends of the arc `a`: the shift of the end `t = 0`,
inwards from its wall, plus the shift of the end `t = 1`, inwards from its wall. -/
def collarSlide (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (t : ℝ) : ℝ :=
  collarShift t * (1 - 2 * ((a (0, 0)).1.1 : ℝ)) +
    collarShift (1 - t) * (1 - 2 * ((a (1, 0)).1.1 : ℝ))

/-- The collar of the arc `a` before the squeeze, in coordinates: the arc with its parameter
changed and its ends slid out of the strip. -/
def collarPre (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  coords (a (collarParam δ θ p.1, p.2)) -
    (Real.smoothTransition (2 * θ - 1) * collarSlide a p.1) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))

/-- The squeeze of the widened strip in coordinates. -/
def squeezeMap (ϑ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (squeeze ϑ p.1, p.2)

/-- The squeeze is injective. -/
theorem squeezeMap_injective {ϑ : ℝ} (hϑ : 0 ≤ ϑ) : Function.Injective (squeezeMap ϑ) := by
  intro p q h
  have h1 : (squeezeMap ϑ p).1 = (squeezeMap ϑ q).1 := congrArg Prod.fst h
  have h2 : (squeezeMap ϑ p).2 = (squeezeMap ϑ q).2 := congrArg Prod.snd h
  exact Prod.ext (squeeze_injective hϑ h1) h2

/-- The linear part of the squeeze in coordinates. -/
def squeezeLin (ϑ : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  ((1 + 2 * ϑ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The squeeze is its linear part plus a constant. -/
theorem squeezeMap_eq (ϑ : ℝ) (p : ℝ × ℝ × ℝ) :
    squeezeMap ϑ p = squeezeLin ϑ p + (ϑ / (1 + 2 * ϑ), 0, 0) := by
  refine Prod.ext ?_ ?_
  · simp only [squeezeMap, squeeze, squeezeLin, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', Prod.fst_add, smul_eq_mul]
    ring
  · simp [squeezeMap, squeezeLin]

/-- The linear part of the squeeze is injective. -/
theorem squeezeLin_injective {ϑ : ℝ} (hϑ : 0 ≤ ϑ) : Function.Injective (squeezeLin ϑ) := by
  intro p q h
  refine squeezeMap_injective hϑ ?_
  rw [squeezeMap_eq, squeezeMap_eq, h]

/-- The squeeze has its linear part as derivative. -/
theorem hasFDerivAt_squeezeMap (ϑ : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (squeezeMap ϑ) (squeezeLin ϑ) p := by
  have h : squeezeMap ϑ = fun p => squeezeLin ϑ p + (ϑ / (1 + 2 * ϑ), 0, 0) :=
    funext (squeezeMap_eq ϑ)
  rw [h]
  exact (squeezeLin ϑ).hasFDerivAt.add_const _

/-- The slide of the ends is at most `1` in absolute value. -/
theorem abs_collarSlide_le (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : |collarSlide a t| ≤ 1 := by
  have h0 := (a (0, 0)).1.1.2
  have h1 := (a (1, 0)).1.1.2
  have hs := collarShift_mem ht.1
  have hs' := collarShift_mem (t := 1 - t) (by linarith [ht.2])
  have hd0 : |1 - 2 * ((a (0, 0)).1.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [h0.2], by linarith [h0.1]⟩
  have hd1 : |1 - 2 * ((a (1, 0)).1.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
  rcases mul_eq_zero.1 (collarShift_mul_collarShift_one_sub t) with h | h
  · rw [collarSlide, h, zero_mul, zero_add, abs_mul, abs_of_nonneg hs'.1]
    exact mul_le_one₀ hs'.2 (abs_nonneg _) hd1
  · rw [collarSlide, h, zero_mul, add_zero, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_one₀ hs.2 (abs_nonneg _) hd0

/-- The first coordinate of the collar before the squeeze lies in the widened interval. -/
theorem collarPre_fst_mem (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (collarPre δ θ a (t, s)).1 ∈
      Icc (-Real.smoothTransition (2 * θ - 1)) (1 + Real.smoothTransition (2 * θ - 1)) := by
  have hx := (a (collarParam δ θ t, s)).1.1.2
  have hϑ := Real.smoothTransition.nonneg (2 * θ - 1)
  have hsl := abs_le.1 (abs_collarSlide_le a ht)
  have h1 : (collarPre δ θ a (t, s)).1 = ((a (collarParam δ θ t, s)).1.1 : ℝ) -
      Real.smoothTransition (2 * θ - 1) * collarSlide a t := by
    simp [collarPre, coords]
  rw [h1]
  constructor
  · nlinarith [hx.1, hsl.2]
  · nlinarith [hx.2, hsl.1]

/-- **The coordinates of the collar of an arc**: the squeeze of the arc with its parameter
changed and its ends slid out. -/
theorem coords_collarArc (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    coords (collarArc δ θ a (t, s)) =
      squeezeMap (Real.smoothTransition (2 * θ - 1)) (collarPre δ θ a (t, s)) := by
  have hmem := squeeze_mem (Real.smoothTransition.nonneg (2 * θ - 1))
    (collarPre_fst_mem δ θ a ht s)
  have h1 : (collarPre δ θ a (t, s)).1 = ((a (collarParam δ θ t, s)).1.1 : ℝ) -
      Real.smoothTransition (2 * θ - 1) * (collarShift t * (1 - 2 * ((a (0, 0)).1.1 : ℝ)) +
        collarShift (1 - t) * (1 - 2 * ((a (1, 0)).1.1 : ℝ))) := by
    simp [collarPre, coords, collarSlide]
  have h2 : (collarPre δ θ a (t, s)).2 =
      ((a (collarParam δ θ t, s)).1.2, (a (collarParam δ θ t, s)).2) := by
    simp [collarPre, coords]
  rw [h1] at hmem
  simp only [coords, collarArc, squeezeMap, h2]
  rw [projIcc_of_mem zero_le_one hmem, h1]

/-- **The coordinates of the collar of a closed component**: the squeeze of the component. -/
theorem coords_collarClosed (θ : ℝ) (c : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (p : ℝ × ℝ) :
    coords (collarClosed θ c p) =
      squeezeMap (Real.smoothTransition (2 * θ - 1)) (coords (c p)) := by
  have hϑ := Real.smoothTransition.nonneg (2 * θ - 1)
  have hx := (c p).1.1.2
  have hmem := squeeze_mem hϑ (x := ((c p).1.1 : ℝ)) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [coords, collarClosed, squeezeMap]
  rw [projIcc_of_mem zero_le_one hmem]

/-! ### Smoothness -/

/-- The squeeze is smooth in the widening and the point together, for widenings given by a
smooth function with nonnegative values. -/
theorem contDiffOn_squeeze {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}
    {w x : P → ℝ} (hw : ContDiffOn ℝ ∞ w D) (hx : ContDiffOn ℝ ∞ x D) (h0 : ∀ q, 0 ≤ w q) :
    ContDiffOn ℝ ∞ (fun q => squeeze (w q) (x q)) D :=
  (hx.add hw).div (contDiffOn_const.add (contDiffOn_const.mul hw))
    fun q _ => by linarith [h0 q]

/-- **The collar of a smooth family of arcs is a smooth family**, along smooth paths of widths
in `[0, 1]`, of collar times and of times. -/
theorem contMDiffOn_collarArc_family {A : ℝ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    {δ ϑ υ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) (hϑ : ContDiff ℝ ∞ ϑ) (hυ : ContDiff ℝ ∞ υ)
    (hδ01 : ∀ v, δ v ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => collarArc (δ q.1) (ϑ q.1) (A (υ q.1)) q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  have hF := contDiffOn_coords_comp hA
  -- the point of the arc at the changed parameter
  have hκ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => collarParam (δ q.1) (ϑ q.1) q.2.1 :=
    contDiff_collarParam.comp ((hδ.comp contDiff_fst).prodMk
      ((hϑ.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)))
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      ((υ q.1, collarParam (δ q.1) (ϑ q.1) q.2.1, q.2.2) : ℝ × ℝ × ℝ) :=
    (hυ.comp contDiff_fst).prodMk (hκ.prodMk (contDiff_snd.comp contDiff_snd))
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      coords (A (υ q.1) (collarParam (δ q.1) (ϑ q.1) q.2.1, q.2.2)))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    hF.comp hin.contDiffOn fun q hq =>
      ⟨mem_univ _, collarParam_mem (hδ01 q.1) (ϑ q.1) hq.2.1, mem_univ _⟩
  -- the walls of the two ends
  have hend : ∀ e ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (coords (A (υ q.1) (e, 0))).1 := by
    intro e he
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((υ q.1, e, (0 : ℝ)) : ℝ × ℝ × ℝ) :=
      (hυ.comp contDiff_fst).prodMk contDiff_const
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => coords (A (υ q.1) (e, 0))) univ :=
      hF.comp h1.contDiffOn fun q _ => ⟨mem_univ _, he, mem_univ _⟩
    exact contDiff_fst.comp (contDiffOn_univ.1 h2)
  have he0 := hend 0 (left_mem_Icc.2 zero_le_one)
  have he1 := hend 1 (right_mem_Icc.2 zero_le_one)
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition (2 * ϑ q.1 - 1) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (hϑ.comp contDiff_fst)).sub contDiff_const)
  have hsh : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      collarShift q.2.1 * (1 - 2 * (coords (A (υ q.1) (0, 0))).1) +
        collarShift (1 - q.2.1) * (1 - 2 * (coords (A (υ q.1) (1, 0))).1) :=
    ((contDiff_collarShift.comp (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_const.sub (contDiff_const.mul he0))).add
      ((contDiff_collarShift.comp (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).mul
        (contDiff_const.sub (contDiff_const.mul he1)))
  have hx : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      squeeze (Real.smoothTransition (2 * ϑ q.1 - 1))
        ((coords (A (υ q.1) (collarParam (δ q.1) (ϑ q.1) q.2.1, q.2.2))).1 -
          Real.smoothTransition (2 * ϑ q.1 - 1) *
            (collarShift q.2.1 * (1 - 2 * (coords (A (υ q.1) (0, 0))).1) +
              collarShift (1 - q.2.1) * (1 - 2 * (coords (A (υ q.1) (1, 0))).1))))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    contDiffOn_squeeze hw.contDiffOn
      ((contDiff_fst.comp_contDiffOn hG).sub (hw.mul hsh).contDiffOn)
      fun q => Real.smoothTransition.nonneg _
  have hy : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      (coords (A (υ q.1) (collarParam (δ q.1) (ϑ q.1) q.2.1, q.2.2))).2.1)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hG
  have hh : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      (coords (A (υ q.1) (collarParam (δ q.1) (ϑ q.1) q.2.1, q.2.2))).2.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hG
  refine (contMDiffOn_stripPt hx hy hh fun q hq => ?_).congr fun q hq => rfl
  have h3 := collarPre_fst_mem (δ q.1) (ϑ q.1) (A (υ q.1)) hq.2.1 q.2.2
  have h4 := squeeze_mem (Real.smoothTransition.nonneg (2 * ϑ q.1 - 1)) h3
  have h5 : (collarPre (δ q.1) (ϑ q.1) (A (υ q.1)) (q.2.1, q.2.2)).1 =
      (coords (A (υ q.1) (collarParam (δ q.1) (ϑ q.1) q.2.1, q.2.2))).1 -
        Real.smoothTransition (2 * ϑ q.1 - 1) *
          (collarShift q.2.1 * (1 - 2 * (coords (A (υ q.1) (0, 0))).1) +
            collarShift (1 - q.2.1) * (1 - 2 * (coords (A (υ q.1) (1, 0))).1)) := by
    simp [collarPre, coords, collarSlide]
  rw [h5] at h4
  exact h4

/-- The collar of a smooth arc is smooth. -/
theorem contMDiffOn_collarArc {a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ a
      (Icc (0 : ℝ) 1 ×ˢ univ)) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (collarArc δ θ a)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => (fun _ : ℝ => a) q.1 q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    ha.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => collarArc δ θ a q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    contMDiffOn_collarArc_family (A := fun _ : ℝ => a) hA (δ := fun _ => δ) (ϑ := fun _ => θ)
      (υ := fun _ => 0) contDiff_const contDiff_const contDiff_const fun _ => hδ
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((0 : ℝ), p) : ℝ × ℝ × ℝ) :=
    contDiff_const.prodMk contDiff_id
  have h3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      ((fun q : ℝ × ℝ × ℝ => collarArc δ θ a q.2) ∘ fun p : ℝ × ℝ => (((0 : ℝ), p) : ℝ × ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    h1.comp h2.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩
  exact h3.congr fun p _ => rfl

/-- **The collar of a smooth family of closed components is a smooth family**, along smooth
paths of collar times and of times. -/
theorem contMDiff_collarClosed_family {C : ℝ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hC : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => C q.1 q.2)
    {ϑ υ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hυ : ContDiff ℝ ∞ υ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => collarClosed (ϑ q.1) (C (υ q.1)) q.2 := by
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => coords (C q.1 q.2) :=
    contDiffOn_univ.1 (contDiffOn_coords_comp hC.contMDiffOn)
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((υ q.1, q.2) : ℝ × ℝ × ℝ) :=
    (hυ.comp contDiff_fst).prodMk contDiff_snd
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => coords (C (υ q.1) q.2) := hF.comp hin
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition (2 * ϑ q.1 - 1) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (hϑ.comp contDiff_fst)).sub contDiff_const)
  have hx : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      squeeze (Real.smoothTransition (2 * ϑ q.1 - 1)) (coords (C (υ q.1) q.2)).1) univ :=
    contDiffOn_squeeze hw.contDiffOn (contDiff_fst.comp hG).contDiffOn
      fun q => Real.smoothTransition.nonneg _
  have hy : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (coords (C (υ q.1) q.2)).2.1) univ :=
    ((contDiff_fst.comp contDiff_snd).comp hG).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (coords (C (υ q.1) q.2)).2.2) univ :=
    ((contDiff_snd.comp contDiff_snd).comp hG).contDiffOn
  refine contMDiffOn_univ.1 ((contMDiffOn_stripPt hx hy hh fun q _ => ?_).congr fun q _ => rfl)
  have hc := coords_fst_mem (C (υ q.1) q.2)
  have hϑ0 := Real.smoothTransition.nonneg (2 * ϑ q.1 - 1)
  exact squeeze_mem hϑ0 ⟨by linarith [hc.1], by linarith [hc.2]⟩

end Bigon

end Skein
