/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.Skein.BigonCollarBasic
import Canon.Lemmas.Skein.BigonSqueeze
import Canon.Lemmas.Analysis.SmoothWave

/-!
# The wall chart of the open strip

The interior of the thickened strip `[0, 1] × ℝ × ℝ` is one chart: for a diffeomorphism `G` of
the line onto the open segment `(0, 1)`, the point `(u, y, h)` of `ℝ³` goes to the point of
height `h` over `(G u, y)`.  This is a wall chart in the sense of `Skein.KRel.IsWallChart`, over
the whole open strip, for the line `x = G 0`: the setting in which germs of tangles of the strip
are changed inside the strip (`Skein.KRel.exists_implant_germ_family_of_subset`).

For `0 < ε < 1/2` the diffeomorphism `Skein.Bigon.stripMid ε` is the identity on
`[ε, 1 - ε]`, so that over these levels the chart is `Skein.Bigon.stripPt`: a germ which stays at
the distance `ε` from the two walls is written in the chart by its three coordinates.

## Main definitions

* `Skein.Bigon.stripChart G`: the chart `(u, y, h) ↦ ((G u, y), h)` of the thickened open strip.
* `Skein.Bigon.stripEnd ε`: an increasing diffeomorphism of the line onto `(0, ∞)` which is the
  identity on `[ε, ∞)`.
* `Skein.Bigon.stripMid ε`: an increasing diffeomorphism of the line onto `(0, 1)` which is the
  identity on `[ε, 1 - ε]`.

## Main results

* `Skein.Bigon.exists_isWallChart_stripChart`: the chart `stripChart G` is a wall chart of the
  strip, with a chart of the base defined on the whole open strip, of which the coordinates are
  `(G⁻¹ x, y)`.
* `Skein.Bigon.exists_isWallChart_stripMid`: the wall chart `stripChart (stripMid ε)` of the open
  strip, which is `stripPt` over the levels `[ε, 1 - ε]`
  (`Skein.Bigon.stripChart_stripMid_of_mem`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.Bigon

open KRel

/-! ### The chart of a diffeomorphism of the line onto the open segment -/

/-- The chart of the thickened open strip with the first coordinate `G`: the point `(u, y, h)`
of `ℝ³` goes to the point of height `h` over `(G u, y)`. -/
def stripChart (G : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  stripPt (G (q 0)) (q 1) (q 2)

variable {G : ℝ → ℝ}

/-- The first coordinate of a point of the chart of the thickened open strip. -/
theorem stripChart_fst_coe (h01 : ∀ t, G t ∈ Ioo (0 : ℝ) 1) (q : EuclideanSpace ℝ (Fin 3)) :
    ((stripChart G q).1.1 : ℝ) = G (q 0) := by
  rw [stripChart, stripPt, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (h01 (q 0)))]

/-- The second coordinate of a point of the chart of the thickened open strip. -/
@[simp]
theorem stripChart_fst_snd (G : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    (stripChart G q).1.2 = q 1 :=
  rfl

/-- The height of a point of the chart of the thickened open strip. -/
@[simp]
theorem stripChart_snd (G : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : (stripChart G q).2 = q 2 :=
  rfl

/-- The chart of the thickened open strip is injective. -/
theorem injective_stripChart (h01 : ∀ t, G t ∈ Ioo (0 : ℝ) 1) (hinj : Injective G) :
    Injective (stripChart G) := by
  intro p q h
  have h0 : G (p 0) = G (q 0) := by
    rw [← stripChart_fst_coe h01, ← stripChart_fst_coe h01, h]
  have h1 : p 1 = q 1 := congrArg (fun z => z.1.2) h
  have h2 : p 2 = q 2 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact hinj h0
  · exact h1
  · exact h2

/-- The inverse of an increasing bijection of the line onto the open segment is continuous on
the open segment. -/
theorem continuousOn_invFun_of_strictMono (hmono : StrictMono G)
    (h01 : ∀ t, G t ∈ Ioo (0 : ℝ) 1) (hsurj : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t, G t = x) :
    ContinuousOn (invFun G) (Ioo 0 1) := by
  have hr : ∀ x ∈ Ioo (0 : ℝ) 1, G (invFun G x) = x := fun x hx => invFun_eq (hsurj x hx)
  have hl : ∀ t, invFun G (G t) = t := leftInverse_invFun hmono.injective
  have hmonoOn : StrictMonoOn (invFun G) (Ioo 0 1) := by
    intro x hx y hy hxy
    by_contra hcon
    have h := hmono.monotone (not_lt.1 hcon)
    rw [hr x hx, hr y hy] at h
    exact absurd hxy (not_lt.2 h)
  intro a ha
  refine (hmonoOn.continuousAt_of_image_mem_nhds (Ioo_mem_nhds ha.1 ha.2) ?_).continuousWithinAt
  have himg : invFun G '' Ioo 0 1 = univ := eq_univ_of_forall fun t => ⟨G t, h01 t, hl t⟩
  rw [himg]
  exact Filter.univ_mem

/-- **The wall chart of the open strip.**  For a smooth map `G` of the line onto the open
segment `(0, 1)` with positive derivative, the chart `stripChart G` of the thickened open strip
is a wall chart, for the line `x = G 0` of the strip; its chart of the base is defined on the
whole open strip, and the coordinates `(u, y)` of the point `(x, y)` are given by `G u = x`. -/
theorem exists_isWallChart_stripChart (hG : ContDiff ℝ ∞ G) (h01 : ∀ t, G t ∈ Ioo (0 : ℝ) 1)
    (hd : ∀ t, 0 < deriv G t) (hsurj : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t, G t = x) :
    ∃ e : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × ℝ) (EuclideanSpace ℝ (Fin 2)),
      IsWallChart orientation {p | (p.1 : ℝ) = G 0} e (stripChart G) ∧
      e.source = {p | (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1} ∧
      ∀ p ∈ e.source, G (e p 0) = p.1 ∧ e p 1 = p.2 := by
  have hmono : StrictMono G := strictMono_of_deriv_pos hd
  have hr : ∀ x ∈ Ioo (0 : ℝ) 1, G (invFun G x) = x := fun x hx => invFun_eq (hsurj x hx)
  have hl : ∀ t, invFun G (G t) = t := leftInverse_invFun hmono.injective
  have hinv := continuousOn_invFun_of_strictMono hmono h01 hsurj
  have hcoe : ∀ v : ℝ × ℝ,
      (((projIcc (0 : ℝ) 1 zero_le_one (G v.1), v.2) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = G v.1 :=
    fun v => by rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (h01 v.1))]
  -- the chart of the plane
  have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (G t)) :=
    contMDiffOn_projIcc.comp_contMDiff hG.contMDiff fun t => Ioo_subset_Icc_self (h01 t)
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun v : ℝ × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one (G v.1), v.2) : Icc (0 : ℝ) 1 × ℝ)) :=
    (h0.comp contMDiff_fst).prodMk contMDiff_snd
  have hpres : (Manifold3.realLine.prod Manifold3.realLine).Preserves orientation
      (fun v : ℝ × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one (G v.1), v.2) : Icc (0 : ℝ) 1 × ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (preserves_projIcc_comp hG h01 hd)
      (fun t => Manifold.Orientation.preservesAt_id Manifold3.realLine t)
      (h0.mdifferentiable (by simp)) mdifferentiable_id
  have hinjP : Injective
      (fun v : ℝ × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one (G v.1), v.2) : Icc (0 : ℝ) 1 × ℝ)) := by
    intro v v' h
    have h1 : G v.1 = G v'.1 := by rw [← hcoe v, ← hcoe v']; exact congrArg (fun z => (z.1 : ℝ)) h
    exact Prod.ext (hmono.injective h1) (Prod.ext_iff.1 h).2
  have hball := isOrientedBall_planeChart hsm hpres hinjP.injOn
  -- the chart of the base
  let e : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × ℝ) (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun p => !₂[invFun G p.1, p.2]
      invFun := fun v => (projIcc (0 : ℝ) 1 zero_le_one (G (v 0)), v 1)
      source := {p | (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun v _ => by
        show ((projIcc (0 : ℝ) 1 zero_le_one (G (v 0)) : Icc (0 : ℝ) 1) : ℝ) ∈ Ioo (0 : ℝ) 1
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (h01 (v 0)))]
        exact h01 (v 0)
      left_inv' := fun p hp => by
        refine Prod.ext (Subtype.ext ?_) rfl
        show ((projIcc (0 : ℝ) 1 zero_le_one (G (invFun G p.1)) : Icc (0 : ℝ) 1) : ℝ) = p.1
        rw [hr _ hp, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp)]
      right_inv' := fun v _ => by
        ext i
        fin_cases i
        · show invFun G ((projIcc (0 : ℝ) 1 zero_le_one (G (v 0)) : Icc (0 : ℝ) 1) : ℝ) = v 0
          rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (h01 (v 0))), hl]
        · rfl
      open_source := isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)
      open_target := isOpen_univ
      continuousOn_toFun := by
        have h1 : ContinuousOn (fun p : Icc (0 : ℝ) 1 × ℝ => invFun G p.1)
            {p | (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1} :=
          hinv.comp (continuous_subtype_val.comp continuous_fst).continuousOn fun p hp => hp
        have h3 : ContinuousOn (fun p : Icc (0 : ℝ) 1 × ℝ => ![invFun G p.1, p.2])
            {p | (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1} := by
          refine continuousOn_pi.2 fun i => ?_
          fin_cases i
          · exact h1
          · exact continuous_snd.continuousOn
        exact (PiLp.continuous_toLp 2 _).comp_continuousOn h3
      continuousOn_invFun := by
        have hc : Continuous fun v : EuclideanSpace ℝ (Fin 2) => ((v 0, v 1) : ℝ × ℝ) := by
          fun_prop
        exact (hsm.continuous.comp hc).continuousOn }
  refine ⟨e, ⟨⟨rfl, hball.1, hball.2.1, injective_stripChart h01 hmono.injective, fun q => ?_,
    fun q => rfl, fun x hx hxs => ?_⟩, fun q => rfl, fun x hx => ?_⟩, rfl,
    fun p hp => ⟨hr _ hp, rfl⟩⟩
  · rw [isInteriorPoint_thickStrip_iff, stripChart_fst_coe h01]
    exact h01 (q 0)
  · refine ⟨!₂[invFun G x.1.1, x.1.2, x.2], ?_⟩
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    have hx' : (x.1.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := (isInteriorPoint_thickStrip_iff x).1 hx
    rw [stripChart_fst_coe h01]
    exact hr _ hx'
  · show (x.1 : ℝ) = G 0 ↔ invFun G x.1 = 0
    constructor
    · intro h
      rw [h, hl]
    · intro h
      rw [← hr _ hx, h]

/-! ### A diffeomorphism of the line onto the open segment which is the identity in the middle -/

/-- An increasing diffeomorphism of the line onto `(0, ∞)` which is the identity on `[1, ∞)`:
it is `exp (v - 1) / 4` for `v ≤ 1/2`, and the two are combined by a smooth step in between. -/
def endProfile (v : ℝ) : ℝ :=
  Real.smoothTransition (2 * v - 1) * v +
    (1 - Real.smoothTransition (2 * v - 1)) * (Real.exp (v - 1) / 4)

/-- The profile is the identity on `[1, ∞)`. -/
theorem endProfile_of_one_le {v : ℝ} (hv : 1 ≤ v) : endProfile v = v := by
  rw [endProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The profile is an exponential on `(-∞, 1/2]`. -/
theorem endProfile_of_le_half {v : ℝ} (hv : v ≤ 1 / 2) :
    endProfile v = Real.exp (v - 1) / 4 := by
  rw [endProfile, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The profile is positive. -/
theorem endProfile_pos (v : ℝ) : 0 < endProfile v := by
  have hE : 0 < Real.exp (v - 1) / 4 := by positivity
  rcases le_or_gt v (1 / 2) with h | h
  · rw [endProfile_of_le_half h]
    exact hE
  · rw [endProfile]
    have hpos : 0 < Real.smoothTransition (2 * v - 1) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    have h1 := mul_pos hpos (by linarith : (0 : ℝ) < v)
    have h2 := mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one (2 * v - 1))) hE.le
    linarith

/-- The profile is smooth. -/
theorem contDiff_endProfile : ContDiff ℝ ∞ endProfile := by
  have hs : ContDiff ℝ ∞ fun v : ℝ => Real.smoothTransition (2 * v - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hE : ContDiff ℝ ∞ fun v : ℝ => Real.exp (v - 1) / 4 :=
    (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).div_const 4
  exact (hs.mul contDiff_id).add ((contDiff_const.sub hs).mul hE)

/-- The derivative of the profile. -/
theorem hasDerivAt_endProfile (v : ℝ) :
    HasDerivAt endProfile
      (Real.smoothTransition (2 * v - 1) +
        (1 - Real.smoothTransition (2 * v - 1)) * (Real.exp (v - 1) / 4) +
        deriv Real.smoothTransition (2 * v - 1) * 2 * (v - Real.exp (v - 1) / 4)) v := by
  have h1 : HasDerivAt (fun v : ℝ => 2 * v - 1) 2 v := by
    simpa using ((hasDerivAt_id v).const_mul 2).sub_const 1
  have hs : HasDerivAt (fun v : ℝ => Real.smoothTransition (2 * v - 1))
      (deriv Real.smoothTransition (2 * v - 1) * 2) v := by
    have h := (Real.hasDerivAt_smoothTransition (2 * v - 1)).comp v h1
    exact h
  have hE : HasDerivAt (fun v : ℝ => Real.exp (v - 1) / 4) (Real.exp (v - 1) / 4) v := by
    have h2 : HasDerivAt (fun v : ℝ => v - 1) 1 v := by
      simpa using (hasDerivAt_id v).sub_const 1
    simpa using h2.exp.div_const 4
  have h := (hs.mul (hasDerivAt_id v)).add (((hasDerivAt_const v (1 : ℝ)).sub hs).mul hE)
  refine h.congr_deriv ?_
  simp only [id_eq, mul_one, zero_sub, Pi.sub_apply]
  ring

/-- The derivative of the profile is positive. -/
theorem deriv_endProfile_pos (v : ℝ) : 0 < deriv endProfile v := by
  rw [(hasDerivAt_endProfile v).deriv]
  have hE : 0 < Real.exp (v - 1) / 4 := by positivity
  rcases le_or_gt v (1 / 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.deriv_smoothTransition_of_nonpos (by linarith)]
    linarith
  rcases le_or_gt 1 v with h1 | h1
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.deriv_smoothTransition_of_one_le (by linarith)]
    norm_num
  · have hs0 := Real.smoothTransition.nonneg (2 * v - 1)
    have hE1 : Real.exp (v - 1) / 4 ≤ 1 / 4 := by
      have h2 : Real.exp (v - 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have h3 : 0 ≤ deriv Real.smoothTransition (2 * v - 1) * 2 * (v - Real.exp (v - 1) / 4) :=
      mul_nonneg (mul_nonneg (Real.deriv_smoothTransition_nonneg _) (by norm_num)) (by linarith)
    have h4 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 - Real.exp (v - 1) / 4)
    nlinarith

/-- The derivative of the profile is `1` on `[1, ∞)`. -/
theorem deriv_endProfile_of_one_le {v : ℝ} (hv : 1 ≤ v) : deriv endProfile v = 1 := by
  rw [(hasDerivAt_endProfile v).deriv, Real.smoothTransition.one_of_one_le (by linarith),
    Real.deriv_smoothTransition_of_one_le (by linarith)]
  ring

/-- The profile is increasing. -/
theorem strictMono_endProfile : StrictMono endProfile :=
  strictMono_of_deriv_pos deriv_endProfile_pos

/-- The profile takes arbitrarily small values. -/
theorem exists_endProfile_le {x : ℝ} (hx : 0 < x) : ∃ v ≤ 1 / 2, endProfile v ≤ x := by
  refine ⟨min (1 / 2) (Real.log x), min_le_left _ _, ?_⟩
  rw [endProfile_of_le_half (min_le_left _ _)]
  have h1 : Real.exp (min (1 / 2) (Real.log x) - 1) ≤ Real.exp (Real.log x) :=
    Real.exp_le_exp.2 (by linarith [min_le_right (1 / 2 : ℝ) (Real.log x)])
  rw [Real.exp_log hx] at h1
  linarith [Real.exp_pos (min (1 / 2) (Real.log x) - 1)]

/-- An increasing diffeomorphism of the line onto `(0, ∞)` which is the identity on `[ε, ∞)`. -/
def stripEnd (ε u : ℝ) : ℝ :=
  ε * endProfile (u / ε)

/-- An increasing diffeomorphism of the line onto the open segment `(0, 1)` which is the
identity on `[ε, 1 - ε]`, for `0 < ε < 1/2`: it is `stripEnd ε u` for `u ≤ 1 - ε` and
`1 - stripEnd ε (1 - u)` for `ε ≤ u`. -/
def stripMid (ε u : ℝ) : ℝ :=
  stripEnd ε u - stripEnd ε (1 - u) + 1 - u

variable {ε : ℝ}

/-- The map `stripEnd ε` is the identity on `[ε, ∞)`. -/
theorem stripEnd_of_le (hε : 0 < ε) {u : ℝ} (hu : ε ≤ u) : stripEnd ε u = u := by
  rw [stripEnd, endProfile_of_one_le ((one_le_div hε).2 hu), mul_div_cancel₀ _ hε.ne']

/-- The map `stripEnd ε` is positive. -/
theorem stripEnd_pos (hε : 0 < ε) (u : ℝ) : 0 < stripEnd ε u :=
  mul_pos hε (endProfile_pos _)

/-- The map `stripEnd ε` is smooth. -/
theorem contDiff_stripEnd (ε : ℝ) : ContDiff ℝ ∞ (stripEnd ε) :=
  contDiff_const.mul (contDiff_endProfile.comp (contDiff_id.div_const ε))

/-- The derivative of the map `stripEnd ε`. -/
theorem hasDerivAt_stripEnd (hε : ε ≠ 0) (u : ℝ) :
    HasDerivAt (stripEnd ε) (deriv endProfile (u / ε)) u := by
  have h1 : HasDerivAt (fun u : ℝ => u / ε) (1 / ε) u := (hasDerivAt_id u).div_const ε
  have h2 : HasDerivAt endProfile (deriv endProfile (u / ε)) (u / ε) :=
    (contDiff_endProfile.differentiable (by simp) _).hasDerivAt
  have h := (h2.comp u h1).const_mul ε
  refine h.congr_deriv ?_
  field_simp

/-- The map `stripEnd ε` is increasing. -/
theorem strictMono_stripEnd (hε : 0 < ε) : StrictMono (stripEnd ε) := fun _ _ h =>
  mul_lt_mul_of_pos_left (strictMono_endProfile (div_lt_div_of_pos_right h hε)) hε

/-- The map `stripMid ε` is `stripEnd ε` on `(-∞, 1 - ε]`. -/
theorem stripMid_of_le (hε : 0 < ε) {u : ℝ} (hu : u ≤ 1 - ε) : stripMid ε u = stripEnd ε u := by
  rw [stripMid, stripEnd_of_le hε (by linarith : ε ≤ 1 - u)]
  ring

/-- The map `stripMid ε` is the mirror image of `stripEnd ε` on `[ε, ∞)`. -/
theorem stripMid_of_ge (hε : 0 < ε) {u : ℝ} (hu : ε ≤ u) :
    stripMid ε u = 1 - stripEnd ε (1 - u) := by
  rw [stripMid, stripEnd_of_le hε hu]
  ring

/-- The map `stripMid ε` is the identity on `[ε, 1 - ε]`. -/
theorem stripMid_of_mem (hε : 0 < ε) {u : ℝ} (hu : u ∈ Icc ε (1 - ε)) : stripMid ε u = u := by
  rw [stripMid_of_le hε hu.2, stripEnd_of_le hε hu.1]

/-- The map `stripMid ε` is smooth. -/
theorem contDiff_stripMid (ε : ℝ) : ContDiff ℝ ∞ (stripMid ε) :=
  (((contDiff_stripEnd ε).sub ((contDiff_stripEnd ε).comp (contDiff_const.sub contDiff_id))).add
    contDiff_const).sub contDiff_id

/-- The derivative of the map `stripMid ε`. -/
theorem hasDerivAt_stripMid (hε : ε ≠ 0) (u : ℝ) :
    HasDerivAt (stripMid ε)
      (deriv endProfile (u / ε) + deriv endProfile ((1 - u) / ε) - 1) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  have h2 := (hasDerivAt_stripEnd hε (1 - u)).comp u h1
  have h := (((hasDerivAt_stripEnd hε u).sub h2).add_const 1).sub (hasDerivAt_id u)
  refine h.congr_deriv ?_
  ring

/-- The derivative of the map `stripMid ε` is positive. -/
theorem deriv_stripMid_pos (hε : 0 < ε) (hε2 : ε < 1 / 2) (u : ℝ) :
    0 < deriv (stripMid ε) u := by
  rw [(hasDerivAt_stripMid hε.ne' u).deriv]
  rcases le_or_gt u (1 - ε) with h | h
  · rw [deriv_endProfile_of_one_le ((one_le_div hε).2 (by linarith : ε ≤ 1 - u))]
    linarith [deriv_endProfile_pos (u / ε)]
  · rw [deriv_endProfile_of_one_le ((one_le_div hε).2 (by linarith : ε ≤ u))]
    linarith [deriv_endProfile_pos ((1 - u) / ε)]

/-- The map `stripMid ε` is increasing. -/
theorem strictMono_stripMid (hε : 0 < ε) (hε2 : ε < 1 / 2) : StrictMono (stripMid ε) :=
  strictMono_of_deriv_pos (deriv_stripMid_pos hε hε2)

/-- The values of the map `stripMid ε` lie in the open segment. -/
theorem stripMid_mem_Ioo (hε : 0 < ε) (hε2 : ε < 1 / 2) (u : ℝ) :
    stripMid ε u ∈ Ioo (0 : ℝ) 1 := by
  have hle : ∀ v : ℝ, v ≤ 1 - ε → stripEnd ε v ≤ 1 - ε := fun v hv => by
    have h := (strictMono_stripEnd hε).monotone hv
    rwa [stripEnd_of_le hε (by linarith : ε ≤ 1 - ε)] at h
  rcases le_or_gt u (1 - ε) with h | h
  · rw [stripMid_of_le hε h]
    exact ⟨stripEnd_pos hε u, by linarith [hle u h]⟩
  · rw [stripMid_of_ge hε (by linarith : ε ≤ u)]
    exact ⟨by linarith [hle (1 - u) (by linarith)], by linarith [stripEnd_pos hε (1 - u)]⟩

/-- The map `stripMid ε` takes every value of the open segment. -/
theorem exists_stripMid_eq (hε : 0 < ε) (hε2 : ε < 1 / 2) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ u, stripMid ε u = x := by
  have hsmall : ∀ y : ℝ, 0 < y → ∃ v ≤ ε / 2, stripEnd ε v ≤ y := fun y hy => by
    obtain ⟨v, hv, hvy⟩ := exists_endProfile_le (div_pos hy hε)
    refine ⟨ε * v, by nlinarith, ?_⟩
    rw [stripEnd, mul_div_cancel_left₀ _ hε.ne']
    calc ε * endProfile v ≤ ε * (y / ε) := mul_le_mul_of_nonneg_left hvy hε.le
      _ = y := mul_div_cancel₀ _ hε.ne'
  obtain ⟨a, ha, hax⟩ := hsmall x hx.1
  obtain ⟨b, hb, hbx⟩ := hsmall (1 - x) (by linarith [hx.2])
  refine mem_range_of_exists_le_of_exists_ge (contDiff_stripMid ε).continuous ⟨a, ?_⟩
    ⟨1 - b, ?_⟩
  · rw [stripMid_of_le hε (by linarith : a ≤ 1 - ε)]
    exact hax
  · rw [stripMid_of_ge hε (by linarith : ε ≤ 1 - b), sub_sub_cancel]
    linarith

/-- A value of the map `stripMid ε` lies in `[ε, 1 - ε]` exactly when the point does. -/
theorem stripMid_mem_Icc_iff (hε : 0 < ε) (hε2 : ε < 1 / 2) {u : ℝ} :
    stripMid ε u ∈ Icc ε (1 - ε) ↔ u ∈ Icc ε (1 - ε) := by
  have hmono := strictMono_stripMid hε hε2
  have h0 : stripMid ε ε = ε := stripMid_of_mem hε ⟨le_rfl, by linarith⟩
  have h1 : stripMid ε (1 - ε) = 1 - ε := stripMid_of_mem hε ⟨by linarith, le_rfl⟩
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨hmono.le_iff_le.1 (h0.le.trans ha), hmono.le_iff_le.1 (hb.trans h1.ge)⟩
  · intro hu
    rwa [stripMid_of_mem hε hu]

/-! ### The wall chart which is the identity in the middle of the strip -/

/-- Over the levels `[ε, 1 - ε]` the chart `stripChart (stripMid ε)` is given by the three
coordinates of the thickened strip. -/
theorem stripChart_stripMid_of_mem (hε : 0 < ε) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q 0 ∈ Icc ε (1 - ε)) : stripChart (stripMid ε) q = stripPt (q 0) (q 1) (q 2) := by
  rw [stripChart, stripMid_of_mem hε hq]

/-- The point with the coordinates `(x, y, h)`, for a level `x` of `[ε, 1 - ε]`, is the point
`(x, y, h)` of the chart `stripChart (stripMid ε)`. -/
theorem stripChart_stripMid_mk (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc ε (1 - ε)) (y h : ℝ) :
    stripChart (stripMid ε) !₂[x, y, h] = stripPt x y h :=
  stripChart_stripMid_of_mem hε hx

/-- **The wall chart of the open strip which is the identity in the middle.**  For
`0 < ε < 1/2` the chart `stripChart (stripMid ε)` of the thickened open strip is a wall chart,
with a chart of the base defined on the whole open strip which over the levels `[ε, 1 - ε]`
sends a point to its two coordinates.  (Over these levels the chart itself is `stripPt`:
`stripChart_stripMid_of_mem`.) -/
theorem exists_isWallChart_stripMid (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ (W : Set (Icc (0 : ℝ) 1 × ℝ))
      (e : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × ℝ) (EuclideanSpace ℝ (Fin 2))),
      IsWallChart orientation W e (stripChart (stripMid ε)) ∧
      e.source = {p | (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1} ∧
      ∀ p : Icc (0 : ℝ) 1 × ℝ, (p.1 : ℝ) ∈ Icc ε (1 - ε) → e p = !₂[(p.1 : ℝ), p.2] := by
  obtain ⟨e, he, hsrc, hcoord⟩ := exists_isWallChart_stripChart (contDiff_stripMid ε)
    (stripMid_mem_Ioo hε hε2) (deriv_stripMid_pos hε hε2)
    (fun x hx => exists_stripMid_eq hε hε2 hx)
  refine ⟨_, e, he, hsrc, fun p hp => ?_⟩
  have hps : p ∈ e.source := by
    rw [hsrc]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  obtain ⟨h1, h2⟩ := hcoord p hps
  have h3 : e p 0 ∈ Icc ε (1 - ε) := by
    rw [← stripMid_mem_Icc_iff hε hε2, h1]
    exact hp
  rw [stripMid_of_mem hε h3] at h1
  ext i
  fin_cases i
  · exact h1
  · exact h2

end Skein.Bigon
