/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Code
import Canon.Lemmas.Skein.KauffmanFraming
import Canon.Lemmas.Knot.FramedWinding

/-!
# The framing of a family of bands as a local twist integral

Let the cores of a family of bands of Euclidean 3-space project regularly to the plane, with code
`P`.  The total framing of the framed link swept out by the bands differs from the sum `s(P)` of
the signs of the crossings of a component of `P` with itself by the number of full turns that the
bands make about their cores against the vertical direction.  This number is the integral of a
density which is read off the band at each point of its core: the angular velocity, in the normal
plane of the core, of the direction of the band across the core, measured from the normal part of
the vertical unit vector.

## Main definitions

* `Skein.KauffmanSphere.twistDensity`: the twist density of a band at a point of its core.
* `Skein.KauffmanSphere.bbTwist`: the total twist of a family of bands, in full turns.

## Main results

* `Skein.KauffmanSphere.framing_sub_selfWrithe_eq_bbTwist`: the total framing minus `s(P)` is
  the total twist.
* `Skein.KauffmanSphere.twistDensity_comp`: the twist density does not see the parametrisation of
  the band, its direction, or the side of the core.
* `Skein.KauffmanSphere.twistDensity_eq_zero_of_flat`,
  `Skein.KauffmanSphere.twistDensity_eq_zero_of_horizontal`: it vanishes where the band lies in a
  horizontal plane, and where the band is swept by horizontal segments orthogonal to the core.
-/

open scoped Manifold ContDiff Topology InnerProductSpace

open Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Knot

/-- The cross product is homogeneous in its first argument. -/
theorem cross_smul_left (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    cross (c • x) y = c • cross x y := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The normal part of a vector does not change when the axis is rescaled. -/
theorem normalPart_smul_left {c : ℝ} (hc : c ≠ 0) (T v : EuclideanSpace ℝ (Fin 3)) :
    normalPart (c • T) v = normalPart T v := by
  by_cases hT : T = 0
  · simp [normalPart, hT]
  · have h : ⟪T, T⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hT
    rw [normalPart, normalPart, inner_smul_right, inner_smul_left, inner_smul_right, smul_smul]
    congr 2
    simp only [RCLike.conj_to_real]
    field_simp

/-- The quarter turn about a rescaled axis: it keeps its sense when the factor is positive and
reverses it when the factor is negative. -/
theorem normalQuarter_smul_left (c : ℝ) (T v : EuclideanSpace ℝ (Fin 3)) :
    normalQuarter (c • T) v = (c / |c|) • normalQuarter T v := by
  rw [normalQuarter, normalQuarter, cross_smul_left, norm_smul, smul_smul, smul_smul,
    Real.norm_eq_abs, mul_inv]
  congr 1
  ring

namespace Link

namespace AngularForm

/-- The angular velocity of a plane curve vanishes where its first coordinate vanishes
identically. -/
theorem angVel_eq_zero_of_eventually {x y : ℝ → ℝ} {s : ℝ} (h : ∀ᶠ s' in 𝓝 s, x s' = 0) :
    angVel x y s = 0 := by
  have h0 : x s = 0 := h.self_of_nhds
  have h1 : deriv x s = 0 := by
    have e : x =ᶠ[𝓝 s] fun _ => (0 : ℝ) := h
    rw [e.deriv_eq, deriv_const]
  rw [angVel, h0, h1]
  simp

end AngularForm

end Link

end Knot

/-- The derivative of a function of a real variable composed with a continuously differentiable
change of the variable with nonzero derivative, also where the function is not differentiable. -/
theorem deriv_comp_of_deriv_ne_zero {f g : ℝ → ℝ} {s : ℝ} (hg : ContDiffAt ℝ 1 g s)
    (hg' : deriv g s ≠ 0) : deriv (fun s' => f (g s')) s = deriv f (g s) * deriv g s := by
  have hgd : HasDerivAt g (deriv g s) s := (hg.differentiableAt (by simp)).hasDerivAt
  by_cases hf : DifferentiableAt ℝ f (g s)
  · exact (hf.hasDerivAt.comp s hgd).deriv
  · rw [deriv_zero_of_not_differentiableAt hf, zero_mul]
    refine deriv_zero_of_not_differentiableAt fun hfg => hf ?_
    have hstrict : HasStrictDerivAt g (deriv g s) s := hg.hasStrictDerivAt (by simp)
    have hinv := hstrict.to_localInverse hg'
    have hright : ∀ᶠ y in 𝓝 (g s), g (hstrict.localInverse g (deriv g s) s hg' y) = y :=
      (hstrict.hasStrictFDerivAt_equiv hg').eventually_right_inverse
    have hat : hstrict.localInverse g (deriv g s) s hg' (g s) = s :=
      (hstrict.hasStrictFDerivAt_equiv hg').localInverse_apply_image
    have hcomp : DifferentiableAt ℝ
        (fun y => f (g (hstrict.localInverse g (deriv g s) s hg' y))) (g s) := by
      have h1 : DifferentiableAt ℝ (fun s' => f (g s'))
          (hstrict.localInverse g (deriv g s) s hg' (g s)) := by
        rw [hat]
        exact hfg
      exact h1.comp (g s) hinv.hasDerivAt.differentiableAt
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hright] with y hy
    rw [hy]

namespace Skein

namespace KauffmanSphere

/-- The first coordinate of the direction of a band across its core, in the frame of the normal
plane of the core given by the normal part of the vertical unit vector and its quarter turn about
the velocity of the core: with `T = ∂β/∂s` and `ν = ∂β/∂t` at the point `(s, 0)`, the number
`ν_z - T_z ⟨ν, T⟩ / ⟨T, T⟩`. -/
def twistCos (β : ℝ × ℝ → E3) (s : ℝ) : ℝ :=
  ⟪fderiv ℝ β (s, 0) (0, 1), Knot.normalPart (fderiv ℝ β (s, 0) (1, 0)) vertical⟫_ℝ

/-- The second coordinate of the direction of a band across its core in the same frame: with
`T = ∂β/∂s` and `ν = ∂β/∂t` at the point `(s, 0)`, the number `(ν_x T_y - ν_y T_x) / ‖T‖`. -/
def twistSin (β : ℝ × ℝ → E3) (s : ℝ) : ℝ :=
  ⟪fderiv ℝ β (s, 0) (0, 1), Knot.normalQuarter (fderiv ℝ β (s, 0) (1, 0))
    (Knot.normalPart (fderiv ℝ β (s, 0) (1, 0)) vertical)⟫_ℝ

/-- The density of the twist of a band against the blackboard framing at the point `s` of its
core: the angular velocity, in the normal plane of the core, of the direction of the band across
the core measured from the normal part of the vertical direction, counted positively for a
right-handed screw. -/
def twistDensity (β : ℝ × ℝ → E3) (s : ℝ) : ℝ :=
  Knot.Link.AngularForm.angVel (twistCos β) (twistSin β) s

/-- The total twist of a family of bands against the blackboard framing, in full turns. -/
def bbTwist {n : ℕ} (b : Fin n → ℝ × ℝ → E3) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ i, ∫ s in (0 : ℝ)..1, twistDensity (b i) s

/-- The first coordinate of the direction of a band across its core, in coordinates. -/
theorem twistCos_eq (β : ℝ × ℝ → E3) (s : ℝ) :
    twistCos β s = fderiv ℝ β (s, 0) (0, 1) 2 -
      fderiv ℝ β (s, 0) (1, 0) 2 /
        ⟪fderiv ℝ β (s, 0) (1, 0), fderiv ℝ β (s, 0) (1, 0)⟫_ℝ *
        ⟪fderiv ℝ β (s, 0) (0, 1), fderiv ℝ β (s, 0) (1, 0)⟫_ℝ := by
  rw [twistCos, Knot.normalPart, inner_sub_right, inner_smul_right]
  simp [vertical, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]

/-! ### Where the twist density vanishes -/

/-- The twist density vanishes where the band lies in a horizontal plane. -/
theorem twistDensity_eq_zero_of_flat {β : ℝ × ℝ → E3} {s z₀ : ℝ}
    (h : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), β p 2 = z₀) : twistDensity β s = 0 := by
  refine Knot.Link.AngularForm.angVel_eq_zero_of_eventually ?_
  have hcont : Continuous fun s' : ℝ => ((s', 0) : ℝ × ℝ) := by fun_prop
  filter_upwards [(hcont.tendsto s).eventually h.eventually_nhds] with s' hs'
  have hz : ∀ v : ℝ × ℝ, fderiv ℝ β (s', 0) v 2 = 0 := by
    intro v
    by_cases hd : DifferentiableAt ℝ β (s', 0)
    · have h1 : HasFDerivAt (fun p => β p 2)
          ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp (fderiv ℝ β (s', 0))) (s', 0) :=
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp (s', 0) hd.hasFDerivAt
      have h2 : HasFDerivAt (fun p => β p 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (s', 0) :=
        (hasFDerivAt_const z₀ (s', 0)).congr_of_eventuallyEq hs'
      have h3 := h1.unique h2
      have h4 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v) h3
      simpa using h4
    · rw [fderiv_zero_of_not_differentiableAt hd]
      simp
  rw [twistCos_eq, hz, hz]
  simp

/-- The twist density vanishes where the band is swept by horizontal segments orthogonal to the
core. -/
theorem twistDensity_eq_zero_of_horizontal {β : ℝ × ℝ → E3} {s : ℝ}
    (h : ∀ᶠ s' in 𝓝 s, fderiv ℝ β (s', 0) (0, 1) 2 = 0 ∧
      inner ℝ (fderiv ℝ β (s', 0) (0, 1)) (fderiv ℝ β (s', 0) (1, 0)) = 0) :
    twistDensity β s = 0 := by
  refine Knot.Link.AngularForm.angVel_eq_zero_of_eventually ?_
  filter_upwards [h] with s' hs'
  rw [twistCos_eq, hs'.1, hs'.2]
  simp

/-! ### The twist density is a density on the band -/

/-- The two partial derivatives on the core of a band reparametrised lengthwise and possibly
turned over across the core. -/
theorem fderiv_eq_of_eventuallyEq_reparam {β β' : ℝ × ℝ → E3} {g : ℝ → ℝ} {e s : ℝ}
    (hβ : ContDiff ℝ ∞ β) (hg : DifferentiableAt ℝ g s)
    (h : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), β' p = β (g p.1, e * p.2)) :
    fderiv ℝ β' (s, 0) (1, 0) = deriv g s • fderiv ℝ β (g s, 0) (1, 0) ∧
      fderiv ℝ β' (s, 0) (0, 1) = e • fderiv ℝ β (g s, 0) (0, 1) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => g p.1) (deriv g s • ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((s, 0) : ℝ × ℝ) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := g) ((s, 0) : ℝ × ℝ) hg.hasDerivAt hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => e * p.2) (e • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((s, 0) : ℝ × ℝ) := hasFDerivAt_snd.const_mul e
  have hψ := h1.prodMk h2
  have hβd : HasFDerivAt β (fderiv ℝ β (g s, e * 0)) (g s, e * 0) :=
    (hβ.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt β' ((fderiv ℝ β (g s, e * 0)).comp
      ((deriv g s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)))
      ((s, 0) : ℝ × ℝ) :=
    (HasFDerivAt.comp (g := β) ((s, 0) : ℝ × ℝ) hβd hψ).congr_of_eventuallyEq h
  rw [hcomp.fderiv, mul_zero]
  constructor
  · have e1 : ((deriv g s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) ((1 : ℝ), (0 : ℝ)) =
        deriv g s • ((1 : ℝ), (0 : ℝ)) := by
      simp
    rw [ContinuousLinearMap.comp_apply, e1, map_smul]
  · have e1 : ((deriv g s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) ((0 : ℝ), (1 : ℝ)) = e • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [ContinuousLinearMap.comp_apply, e1, map_smul]

/-- **The twist density is a density on the band**: it does not see the parametrisation of the
band, its direction, or the side of the core. -/
theorem twistDensity_comp {β β' : ℝ × ℝ → E3} {g : ℝ → ℝ} {e s : ℝ} (hβ : ContDiff ℝ ∞ β)
    (he : |e| = 1) (hg : ContDiffAt ℝ ∞ g s) (hg' : deriv g s ≠ 0)
    (h : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), β' p = β (g p.1, e * p.2)) :
    twistDensity β' s = |deriv g s| * twistDensity β (g s) := by
  have hg2 : ContDiffAt ℝ 2 g s := hg.of_le ENat.LEInfty.out
  have hg1 : ContDiffAt ℝ 1 g s := hg2.of_le (by norm_num)
  have hgev : ∀ᶠ s' in 𝓝 s, ContDiffAt ℝ 2 g s' := hg2.eventually (by simp)
  have hdcont : ContinuousAt (deriv g) s := by
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ g) s := hg2.fderiv_right (by norm_num)
    have h2 : ContinuousAt (fun s' => fderiv ℝ g s' 1) s :=
      h1.continuousAt.clm_apply continuousAt_const
    exact h2
  have hcont : Continuous fun s' : ℝ => ((s', 0) : ℝ × ℝ) := by fun_prop
  have hev : ∀ᶠ s' in 𝓝 s, ∀ᶠ p in 𝓝 ((s', 0) : ℝ × ℝ), β' p = β (g p.1, e * p.2) :=
    (hcont.tendsto s).eventually h.eventually_nhds
  have he2 : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
  have hσ : (deriv g s / |deriv g s|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hg')]
  have hσg : deriv g s / |deriv g s| * deriv g s = |deriv g s| := by
    have h0 : |deriv g s| ≠ 0 := abs_ne_zero.2 hg'
    rw [div_mul_eq_mul_div, div_eq_iff h0, ← sq, ← sq, sq_abs]
  have hsign : ∀ᶠ s' in 𝓝 s, deriv g s' / |deriv g s'| = deriv g s / |deriv g s| := by
    rcases lt_or_gt_of_ne hg' with hneg | hpos
    · filter_upwards [hdcont.eventually (gt_mem_nhds hneg)] with s' hs'
      rw [abs_of_neg hs', abs_of_neg hneg, div_neg, div_self hs'.ne, div_neg, div_self hneg.ne]
    · filter_upwards [hdcont.eventually (lt_mem_nhds hpos)] with s' hs'
      rw [abs_of_pos hs', abs_of_pos hpos, div_self hs'.ne', div_self hpos.ne']
  have hX : ∀ᶠ s' in 𝓝 s, twistCos β' s' = e * twistCos β (g s') := by
    filter_upwards [hev, hgev, hdcont.eventually_ne hg'] with s' h1 h2 h3
    obtain ⟨hT, hN⟩ := fderiv_eq_of_eventuallyEq_reparam hβ (h2.differentiableAt (by norm_num)) h1
    rw [twistCos, twistCos, hT, hN, Knot.normalPart_smul_left h3, inner_smul_left]
    simp
  have hY : ∀ᶠ s' in 𝓝 s,
      twistSin β' s' = e * (deriv g s / |deriv g s|) * twistSin β (g s') := by
    filter_upwards [hev, hgev, hdcont.eventually_ne hg', hsign] with s' h1 h2 h3 h4
    obtain ⟨hT, hN⟩ := fderiv_eq_of_eventuallyEq_reparam hβ (h2.differentiableAt (by norm_num)) h1
    rw [twistSin, twistSin, hT, hN, Knot.normalPart_smul_left h3, Knot.normalQuarter_smul_left, h4,
      inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  have hdX : deriv (twistCos β') s = e * (deriv (twistCos β) (g s) * deriv g s) := by
    have e1 : twistCos β' =ᶠ[𝓝 s] fun s' => e * twistCos β (g s') := hX
    rw [e1.deriv_eq, deriv_const_mul_field, deriv_comp_of_deriv_ne_zero hg1 hg']
  have hdY : deriv (twistSin β') s =
      e * (deriv g s / |deriv g s|) * (deriv (twistSin β) (g s) * deriv g s) := by
    have e1 : twistSin β' =ᶠ[𝓝 s] fun s' => e * (deriv g s / |deriv g s|) * twistSin β (g s') :=
      hY
    rw [e1.deriv_eq, deriv_const_mul_field, deriv_comp_of_deriv_ne_zero hg1 hg']
  rw [twistDensity, twistDensity, Knot.Link.AngularForm.angVel_comp he2 hσ hdX hdY
    hX.self_of_nhds hY.self_of_nhds, hσg]

/-! ### The framing as the total twist -/

/-- The total framing of the band link of a link over a plane diagram with code `P`, framed by
the constant vertical field, is the sum of the signs of the crossings of a component of `P` with
itself. -/
theorem framing_bandLink_blackboard_vertical {n : ℕ} {K : Knot.Link 𝓘(ℝ, E3) E3 n}
    {D : PlaneDiagram n} (hD : D.IsProjectionOf K) {P : PD} {o : P.Orientation}
    (hP : P.Presents o D) {w : ℝ}
    (hw : IsBandFamily 𝓘(ℝ, E3)
      ((Knot.FramedLink.blackboard K vertical hD.vertical_ne_smul_deriv).bandOfWidth w))
    (hwpos : 0 < w) :
    ((Knot.FramedLink.blackboard K vertical hD.vertical_ne_smul_deriv).bandLink w hw).framing =
      selfWrithe P := by
  choose e he heq using fun i => hD.exists_pos_linkingIntegral_self_add_vertical i
  obtain ⟨ε, hε, hεw, hεe⟩ := Knot.exists_pos_le_forall_le (fun i => e i / 2)
    (fun i => half_pos (he i)) hwpos
  have h1 := (Knot.FramedLink.blackboard K vertical hD.vertical_ne_smul_deriv).framing_bandLink
    hw hwpos hε hεw
  have h2 : ∀ i, Knot.linkingIntegral
      ((Knot.FramedLink.blackboard K vertical hD.vertical_ne_smul_deriv).toFun i)
      ((Knot.FramedLink.blackboard K vertical hD.vertical_ne_smul_deriv).pushoff i ε) =
      4 * Real.pi * ((∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p : ℤ) : ℝ) := fun i =>
    heq i ε hε (by linarith [hεe i, he i])
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum] at h1
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h3 := mul_left_cancel₀ hpi h1
  rw [← hP.sum_finsum_overCrossings_eq hD]
  exact_mod_cast h3

/-- **Framing minus self-writhe is the total twist against the blackboard framing.**  If the
cores of a family of bands of `ℝ³` project regularly onto a plane diagram with code `P`, the total
framing of the framed link swept out by the bands minus the sum of the signs of the crossings of
a component of `P` with itself is the total twist of the bands. -/
theorem framing_sub_selfWrithe_eq_bbTwist {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {D : PlaneDiagram n} (hD : D.IsProjectionOf (coreLink b hb))
    {P : PD} {o : P.Orientation} (hP : P.Presents o D) {L : FramedLink 𝓘(ℝ, E3) E3}
    (hL : (L : Set E3) = bandSet b) :
    ((L.framing - selfWrithe P : ℤ) : ℝ) = bbTwist b := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hpi' : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.2 Real.two_pi_pos
  obtain ⟨k, hiso, hint⟩ := (Knot.FramedLink.ofBands b hb).exists_isotopic_twist_integral
    (Knot.FramedLink.blackboard (coreLink b hb) vertical hD.vertical_ne_smul_deriv)
    (fun _ _ => rfl)
  -- the total framing
  obtain ⟨w, hw, hfam⟩ := (Knot.FramedLink.ofBands b hb).exists_pos_isBandFamily
  obtain ⟨w₀, hw₀, hfam₀⟩ := (Knot.FramedLink.blackboard (coreLink b hb) vertical
    hD.vertical_ne_smul_deriv).exists_pos_isBandFamily
  obtain ⟨w₁, hw₁, hfam₁⟩ := ((Knot.FramedLink.blackboard (coreLink b hb) vertical
    hD.vertical_ne_smul_deriv).twist k).exists_pos_isBandFamily
  have hbw := hfam w hw le_rfl
  have hbw₀ := hfam₀ w₀ hw₀ le_rfl
  have hbw₁ := hfam₁ w₁ hw₁ le_rfl
  have e1 : L.framing = ((Knot.FramedLink.ofBands b hb).bandLink w hbw).framing := by
    have h1 := Knot.FramedLink.skeinClass_ofBands b hb hL
    have h2 := (Knot.FramedLink.ofBands b hb).skeinClass_eq hw hbw
    exact FramedLink.IsotopicB.framing_eq (Quotient.exact (h1.symm.trans h2))
  have e2 : ((Knot.FramedLink.ofBands b hb).bandLink w hbw).framing =
      (((Knot.FramedLink.blackboard (coreLink b hb) vertical
        hD.vertical_ne_smul_deriv).twist k).bandLink w₁ hbw₁).framing := by
    have h1 := hiso.skeinClass_eq
    rw [(Knot.FramedLink.ofBands b hb).skeinClass_eq hw hbw,
      ((Knot.FramedLink.blackboard (coreLink b hb) vertical
        hD.vertical_ne_smul_deriv).twist k).skeinClass_eq hw₁ hbw₁] at h1
    exact FramedLink.IsotopicB.framing_eq (Quotient.exact h1)
  have e3 := (Knot.FramedLink.blackboard (coreLink b hb) vertical
    hD.vertical_ne_smul_deriv).framing_bandLink_twist k hbw₀ hw₀ hbw₁ hw₁
  have e4 := framing_bandLink_blackboard_vertical hD hP hbw₀ hw₀
  have hsum : L.framing - selfWrithe P = ∑ i, k i := by
    rw [e1, e2, e3, e4]
    ring
  -- the winding integrals are the twist integrals
  have hb0 := isBandFamily_iff_fderiv.1 hb
  have hd : ∀ i t, deriv ((Knot.FramedLink.blackboard (coreLink b hb) vertical
      hD.vertical_ne_smul_deriv).toFun i) t =
      (2 * Real.pi)⁻¹ • fderiv ℝ (b i) (t / (2 * Real.pi), 0) (1, 0) := fun i t =>
    (Knot.FramedLink.hasDerivAt_core (hb0.1 i) t).deriv
  have hint' : ∀ i, ∫ s in (0 : ℝ)..1, twistDensity (b i) s = k i * (2 * Real.pi) := by
    intro i
    have hcos : (fun t => ⟪(Knot.FramedLink.ofBands b hb).framing i t,
        Knot.normalPart (deriv ((Knot.FramedLink.blackboard (coreLink b hb) vertical
          hD.vertical_ne_smul_deriv).toFun i) t)
          ((Knot.FramedLink.blackboard (coreLink b hb) vertical
            hD.vertical_ne_smul_deriv).framing i t)⟫_ℝ) =
        fun t => twistCos (b i) (t / (2 * Real.pi)) := by
      funext t
      rw [hd, Knot.normalPart_smul_left hpi'.ne']
      rfl
    have hsin : (fun t => ⟪(Knot.FramedLink.ofBands b hb).framing i t,
        Knot.normalQuarter (deriv ((Knot.FramedLink.blackboard (coreLink b hb) vertical
          hD.vertical_ne_smul_deriv).toFun i) t)
          (Knot.normalPart (deriv ((Knot.FramedLink.blackboard (coreLink b hb) vertical
            hD.vertical_ne_smul_deriv).toFun i) t)
            ((Knot.FramedLink.blackboard (coreLink b hb) vertical
              hD.vertical_ne_smul_deriv).framing i t))⟫_ℝ) =
        fun t => twistSin (b i) (t / (2 * Real.pi)) := by
      funext t
      rw [hd, Knot.normalPart_smul_left hpi'.ne', Knot.normalQuarter_smul_left,
        abs_of_pos hpi', div_self hpi'.ne', one_smul]
      rfl
    have h1 := hint i
    rw [hcos, hsin] at h1
    have hg : ∀ t : ℝ, ContDiffAt ℝ 1 (fun t : ℝ => t / (2 * Real.pi)) t := fun t =>
      (contDiff_id.div_const _).contDiffAt
    have hg' : ∀ t : ℝ, deriv (fun t : ℝ => t / (2 * Real.pi)) t = (2 * Real.pi)⁻¹ := fun t => by
      simp
    have h2 : ∀ t, Knot.Link.AngularForm.angVel (fun t => twistCos (b i) (t / (2 * Real.pi)))
        (fun t => twistSin (b i) (t / (2 * Real.pi))) t =
        (2 * Real.pi)⁻¹ * twistDensity (b i) (t / (2 * Real.pi)) := by
      intro t
      have hne : deriv (fun t : ℝ => t / (2 * Real.pi)) t ≠ 0 := by
        rw [hg']
        exact hpi'.ne'
      rw [Knot.Link.AngularForm.angVel_comp (x := twistCos (b i)) (y := twistSin (b i))
        (g := fun t : ℝ => t / (2 * Real.pi)) (e := 1) (σ := 1) (one_pow 2) (one_pow 2)
        (by rw [deriv_comp_of_deriv_ne_zero (hg t) hne, one_mul])
        (by rw [deriv_comp_of_deriv_ne_zero (hg t) hne, one_mul, one_mul])
        (by rw [one_mul]) (by rw [one_mul, one_mul]), hg', one_mul]
      rfl
    simp only [h2] at h1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hpi,
      zero_div, div_self hpi, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul] at h1
    exact h1
  rw [bbTwist, Finset.sum_congr rfl fun i _ => hint' i, hsum, ← Finset.sum_mul]
  push_cast
  field_simp

end KauffmanSphere

end Skein
