/-
The coefficient of a surgery on the great circle realised by the twist.
-/
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Manifold3.UnknotTwistSurgery

/-!
# The coefficient of the twist of the complement of the great circle

The twist `(z, w) ↦ (z w / |w|, w)` of the complement of the great circle is the surgery on it
with coefficient `-1` read from the Seifert framing, and with no other: along whatever tube it is
a surgery map with `p` meridians and `q` parallels, the parallel of the tube having linking
number `k` with the circle, the number `p + q k` of meridians in the Seifert framing is `-q`.  The
curve with these numbers bounds a disc in the new solid torus, near whose centre `z` does not
vanish, so `z` does not wind along its image; and its winding is `q + (p + q k)`.

## Main results

* `Manifold3.IsSurgeryMap.coefficient_unknotTwist`.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Manifold3.UnknotSurgery

open Knot.SphereTube

/-- The direction of a function without zeros, as a map to the circle. -/
private def direction {X : Type*} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : C(X, Circle) :=
  ⟨fun x => ⟨phase (f x), mem_sphere_zero_iff_norm.2 (norm_phase (h x))⟩,
    Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_phase (h x)).continuousAt.comp hf.continuousAt) _⟩

/-- In a homotopy of closed curves in the circle the growth of the angle over a period does not
change. -/
private theorem exists_lift_jump (J : C(ℝ × ℝ, Circle))
    (hper : ∀ s θ, J (s, θ + 2 * Real.pi) = J (s, θ)) {a : ℝ → ℝ} (ha : Continuous a) {d : ℤ}
    (hjump : ∀ θ, a (θ + 2 * Real.pi) = a θ + d * (2 * Real.pi))
    (h0 : ∀ θ, J (0, θ) = Circle.exp (a θ)) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ θ, Circle.exp (b θ) = J (1, θ)) ∧
      ∀ θ, b (θ + 2 * Real.pi) = b θ + d * (2 * Real.pi) := by
  obtain ⟨L, hL⟩ := Circle.exists_lift_plane J
  obtain ⟨e, he⟩ := Circle.exists_int_forall_eq_add
    (f := fun x : ℝ × ℝ => L (x.1, x.2 + 2 * Real.pi)) (g := L) (by fun_prop) L.continuous
    fun x => by rw [hL, hL]; exact hper x.1 x.2
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add (f := fun θ => L (0, θ)) (g := a)
    (by fun_prop) ha fun θ => (hL _).trans (h0 θ)
  have hed : (e : ℝ) * (2 * Real.pi) = d * (2 * Real.pi) := by
    have h1 : L (0, 0 + 2 * Real.pi) = L (0, 0) + e * (2 * Real.pi) := he (0, 0)
    have h2 : L (0, 0 + 2 * Real.pi) = a (0 + 2 * Real.pi) + m * (2 * Real.pi) := hm _
    have h3 : L (0, 0) = a 0 + m * (2 * Real.pi) := hm 0
    rw [hjump] at h2
    linarith
  exact ⟨fun θ => L (1, θ), by fun_prop, fun θ => hL _, fun θ => by rw [← hed]; exact he (1, θ)⟩

/-- The angle of the second complex coordinate around a tube of the great circle: it grows by the
linking number along the core and by one around it. -/
private theorem exists_angle (U : Knot.Tube greatCircle)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ G : C(ℝ × ℝ × ℝ, ℝ),
      (∀ u t θ : ℝ, (Circle.exp (G (u, t, θ)) : ℂ) = phase (wCoord (U 0 (t,
        Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) : S3))) ∧
      (∀ u t θ : ℝ, G (u, t + 2 * Real.pi, θ) = G (u, t, θ) +
        (U.corePair 0).sphereLinkingNumber 0 1 * (2 * Real.pi)) ∧
      ∀ u t θ : ℝ, G (u, t, θ + 2 * Real.pi) = G (u, t, θ) + 2 * Real.pi := by
  let F : C(ℝ × ℝ × ℝ, Circle) :=
    ⟨fun x => Sphere3.toCircle ⟨U 0 (x.2.1, Complex.exp ((x.1 : ℂ) + (x.2.2 : ℂ) * Complex.I)),
      tube_notMem_greatCircle U x.2.1 (Complex.exp_ne_zero _)⟩, by
      refine Sphere3.toCircle.continuous.comp (Continuous.subtype_mk ?_ _)
      exact (U.continuous 0).comp (by fun_prop)⟩
  obtain ⟨x₀, hx₀⟩ := Circle.exp_surjective (F (0, 0, 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F (0, 0, 0)
    x₀ hx₀
  have hGF : ∀ x, Circle.exp (G x) = F x := fun x => congrFun hG x
  obtain ⟨a, ha⟩ := Circle.exists_int_forall_eq_add
    (f := fun x : ℝ × ℝ × ℝ => G (x.1, x.2.1 + 2 * Real.pi, x.2.2)) (g := G) (by fun_prop)
    G.continuous fun x => by
      rw [hGF, hGF]
      exact congrArg Sphere3.toCircle (Subtype.ext (U.periodic 0 x.2.1 _))
  obtain ⟨b, hb⟩ := Circle.exists_int_forall_eq_add
    (f := fun x : ℝ × ℝ × ℝ => G (x.1, x.2.1, x.2.2 + 2 * Real.pi)) (g := G) (by fun_prop)
    G.continuous fun x => by
      rw [hGF, hGF]
      refine congrArg Sphere3.toCircle (Subtype.ext (congrArg (fun w => U 0 (x.2.1, w)) ?_))
      rw [show ((x.1 : ℂ) + ((x.2.2 + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        ((x.1 : ℂ) + (x.2.2 : ℂ) * Complex.I) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hk : a = (U.corePair 0).sphereLinkingNumber 0 1 := by
    refine Multiplicative.ofAdd.injective (Eq.trans (Eq.symm ?_)
      (groupEquivOfEq_parallelLoop_eq_sphereLinkingNumber U))
    rw [Sphere3.groupEquivOfEq_mk]
    refine (Sphere3.fundamentalGroupGreatCircleCompl_eq_iff _
      ⟨fun s => G (0, 2 * Real.pi * s, 0), by fun_prop⟩ (fun s => ?_) a).2 ?_
    · show Circle.exp (G _) = _
      rw [hGF]
      refine congrArg Sphere3.toCircle (Subtype.ext ?_)
      show U 0 (_, Complex.exp _) = U 0 (2 * Real.pi * (s : ℝ), 1)
      simp
    · show G (0, 2 * Real.pi * ((1 : unitInterval) : ℝ), 0) =
        G (0, 2 * Real.pi * ((0 : unitInterval) : ℝ), 0) + _
      simpa using ha (0, 0, 0)
  have hone : b = 1 := by
    let x : greatCircle.complement := ⟨U 0 (0, 1), U.mem_complement 0 0 one_ne_zero⟩
    let γ : Path x x :=
      { toFun := fun s => ⟨U 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)),
          U.mem_complement 0 0 (Complex.exp_ne_zero _)⟩
        continuous_toFun := Continuous.subtype_mk ((U.continuous 0).comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x])
        target' := Subtype.ext (by simp [x, Complex.exp_two_pi_mul_I]) }
    refine Multiplicative.ofAdd.injective (Eq.trans (Eq.symm ?_)
      (groupEquiv_meridian_of_preservesOrientation U hU γ fun s => rfl))
    refine (Sphere3.fundamentalGroupGreatCircleCompl_eq_iff _
      ⟨fun s => G (0, 0, 2 * Real.pi * s), by fun_prop⟩ (fun s => ?_) b).2 ?_
    · show Circle.exp (G _) = _
      rw [hGF]
      refine congrArg Sphere3.toCircle (Subtype.ext ?_)
      show U 0 (_, Complex.exp _) = U 0 (0, Complex.exp _)
      simp
    · show G (0, 0, 2 * Real.pi * ((1 : unitInterval) : ℝ)) =
        G (0, 0, 2 * Real.pi * ((0 : unitInterval) : ℝ)) + _
      simpa using hb (0, 0, 0)
  refine ⟨G, fun u t θ => ?_, fun u t θ => hk ▸ ha (u, t, θ), fun u t θ => by
    simpa [hone] using hb (u, t, θ)⟩
  rw [hGF]
  rw [phase, Complex.norm_def, Complex.normSq_apply]
  simp only [wCoord, ← sq, div_eq_inv_mul, ← Complex.ofReal_inv]
  rfl

end Manifold3.UnknotSurgery

namespace Manifold3

open Knot.SphereTube UnknotSurgery

/-- **The twist is the surgery with Seifert coefficient `-1` only.**  If the twist of the
complement of the great circle is a surgery map along a tube with `p` meridians and `q`
parallels, then `p + q k = -q`, `k` being the linking number of the circle and the parallel. -/
theorem IsSurgeryMap.coefficient_unknotTwist {U : Knot.Tube greatCircle} {p q : Fin 1 → ℤ}
    {oM : Manifold.Orientation (𝓡 3) S3}
    (h : IsSurgeryMap (Manifold.sphereOrientation 3) U p q oM unknotTwist) :
    p 0 + q 0 * (U.corePair 0).sphereLinkingNumber 0 1 = -q 0 := by
  obtain ⟨-, hU, g, r, s, -, -, -, hg, -, -, -, hglue, -, -⟩ := h
  obtain ⟨G, hGw, hGt, hGθ⟩ := exists_angle U hU
  set k := (U.corePair 0).sphereLinkingNumber 0 1
  -- the first coordinate along the old and along the new tube
  let zU : ℝ × ℂ → ℂ := fun x => zCoord (U 0 x : S3)
  let zg : ℂ → ℂ := fun w => zCoord (g 0 (0, w) : S3)
  have hzU : Continuous zU :=
    contDiff_zCoord.continuous.comp (continuous_subtype_val.comp (U.continuous 0))
  have hg0 : Continuous fun w : ℂ => g 0 (0, w) :=
    (hg 0).continuous.comp (continuous_const.prodMk continuous_id)
  have hzg : Continuous zg :=
    contDiff_zCoord.continuous.comp (continuous_subtype_val.comp hg0)
  have hcore : ∀ t : ℝ, zU (t, 0) = (Circle.exp t : ℂ) ∧ wCoord (U 0 (t, 0) : S3) = 0 := by
    intro t
    rw [show zU (t, 0) = zCoord (U 0 (t, 0) : S3) from rfl, U.core, coe_greatCircle]
    constructor <;> apply Complex.ext <;>
      simp [zCoord, wCoord, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
  -- the glued curve
  have hgl : ∀ u θ : ℝ, g 0 (0, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      unknotTwist (U 0 ((q 0 : ℝ) * θ,
        Complex.exp ((u : ℂ) + (((p 0 : ℝ) * θ : ℝ) : ℂ) * Complex.I))) := fun u θ => by
    refine (hglue 0 ⟨_, U.mem_complement 0 ((q 0 : ℝ) * θ)
      (Complex.exp_ne_zero ((u : ℂ) + (((p 0 : ℝ) * θ : ℝ) : ℂ) * Complex.I))⟩ 0 u θ ?_).symm
    simp
  -- the centre of the new disc is on the great circle
  have hzg0 : zg 0 ≠ 0 := by
    have hw0 : wCoord (g 0 (0, 0) : S3) = 0 := by
      have hexp : Filter.Tendsto
          (fun u : ℝ => Complex.exp ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) Filter.atBot (𝓝 0) := by
        have h1 := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
        simpa [Function.comp_def] using h1
      have hwc : Continuous fun x : S3 => wCoord (x : EuclideanSpace ℝ (Fin 4)) :=
        contDiff_wCoord.continuous.comp continuous_subtype_val
      have hl := ((hwc.comp hg0).tendsto 0).comp hexp
      have hr := ((hwc.comp ((U.continuous 0).comp
        (continuous_const.prodMk continuous_id (f := fun _ : ℂ => (0 : ℝ))))).tendsto 0).comp hexp
      refine (tendsto_nhds_unique hl (hr.congr fun u => ?_)).trans (hcore 0).2
      simp only [Function.comp_apply]
      rw [hgl u 0]
      have hm := U.mem_complement 0 (0 : ℝ)
        (Complex.exp_ne_zero ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))
      simp only [mul_zero]
      rw [unknotTwist_coe ⟨_, hm⟩, coe_twistMap, wCoord_twistFun]
      rfl
    intro h0
    have h1 := norm_sq_coords (g 0 (0, 0))
    rw [show zCoord (g 0 (0, 0) : S3) = zg 0 from rfl, h0, hw0] at h1
    norm_num at h1
  -- a radius below which neither vanishes
  have hsub : Icc 0 (2 * Real.pi) ×ˢ ({0} : Set ℂ) ⊆ zU ⁻¹' {0}ᶜ := by
    rintro ⟨t, w⟩ ⟨-, rfl : w = 0⟩
    rw [mem_preimage, (hcore t).1]
    exact Circle.coe_ne_zero _
  obtain ⟨O, V, -, hV, hO, h0V, hOV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (isOpen_compl_singleton.preimage hzU) hsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1
    (hV.inter (isOpen_compl_singleton.preimage hzg)) 0 ⟨h0V rfl, hzg0⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, Real.exp u < ρ := ⟨Real.log (ρ / 2), by
    rw [Real.exp_log (by linarith)]; linarith⟩
  have hTper : ∀ w : ℂ, Function.Periodic (fun t => zU (t, w)) (2 * Real.pi) := fun w t => by
    show zCoord _ = zCoord _
    rw [U.periodic]
  let w : ℝ × ℝ → ℂ := fun x => ((projIcc 0 1 zero_le_one x.1 : ℝ) : ℂ) *
    Complex.exp ((u : ℂ) + (x.2 : ℂ) * Complex.I)
  have hwc : Continuous w := by
    refine Continuous.mul (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))) (by fun_prop)
  have hwball : ∀ x, w x ∈ ball (0 : ℂ) ρ := fun x => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (projIcc 0 1 zero_le_one x.1).2.1]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (Real.exp_pos u).le
      (projIcc 0 1 zero_le_one x.1).2.2) hu
  have hUne : ∀ t x, zU (t, w x) ≠ 0 := fun t x => by
    obtain ⟨y, hy, hty⟩ := (hTper (w x)).exists_mem_Ico₀ Real.two_pi_pos t
    rw [show zU (t, w x) = zU (y, w x) from hty]
    exact hOV ⟨hO ⟨hy.1, hy.2.le⟩, (hball (hwball x)).1⟩
  have hwper : ∀ (n : ℤ) (v θ : ℝ), w (v, θ + n * (2 * Real.pi)) = w (v, θ) := fun n v θ => by
    simp only [w]
    congr 1
    rw [show ((u : ℂ) + ((θ + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        ((u : ℂ) + (θ : ℂ) * Complex.I) + n * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- the angles of `z` along the old and along the new curve
  let JU : C(ℝ × ℝ, Circle) := direction
    (fun x => zU ((q 0 : ℝ) * x.2, w (x.1, (p 0 : ℝ) * x.2)))
    (hzU.comp ((by fun_prop : Continuous fun x : ℝ × ℝ => (q 0 : ℝ) * x.2).prodMk
      (hwc.comp (by fun_prop)))) fun x => hUne _ _
  let Jg : C(ℝ × ℝ, Circle) :=
    direction (fun x => zg (w x)) (hzg.comp hwc) fun x => (hball (hwball x)).2
  obtain ⟨bU, hbU, hbUe, hbUj⟩ := exists_lift_jump JU (fun v θ => by
      refine Subtype.ext (congrArg phase ?_)
      show zU ((q 0 : ℝ) * (θ + 2 * Real.pi), w (v, (p 0 : ℝ) * (θ + 2 * Real.pi))) = _
      rw [mul_add, mul_add, hwper]
      exact (hTper _).int_mul (q 0) _)
    (a := fun θ => (q 0 : ℝ) * θ) (by fun_prop) (d := q 0) (fun θ => by ring) fun θ => by
      refine Subtype.ext ?_
      show phase (zU ((q 0 : ℝ) * θ, w (0, _))) = _
      simp only [w, projIcc_left, Complex.ofReal_zero, zero_mul]
      rw [(hcore _).1, phase, Circle.norm_coe, Complex.ofReal_one, div_one]
  obtain ⟨c, hc⟩ := Circle.exp_surjective (Jg (0, 0))
  obtain ⟨bg, hbg, hbge, hbgj⟩ := exists_lift_jump Jg (fun v θ => by
      refine Subtype.ext (congrArg phase (congrArg zg ?_))
      simpa using hwper 1 v θ)
    (a := fun _ => c) continuous_const (d := 0) (fun θ => by simp) fun θ => by
      rw [hc]
      refine Subtype.ext (congrArg phase (congrArg zg ?_))
      simp [w]
  -- the twist adds the angle of `w`
  have key : ∀ θ, Circle.exp (bg θ) =
      Circle.exp (bU θ + G (u, (q 0 : ℝ) * θ, (p 0 : ℝ) * θ)) := by
    intro θ
    rw [Circle.exp_add, hbge, hbUe]
    refine Subtype.ext ?_
    rw [Circle.coe_mul, hGw]
    show phase (zg (w (1, θ))) = phase (zU (_, w (1, (p 0 : ℝ) * θ))) * _
    simp only [w, zg, zU, projIcc_right, Complex.ofReal_one, one_mul]
    have hm := U.mem_complement 0 ((q 0 : ℝ) * θ)
      (Complex.exp_ne_zero ((u : ℂ) + (((p 0 : ℝ) * θ : ℝ) : ℂ) * Complex.I))
    rw [hgl, unknotTwist_coe ⟨_, hm⟩, coe_twistMap, zCoord_twistFun, neg_neg, zpow_one]
    have hn := norm_phase ((mem_complement_greatCircle _).1 hm)
    generalize phase (wCoord (U 0 ((q 0 : ℝ) * θ, _) : S3)) = c at hn ⊢
    rw [phase, phase, norm_mul, hn, mul_one, mul_div_right_comm]
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add hbg
    (hbU.add (G.continuous.comp (by fun_prop))) key
  have hG1 : G (u, (q 0 : ℝ) * (0 + 2 * Real.pi), (p 0 : ℝ) * (0 + 2 * Real.pi)) =
      G (u, 0, 0) + (q 0 * k + p 0 : ℤ) * (2 * Real.pi) := by
    have ht : Function.Periodic (fun t => G (u, t, (p 0 : ℝ) * (2 * Real.pi)) - k * t)
        (2 * Real.pi) := fun t => by
      simp only [hGt]; ring
    have hθ : Function.Periodic (fun θ => G (u, 0, θ) - θ) (2 * Real.pi) := fun θ => by
      simp only [hGθ]; ring
    have h1 : _ = _ := (ht.int_mul (q 0)) 0
    have h2 : _ = _ := (hθ.int_mul (p 0)) 0
    simp only [zero_add] at h1 h2 ⊢
    push_cast
    linarith
  have h1 := hm (0 + 2 * Real.pi)
  have h2 := hm 0
  simp only [Pi.add_apply, Function.comp_apply, hbgj, hbUj, hG1] at h1
  simp only [Pi.add_apply, Function.comp_apply, mul_zero] at h2
  have h3 : (((q 0 + (q 0 * k + p 0) : ℤ) : ℝ)) * (2 * Real.pi) = 0 := by
    push_cast at h1 ⊢
    linarith
  have h4 : q 0 + (q 0 * k + p 0) = 0 := by
    exact_mod_cast (mul_eq_zero.1 h3).resolve_right (by positivity)
  linarith

end Manifold3
