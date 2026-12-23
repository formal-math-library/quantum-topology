/-
The full twist about a point of the flat torus.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.TorusShear
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting

/-!
# The full twist about a point of the flat torus

The diffeomorphism `fullTurn 1` of the torus `ℝ² / ℤ²` is joined to the identity by a smooth family
of diffeomorphisms that fix the class of the origin; their differentials turn the tangent plane
there once around.  It is not joined to the identity by such a family whose differentials keep the
ray of the first coordinate vector: the angle by which an isotopy to the identity turns this vector
is the angle by which the image of the first coordinate axis under the first stage turns on its way
around the torus, which depends on the first stage alone.

## Main results

* `Manifold.FlatTorus.exists_angles`: two isotopies to the identity that begin with the same map
  turn the first coordinate vector by the same angle.
* `Manifold.FlatTorus.not_exists_isotopy_fullTurn`: no isotopy from `fullTurn 1` to the identity
  fixes the class of the origin and the ray of the first coordinate vector.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold.FlatTorus

/-- The first coordinate vector of the plane. -/
abbrev axis : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- An integer-valued continuous function of one real variable is constant. -/
theorem eq_of_integerValued {f : ℝ → ℝ} (hf : Continuous f) (hint : ∀ s, ∃ k : ℤ, f s = k)
    (s t : ℝ) : f s = f t := by
  choose k hk using hint
  have hk' : Continuous k :=
    Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 (hf.congr hk)
  rw [hk s, hk t, PreconnectedSpace.constant inferInstance hk']

/-- Two continuous paths of the plane over one path of the torus differ by a constant. -/
theorem sub_eq_of_proj_eq {d : ℕ} {u w : ℝ → EuclideanSpace ℝ (Fin d)} (hu : Continuous u)
    (hw : Continuous w) (h : ∀ s, proj (u s) = proj (w s)) (s t : ℝ) : u s - w s = u t - w t := by
  ext i
  have hc : Continuous fun r => u r i - w r i :=
    ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hu)).sub
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hw))
  refine eq_of_integerValued hc (fun r => ?_) s t
  obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 (h r).symm i
  exact ⟨k, hk⟩

/-- Two continuous logarithms of one function of a real variable differ by a constant. -/
theorem sub_eq_of_exp_eq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s, Complex.exp (f s) = Complex.exp (g s)) (s t : ℝ) : f s - g s = f t - g t := by
  choose k hk using fun u => Complex.exp_eq_exp_iff_exists_int.1 (h u)
  have hi : ∀ u, (f u - g u).im / (2 * Real.pi) = k u := fun u => by
    rw [hk u]
    simp [Real.pi_ne_zero]
  have hc : Continuous fun u => (f u - g u).im / (2 * Real.pi) :=
    (Complex.continuous_im.comp (hf.sub hg)).div_const _
  have he : (k s : ℝ) = k t := by
    rw [← hi s, ← hi t]
    exact eq_of_integerValued hc (fun u => ⟨k u, hi u⟩) s t
  rw [hk s, hk t, Int.cast_inj.1 he]
  ring

/-- A smooth family of maps of the torus that fix the class of the origin lifts, along the first
coordinate axis, to a smooth family of paths of the plane from the origin. -/
theorem exists_axisLift {F : ℝ → FlatTorus 2 → FlatTorus 2}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => F p.1 p.2))
    (h0 : ∀ t, F t (proj 0) = proj 0) :
    ∃ u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ u ∧
      (∀ t s, proj (u (t, s)) = F t (proj (s • axis))) ∧ ∀ t, u (t, 0) = 0 := by
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p : ℝ × ℝ => F p.1 (proj (p.2 • axis))) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℝ × ℝ => (p.1, (proj (p.2 • axis) : FlatTorus 2))) :=
      contDiff_fst.contMDiff.prodMk
        ((contMDiff_proj ∞).comp (contDiff_snd.smul contDiff_const).contMDiff)
    exact hF.comp h1
  have hi : ∀ i : Fin 2, ∃ U : C(ℝ × ℝ, ℝ), U (0, 0) = 0 ∧
      ∀ p : ℝ × ℝ, ((U p : ℝ) : AddCircle (1 : ℝ)) = F p.1 (proj (p.2 • axis)) i := fun i => by
    have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
    obtain ⟨U, ⟨hU0, hU⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
      (⟨fun p : ℝ × ℝ => F p.1 (proj (p.2 • axis)) i,
        (continuous_apply i).comp hΦ.continuous⟩ : C(ℝ × ℝ, AddCircle (1 : ℝ))) (0, 0) 0 (by
          change ((0 : ℝ) : AddCircle (1 : ℝ)) = F 0 (proj ((0 : ℝ) • axis)) i
          rw [zero_smul, h0]
          rfl)
    exact ⟨U, hU0, fun p => congrFun hU p⟩
  choose U hU0 hU using hi
  let u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => WithLp.toLp 2 fun i => U i p
  have hc : Continuous u :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (U i).continuous)
  have hu : ∀ p : ℝ × ℝ, proj (u p) = F p.1 (proj (p.2 • axis)) := fun p =>
    funext fun i => hU i p
  refine ⟨u, ?_, fun t s => hu (t, s), fun t => ?_⟩
  · refine ((IsLocalDiffeomorph.contMDiff_comp_iff_left (isLocalDiffeomorph_proj ∞) hc).1
      (hΦ.congr fun p => ?_)).contDiff
    exact hu p
  · have h := sub_eq_of_proj_eq (w := fun _ => 0)
      (hc.comp (continuous_id.prodMk continuous_const)) continuous_const (fun r => by
        refine (hu (r, 0)).trans ?_
        change F r (proj ((0 : ℝ) • axis)) = _
        rw [zero_smul, h0]) t 0
    have h00 : u (0, 0) = 0 := PiLp.ext fun i => hU0 i
    simpa [h00] using h

/-- The mean slope of a family of paths of the plane over `[0, s]`: for `s = 0` it is the velocity
at `0`. -/
def meanSlope (u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ r in (0 : ℝ)..1, deriv (fun σ => u (p.1, σ)) (r * p.2)

/-- The velocity of a path of a smooth family. -/
theorem deriv_slice {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ ∞ u) (t s : ℝ) :
    HasDerivAt (fun σ => u (t, σ)) (fderiv ℝ u (t, s) (0, 1)) s := by
  have h1 : HasDerivAt (fun σ : ℝ => (t, σ)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact ((hu.differentiable (by simp)) (t, s)).hasFDerivAt.comp_hasDerivAt s h1

/-- The mean slope is a continuous function of the path and of the length of the interval. -/
theorem continuous_meanSlope {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ ∞ u) :
    Continuous (meanSlope u) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  have h : (Function.uncurry fun (p : ℝ × ℝ) (r : ℝ) => deriv (fun σ => u (p.1, σ)) (r * p.2)) =
      fun q : (ℝ × ℝ) × ℝ => fderiv ℝ u (q.1.1, q.2 * q.1.2) (0, 1) :=
    funext fun q => (deriv_slice hu q.1.1 (q.2 * q.1.2)).deriv
  rw [h]
  exact ((hu.continuous_fderiv (by simp)).comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.mul (continuous_snd.comp continuous_fst)))).clm_apply continuous_const

/-- The mean slope times the length of the interval is the increment. -/
theorem smul_meanSlope {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ ∞ u) (t s : ℝ) :
    s • meanSlope u (t, s) = u (t, s) - u (t, 0) := by
  have hc : Continuous (deriv fun σ => u (t, σ)) := by
    have h : (deriv fun σ => u (t, σ)) = fun σ => fderiv ℝ u (t, σ) (0, 1) :=
      funext fun σ => (deriv_slice hu t σ).deriv
    rw [h]
    exact ((hu.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  refine (intervalIntegral.smul_integral_comp_mul_right _ s).trans ?_
  rw [zero_mul, one_mul]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun σ _ => (deriv_slice hu t σ).differentiableAt) (hc.intervalIntegrable _ _)

/-- The mean slope over the interval of length zero is the velocity at `0`. -/
theorem meanSlope_zero (u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    meanSlope u (t, 0) = deriv (fun σ => u (t, σ)) 0 := by
  simp [meanSlope]

/-- The velocity at the origin of a path of the plane over a path of the torus. -/
theorem mfderiv_proj_comp {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw : DifferentiableAt ℝ w 0)
    (h0 : w 0 = 0) : deriv w 0 = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (proj ∘ w) 0 (1 : ℝ) := by
  have h := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (y := (0 : EuclideanSpace ℝ (Fin 2)))
    ((contMDiff_proj (d := 2) 1 0).mdifferentiableAt one_ne_zero) hw.mdifferentiableAt h0 (1 : ℝ)
  rw [h, mfderiv_proj, mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv.symm

/-- The velocity at the origin of the path of the plane that covers the image of the first
coordinate axis under a map of the torus. -/
theorem deriv_axisLift {f : FlatTorus 2 → FlatTorus 2}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f (proj 0)) {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw : DifferentiableAt ℝ w 0) (h0 : w 0 = 0) (h : ∀ s : ℝ, proj (w s) = f (proj (s • axis))) :
    deriv w 0 = mfderiv (𝓡 2) (𝓡 2) f (proj 0) axis := by
  have hs : HasDerivAt (fun s : ℝ => s • axis) axis 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const axis
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (proj ∘ fun s : ℝ => s • axis) 0 :=
    ((contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).comp 0
      hs.differentiableAt.mdifferentiableAt
  have hy : (proj ∘ fun s : ℝ => s • axis) 0 = (proj 0 : FlatTorus 2) :=
    congrArg proj (zero_smul ℝ axis)
  have h1 := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) hf hd hy (1 : ℝ)
  rw [← mfderiv_proj_comp hs.differentiableAt (zero_smul ℝ axis), hs.deriv] at h1
  have h2 : proj ∘ w = f ∘ proj ∘ fun s : ℝ => s • axis := funext h
  rw [mfderiv_proj_comp hw h0, h2]
  exact h1

/-- The first coordinate vector of the plane lies over the class of the origin. -/
theorem proj_axis : (proj axis : FlatTorus 2) = proj 0 := by
  simpa using proj_add_single_one (0 : EuclideanSpace ℝ (Fin 2)) 0

/-- The angle at which the image of the first coordinate axis leaves the origin, in an isotopy of
the torus to the identity that fixes the origin: its whole change is the change of the angle along
the first image. -/
theorem exists_angle {F : ℝ → FlatTorus 2 → FlatTorus 2}
    (hF : ∀ t, MDifferentiableAt (𝓡 2) (𝓡 2) (F t) (proj 0)) (h0 : ∀ t, F t (proj 0) = proj 0)
    (hinj : ∀ t, Function.Injective (F t)) (h1 : ∀ q, F 1 q = q)
    (hd : ∀ t, mfderiv (𝓡 2) (𝓡 2) (F t) (proj 0) axis ≠ 0)
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ ∞ u)
    (hup : ∀ t s, proj (u (t, s)) = F t (proj (s • axis))) (hu0 : ∀ t, u (t, 0) = 0) :
    ∃ l : ℝ × ℝ → ℂ, Continuous l ∧
      (∀ t, Complex.exp (l (t, 0)) = toNumber (mfderiv (𝓡 2) (𝓡 2) (F t) (proj 0) axis)) ∧
      (∀ s, Complex.exp (l (0, s)) =
        toNumber (meanSlope u (0, projIcc (0 : ℝ) 1 zero_le_one s))) ∧
      l (1, 0) = l (0, 1) := by
  have hv : ∀ t, meanSlope u (t, 0) = mfderiv (𝓡 2) (𝓡 2) (F t) (proj 0) axis := fun t =>
    (meanSlope_zero u t).trans
      (deriv_axisLift (hF t) (deriv_slice hu t 0).differentiableAt (hu0 t) (hup t))
  have hone : ∀ s, u (1, s) = s • axis := fun s => by
    have h := sub_eq_of_proj_eq (u := fun r => u (1, r)) (w := fun r => r • axis)
      (hu.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_id.smul continuous_const) (fun r => (hup 1 r).trans (h1 _)) s 0
    rw [hu0, zero_smul, sub_zero] at h
    exact sub_eq_zero.1 h
  have hend : ∀ t, u (t, 1) = axis := fun t => by
    have h := sub_eq_of_proj_eq (u := fun r => u (r, 1)) (w := fun _ => axis)
      (hu.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (fun r => by rw [hup, one_smul, proj_axis, h0]) t 1
    rw [hone, one_smul, sub_self] at h
    exact sub_eq_zero.1 h
  have hm : ∀ t s, s • meanSlope u (t, s) = u (t, s) := fun t s => by
    rw [smul_meanSlope hu, hu0, sub_zero]
  have hne : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, meanSlope u (t, s) ≠ 0 := fun t s hs h => by
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hd t ((hv t).symm.trans h)
    · have hz : u (t, s) = 0 := by rw [← hm, h, smul_zero]
      have hp := hinj t ((hup t s).symm.trans ((congrArg proj hz).trans (h0 t).symm))
      obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 hp.symm 0
      have hk' : s = k := by simpa using hk
      have hs1 : s = 1 := by
        have h2 : (0 : ℝ) < k := hk' ▸ lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have h3 : (k : ℝ) ≤ 1 := hk' ▸ hs.2
        have h4 : k = 1 := le_antisymm (by exact_mod_cast h3) (by exact_mod_cast h2)
        rw [hk', h4, Int.cast_one]
      rw [hs1, hend] at hz
      exact one_ne_zero (α := ℝ)
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hz)
  have hcont : Continuous fun p : ℝ × ℝ =>
      toNumber (meanSlope u (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2)) :=
    toNumber.continuous.comp ((continuous_meanSlope hu).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨_, hcont⟩ (a₀ := (0, 0)) (Complex.exp_log ((map_ne_zero_iff _ toNumber.injective).2
      (hne 0 _ (Subtype.prop _)))) fun p => (map_ne_zero_iff _ toNumber.injective).2
        (hne _ _ (Subtype.prop _))
  have hl' : ∀ t s, Complex.exp (l (t, s)) =
      toNumber (meanSlope u (t, projIcc (0 : ℝ) 1 zero_le_one s)) := fun t s => congrFun hl (t, s)
  have hc0 : (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) = 0 := congrArg _ (projIcc_left _)
  have hc1 : (projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) = 1 := congrArg _ (projIcc_right _)
  have hright : ∀ t, Complex.exp (l (t, 1)) = Complex.exp 0 := fun t => by
    have h := hm t 1
    rw [one_smul, hend] at h
    rw [hl', hc1, h, toNumber_axis, Complex.exp_zero]
  have htop : ∀ s, Complex.exp (l (1, s)) = Complex.exp 0 := fun s => by
    have h : meanSlope u (1, projIcc (0 : ℝ) 1 zero_le_one s) = axis := by
      rcases eq_or_ne (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) 0 with h | h
      · rw [h, meanSlope_zero]
        have h2 : (fun σ => u (1, σ)) = fun σ : ℝ => σ • axis := funext hone
        rw [h2]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const axis).deriv
      · exact smul_right_injective _ h ((hm 1 _).trans (hone _))
    rw [hl', h, toNumber_axis, Complex.exp_zero]
  refine ⟨l, l.continuous, fun t => by rw [hl', hc0, hv], fun s => hl' 0 s, ?_⟩
  have h2 := sub_eq_of_exp_eq (f := fun t => l (t, 1)) (g := fun _ => 0)
    (l.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const hright 0 1
  have h3 := sub_eq_of_exp_eq (f := fun s => l (1, s)) (g := fun _ => 0)
    (l.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const htop 0 1
  simp only [sub_zero] at h2 h3
  exact h3.trans h2.symm

/-- Two smooth isotopies of the torus to the identity that begin with the same map and fix the
class of the origin turn the image of the first coordinate vector there by the same angle. -/
theorem exists_angles {F F' : ℝ → (FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2)}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => F p.1 p.2))
    (hF' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => F' p.1 p.2))
    (h0 : ∀ t, F t (proj 0) = proj 0) (h0' : ∀ t, F' t (proj 0) = proj 0) (hs : F 0 = F' 0)
    (h1 : F 1 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞)
    (h1' : F' 1 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞) :
    ∃ l l' : ℝ → ℂ, Continuous l ∧ Continuous l' ∧
      (∀ t, Complex.exp (l t) = toNumber (mfderiv (𝓡 2) (𝓡 2) (F t) (proj 0) axis)) ∧
      (∀ t, Complex.exp (l' t) = toNumber (mfderiv (𝓡 2) (𝓡 2) (F' t) (proj 0) axis)) ∧
      l 0 - l 1 = l' 0 - l' 1 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hne : axis ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by simp
  have hd : ∀ f : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2,
      mfderiv (𝓡 2) (𝓡 2) f (proj 0) axis ≠ 0 := fun f h =>
    hne ((f.mfderivToContinuousLinearEquiv hn (proj 0)).injective (h.trans (map_zero _).symm))
  obtain ⟨u, hu, hup, hu0⟩ := exists_axisLift (F := fun t => F t) hF h0
  obtain ⟨u', hu', hup', hu0'⟩ := exists_axisLift (F := fun t => F' t) hF' h0'
  obtain ⟨l, hl, hlt, hls, hl1⟩ := exists_angle (fun t => (F t).mdifferentiable hn _) h0
    (fun t => (F t).toEquiv.injective) (fun q => by rw [h1]; rfl) (fun t => hd (F t)) hu hup hu0
  obtain ⟨l', hl', hlt', hls', hl1'⟩ := exists_angle (fun t => (F' t).mdifferentiable hn _) h0'
    (fun t => (F' t).toEquiv.injective) (fun q => by rw [h1']; rfl) (fun t => hd (F' t)) hu' hup'
    hu0'
  refine ⟨fun t => l (t, 0), fun t => l' (t, 0), hl.comp (continuous_id.prodMk continuous_const),
    hl'.comp (continuous_id.prodMk continuous_const), hlt, hlt', ?_⟩
  have he : (fun σ => u (0, σ)) = fun σ => u' (0, σ) := funext fun σ => by
    have h := sub_eq_of_proj_eq (u := fun r => u (0, r)) (w := fun r => u' (0, r))
      (hu.continuous.comp (continuous_const.prodMk continuous_id))
      (hu'.continuous.comp (continuous_const.prodMk continuous_id))
      (fun r => by rw [hup, hup', hs]) σ 0
    rw [hu0, hu0', sub_zero] at h
    exact sub_eq_zero.1 h
  have hm : ∀ s, meanSlope u (0, s) = meanSlope u' (0, s) := fun s => by
    rw [meanSlope, meanSlope, he]
  have h := sub_eq_of_exp_eq (f := fun s => l (0, s)) (g := fun s => l' (0, s))
    (hl.comp (continuous_const.prodMk continuous_id))
    (hl'.comp (continuous_const.prodMk continuous_id)) (fun s => by rw [hls, hls', hm]) 0 1
  rw [← hl1, ← hl1'] at h
  linear_combination h

/-- **The full turn is not isotopic to the identity while a ray stays**: the diffeomorphism
`fullTurn 1` is the end of the smooth family `fullTurn a`, which begins at the identity and fixes
the class of the origin, but in every smooth isotopy from `fullTurn 1` to the identity that fixes
the class of the origin some stage moves the ray of the first coordinate vector there. -/
theorem not_exists_isotopy_fullTurn :
    ¬ ∃ F : ℝ → (FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => F p.1 p.2) ∧
        (∀ t, F t (proj 0) = proj 0) ∧
        (∀ t, SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) (F t) (proj 0) axis) axis) ∧
        F 0 = fullTurn 1 ∧ F 1 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞ := by
  rintro ⟨F, hF, h0, hr, hs, h1⟩
  have hF' := contMDiff_fullTurn (φ := fun t => 1 - t) (contDiff_const.sub contDiff_id)
  have hs' : F 0 = fullTurn (1 - 0) := by rw [hs, sub_zero]
  have h1' : fullTurn (1 - 1) = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞ := by
    rw [sub_self, fullTurn_zero]
  obtain ⟨l, l', hl, hl', hlt, hlt', he⟩ := exists_angles hF (F' := fun t => fullTurn (1 - t)) hF'
    h0 (fun t => fullTurn_proj_zero _) hs' h1 h1'
  have hre : ∀ t, Complex.exp (l t) = Complex.exp ((l t).re : ℂ) := fun t => by
    have hne : axis ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by simp
    obtain ⟨r, hr0, hr1⟩ := (hr t).exists_nonneg_right hne
    have h3 : toNumber (r • axis) = r := by
      rw [map_smul, toNumber_axis, Complex.real_smul, mul_one]
    have h : Complex.exp (l t) = r := (hlt t).trans ((congrArg toNumber hr1).trans h3)
    have h2 : Real.exp (l t).re = r := by
      rw [← Complex.norm_exp, h, Complex.norm_real, Real.norm_of_nonneg hr0]
    rw [h, ← Complex.ofReal_exp, h2]
  have h2 := sub_eq_of_exp_eq (g := fun t => ((l t).re : ℂ)) hl
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hl)) hre 0 1
  let g : ℝ → ℂ := fun t => 4 * (Complex.log (1 + ((1 - t : ℝ) : ℂ) * Complex.I) -
    Complex.log (1 - ((1 - t : ℝ) : ℂ) * Complex.I))
  have hg : Continuous g := by
    have hc : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
    refine continuous_const.mul (((continuous_const.add hc).clog fun t => ?_).sub
      ((continuous_const.sub hc).clog fun t => ?_)) <;>
    exact Or.inl (by simp)
  have hge : ∀ t, Complex.exp (l' t) = Complex.exp (g t) := fun t => by
    have hp : (1 + ((1 - t : ℝ) : ℂ) * Complex.I) ≠ 0 := fun h => by
      simpa using congrArg Complex.re h
    rw [hlt', toNumber_mfderiv_fullTurn, toNumber_axis, mul_one, turnNumber]
    change _ = Complex.exp (4 * _)
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_sub,
      Complex.exp_log hp, Complex.exp_log (one_sub_mul_I_ne_zero _)]
  have h3 := sub_eq_of_exp_eq hl' hg hge 0 1
  have h4 : (g 0 - g 1).im = 0 := by
    have h5 := congrArg Complex.im (show l 0 - l 1 = ((l 0).re : ℂ) - ((l 1).re : ℂ) by
      linear_combination h2)
    rw [he, show l' 0 - l' 1 = g 0 - g 1 by linear_combination h3] at h5
    simpa using h5
  have h5 : (g 0 - g 1).im = 4 * ((1 + Complex.I).arg - (1 - Complex.I).arg) := by
    simp [g, Complex.log_im]
  have h6 : 0 ≤ (1 + Complex.I).arg := Complex.arg_nonneg_iff.2 (by simp)
  have h7 : (1 - Complex.I).arg < 0 := Complex.arg_neg_iff.2 (by simp)
  linarith

end Manifold.FlatTorus
