/-
A function that cuts out a knot of the sphere and is the disc coordinate of a zero-framed tube.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.CutOut
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.Solvable.CapTube

/-!
# Functions cutting out a knot in a zero-framed tube

A defining function of a knot is `w e^{ikt}` in some tube.  Moved by an ambient diffeomorphism it
becomes, for every oriented tube, a twisted disc coordinate, and the twist is the winding of its
phase along the parallel, so it vanishes for a zero-framed tube.

## Main results

* `FarTopology.CG.exists_tubeFunction`: the function.
* `FarTopology.CG.exists_cutOut_tubeFunction`: the same with the data of a cut-out knot.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology Real unitInterval

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {K : Link (𝓡 3) Sphere₃ 1}

/-- In any oriented tube some defining function is a twisted disc coordinate on the disc of
radius two. -/
theorem exists_twistedTubeFunction (T : Tube K)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (g : Sphere₃ → ℂ) (j : ℤ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧
      (∀ y, g y = 0 ↔ y ∈ K.carrier) ∧
      ∀ t w, ‖w‖ < 2 → g (T 0 (t, w)) = w * Complex.exp (j * t * Complex.I) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨C⟩ := CutOut.nonempty K
  have hB := Tube.scale_preservesOrientation ho (show (0 : ℝ) < 4 by norm_num)
  obtain ⟨Ξ, -, hΞ⟩ := C.T.exists_diffeomorph_twist_sphere _ C.preserves hB
  set m : ℤ := ((T.scale 4 (by norm_num)).corePair 0).sphereLinkingNumber 0 1 -
    (C.T.corePair 0).sphereLinkingNumber 0 1 with hm
  have hback : ∀ t w, ‖w‖ ≤ 1 →
      Ξ.symm (T 0 (t, 4 * w)) = C.T 0 (t, Complex.exp (m * t * Complex.I) * w) := fun t w hw => by
    have h := hΞ 0 t w hw
    rw [Tube.scale_apply, Tube.twist_apply, ← hm, show ((4 : ℝ) : ℂ) = 4 by norm_num] at h
    rw [← h, Ξ.symm_apply_apply]
  refine ⟨fun y => 4 * C.g (Ξ.symm y), m + C.k, ?_, fun y => ?_, fun t w hw => ?_⟩
  · exact (contDiff_const.mul C.contDiff).contMDiff.comp
      (contMDiff_coe_sphere.comp Ξ.symm.contMDiff)
  · rw [mul_eq_zero, or_iff_right (by norm_num), C.zero_iff]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := C.exists_eq_core h
      have e := hΞ 0 t 0 (by simp)
      rw [Tube.twist_apply, mul_zero, ht, Ξ.apply_symm_apply, Tube.core] at e
      exact mem_iUnion.2 ⟨0, t, e.symm⟩
    · intro h
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have e := hback t 0 (by simp)
      rw [mul_zero, mul_zero, T.core, C.T.core] at e
      rw [e]
      exact mem_iUnion.2 ⟨0, t, rfl⟩
  · have hw4 : ‖w / 4‖ < 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have e := hback t (w / 4) (by linarith)
    rw [mul_div_cancel₀ w (by norm_num)] at e
    have hn : ‖Complex.exp (m * t * Complex.I) * (w / 4)‖ < 1 / 2 := by
      rw [norm_mul, show (m : ℂ) * t * Complex.I = ((m * t : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hw4
    show 4 * C.g (Ξ.symm (T 0 (t, w)) : EuclideanSpace ℝ (Fin 4)) = _
    rw [e, C.near_core t _ hn, mul_right_comm (Complex.exp _) (w / 4), ← Complex.exp_add]
    push_cast
    ring_nf

/-- **The disc coordinate of a zero-framed tube extends to a function cutting out the knot.** -/
theorem exists_tubeFunction (T : Tube K) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ g : Sphere₃ → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ y, g y = 0 ↔ y ∈ K.carrier) ∧
      (∀ y ∈ K.carrier, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y)) ∧
      ∀ t w, ‖w‖ ≤ 1 → g (T 0 (t, w)) = w := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨g, j, hg, hg0, hgT⟩ := exists_twistedTubeFunction T ho
  have hne : ∀ x : ↥(range (K 0))ᶜ, g x ≠ 0 := fun x hx => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hg0 _).1 hx)
    exact x.2 ⟨s, by rw [← hs, Subsingleton.elim i 0]⟩
  let u : C(↥(range (K 0))ᶜ, Circle) := ⟨fun x => Complex.circleArg (g x),
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := Complex.circleArg)
      (f := fun x : ↥(range (K 0))ᶜ => g x) (Complex.continuousAt_circleArg (hne x))
      (hg.continuous.comp continuous_subtype_val).continuousAt⟩
  -- the twist is the winding along the parallel
  let w : FundamentalGroup ↥(range (K 0))ᶜ (T.framingBase 0) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (u _)).toMonoidHom.comp (FundamentalGroup.map u _)
  have hw : w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0))) = 1 := by
    rw [← Abelianization.lift_apply_of w, show Abelianization.of _ = (1 : Abelianization _) from
      hT 0, map_one]
  have hj : j = 0 := by
    have h := (Circle.fundamentalGroupEquiv_apply_eq_iff ((T.parallelLoop 0).map u.continuous)
      ⟨fun s : I => 2 * π * j * s, by fun_prop⟩ (fun s => ?_) 0).1 hw
    · simpa [Real.pi_ne_zero] using h
    · show Circle.exp (2 * π * j * s) = Complex.circleArg (g (T 0 (2 * π * s, 1)))
      rw [hgT _ _ (by norm_num), one_mul, ← Complex.circleArg_coe (Circle.exp (2 * π * j * s)),
        Circle.coe_exp]
      congr 1
      push_cast
      ring_nf
  subst hj
  have hgT' : ∀ t w, ‖w‖ < 2 → g (T 0 (t, w)) = w := fun t w hw => by simp [hgT t w hw]
  refine ⟨g, hg, hg0, fun y hy => ?_, fun t w hw => hgT' t w (by linarith)⟩
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hy
  obtain rfl : i = 0 := Subsingleton.elim _ _
  let k : ℂ → Sphere₃ := fun z => T 0 (θ, z)
  have hk : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k :=
    (T.contMDiff 0).comp (contMDiff_const.prodMk contMDiff_id)
  have hk0 : k 0 = K 0 θ := T.core 0 θ
  have hev : (g ∘ k) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [ball_mem_nhds (0 : ℂ) two_pos] with z hz
    exact hgT' θ z (mem_ball_zero_iff.1 hz)
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ k) 0 =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_id
  rw [mfderiv_comp (I' := 𝓡 3) (0 : ℂ) (hg.mdifferentiable (by simp) _)
    (hk.mdifferentiable (by simp) _), hk0] at hd
  exact fun z => ⟨_, (DFunLike.congr_fun hd z :)⟩

/-- **A knot is cut out by a function that is the disc coordinate of a zero-framed tube.** -/
theorem exists_cutOut_tubeFunction (T : Tube K) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ C : CutOut K, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y : Sphere₃ => C.g y) ∧
      (∀ y ∈ K.carrier, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y : Sphere₃ => C.g y) y)) ∧
      ∀ t w, ‖w‖ ≤ 1 → C.g (T 0 (t, w) : EuclideanSpace ℝ (Fin 4)) = w := by
  obtain ⟨g, hg, hg0, hgd, hgT⟩ := exists_tubeFunction T hT ho
  obtain ⟨G, hG, hGx⟩ := exists_contDiff_extend_sphere hg
  have hne : ∀ x : K.complement, G (x : Sphere₃) ≠ 0 := fun x h => by
    rw [hGx, hg0] at h
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exact (K.mem_complement x.1).1 x.2 i t ht
  let u : C(↥K.complement, Circle) := ⟨fun x => Complex.circleArg (G (x : Sphere₃)),
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := Complex.circleArg)
      (f := fun x : ↥K.complement => G (x : Sphere₃)) (Complex.continuousAt_circleArg (hne x))
      (hG.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousAt⟩
  have hfun : (fun y : Sphere₃ => G y) = g := funext hGx
  refine ⟨⟨G, T, 0, u, hG, fun x => by rw [hGx, hg0], ho,
    fun t w hw => by rw [hGx, hgT t w (by linarith)]; simp,
    fun x => by simp only [u, ContinuousMap.coe_mk]; exact Complex.coe_circleArg (hne x),
    K.map_meridian_eq_of_tube u T ho ?_⟩, hfun.symm ▸ hg, hfun.symm ▸ hgd,
    fun t w hw => (hGx _).trans (hgT t w hw)⟩
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff ((T.torusLoop 0 1 0).map u.continuous)
    ⟨fun s : I => 2 * π * s, by fun_prop⟩ (fun s => ?_) 1).2 (by simp)
  show Circle.exp (2 * π * s) = Complex.circleArg (G ((T.torusLoop 0 1 0 s).1 : Sphere₃))
  rw [hGx, show ((T.torusLoop 0 1 0 s).1 : Sphere₃) = T 0 (0, (Circle.exp (2 * π * s) : ℂ)) by
    simp [Tube.torusLoop, Circle.coe_exp], hgT _ _ (Circle.norm_coe _).le, Complex.circleArg_coe]

end FarTopology.CG
