/-
Unknowns and equations that are given by functions near a closed orbit, at the ends of surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Flat.LinearStructure
import Canon.Lemmas.EmbeddedContact.Nearby.TubeEndFrames
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeGraph

/-!
# Functions near closed orbits on the ends of surfaces

Functions on the product that are given near a closed orbit give unknowns and equations for the
linearised equation of a surface. At an end at this orbit we compute them.

## Main results

* `SeibergWitten.VortexSurface.isTestField_tubeFunction`: these functions.
* `SeibergWitten.VortexSurface.HasTubeEnd.eventually_mem_image`: the ends lie in the tubes.
* `SeibergWitten.VortexSurface.HasTubeEnd.eventually_norm_graphUnknown_sub_le`: the unknowns and the
  equations at the end.
-/

open Complex EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Filter Manifold Manifold3
open MonopoleFloer SeibergWitten.VortexLine Set
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Coordinates of a linear tube as quaternions. -/
private def tubeQuaternion : ℝ × ℝ × ℂ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.re, x.2.2.im⟩
      map_add' := fun x y => by ext <;> rfl
      map_smul' := fun r x => by ext <;> simp <;> rfl }

private theorem tubeQuaternion_apply (x : ℝ × ℝ × ℂ) :
    (tubeQuaternion x).re = x.1 ∧ (tubeQuaternion x).imI = x.2.1 ∧
      (tubeQuaternion x).imJ = x.2.2.re ∧ (tubeQuaternion x).imK = x.2.2.im :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem inner_tubeQuaternion (x y : ℝ × ℝ × ℂ) :
    ⟪tubeQuaternion x, tubeQuaternion y⟫ =
      x.1 * y.1 + x.2.1 * y.2.1 + (conj x.2.2 * y.2.2).re := by
  simp [Quaternion.inner_def, tubeQuaternion_apply]
  ring

private theorem norm_tubeQuaternion_sq (b : ℂ) :
    ‖tubeQuaternion (b.re, b.im, 0)‖ ^ 2 = ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tubeQuaternion, Complex.sq_norm, normSq_apply]
  simp

/-- The part of a quaternion that is orthogonal to a complex number. -/
private theorem half_smul_eq {c w : ℂ} (hc : c ≠ 0) :
    let h := tubeQuaternion (c.re, c.im, 0)
    let n := tubeQuaternion (0, 0, w)
    (1 / 2 : ℝ) • ((n * h⁻¹ + imQ ![1, 0, 0] * (n * h⁻¹) * imQ ![1, 0, 0]) * h) = n := by
  intro h n
  have h0 : h ≠ 0 := fun h0 => hc (Complex.ext (congrArg (·.re) h0) (congrArg (·.imI) h0))
  have h1 : imQ ![1, 0, 0] * h = h * imQ ![1, 0, 0] := by
    ext <;> simp [h, imQ_re, imQ_imI, imQ_imJ, imQ_imK, tubeQuaternion_apply]
  have h2 : imQ ![1, 0, 0] * n * imQ ![1, 0, 0] = n := by
    ext <;> simp [n, imQ_re, imQ_imI, imQ_imJ, imQ_imK, tubeQuaternion_apply]
  have h3 : imQ ![1, 0, 0] * (n * h⁻¹) * imQ ![1, 0, 0] * h = n := by
    rw [mul_assoc _ _ h, h1, mul_assoc, mul_assoc n, inv_mul_cancel_left₀ h0, ← mul_assoc, h2]
  rw [add_mul, h3, mul_assoc, inv_mul_cancel₀ h0, mul_one, ← two_smul ℝ, smul_smul]
  norm_num

/-- Values of a function with compact support along an ultrafilter. -/
private theorem exists_tendsto_apply {X : Type*} (l : Ultrafilter X) {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hgc : ∃ r, ∀ s t, r ≤ |s| → g (s, t) = 0) {s s' t t' : X → ℝ} {t₀ : ℝ}
    (hs : Tendsto (fun x => s' x - s x) l (𝓝 0)) (ht : Tendsto t l (𝓝 t₀))
    (ht' : Tendsto t' l (𝓝 t₀)) : ∃ w, Tendsto (fun x => g (s x, t x)) l (𝓝 w) ∧
      Tendsto (fun x => g (s' x, t' x)) l (𝓝 w) := by
  obtain ⟨r, hr⟩ := hgc
  rcases l.em fun x => |s x| ≤ r + 1 with h | h
  · obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map s)
      (Ultrafilter.mem_map.2 (h.mono fun x hx => abs_le.1 hx))
    replace hs₀ : Tendsto s l (𝓝 s₀) := hs₀
    refine ⟨g (s₀, t₀), (hg.tendsto _).comp (hs₀.prodMk_nhds ht),
      (hg.tendsto _).comp (Tendsto.prodMk_nhds ?_ ht')⟩
    simpa using hs.add hs₀
  · refine ⟨0, tendsto_const_nhds.congr' (h.mono fun x hx => (hr _ _ ?_).symm),
      tendsto_const_nhds.congr' ?_⟩
    · linarith [not_le.1 hx]
    · filter_upwards [h, hs.norm.eventually_lt_const (norm_zero.trans_lt one_pos)] with x hx hx'
      refine (hr _ _ ?_).symm
      have h3 := abs_sub_abs_le_abs_sub (s x) (s' x)
      rw [Real.norm_eq_abs, abs_sub_comm] at hx'
      linarith [not_le.1 hx]

section Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)
  {q : ℝ × ℂ}

private theorem tubeFunction_eq (g : ℝ × ℝ → ℂ) (t : ℝ) : tubeFunction T g t =
    T.extend fun p => T.cutoff p.2 • tubeQuaternion (0, 0, I * g (t, p.1)) := by
  refine congrArg T.extend (funext fun p => congrArg (T.cutoff p.2 • ·) ?_)
  ext <;> simp [tubeQuaternion_apply]

/-- Tangent vectors in a linear tube. -/
private theorem tubeDeriv_eq (hq : ‖q.2‖ < T.radius) (s : ℝ) (x : ℝ × ℝ × ℂ) :
    tubeDeriv 1 T q x = tangentVector e (s, T q)
      (tubeQuaternion (x.1, x.2.1, x.2.2 - x.2.1 * flow (T.rotation q.1) (T.shear q.1) q.2)) := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (s, q))).hasMFDerivAt.prodMk
    (((LinearTube.contMDiffAt hq).mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, q)
      (hasFDerivAt_snd (𝕜 := ℝ)).hasMFDerivAt)).mfderiv
  refine Eq.trans ?_ (mfderiv_tube T (q := (s, q)) hq x.1 x.2.1 x.2.2)
  refine Eq.trans ?_ (congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L x) h).symm
  exact Prod.ext (one_mul _) rfl

/-- The components of tangent vectors in a linear tube. -/
private def tubeComponents (x : (ℝ × ℂ) × ℝ × ℝ × ℂ) : ℍ[ℝ] :=
  tubeQuaternion (x.2.1, x.2.2.1,
    x.2.2.2 - x.2.2.1 * flow (T.rotation x.1.1) (T.shear x.1.1) x.1.2)

private theorem continuous_tubeComponents : Continuous (tubeComponents T) := by
  have h1 := T.contDiff_rotation.continuous
  have h2 := T.contDiff_shear.continuous
  unfold tubeComponents flow
  exact tubeQuaternion.continuous.comp (by fun_prop)

variable [IsManifold (𝓡 3) ∞ Y]

/-- **Functions near the orbit** are smooth and have compact support. -/
theorem isTestField_tubeFunction [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (T : LinearTube e)
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgp : ∀ s t, g (s, t + T.period) = g (s, t))
    (hgc : ∃ r, ∀ s t, r ≤ |s| → g (s, t) = 0) :
    IsTestField (univ ×ˢ T.image T.radius) (tubeFunction T g) := by
  obtain ⟨r, hr⟩ := hgc
  have hd : 2 * T.radius / 3 < T.radius := by linarith [T.radius_pos]
  set f : ℝ → ℝ × ℂ → ℍ[ℝ] := fun s p => T.cutoff p.2 • tubeQuaternion (0, 0, I * g (s, p.1))
  have hfp (s t : ℝ) (z : ℂ) : f s (t + T.period, z) = f s (t, z) := by simp only [f, hgp]
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => f q.1 q.2 :=
    (T.contDiff_cutoff.comp (by fun_prop)).smul (tubeQuaternion.contDiff.comp
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.mul (hg.comp (by fun_prop))))))
  have hf0 (s : ℝ) (p : ℝ × ℂ) (hp : 2 * T.radius / 3 ≤ ‖p.2‖) : f s p = 0 := by
    simp only [f, T.cutoff_eq_zero hp, zero_smul]
  have h1 : tubeFunction T g = fun s => T.extend (f s) := funext (tubeFunction_eq T g)
  obtain ⟨K, hK, hKT, hK'⟩ := T.exists_isCompact hd
  have h2 : Function.support (fun q : ℝ × Y => tubeFunction T g q.1 q.2) ⊆ Icc (-r) r ×ˢ K := by
    rintro ⟨s, y⟩ hsy
    rw [Function.mem_support, h1] at hsy
    change T.extend (f s) y ≠ 0 at hsy
    obtain ⟨p, hp, rfl⟩ : y ∈ T.image T.radius := by_contra fun hy => hsy (T.extend_eq_zero hy)
    rw [T.extend_apply (hfp s) hp] at hsy
    refine ⟨abs_le.1 (le_of_not_ge fun h => hsy ?_), hK' p (le_of_not_ge fun h => hsy (hf0 s p h))⟩
    simp only [f, hr s p.1 h, mul_zero]
    exact (congrArg _ (map_zero tubeQuaternion)).trans (smul_zero _)
  exact ⟨h1 ▸ contMDiff_extend_tube T he hf hfp hd hf0,
    .of_support_subset_isCompact (isCompact_Icc.prod hK) h2,
    (closure_minimal h2 (isClosed_Icc.prod hK.isClosed)).trans
      (prod_mono (subset_univ _) hKT)⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Functions near the orbit are zero elsewhere. -/
theorem exists_of_tubeFunction_ne_zero {g : ℝ × ℝ → ℂ} {t : ℝ} {y : Y}
    (h : tubeFunction T g t y ≠ 0) : y ∈ T.image T.radius ∧ ∃ s, g (t, s) ≠ 0 := by
  have hy : y ∈ T.image T.radius := by_contra fun hy => h (T.extend_eq_zero hy)
  refine ⟨hy, by_contra fun h0 => h ?_⟩
  obtain ⟨p, hp, rfl⟩ := hy
  have h1 (s : ℝ) : g (t, s) = 0 := not_not.1 fun hs => h0 ⟨s, hs⟩
  refine (T.extend_apply (fun s z => ?_) hp).trans ?_
  · simp only [h1]
  · simp only [h1, zero_im, zero_re, neg_zero]
    exact smul_zero _

private theorem components_tubeDeriv (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hq : ‖q.2‖ < T.radius) (x : ℝ × ℝ × ℂ) :
    components he (T q) (tubeDeriv 1 T q x) = tubeComponents T (q, x) :=
  (congrArg _ (tubeDeriv_eq T hq 0 x)).trans (components_tangentVector he (0, T q) _)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}
  {C : NormalGraph α J (leftMul he v) E}

/-- Unknowns and equations at points of a surface whose planes converge to that of an orbit. -/
private theorem tendsto_graphUnknown (hv : ∀ q, ‖q.2‖ < T.radius → v (T q) = ![1, 0, 0])
    {X : Type*} {l : Filter X} {z : X → C.curve.Domain} {Q : X → ℝ × ℂ}
    {G : X → ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s : ℝ} {b u : ℂ} (hb : b ≠ 0) (hu : ‖u‖ = 1)
    (hQ : Tendsto Q l (𝓝 (s, 0))) (hG : Tendsto G l (𝓝 (cylinderFrame b u)))
    (hj : Tendsto (fun x => fieldJet C.field C.function (z x)) l (𝓝 0))
    (h : ∀ᶠ x in l, z x ∈ C.curve.interior ∧ (C.map (z x)).2 = T (Q x) ∧ ∀ a,
      normalDeriv α J E C.curve C.frame C.field (z x) (C.function (z x)) a =
        tubeDeriv 1 T (Q x) (G x a)) {H : X → ℝ → Y → ℍ[ℝ]} {w : ℂ}
    (hH : Tendsto (fun x => H x (C.map (z x)).1 (C.map (z x)).2) l
      (𝓝 (tubeQuaternion (0, 0, I * w)))) :
    Tendsto (fun x => graphUnknown C (H x) (z x)) l (𝓝 (conj (b * u) * w)) ∧
      Tendsto (fun x => graphEquation C (H x) (z x)) l (𝓝 (‖b‖ ^ 2 * (conj u * w))) := by
  have hr := hQ.snd_nhds.norm.eventually_lt_const (norm_zero.trans_lt T.radius_pos)
  have h1 : ∀ᶠ x in l, ∀ a, components he (C.map (z x)).2
      (normalDeriv α J E C.curve C.frame C.field (z x) (C.function (z x)) a) =
        tubeComponents T (Q x, G x a) := by
    filter_upwards [h, hr] with x hx hxr a
    rw [hx.2.2 a, hx.2.1, components_tubeDeriv T he hxr]
  have h2 {g : X → ℂ × ℂ} {g₀ : ℂ × ℂ} (hg : Tendsto g l (𝓝 g₀)) :
      Tendsto (fun x => tubeComponents T (Q x, G x (g x))) l
        (𝓝 (tubeQuaternion ((b * g₀.1).re, (b * g₀.1).im, u * g₀.2))) := by
    have h3 : Tendsto (fun x => G x (g x)) l (𝓝 (cylinderFrame b u g₀)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (cylinderFrame b u, g₀)).comp
        (hG.prodMk_nhds hg)
    have h4 : tubeComponents T ((s, 0), cylinderFrame b u g₀) =
        tubeQuaternion ((b * g₀.1).re, (b * g₀.1).im, u * g₀.2) := by
      rw [cylinderFrame_apply]
      simp [tubeComponents, flow]
    exact h4 ▸ ((continuous_tubeComponents T).tendsto _).comp (hQ.prodMk_nhds h3)
  have h3 (c : ℂ) : Tendsto (fun x => components he (C.map (z x)).2 (curveDeriv
      (moved E C.curve (frameSection α J C.curve C.frame C.function ())) (z x)
        (C.field (z x) * c))) l (𝓝 (tubeQuaternion ((b * c).re, (b * c).im, 0))) := by
    have h4 := h2 (g₀ := (c, c.re • 0 + c.im • 0)) (tendsto_const_nhds.prodMk_nhds
      ((hj.snd_nhds.fst_nhds.const_smul c.re).add (hj.snd_nhds.snd_nhds.const_smul c.im)))
    rw [smul_zero, smul_zero, add_zero, mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [h, h1] with x hx h5
    rw [C.curveDeriv_mul hx.1]
    exact (h5 _).symm
  have h4 := by simpa only [mul_one] using h3 1
  have h5 := by simpa only [mul_comm _ I] using h3 I
  have h6 : Tendsto (fun x => graphArea C (z x)) l (𝓝 (‖b‖ ^ 2)) := by
    have h7 := (((h4.norm.pow 2).mul (h5.norm.pow 2)).sub ((h4.inner h5 (𝕜 := ℝ)).pow 2)).sqrt
    rw [norm_tubeQuaternion_sq, norm_tubeQuaternion_sq, inner_tubeQuaternion, norm_mul, norm_I,
      one_mul, show b.re * (I * b).re + b.im * (I * b).im + (conj (0 : ℂ) * 0).re = 0 by
        simp [mul_comm b.re], zero_pow two_ne_zero, sub_zero,
      Real.sqrt_mul_self (sq_nonneg _)] at h7
    exact h7
  have h7 : Tendsto (fun x => imQ (v (C.map (z x)).2)) l (𝓝 (imQ ![1, 0, 0])) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [h, hr] with x hx hxr
      rw [hx.2.1, hv _ hxr])
  have h8 (c : ℂ) : Tendsto (fun x => graphNormal C (z x) c) l
      (𝓝 (tubeQuaternion (0, 0, u * c))) := by
    have h9 := h2 (g₀ := (0, c)) tendsto_const_nhds
    rw [mul_zero, zero_re, zero_im] at h9
    have h10 : tubeQuaternion (b.re, b.im, 0) ≠ 0 := by
      rw [← norm_ne_zero_iff, ← pow_ne_zero_iff two_ne_zero, norm_tubeQuaternion_sq]
      simpa using hb
    have h11 := h9.mul (h4.inv₀ h10)
    have h12 := ((h11.add ((h7.mul h11).mul h7)).mul h4).const_smul (1 / 2 : ℝ)
    rw [half_smul_eq hb] at h12
    refine h12.congr' (h1.mono fun x hx => ?_)
    rw [← hx]
    rfl
  have h9 (c : ℂ) : Tendsto (fun x => graphArea C (z x) * ⟪graphNormal C (z x) c,
      imQ (v (C.map (z x)).2) * star (H x (C.map (z x)).1 (C.map (z x)).2)⟫) l
      (𝓝 (‖b‖ ^ 2 * (conj (u * c) * w).re)) := by
    have h10 : imQ ![1, 0, 0] * star (tubeQuaternion (0, 0, I * w)) = tubeQuaternion (0, 0, w) := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, tubeQuaternion_apply]
    have h11 := h6.mul ((h8 c).inner (h7.mul hH.star) (𝕜 := ℝ))
    rw [h10, inner_tubeQuaternion] at h11
    simpa using h11
  refine ⟨?_, ?_⟩
  · have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
    have h10 := isInvertible_cylinderFrame hb hu0
    set η : X → ℍ[ℝ] := fun x => H x (C.map (z x)).1 (C.map (z x)).2 * graphTangent C (z x)
    have h11 : Tendsto η l (𝓝 (tubeQuaternion (0, 0, I * w * conj b))) := by
      have h12 : tubeQuaternion (0, 0, I * w) * tubeQuaternion (b.re, b.im, 0) =
          tubeQuaternion (0, 0, I * w * conj b) := by
        ext <;> simp [tubeQuaternion_apply]
      exact h12 ▸ hH.mul h4
    set φ : X → ℂ := fun x => flow (T.rotation (Q x).1) (T.shear (Q x).1) (Q x).2
    have h12 : Tendsto φ l (𝓝 0) := by
      have h13 : Continuous fun q : ℝ × ℂ => flow (T.rotation q.1) (T.shear q.1) q.2 := by
        have h14 := T.contDiff_rotation.continuous
        have h15 := T.contDiff_shear.continuous
        unfold flow
        fun_prop
      have h14 := (h13.tendsto _).comp hQ
      rw [show flow (T.rotation s) (T.shear s) 0 = 0 by simp [flow]] at h14
      exact h14
    set y : X → ℝ × ℝ × ℂ := fun x => ((η x).re, (η x).imI,
      (η x).imJ + (η x).imK * I + (η x).imI * φ x)
    have h13 : Tendsto y l (𝓝 (0, 0, I * w * conj b)) := by
      have h14 := Quaternion.continuous_re
      have h15 := Quaternion.continuous_imI
      have h16 := Quaternion.continuous_imJ
      have h17 := Quaternion.continuous_imK
      have h18 : Continuous fun x : ℍ[ℝ] × ℂ =>
        (x.1.re, x.1.imI, x.1.imJ + x.1.imK * I + x.1.imI * x.2) := by fun_prop
      have h19 := (h18.tendsto (tubeQuaternion (0, 0, I * w * conj b), 0)).comp
        (h11.prodMk_nhds h12)
      simp only [tubeQuaternion_apply, mul_zero, add_zero, re_add_im] at h19
      exact h19
    have h14 : Tendsto (fun x => (G x).inverse (y x)) l
        (𝓝 ((cylinderFrame b u).inverse (0, 0, I * w * conj b))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (_, _)).comp
        (((h10.1.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hG).prodMk_nhds h13)
    have h15 := (h14.snd_nhds.sub
      (((continuous_re.tendsto _).comp h14.fst_nhds).smul hj.snd_nhds.fst_nhds |>.add
        (((continuous_im.tendsto _).comp h14.fst_nhds).smul hj.snd_nhds.snd_nhds))).const_mul (-I)
    simp only [h10.2, Prod.snd_zero, Prod.fst_zero, smul_zero, add_zero, sub_zero] at h15
    have h16 : -I * (u⁻¹ * (I * w * conj b)) = conj (b * u) * w := by
      rw [Complex.inv_eq_conj hu, map_mul]
      linear_combination -(conj u * conj b * w) * I_mul_I
    rw [h16] at h15
    refine h15.congr' ?_
    obtain ⟨g, hg⟩ := h10.1
    have h17 : ∀ᶠ x in l, (G x).IsInvertible := hG.eventually (hg ▸ g.nhds)
    filter_upwards [h, hr, h17] with x hx hxr hGx
    have h18 : tangentVector e (C.map (z x)) (η x) = normalDeriv α J E C.curve C.frame C.field
        (z x) (C.function (z x)) ((G x).inverse (y x)) := by
      rw [hx.2.2, hGx.self_apply_inverse, tubeDeriv_eq T hxr (C.map (z x)).1, ← hx.2.1]
      refine congrArg _ ?_
      ext <;> simp [tubeQuaternion_apply, y, φ]
    rw [graphUnknown, h18, C.graphQuotient_normalDeriv hx.1]
    rfl
  · have h10 := (equivRealProdCLM.symm.continuous.tendsto _).comp ((h9 1).prodMk_nhds (h9 I))
    have h11 : equivRealProdCLM.symm (‖b‖ ^ 2 * (conj (u * 1) * w).re,
        ‖b‖ ^ 2 * (conj (u * I) * w).re) = ‖b‖ ^ 2 * (conj u * w) := by
      rw [← ofReal_pow]
      refine Complex.ext ?_ ?_
      · rw [re_ofReal_mul, mul_one]
        rfl
      · rw [im_ofReal_mul]
        refine congrArg (‖b‖ ^ 2 * ·) ?_
        simp
        ring
    exact h11 ▸ h10

end Tube

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}
  {C : NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : ι} {m : ℕ} {θ a : ℝ}
  {u : ℝ → ℂ} {p : C.curve.Domain} (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
  (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (h : HasTubeEnd C (T i) (m * (T i).period) θ a u p)

include hP hα hn hJ h

/-- Unknowns and equations at points that converge to the puncture. -/
private theorem HasTubeEnd.exists_tendsto {X : Type*} {l : Filter X} {z : X → C.curve.Domain}
    (hz : Tendsto z l (𝓝[≠] p)) {t : ℝ}
    (ht : Tendsto (fun x => (endCoordinate C.curve p (C.side p) (z x)).im) l (𝓝 t)) :
    let c := m * (T i).period
    ∃ Q : X → ℝ × ℂ, Tendsto Q l (𝓝 (c * t + θ, 0)) ∧ (∀ᶠ x in l, (C.map (z x)).2 = T i (Q x)) ∧
      ∀ (H : X → ℝ → Y → ℍ[ℝ]) (g : X → ℂ) (w : ℂ), Tendsto g l (𝓝 w) →
        Tendsto (fun x => H x (C.map (z x)).1 (C.map (z x)).2) l
          (𝓝 (tubeQuaternion (0, 0, I * w))) →
        Tendsto (fun x => endTurn C.curve p (C.side p) (C.turn p) (z x) *
          graphUnknown C (H x) (z x) -
            conj (u (endCoordinate C.curve p (C.side p) (z x)).im) * c * g x) l (𝓝 0) ∧
        Tendsto (fun x => graphEquation C (H x) (z x) -
          c * (conj (u (endCoordinate C.curve p (C.side p) (z x)).im) * c * g x)) l (𝓝 0) := by
  intro c
  obtain ⟨ρ, H₀, B, hΨ, -⟩ := hP.exists_isContactTube i
  have hp := h.mem_punctures
  have hτ := (T i).period_pos
  have hm : 0 < m := (h.isTubeEnd.isEnd hΨ hτ hp).1
  have hc : 0 < c := by positivity
  have hf : Tendsto C.function (𝓝[≠] p) (𝓝 0) := (continuous_fst.tendsto _).comp h.tendsto_fieldJet
  have hJT (t : ℝ) := (T i).apply_mfderiv_of_leftMul_eq (P.isLocalFrameOn 0)
    ((hP.isAdapted i).field_eq (t, 0) (norm_zero.trans_lt (T i).radius_pos)) (R.structure_eq i t)
  obtain ⟨hu, -, hu1⟩ := h.isTubeEnd.contDiff_frame hα hn hJ C.isFramedCurve hΨ hτ
    hJT hp
  obtain ⟨Q, G, hQ, hG, hQG⟩ := h.isTubeEnd.exists_tubePlanes hα hn hJ C.isFramedCurve hΨ hτ
    hJT hp R.isLocalAddition hf t
  have hF : Tendsto z l
      (𝓝[≠] p ⊓ comap (fun z => (endCoordinate C.curve p (C.side p) z).im) (𝓝 t)) :=
    tendsto_inf.2 ⟨hz, tendsto_comap_iff.2 ht⟩
  have hQ' : Tendsto (fun x => Q (z x)) l (𝓝 (c * t + θ, 0)) := hQ.comp hF
  have hzi : ∀ᶠ x in l, z x ∈ C.curve.interior :=
    have := C.t2Space
    hz.eventually (eventually_mem_interior p)
  have hQG' := hF.eventually hQG
  refine ⟨fun x => Q (z x), hQ', hQG'.mono fun x hx => hx.1, fun H g w hg hH => ?_⟩
  set E := exp (2 * Real.pi * C.turn p * t * I)
  have hE1 : conj E * E = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_exp]
    simp
  have hE : Tendsto (fun x => endTurn C.curve p (C.side p) (C.turn p) (z x)) l (𝓝 E) :=
    ((ht.ofReal.const_mul _).mul_const I).cexp
  have hcE : (c : ℂ) * E ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hc.ne') (exp_ne_zero _)
  obtain ⟨h1, h2⟩ := tendsto_graphUnknown (T i) (hP.isAdapted i).field_eq hcE (hu1 t) hQ'
    (hG.comp hF) (h.tendsto_fieldJet.comp hz)
    (hzi.mp (hQG'.mono fun x h3 h4 => ⟨h4, h3⟩)) hH
  have h3 : Tendsto (fun x => conj (u (endCoordinate C.curve p (C.side p) (z x)).im) * c * g x) l
      (𝓝 (conj (u t) * c * w)) :=
    (((continuous_conj.comp hu.continuous).tendsto t |>.comp ht).mul_const _).mul hg
  refine ⟨?_, ?_⟩
  · convert (hE.mul h1).sub h3 using 2
    simp only [map_mul, conj_ofReal]
    linear_combination (-conj (u t) * c * w) * hE1
  · convert h2.sub (h3.const_mul (c : ℂ)) using 2
    rw [← conj_mul', map_mul, conj_ofReal]
    linear_combination (-c * c * conj (u t) * w) * hE1

/-- The end has a positive multiplicity, and its frame turns smoothly. -/
theorem HasTubeEnd.contDiff_frame :
    0 < m ∧ ContDiff ℝ ∞ u ∧ Function.Periodic u 1 ∧ ∀ t, ‖u t‖ = 1 := by
  obtain ⟨ρ, H, B, hΨ, -⟩ := hP.exists_isContactTube i
  have hp := h.mem_punctures
  have hτ := (T i).period_pos
  exact ⟨(h.isTubeEnd.isEnd hΨ hτ hp).1, h.isTubeEnd.contDiff_frame hα hn hJ C.isFramedCurve hΨ hτ
    (fun t => (T i).apply_mfderiv_of_leftMul_eq (P.isLocalFrameOn 0) ((hP.isAdapted i).field_eq
      (t, 0) (norm_zero.trans_lt (T i).radius_pos)) (R.structure_eq i t)) hp⟩

/-- The end lies in the tube. -/
theorem HasTubeEnd.eventually_mem_image :
    ∀ᶠ z in 𝓝[≠] p, (C.map z).2 ∈ (T i).image (T i).radius := by
  refine mem_iff_ultrafilter.2 fun l hl => ?_
  obtain ⟨t, -, ht⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (l.map fun z => (endCoordinate C.curve p (C.side p) z).im)
    (Ultrafilter.mem_map.2 (univ_mem' fun z => im_endCoordinate_mem C.curve p (C.side p) z))
  obtain ⟨Q, hQ, hCQ, -⟩ := h.exists_tendsto hP hα hn hJ (z := id) hl ht
  filter_upwards [hCQ, hQ.snd_nhds.norm.eventually_lt_const
    (norm_zero.trans_lt (T i).radius_pos)] with z hz hzr using ⟨Q z, hzr, hz.symm⟩

/-- Unknowns and equations that are given by functions near the orbit, along an ultrafilter. -/
private theorem HasTubeEnd.tendsto_tubeFunction {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hgp : ∀ s t, g (s, t + (T i).period) = g (s, t)) (hgc : ∃ r, ∀ s t, r ≤ |s| → g (s, t) = 0)
    {X : Type*} {l : Ultrafilter X} {z : X → C.curve.Domain} (hz : Tendsto z l (𝓝[≠] p))
    (b : X → ℝ) :
    let c := m * (T i).period
    let ζ (x : X) := endCoordinate C.curve p (C.side p) (z x)
    let f (x : X) := conj (u (ζ x).im) * c * g (c * (ζ x).re + a - b x, c * (ζ x).im + θ)
    let H (x : X) (t : ℝ) := tubeFunction (T i) g (t - b x)
    Tendsto (fun x => endTurn C.curve p (C.side p) (C.turn p) (z x) * graphUnknown C (H x) (z x) -
        f x) l (𝓝 0) ∧ Tendsto (fun x => graphEquation C (H x) (z x) - c * f x) l (𝓝 0) := by
  intro c ζ f H
  obtain ⟨t, -, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map fun x => (ζ x).im)
    (Ultrafilter.mem_map.2 (univ_mem' fun x => im_endCoordinate_mem C.curve p (C.side p) (z x)))
  replace ht : Tendsto (fun x => (ζ x).im) l (𝓝 t) := ht
  obtain ⟨Q, hQ, hCQ, hH⟩ := h.exists_tendsto hP hα hn hJ hz ht
  obtain ⟨w, h1, h2⟩ : ∃ w,
      Tendsto (fun x => g (c * (ζ x).re + a - b x, c * (ζ x).im + θ)) l (𝓝 w) ∧
        Tendsto (fun x => g ((C.map (z x)).1 - b x, (Q x).1)) l (𝓝 w) := by
    refine exists_tendsto_apply l hg hgc ?_ ((ht.const_mul c).add_const θ) hQ.fst_nhds
    have h1 := (h.tendsto_height.comp hz).sub_const a
    rw [sub_self] at h1
    refine h1.congr fun x => ?_
    simp only [Function.comp_apply, ζ]
    ring
  refine hH H _ w h1 ?_
  have h0 : Tendsto (fun _ => (0 : ℝ)) (l : Filter X) (𝓝 0) := tendsto_const_nhds
  have h3 := (tubeQuaternion.continuous.tendsto (0, 0, I * w)).comp
    (h0.prodMk_nhds (h0.prodMk_nhds (h2.const_mul I)))
  refine h3.congr' ?_
  have h4 := (T i).radius_pos
  filter_upwards [hCQ, hQ.snd_nhds.norm.eventually_lt_const
    (norm_zero.trans_lt (show 0 < (T i).radius / 3 by positivity))] with x hx hxr
  have h5 := (T i).extend_apply (f := fun p : ℝ × ℂ => (T i).cutoff p.2 •
    tubeQuaternion (0, 0, I * g ((C.map (z x)).1 - b x, p.1))) (fun s w => by simp only [hgp])
    (p := Q x) (by linarith)
  rw [(T i).cutoff_eq_one hxr.le, one_smul, ← tubeFunction_eq, ← hx] at h5
  exact h5.symm

/-- **Unknowns and equations that are given by functions near the orbit.** -/
theorem HasTubeEnd.eventually_norm_graphUnknown_sub_le {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgp : ∀ s t, g (s, t + (T i).period) = g (s, t)) (hgc : ∃ r, ∀ s t, r ≤ |s| → g (s, t) = 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝[≠] p, ∀ b : ℝ,
      let c := m * (T i).period
      let ζ := endCoordinate C.curve p (C.side p) z
      let f := conj (u ζ.im) * c * g (c * ζ.re + a - b, c * ζ.im + θ)
      let H (t : ℝ) := tubeFunction (T i) g (t - b)
      ‖endTurn C.curve p (C.side p) (C.turn p) z * graphUnknown C H z - f‖ ≤ ε ∧
        ‖graphEquation C H z - c * f‖ ≤ ε := by
  suffices h1 : ∀ᶠ x : C.curve.Domain × ℝ in comap Prod.fst (𝓝[≠] p),
      let c := m * (T i).period
      let ζ := endCoordinate C.curve p (C.side p) x.1
      let f := conj (u ζ.im) * c * g (c * ζ.re + a - x.2, c * ζ.im + θ)
      let H (t : ℝ) := tubeFunction (T i) g (t - x.2)
      ‖endTurn C.curve p (C.side p) (C.turn p) x.1 * graphUnknown C H x.1 - f‖ ≤ ε ∧
        ‖graphEquation C H x.1 - c * f‖ ≤ ε from
    (eventually_comap.1 h1).mono fun z hz b => hz (z, b) rfl
  refine mem_iff_ultrafilter.2 fun l hl => ?_
  obtain ⟨h1, h2⟩ := h.tendsto_tubeFunction hP hα hn hJ hg.continuous hgp hgc
    (tendsto_iff_comap.2 hl) Prod.snd
  have h3 : ‖(0 : ℂ)‖ < ε := norm_zero.trans_lt hε
  exact (h1.norm.eventually_le_const h3).and (h2.norm.eventually_le_const h3)

end SeibergWitten.VortexSurface
