/-
The two-form of the zeros of a path of spinors along the slices.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormComponents
import Canon.Lemmas.SeibergWitten.LargeField.LineCovariant
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists

/-!
# The two-form of the zeros along the slices

The part `α` of a path of spinors over `ℝ × Y` is a section of a complex line bundle. Its phase is
defined where `α` is long. So along the slices the two-form of the zeros of `α` is the difference of
the derivative of the phase and the connection, up to the exterior derivative, and the curvature of
the line bundle is half the curvature of the path, up to a fixed two-form.

## Main definition

* `SeibergWitten.LargeField.phaseForm he u v z t`: the derivative of the phase of `α` along the
  slice at the time `t`, cut off near the zeros.

## Main result

* `SeibergWitten.LargeField.exists_four_pi_mul_apply_eq`: the two-form of the zeros.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace ComplexConjugate Topology Matrix
open Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

/-- The derivative of the phase of a section of a complex line, in terms of the real product. -/
theorem im_conj_mul_spinorInner {v n : Fin 3 → ℝ} {q ψ : ℍ[ℝ]} (hn : n ⬝ᵥ n = 1) (hq1 : ‖q‖ = 1)
    (hq : imQ v * q = q * imQ n) (hψ : imQ v * ψ = ψ * imQ n) (φ : ℍ[ℝ]) :
    (conj (spinorInner n ψ q) * spinorInner n φ q).im = ⟪φ * imQ n, ψ⟫ := by
  have h1 := eq_inner_smul_sub hn hq1 hq hψ
  have h2 : ⟪φ * imQ n, q * imQ n⟫ = ⟪φ, q⟫ := by
    rw [inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, inner_neg_right,
      neg_neg]
  conv_rhs => rw [h1, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h2]
  rw [spinorInner_eq, spinorInner_eq]
  simp
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (v : Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y)

/-- The derivative of the phase of the part `α` along the slices, cut off near its zeros. -/
def phaseForm (t : ℝ) (y : Y) (k : Fin 3) : ℝ :=
  cutInverse (‖alphaPath he u v z t y‖ ^ 2) *
    phaseDeriv he u (fun t => (z t).1) (alphaPath he u v z) (some k) t y

variable {he u v z} (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hdir hv in
theorem isSmoothFunctionFamily_phaseForm (hz : MonopoleFloer.IsSmoothFamily z) :
    IsSmoothFunctionFamily (phaseForm he u v z) := by
  have h1 := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz
  refine contMDiff_pi_space.2 fun k => ?_
  exact (contDiff_cutInverse.contMDiff.comp (isSmoothFunctionFamily_norm_sq h1)).mul
    (isSmoothFunctionFamily_phaseDeriv hdir (a := fun t => (z t).1) hz.1 h1 (some k))

include hdir hv in
theorem isSmoothFunctionFamily_add_phaseForm (hz : MonopoleFloer.IsSmoothFamily z) :
    IsSmoothFunctionFamily fun t => (z t).1 + (-2 : ℝ) • phaseForm he u v z t :=
  ContMDiff.add (f := fun p : ℝ × Y => (z p.1).1 p.2) hz.1
    ((isSmoothFunctionFamily_phaseForm hdir hv hz).const_smul (-2))

variable {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]} {W : Set (ℂ × ℂ)} {p : ℂ × ℂ} {t : ℝ}

include hdir hn hv hv1 in
/-- The one-form of the part `α` along a slice. -/
theorem sectionForm_line (hz : MonopoleFloer.IsSmoothFamily z) (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (ht : ∀ p ∈ W, (Φ p).1 = t)
    (hq : ContDiffOn ℝ ∞ q W)
    (hq1 : ∀ p ∈ W, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))
    (hp : p ∈ W) :
    sectionForm (lineCoordinate he u v z Φ q) (lineConnection he u (fun t => (z t).1) Φ q) p =
      -lineConnection he u (fun t => (z t).1 + (-2 : ℝ) • phaseForm he u v z t) Φ q p := by
  have hWp := hW.mem_nhds hp
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz
  have hαv : imQ (v (Φ p).2) * alphaPath he u v z (Φ p).1 (Φ p).2 =
      alphaPath he u v z (Φ p).1 (Φ p).2 * imQ (direction he u (Φ p).2) :=
    imQ_mul_alphaPart (hv1 _) (hn _)
  have h0 (x : ℂ × ℂ) : boxComponent he Φ p none x = 0 := by
    have h1 : (fun q => (Φ q).1) =ᶠ[𝓝 p] fun _ => t := Filter.eventually_of_mem hWp ht
    simp [boxComponent, h1.fderiv_eq]
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 := covariantDeriv_spinorInner (a := fun t => (z t).1) hdir hn hα hαv
    ((hΦ.contMDiffAt hWp).mdifferentiableAt (by simp)) ((hq.contDiffAt hWp).differentiableAt
      (by simp)) (Filter.eventually_of_mem hWp fun p hp => (hq1 p hp).1) (hq1 p hp).2 x
  rw [sectionForm_apply, norm_lineCoordinate hn hv1 (hq1 p hp)]
  rw [lineConnection_eq_add (a := fun t => (z t).1) hn (hq1 p hp).1, lineConnection_eq_add
    (a := fun t => (z t).1 + (-2 : ℝ) • phaseForm he u v z t) hn (hq1 p hp).1]
  have h3 : (conj (lineCoordinate he u v z Φ q p) * covariantDeriv
      (lineConnection he u (fun t => (z t).1) Φ q) (lineCoordinate he u v z Φ q) p x).im =
        ∑ k, boxComponent he Φ p (some k) x *
          phaseDeriv he u (fun t => (z t).1) (alphaPath he u v z) (some k) (Φ p).1 (Φ p).2 := by
    refine (congrArg (fun w => (conj (lineCoordinate he u v z Φ q p) * w).im) h1).trans ?_
    rw [lineCoordinate, im_conj_mul_spinorInner (hn _) (hq1 p hp).1 (hq1 p hp).2 hαv,
      Fintype.sum_option, h0, zero_smul, zero_add, Finset.sum_mul, sum_inner]
    simp only [smul_mul_assoc, real_inner_smul_left, phaseDeriv]
  rw [h3]
  simp [phaseForm, Fin.sum_univ_three]
  ring

include hdir hn hv hv1 in
/-- The two-form of the zeros along a slice. -/
theorem exists_forall_apply_eq [CompactSpace Y] [T2Space Y] (y : Y) : ∃ B : Fin 3 → ℝ, ∀ z,
    MonopoleFloer.IsSmoothFamily z → ∀ τ, IsWindingForm he u v z τ → ∀ t k,
      4 * Real.pi * τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)] =
        B k - MonopoleFloer.starCurvature he u ((z t).1 + (-2 : ℝ) • phaseForm he u v z t) y k := by
  obtain ⟨Φ₀, U, hU, hΦ₀, p, hp, hpy, hs⟩ := exists_surjective_boxDeriv ((0 : ℝ), y)
  obtain rfl : (Φ₀ p).2 = y := congrArg Prod.snd hpy
  obtain ⟨W, q, hW, hpW, hWU, hq, hq1⟩ := exists_line_section (he := he) (u := u) hdir hn hv hv1 hU
    hΦ₀ hp
  choose x hx using fun k => hs (0, e k (Φ₀ p).2)
  let Φ (t : ℝ) (p : ℂ × ℂ) : ℝ × Y := (t, (Φ₀ p).2)
  have hΦ (t : ℝ) : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Φ t) W :=
    contMDiffOn_const.prodMk ((contMDiff_snd.comp_contMDiffOn hΦ₀).mono hWU)
  have hx' (t : ℝ) (k : Fin 3) : boxDeriv (Φ t) p (x k) = (0, e k (Φ₀ p).2) := by
    have h1 := congrArg Prod.snd (hx k)
    have h2 : fderiv ℝ (fun _ : ℂ × ℂ => t) p (x k) = 0 := by simp
    exact Prod.ext h2 h1
  refine ⟨fun k => MonopoleFloer.starCurvature he u 0 (Φ₀ p).2 k - 2 * connectionCurvature
    (lineConnection he u 0 (Φ 0) q) p (x (k + 1)) (x (k + 2)), fun z hz τ hτ t k => ?_⟩
  have hq1' (p) (hp : p ∈ W) :
      ‖q p‖ = 1 ∧ imQ (v (Φ t p).2) * q p = q p * imQ (direction he u (Φ t p).2) := hq1 p hp
  set a := fun t => (z t).1 + (-2 : ℝ) • phaseForm he u v z t
  have ha : IsSmoothFunctionFamily a := isSmoothFunctionFamily_add_phaseForm hdir hv hz
  have h1 : sectionForm (lineCoordinate he u v z (Φ t) q)
      (lineConnection he u (fun t => (z t).1) (Φ t) q) =ᶠ[𝓝 p]
        fun p => -lineConnection he u a (Φ t) q p :=
    Filter.eventually_of_mem (hW.mem_nhds hpW) fun p hp =>
      sectionForm_line hdir hn hv hv1 hz hW (hΦ t) (fun _ _ => rfl) hq hq1' hp
  have h2 := windingForm_apply (((contDiffOn_sectionForm hW
    (contDiffOn_lineCoordinate hdir (hΦ t) hq hv hz) (contDiffOn_lineConnection (he := he)
      (a := fun t => (z t).1) hdir hW (hΦ t) hq hz.1)).contDiffAt
        (hW.mem_nhds hpW)).differentiableAt (by simp)) (x (k + 1)) (x (k + 2))
  have h3 : fderiv ℝ (sectionForm (lineCoordinate he u v z (Φ t) q)
      (lineConnection he u (fun t => (z t).1) (Φ t) q)) p =
        -fderiv ℝ (lineConnection he u a (Φ t) q) p :=
    h1.fderiv_eq.trans fderiv_neg
  have h4 := connectionCurvature_lineConnection hdir hn ha hW (hΦ t) hq
    (fun p hp => (hq1 p hp).1) hpW (x (k + 1)) (x (k + 2))
  have h5 : boxForm (Φ t) τ p ![x (k + 1), x (k + 2)] =
      τ (t, (Φ₀ p).2) ![(0, e (k + 1) (Φ₀ p).2), (0, e (k + 2) (Φ₀ p).2)] :=
    congrArg (τ (t, (Φ₀ p).2)) (funext (Fin.forall_fin_two.2 ⟨hx' t (k + 1), hx' t (k + 2)⟩))
  have h7 (i : Option (Fin 3)) (k : Fin 3) :
      boxComponent he (Φ t) p i (x k) = if i = some k then 1 else 0 := by
    cases i with
    | none => exact congrArg Prod.fst (hx' t k)
    | some i =>
      have h8 : (he.toBasisAt (mem_univ (Φ₀ p).2)).equivFun (e k (Φ₀ p).2) i =
          if i = k then 1 else 0 := by
        rw [← he.toBasisAt_coe (mem_univ (Φ₀ p).2) k, Module.Basis.equivFun_self]
        simp [eq_comm]
      refine (congrArg (fun w => (he.toBasisAt (mem_univ (Φ₀ p).2)).equivFun w.2 i)
        (hx' t k)).trans (h8.trans ?_)
      simp
  simp only [h7, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h4
  have h8 : pathCurvature he u a (some (k + 1)) (some (k + 2)) (Φ t p).1 (Φ t p).2 =
      MonopoleFloer.starCurvature he u (a t) (Φ₀ p).2 k := rfl
  have h9 : pathCurvature he u 0 (some (k + 1)) (some (k + 2)) (Φ t p).1 (Φ t p).2 =
      MonopoleFloer.starCurvature he u 0 (Φ₀ p).2 k := rfl
  have h10 : lineConnection he u 0 (Φ t) q = lineConnection he u 0 (Φ 0) q := rfl
  rw [h3] at h2
  rw [h8, h9, h10, connectionCurvature] at h4
  rw [← h5, hτ (Φ t) q W hW (hΦ t) hq hq1' p hpW]
  simp only [_root_.neg_apply] at h2
  linarith

include hdir hn hv hv1 in
/-- **The two-form of the zeros along the slices** is minus the curvature plus the exterior
derivative of the phase of `α`, up to a two-form that does not depend on the path. -/
theorem exists_four_pi_mul_apply_eq [CompactSpace Y] [T2Space Y] : ∃ B : Y → Fin 3 → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ B ∧ ∀ z, MonopoleFloer.IsSmoothFamily z → ∀ τ,
      IsWindingForm he u v z τ → ∀ t y k,
        4 * Real.pi * τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)] =
          B y k - MonopoleFloer.starCurvature he u (z t).1 y k +
            2 * frameCurl he (fun k y => phaseForm he u v z t y k) k y := by
  choose B hB using exists_forall_apply_eq (he := he) (u := u) hdir hn hv hv1
  refine ⟨B, ?_, fun z hz τ hτ t y k => ?_⟩
  · have hz : MonopoleFloer.IsSmoothFamily fun _ : ℝ => (0 : MonopoleFloer.Field Y) :=
      ⟨contMDiff_const, contMDiff_const⟩
    obtain ⟨τ, hτ⟩ := exists_isWindingForm (he := he) (u := u) hdir hn hv hz
    refine contMDiff_pi_space.2 fun k => ?_
    have h1 : (fun y => B y k) = fun y => 4 * Real.pi *
        τ (0, y) ![(0, e (k + 1) y), (0, e (k + 2) y)] + MonopoleFloer.starCurvature he u
          (0 + (-2 : ℝ) • phaseForm he u v (fun _ => 0) 0) y k :=
      funext fun y => by rw [hB y _ hz τ hτ]; simp
    have h2 := contMDiff_apply_of_boxForm (fun Φ W hW hΦ =>
      (hτ.contDiffOn_boxForm hdir hn hv hv1 hz hW hΦ).1) 0 0
        (contMDiff_totalSpace_of_isLocalFrameOn he (k + 1))
        (contMDiff_totalSpace_of_isLocalFrameOn he (k + 2))
    have h3 := isSmoothFunctionFamily_starCurvature hdir
      (isSmoothFunctionFamily_add_phaseForm (he := he) hdir hv hz) k
    rw [h1]
    exact (contMDiff_const.mul (h2.comp (contMDiff_const.prodMk contMDiff_id))).add
      (h3.contMDiff 0)
  · have h1 {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (l : Fin 3) :
        MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => w t y l) y :=
      (contMDiff_pi_space.1 (hw.contMDiff t) l).mdifferentiableAt (by simp)
    have h2 : frameCurl he (fun i y => ((z t).1 + (-2 : ℝ) • phaseForm he u v z t) y i) k y = _ :=
      frameCurl_add_smul (h1 (w := fun t => (z t).1) hz.1)
        (h1 (isSmoothFunctionFamily_phaseForm hdir hv hz)) (-2) k
    rw [hB y z hz τ hτ, starCurvature_eq_frameCurl_sub, starCurvature_eq_frameCurl_sub, h2]
    ring

end SeibergWitten.LargeField
