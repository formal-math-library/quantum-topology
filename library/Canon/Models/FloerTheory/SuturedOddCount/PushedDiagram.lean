/-
Lemmas only: the parallel diagram of the shell with the upper circle pushed across the lower one.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.FloerAnalysis.BP.DiscIsotopy
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Sutured.Models.ShellDiagram

/-!
# A diagram with four generators on the shell

The upper circle `u = -1` of a parallel diagram of the shell is pushed along the rays to
`u = 3/2 - (cos θ)^2`, which crosses the lower circle `u = 1` where `cos 2θ = 0`.  So each two
neighbouring crossings are joined by one bigon.

## Main definitions and results

* `FloerTheory.SuturedOddCount.upperCircle`: the pushed circle.
* `FloerTheory.SuturedOddCount.diagram`: the diagram.
* `FloerTheory.SuturedOddCount.upper_eq`: its upper circle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Sutured Sutured.Shell

noncomputable section

namespace FloerTheory.SuturedOddCount

attribute [local instance] finrank_real_complex_fact'

/-- The circle `u = 3/2 - (cos θ)^2`. -/
def upperCircle (z : Circle) : Equator :=
  ⟨(Real.exp (3 / 2 - (z : ℂ).re ^ 2) : ℂ) * z,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') z.coe_ne_zero⟩

theorem coe_upperCircle (z : Circle) :
    (upperCircle z : ℂ) = (Real.exp (3 / 2 - (z : ℂ).re ^ 2) : ℂ) * z :=
  rfl

/-- The points of the pushed circle. -/
theorem mem_range_upperCircle {w : Equator} :
    w ∈ range upperCircle ↔ logRadius (w : ℂ) = 3 / 2 - cosArg (w : ℂ) ^ 2 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [coe_upperCircle, logRadius_smul (Real.exp_pos _) z.coe_ne_zero,
      cosArg_smul (Real.exp_pos _), Real.log_exp]
    simp [logRadius, cosArg, Circle.norm_coe]
  · intro h
    obtain ⟨u, hu, hc⟩ := exists_eq_equatorRay w
    refine ⟨u, hu.symm ▸ Subtype.ext ?_⟩
    rw [coe_upperCircle, coe_equatorRay, Complex.real_smul, hc, h]

theorem coe_upperCircle_exp (θ : ℝ) :
    (upperCircle (Circle.exp θ) : ℂ) =
      Complex.exp (((3 / 2 - Real.cos θ ^ 2 : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
  rw [coe_upperCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_add,
    Complex.ofReal_exp]

/-- The velocity of the pushed circle. -/
theorem velocity_upperCircle (θ : ℝ) :
    HeegaardFloer.velocity upperCircle (Circle.exp θ) =
      (upperCircle (Circle.exp θ) : ℂ) * ((Real.sin (2 * θ) : ℂ) + Complex.I) := by
  have h1 : HasDerivAt (fun t : ℝ => ((3 / 2 - Real.cos (θ + t) ^ 2 : ℝ) : ℂ) +
      ((θ + t : ℝ) : ℂ) * Complex.I) ((Real.sin (2 * θ) : ℂ) + Complex.I) 0 := by
    have ha : HasDerivAt (fun t : ℝ => θ + t) 1 0 := (hasDerivAt_id 0).const_add θ
    have hb : HasDerivAt (fun t : ℝ => 3 / 2 - Real.cos (θ + t) ^ 2) (Real.sin (2 * θ)) 0 := by
      refine ((ha.cos.pow 2).const_sub (3 / 2)).congr_deriv ?_
      rw [Real.sin_two_mul]
      simp
      ring
    exact (hb.ofReal_comp.add (ha.ofReal_comp.mul_const Complex.I)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ => (upperCircle (Circle.exp θ * Circle.exp t) : ℂ))
      ((upperCircle (Circle.exp θ) : ℂ) * ((Real.sin (2 * θ) : ℂ) + Complex.I)) 0 := by
    have h := h1.cexp
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [← Circle.exp_add, coe_upperCircle_exp]
    · rw [coe_upperCircle_exp, add_zero]
  refine h2.deriv.symm.trans ?_ |>.symm
  simp [HeegaardFloer.velocity, TopologicalSpace.Opens.chartAt_eq]
  rfl

/-- The annulus as an open disc of itself. -/
def annulusPoint (z : ℂ) : Equator :=
  if h : z ≠ 0 then ⟨z, h⟩ else ⟨1, one_ne_zero⟩

theorem annulusPoint_coe (w : Equator) : annulusPoint (w : ℂ) = w := by
  rw [annulusPoint, dif_pos w.ne_zero]

theorem isDisc_annulusPoint : FloerAnalysis.BP.IsDisc annulusPoint {0}ᶜ := by
  have hval : ∀ z : ℂ, z ≠ 0 →
      (fun v => ((annulusPoint v : Equator) : ℂ)) =ᶠ[𝓝 z] id := fun z hz => by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with v hv
    exact congrArg Subtype.val (dif_pos (show v ≠ 0 from hv))
  have hsm : ∀ z : ℂ, z ≠ 0 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ annulusPoint z := fun z hz =>
    (ContMDiffAt.subtypeVal_comp_iff equatorOpens annulusPoint z).1
      (contMDiffAt_id.congr_of_eventuallyEq (hval z hz))
  refine ⟨isOpen_compl_singleton, fun z hz => (hsm z hz).contMDiffWithinAt, fun z hz w hw h => ?_,
    fun z hz => ?_⟩
  · exact ((hval z hz).self_of_nhds.symm.trans (congrArg Subtype.val h)).trans
      (hval w hw).self_of_nhds
  · have h := mfderiv_comp z ((contMDiff_subtype_val (n := ∞) (annulusPoint z)).mdifferentiableAt
      (by simp)) ((hsm z hz).mdifferentiableAt (by simp))
    rw [FarFloer.Sutured.mfderiv_opens_val] at h
    have h' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) annulusPoint z = ContinuousLinearMap.id ℝ ℂ := by
      refine (h.trans (ContinuousLinearMap.id_comp _)).symm.trans ?_
      exact (hval z hz).mfderiv_eq.trans mfderiv_id
    rw [h']
    exact one_pos.trans_eq LinearMap.det_id.symm

/-- How far the point on the circle `u = -1` is moved. -/
def amount (z : ℂ) : ℝ := 5 / 2 - (z.re / ‖z‖) ^ 2

/-- The push along the rays. -/
def push (s : ℝ) (z : ℂ) : ℂ := (Real.exp (s * amount z) : ℂ) * z

theorem amount_smul {r : ℝ} (hr : 0 < r) (z : ℂ) : amount ((r : ℂ) * z) = amount z := by
  have := cosArg_smul hr z
  simp only [amount, cosArg] at this ⊢
  rw [this]

theorem contDiffAt_amount {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ amount z :=
  contDiffAt_const.sub
    (((Complex.reCLM.contDiff.contDiffAt).div (contDiffAt_norm ℝ hz)
      (norm_ne_zero_iff.2 hz)).pow 2)

/-- The push has injective differential. -/
theorem bijective_fderiv_push (s : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Function.Bijective (fderiv ℝ (push s) z) := by
  have hg := ((contDiffAt_amount hz).differentiableAt (by simp)).hasFDerivAt
  set G := fderiv ℝ amount z
  have hGz : G z = 0 := by
    have hcur : HasDerivAt (fun t : ℝ => (Real.exp t : ℂ) * z) z 0 := by
      simpa using ((Real.hasDerivAt_exp 0).ofReal_comp).mul_const z
    have h1 : HasDerivAt (fun t : ℝ => amount ((Real.exp t : ℂ) * z)) (G z) 0 :=
      hg.comp_hasDerivAt_of_eq (0 : ℝ) hcur (by simp)
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (amount z)).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun t => amount_smul (Real.exp_pos t) z
  have hf : HasFDerivAt (push s) (Real.exp (s * amount z) •
      (ContinuousLinearMap.id ℝ ℂ + (s • G).smulRight z)) z := by
    refine ((Complex.ofRealCLM.hasFDerivAt.comp z (hg.const_mul s).exp).mul
      (hasFDerivAt_id _)).congr_fderiv ?_
    ext1 v
    simp [Complex.real_smul]
    ring
  rw [hf.fderiv]
  set L := Real.exp (s * amount z) • (ContinuousLinearMap.id ℝ ℂ + (s • G).smulRight z)
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    have h0 : v + (s * G v) • z = 0 := (smul_eq_zero.1 hv).resolve_left (Real.exp_pos _).ne'
    have hv' : v = (-(s * G v)) • z := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
    have hG : G v = 0 := by rw [hv', map_smul, hGz, smul_zero]
    rw [hv', hG, mul_zero, neg_zero, zero_smul]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩

/-- **The isotopy** carries `u = -1` to the pushed circle. -/
theorem exists_isotopy : ∃ L : Set Equator, IsCompact L ∧
    ∃ A : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      ∀ z : Circle, A.map 1 (equatorCircle (-0) (-1) z) = upperCircle z := by
  set K : Set ℂ := Metric.sphere 0 (Real.exp (-1))
  have hK0 : K ⊆ {0}ᶜ := fun z hz h => by
    rw [mem_sphere_zero_iff_norm, show z = 0 from h, norm_zero] at hz
    exact (Real.exp_pos _).ne hz
  have hne : ∀ s z, z ≠ (0 : ℂ) → push s z ≠ 0 := fun s z hz =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hz
  obtain ⟨Θ, τ, hΘ, -, -, -, -, -, hτ1, -, hev⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (K := K) (W := {0}ᶜ) (V := ∅)
      (O := {0}ᶜ) (A₀ := ∅) (f := push) (isCompact_sphere _ _) isOpen_compl_singleton hK0
      (fun p hp => by
        refine ContDiffAt.contDiffWithinAt ?_
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p ((contDiffAt_fst.mul
          ((contDiffAt_amount hp.2).comp p contDiffAt_snd)).exp)).mul contDiffAt_snd)
      (fun z _ => by simp [push]) isOpen_compl_singleton isOpen_empty
      (fun s z hz => hz.1.elim)
      (fun s _ z hz w hw h => by
        have hn := congrArg (fun v : ℂ => (‖v‖ : ℂ)) h
        simp only [push, norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 hz,
          mem_sphere_zero_iff_norm.1 hw, Real.norm_of_nonneg (Real.exp_pos _).le] at hn
        rw [Complex.ofReal_mul, Complex.ofReal_mul] at hn
        have he : (Real.exp (s * amount z) : ℂ) = Real.exp (s * amount w) :=
          mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos (-1)).ne') hn
        rw [push, push, he] at h
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h)
      (fun s _ z hz => bijective_fderiv_push s (hK0 hz))
      (fun s _ z hz => Or.inl (hne s z (hK0 hz))) isClosed_empty
      (fun s _ z hz => hz.1.elim) (fun s _ z _ h => h.elim)
  obtain ⟨C, hC, hC0, hCfix⟩ := hΘ.2.2.2
  have hΘC : Manifold.IsSupportedFamily C Θ :=
    ⟨hΘ.1, hΘ.2.1, hΘ.2.2.1, C, hC, subset_rfl, hCfix⟩
  have hd := isDisc_annulusPoint
  obtain ⟨A, hA⟩ := hd.exists_ambientIsotopy hC0 hΘC
  refine ⟨_, hC.image_of_continuousOn (hd.contMDiffOn.continuousOn.mono hC0), A, fun z => ?_⟩
  set w := equatorCircle (-0) (-1) z
  have hwv : (w : ℂ) = (Real.exp (-1) : ℂ) * z := by
    simp [w, coe_equatorCircle, graphCircle]
  have hwK : (w : ℂ) ∈ K := by
    rw [mem_sphere_zero_iff_norm, hwv, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← annulusPoint_coe w, hA 1 _ w.ne_zero,
    (eventually_nhdsSet_iff_forall.1 hev _ hwK).self_of_nhds 1, hτ1, annulusPoint,
    dif_pos (hne 1 _ w.ne_zero)]
  refine Subtype.ext ?_
  show push 1 (w : ℂ) = upperCircle z
  rw [push, hwv, amount_smul (Real.exp_pos _), coe_upperCircle, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, one_mul, amount, Circle.norm_coe, div_one]
  congr 3
  ring

/-- The parallel diagram. -/
abbrev parallel : BalancedDiagram Shell.sutures := Shell.diagram 0 1 (by norm_num)

/-- The pushed circle crosses the lower one transversally. -/
theorem crosses : HeegaardFloer.CurveFamily.Crosses (fun _ : Fin 1 => equatorCircle 0 1)
    (fun _ : Fin 1 => upperCircle) := by
  intro i j s t h
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = t := ⟨_, Circle.exp_arg t⟩
  have hm : logRadius (upperCircle (Circle.exp θ) : ℂ) = 1 := by
    rw [← show equatorCircle 0 1 s = upperCircle (Circle.exp θ) from h,
      mem_range_equatorCircle.1 (mem_range_self s)]
    ring
  rw [mem_range_upperCircle.1 (mem_range_self _), coe_upperCircle,
    cosArg_smul (Real.exp_pos _)] at hm
  simp only [cosArg, Circle.norm_coe, div_one] at hm
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hm
  have hs : Real.sin (2 * θ) ≠ 0 := fun h0 => by
    rw [Real.sin_two_mul] at h0
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_self_eq_zero.2 h0]
  have he : graphCircle 0 1 s = (upperCircle (Circle.exp θ) : ℂ) := congrArg Subtype.val h
  rw [velocity_equatorCircle, velocity_upperCircle, he, map_mul, mul_mul_mul_comm,
    ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
  refine mul_ne_zero (Complex.normSq_pos.2 (upperCircle _).ne_zero).ne' ?_
  simp [Complex.mul_im]
  rwa [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.sin_ofReal_re]

/-- The data of the push. -/
theorem exists_pushData : ∃ (L : Set parallel.Surface) (_ : IsCompact L)
    (A : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (_ : HeegaardFloer.CurveFamily.Crosses parallel.lower fun j => A.map 1 ∘ parallel.upper j)
    (w' : ∀ q : Shell, TangentSpace (𝓡∂ 3) q)
    (_ : IsGradientLike Shell.sutures w' parallel.height parallel.lowerZero parallel.upperZero)
    (_ : ∀ q, parallel.height q ≤ 0 → w' q = parallel.field q)
    (_ : ∀ i, ascendingTrace w' parallel.height (parallel.lowerZero i) =
      ascendingTrace parallel.field parallel.height (parallel.lowerZero i))
    (_ : ∀ j, ascendingTrace (fun q => -w' q) (fun q => -parallel.height q)
        (parallel.upperZero j) =
      parallel.inclusion '' (A.map 1 '' (parallel.inclusion ⁻¹'
        ascendingTrace (fun q => -parallel.field q) (fun q => -parallel.height q)
          (parallel.upperZero j)))),
    ∀ z : Circle, A.map 1 (equatorCircle (-0) (-1) z) = upperCircle z := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ parallel.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨L, hL, A, hA⟩ := exists_isotopy
  have hup : (fun j : Fin parallel.size => A.map 1 ∘ parallel.upper j) =
      fun _ : Fin 1 => upperCircle := funext fun _ => funext hA
  obtain ⟨w', hgl, hlow, ha, hb⟩ := parallel.isGradientLike.exists_push parallel.tori_eq_empty
    (fun _ hq => parallel.isGradientLike.abs_lt_one_of_zero hq) parallel.contMDiff
    parallel.isEmbedding parallel.range_inclusion
    (fun z => Manifold.exists_localRetraction parallel.contMDiff (parallel.injective_mfderiv z))
    hL A
  exact ⟨L, hL, A, hup ▸ crosses, w', hgl, hlow, ha, hb, hA⟩

/-- **The diagram.** -/
def diagram : BalancedDiagram Shell.sutures :=
  parallel.pushedDiagram
    (exists_pushData.choose_spec.choose)
    (exists_pushData.choose_spec.choose_spec.choose)
    (exists_pushData.choose_spec.choose_spec.choose_spec.choose)
    (exists_pushData.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose)
    (exists_pushData.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      |>.choose_spec.choose)
    (exists_pushData.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      |>.choose_spec.choose)
    (exists_pushData.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      |>.choose_spec.choose_spec.choose)

/-- **The upper circle** of the diagram. -/
theorem upper_eq : diagram.upper = fun _ : Fin 1 => upperCircle :=
  funext fun _ => funext
    (exists_pushData.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      |>.choose_spec.choose_spec.choose_spec)

/-- The lower circle of the diagram. -/
theorem lower_eq : diagram.lower = fun _ : Fin 1 => equatorCircle 0 1 :=
  rfl

/-- The two families of curves of the diagram. -/
theorem range_circles :
    range ∘ diagram.lower = (fun _ : Fin 1 => range (equatorCircle 0 1)) ∧
      range ∘ diagram.upper = fun _ : Fin 1 => range upperCircle :=
  ⟨rfl, by rw [upper_eq]; rfl⟩

end FloerTheory.SuturedOddCount
