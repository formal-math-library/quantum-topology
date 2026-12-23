import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Turning a map to the circle into general position on a level

The values at which a function on a regular level of a map is critical there form a null set. So a
map with values on the circle turned back by a small multiple of a weight `β` takes the value one
transversally on the level, where it does so at the zeros of `β`.

## Main results

* `Canon.Sutured.volume_image_nonsubmersive_eq_zero`
* `Canon.Sutured.exists_regular_turn`
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : N → V}

/-- Near a point where the differential of `G` is onto, the values at which `r` is critical on the
zero level of `G` form a null set. -/
private theorem exists_nhds_volume_eq_zero (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {r : N → ℝ}
    {U : Set N} (hU : IsOpen U) (hr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ r U) {x : N}
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ volume (r '' {y ∈ U ∩ O | G y = 0 ∧
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G y) ∧
      ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ) (fun z => (G z, r z)) y)}) = 0 := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] V := mfderiv (𝓡 3) 𝓘(ℝ, V) G x
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.ker D.toLinearMap
  obtain ⟨p, hp⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] K := LinearMap.toContinuousLinearMap p
  have hℓ : ∀ k : K, ℓ k = k := fun k => LinearMap.congr_fun hp k
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hF : ContMDiffOn (𝓡 3) 𝓘(ℝ, V × K) ∞ (fun y => (G y, ℓ (c y))) c.source :=
    hG.contMDiffOn.prodMk_space (ℓ.contMDiff.comp_contMDiffOn contMDiffOn_chart)
  have hc : HasMFDerivAt (𝓡 3) (𝓡 3) c x (ContinuousLinearMap.id ℝ _) := by
    have h₁ := (mdifferentiableAt_extChartAt (I := 𝓡 3) hxc).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h₁
    simpa [c] using h₁
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, V × K) (fun y => (G y, ℓ (c y))) x = D.prod ℓ := by
    have h1 := ((hG x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, K) (fun y => ℓ (c y)) x ℓ :=
      HasMFDerivAt.comp x (g := ℓ) ℓ.hasFDerivAt.hasMFDerivAt hc
    exact (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, V × K) (fun y => (G y, ℓ (c y))) x (D.prod ℓ) from
      ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩).mfderiv
  have hbij : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, V × K) (fun y => (G y, ℓ (c y))) x) := by
    rw [hd]
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun w => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hu
      change ℓ u = 0 at h2
      rw [show u = ((⟨u, h1⟩ : K) : EuclideanSpace ℝ (Fin 3)) from rfl, hℓ] at h2
      exact congrArg Subtype.val h2
    · obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), D u = w.1 := hs w.1
      refine ⟨u + ((w.2 - ℓ u : K) : EuclideanSpace ℝ (Fin 3)), Prod.ext ?_ ?_⟩
      · show D (u + _) = w.1
        rw [map_add, show D ((w.2 - ℓ u : K) : EuclideanSpace ℝ (Fin 3)) = 0 from (w.2 - ℓ u).2,
          add_zero, hu]
      · show ℓ (u + _) = w.2
        rw [map_add, hℓ, add_sub_cancel]
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv c.open_source hF hxc hbij
  have hΦ1 : ∀ y ∈ Φ.source, (Φ y).1 = G y := fun y hy => congrArg Prod.fst (hΦ hy).symm
  set T : Set K := {u | ((0 : V), u) ∈ Φ.target ∧ Φ.symm ((0 : V), u) ∈ U}
  have hι : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, V × K) ∞ fun u : K => ((0 : V), u) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hS : ContMDiffOn 𝓘(ℝ, K) (𝓡 3) ∞ (fun u : K => Φ.symm ((0 : V), u))
      {u : K | ((0 : V), u) ∈ Φ.target} :=
    Φ.contMDiffOn_invFun.comp hι.contMDiffOn fun u hu => hu
  have hT : IsOpen T :=
    hS.continuousOn.isOpen_inter_preimage (Φ.open_target.preimage hι.continuous) hU
  have hf : ContDiffOn ℝ ∞ (fun u => r (Φ.symm ((0 : V), u))) T :=
    (hr.comp (hS.mono fun u hu => hu.1) fun u hu => hu.2).contDiffOn
  refine ⟨Φ.source, Φ.open_source, hxΦ, measure_mono_null ?_ (volume_image_critical_eq_zero hT hf)⟩
  rintro _ ⟨y, ⟨⟨hyU, hyO⟩, hG0, hsy, hns⟩, rfl⟩
  have hy : Φ y = ((0 : V), (Φ y).2) := Prod.ext ((hΦ1 y hyO).trans hG0) rfl
  have hback : Φ.symm ((0 : V), (Φ y).2) = y := hy ▸ Φ.left_inv hyO
  have hmem : (Φ y).2 ∈ T := ⟨hy ▸ Φ.map_source hyO, hback.symm ▸ hyU⟩
  refine ⟨(Φ y).2, ⟨hmem, ?_⟩, congrArg r hback⟩
  by_contra hne
  refine hns ?_
  set u₀ := (Φ y).2
  have hSd : MDifferentiableAt 𝓘(ℝ, K) (𝓡 3) (fun u : K => Φ.symm ((0 : V), u)) u₀ :=
    (hS.contMDiffAt ((Φ.open_target.preimage hι.continuous).mem_nhds hmem.1)).mdifferentiableAt
      (by simp)
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (fun u => r (Φ.symm ((0 : V), u))) u₀ w ≠ 0 := by
    by_contra! hall
    exact hne (ContinuousLinearMap.ext hall)
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] V := mfderiv (𝓡 3) 𝓘(ℝ, V) G y
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r y
  let v : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, K) (𝓡 3) (fun u : K => Φ.symm ((0 : V), u)) u₀ w
  have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G y := (hG y).mdifferentiableAt (by simp)
  have hrd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) r y :=
    (hr.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)
  have hA : A v = 0 := by
    have h : HasMFDerivAt 𝓘(ℝ, K) 𝓘(ℝ, V) (G ∘ fun u : K => Φ.symm ((0 : V), u)) u₀
        (A.comp (mfderiv 𝓘(ℝ, K) (𝓡 3) (fun u : K => Φ.symm ((0 : V), u)) u₀)) :=
      HasMFDerivAt.comp u₀ (by rw [hback]; exact hGd.hasMFDerivAt) hSd.hasMFDerivAt
    have h0 : HasMFDerivAt 𝓘(ℝ, K) 𝓘(ℝ, V) (G ∘ fun u : K => Φ.symm ((0 : V), u)) u₀ 0 := by
      refine (hasMFDerivAt_const (0 : V) u₀).congr_of_eventuallyEq ?_
      filter_upwards [(Φ.open_target.preimage hι.continuous).mem_nhds hmem.1] with u hu
      exact (hΦ1 _ (Φ.map_target hu)).symm.trans (congrArg Prod.fst (Φ.right_inv hu))
    exact DFunLike.congr_fun (hasMFDerivAt_unique h h0) w
  have hB : B v ≠ 0 := by
    have h : HasMFDerivAt 𝓘(ℝ, K) 𝓘(ℝ, ℝ) (r ∘ fun u : K => Φ.symm ((0 : V), u)) u₀
        (B.comp (mfderiv 𝓘(ℝ, K) (𝓡 3) (fun u : K => Φ.symm ((0 : V), u)) u₀)) :=
      HasMFDerivAt.comp u₀ (by rw [hback]; exact hrd.hasMFDerivAt) hSd.hasMFDerivAt
    have he := ((hf.contDiffAt (hT.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    exact fun h0 => hw ((DFunLike.congr_fun (hasMFDerivAt_unique he.hasMFDerivAt h) w).trans h0)
  rintro ⟨a, b⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), A u = a := hsy a
  refine ⟨u + ((b - B u) / B v) • v, (mfderiv_pair_apply hGd hrd _).trans ?_⟩
  show (A (u + ((b - B u) / B v) • v), B (u + ((b - B u) / B v) • v)) = (a, b)
  rw [map_add, map_add, map_smul, map_smul, hA, smul_zero, add_zero, hu, smul_eq_mul,
    div_mul_cancel₀ _ hB, add_sub_cancel]

variable [SigmaCompactSpace N]

/-- The values at which a function is critical on the zero level of a map, where this is regular,
form a null set. -/
theorem volume_image_nonsubmersive_eq_zero (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {r : N → ℝ}
    {U : Set N} (hU : IsOpen U) (hr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ r U) :
    volume (r '' {x ∈ U | G x = 0 ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x) ∧
      ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ) (fun z => (G z, r z)) x)}) = 0 := by
  set Z := {x ∈ U | G x = 0 ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x) ∧
    ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ) (fun z => (G z, r z)) x)}
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  choose O hO hxO hnull using fun x : Z => exists_nhds_volume_eq_zero hG hU hr (x := x) x.2.2.2.1
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hs).2 fun x _ => hnull x)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov.ge (mem_iUnion.2 ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩))
  exact mem_iUnion₂.2 ⟨z, hz, x, ⟨⟨hx.1, hxz⟩, hx.2⟩, rfl⟩

/-- The turned imaginary part and the turn over the weight have proportional differentials where
the turn is the weight. -/
private theorem fderiv_turn_eq {α : ℝ} {p : ℂ × ℝ} (hb : p.2 ≠ 0)
    (hp : p.1 = (Circle.exp (α * p.2) : ℂ)) (hre : 0 < p.1.re) (hα : |α * p.2| < π / 2) :
    fderiv ℝ (fun q : ℂ × ℝ => (q.1 * Circle.exp (-(α * q.2))).im) p =
      p.2 • fderiv ℝ (fun q : ℂ × ℝ => (Complex.log q.1).im / q.2) p := by
  have hpm : -π < α * p.2 ∧ α * p.2 ≤ π := by
    constructor <;> linarith [abs_lt.1 hα, Real.pi_pos]
  have he : (fun q : ℂ × ℝ => (q.1 * Circle.exp (-(α * q.2))).im) =
      fun q : ℂ × ℝ => (q.1 * Complex.exp ((-(α * q.2) : ℝ) * Complex.I)).im := by
    funext q; rw [Circle.coe_exp]
  have hlog : (Complex.log p.1).im = α * p.2 := by
    rw [hp, Circle.coe_exp, Complex.log_exp (by simpa using hpm.1) (by simpa using hpm.2)]
    simp
  have hone : p.1 * Complex.exp ((-(α * p.2) : ℝ) * Complex.I) = 1 := by
    rw [hp, Circle.coe_exp, ← Complex.exp_add]
    simp
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℂ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) p :=
    hasFDerivAt_snd
  have hE := ((Complex.ofRealCLM.hasFDerivAt.comp p ((h2.const_mul α).neg)).mul_const
    Complex.I).cexp
  have hQ : HasFDerivAt
      (fun q : ℂ × ℝ => (q.1 * Complex.exp ((-(α * q.2) : ℝ) * Complex.I)).im) _ p :=
    Complex.imCLM.hasFDerivAt.comp p (h1.mul hE)
  have hL := Complex.imCLM.hasFDerivAt.comp p
    (((Complex.hasStrictDerivAt_log (Or.inl hre)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
      h1)
  have hR : HasFDerivAt (fun q : ℂ × ℝ => (Complex.log q.1).im * q.2⁻¹) _ p :=
    hL.mul ((hasDerivAt_inv hb).comp_hasFDerivAt p h2)
  have hinv : p.1⁻¹ = Complex.exp ((-(α * p.2) : ℝ) * Complex.I) := inv_eq_of_mul_eq_one_right hone
  have harg : (⇑Complex.ofRealCLM ∘ (-fun y : ℂ × ℝ => α * y.2)) p * Complex.I =
      ((-(α * p.2) : ℝ) : ℂ) * Complex.I := rfl
  rw [harg, ← hinv, smul_smul,
    mul_inv_cancel₀ (show p.1 ≠ 0 from fun h => by simp [h] at hre), one_smul] at hQ
  simp only [div_eq_mul_inv]
  rw [he, hQ.fderiv, hR.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [hlog, smul_eq_mul, mul_add]
  field_simp
  ring

/-- A map with values on the circle turned back by a small multiple of a weight is transversal on
a regular level, where it is so at the zeros of the weight. -/
theorem exists_regular_turn (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {φ : N → ℂ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {β : N → ℝ} (hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ β)
    (hβI : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hsurj : ∀ x, G x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x))
    (h0 : ∀ x, G x = 0 → β x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ) (fun y => (G y, (φ y).im)) x)) :
    ∀ᵐ α : ℝ, α ∈ Ioo (0 : ℝ) 1 → ∀ x, G x = 0 →
      φ x * (Circle.exp (-(α * β x)) : ℂ) = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ)
          (fun y => (G y, (φ y * (Circle.exp (-(α * β y)) : ℂ)).im)) x) := by
  set p : N → ℂ × ℝ := fun y => (φ y, β y)
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ p := hφ.prodMk_space hβ
  set R : ℂ × ℝ → ℝ := fun q => (Complex.log q.1).im / q.2
  set U : Set N := {y | 0 < (φ y).re ∧ 0 < β y}
  have hU : IsOpen U := (isOpen_lt continuous_const
    (Complex.continuous_re.comp hφ.continuous)).inter (isOpen_lt continuous_const hβ.continuous)
  have hRc : ∀ q : ℂ × ℝ, 0 < q.1.re → q.2 ≠ 0 → ContDiffAt ℝ ∞ R q := fun q hq hb =>
    ((Complex.imCLM.contDiff.contDiffAt.comp q
      (((Complex.contDiffAt_log (Or.inl hq)).restrict_scalars ℝ).comp q contDiffAt_fst)).div
        contDiffAt_snd hb)
  have hr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (R ∘ p) U := fun y hy =>
    ((hRc (p y) hy.1 hy.2.ne').contMDiffAt.comp y (hp y)).contMDiffWithinAt
  filter_upwards [compl_mem_ae_iff.2 (volume_image_nonsubmersive_eq_zero hG hU hr)] with α hα hI
    x hx h1
  set Q : ℂ × ℝ → ℝ := fun q => (q.1 * Circle.exp (-(α * q.2))).im
  have hQc : ContDiff ℝ ∞ Q := Complex.imCLM.contDiff.comp (contDiff_fst.mul
    (show ContDiff ℝ ∞ fun q : ℂ × ℝ => (Circle.exp (-(α * q.2)) : ℂ) by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd).neg).mul
        contDiff_const).cexp))
  have hpd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) p x := (hp x).mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G x := (hG x).mdifferentiableAt (by simp)
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] V := mfderiv (𝓡 3) 𝓘(ℝ, V) G x
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) p x
  have hQd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (Q ∘ p) x ((fderiv ℝ Q (p x)).comp T) :=
    (hQc.differentiable (by simp) (p x)).hasFDerivAt.hasMFDerivAt.comp x hpd.hasMFDerivAt
  suffices hkey : Surjective (A.prod ((fderiv ℝ Q (p x)).comp T)) by
    rw [show (fun y => (G y, (φ y * (Circle.exp (-(α * β y)) : ℂ)).im)) =
      fun y => (G y, (Q ∘ p) y) from rfl, (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, V × ℝ)
        (fun y => (G y, (Q ∘ p) y)) x (A.prod ((fderiv ℝ Q (p x)).comp T)) from
          ⟨hGd.hasMFDerivAt.1.prodMk hQd.1, hGd.hasMFDerivAt.2.prodMk hQd.2⟩).mfderiv]
    exact hkey
  rcases (hβI x).1.eq_or_lt with hb | hb
  · -- at a zero of the weight nothing changes to first order
    have hφ1 : φ x = 1 := by simpa [← hb] using h1
    have hmin : IsLocalMin β x := Eventually.of_forall fun y => hb ▸ (hβI y).1
    have hTs : ∀ v, (T v).2 = 0 := fun v => by
      have h := hpd.hasMFDerivAt
      have h2 := ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasMFDerivAt.comp x h).mfderiv
      exact (DFunLike.congr_fun h2 v).symm.trans (DFunLike.congr_fun hmin.mfderiv_eq_zero v)
    have hQ0 : ∀ v, fderiv ℝ Q (p x) (T v) = (T v).1.im := fun v => by
      have hg : HasFDerivAt (fun q : ℂ × ℝ => Complex.exp ((-(α * q.2) : ℝ) * Complex.I)) _ (p x) :=
        ((Complex.ofRealCLM.hasFDerivAt.comp (p x)
          ((hasFDerivAt_snd.const_mul α).neg)).mul_const Complex.I).cexp
      have hh : HasFDerivAt
          (fun q : ℂ × ℝ => (q.1 * Complex.exp ((-(α * q.2) : ℝ) * Complex.I)).im) _ (p x) :=
        Complex.imCLM.hasFDerivAt.comp (p x) (hasFDerivAt_fst.mul hg)
      rw [show Q = fun q : ℂ × ℝ => (q.1 * Complex.exp ((-(α * q.2) : ℝ) * Complex.I)).im from
        funext fun q => by simp only [Q, Circle.coe_exp]]
      rw [hh.fderiv]
      simp [p, ← hb, hφ1, hTs v]
    have hB : ∀ v, fderiv ℝ Q (p x) (T v) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v) := fun v => by
      rw [hQ0]
      exact (DFunLike.congr_fun ((Complex.imCLM.comp
        (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasMFDerivAt.comp x hpd.hasMFDerivAt).mfderiv v).symm
    intro w
    obtain ⟨u, hu⟩ := h0 x hx hb.symm hφ1 w
    have hu' := (mfderiv_pair_apply hGd
      (((Complex.imCLM.contMDiff.comp hφ) x).mdifferentiableAt (by simp)) u).symm.trans hu
    refine ⟨u, Eq.trans ?_ hu'⟩
    exact Prod.ext rfl (hB u)
  · -- elsewhere `α` is a regular value of the turn over the weight
    have hab : |α * β x| < π / 2 := by
      rw [abs_of_pos (mul_pos hI.1 hb)]
      nlinarith [(hβI x).2, hI.2, Real.pi_gt_three]
    have hφe : φ x = (Circle.exp (α * β x) : ℂ) := by
      rw [eq_comm, ← mul_one (Circle.exp (α * β x) : ℂ), ← h1, ← mul_assoc,
        mul_comm (Circle.exp (α * β x) : ℂ), mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
        add_neg_cancel, Circle.exp_zero, Circle.coe_one, mul_one]
    have hre : 0 < (φ x).re := by
      rw [hφe, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hab).1, (abs_lt.1 hab).2⟩
    have hval : (R ∘ p) x = α := by
      have hlog : (Complex.log (φ x)).im = α * β x := by
        rw [Complex.log_im, hφe, Circle.coe_exp, Complex.arg_exp_mul_I,
          toIocMod_eq_self Real.two_pi_pos]
        constructor <;> linarith [abs_lt.1 hab, Real.pi_pos]
      simp only [comp_apply, R, p, hlog]
      exact mul_div_cancel_right₀ α hb.ne'
    have hreg : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ) (fun z => (G z, (R ∘ p) z)) x) := by
      by_contra hn
      exact hα ⟨x, ⟨⟨hre, hb⟩, hx, hsurj x hx, hn⟩, hval⟩
    have hrd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (R ∘ p) x :=
      (hr.contMDiffAt (hU.mem_nhds ⟨hre, hb⟩)).mdifferentiableAt (by simp)
    have hRd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (R ∘ p) x ((fderiv ℝ R (p x)).comp T) :=
      ((hRc (p x) hre hb.ne').differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp x
        hpd.hasMFDerivAt
    rw [fderiv_turn_eq (p := p x) hb.ne' hφe hre hab]
    rintro ⟨a, b⟩
    obtain ⟨u, hu⟩ := hreg (a, b / β x)
    refine ⟨u, ?_⟩
    obtain ⟨hu1, hu2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply hGd hrd u).symm.trans hu)
    rw [hRd.mfderiv] at hu2
    refine Prod.ext hu1 ?_
    show β x * fderiv ℝ R (p x) (T u) = b
    rw [show fderiv ℝ R (p x) (T u) = b / β x from hu2, mul_div_cancel₀ _ hb.ne']

end Canon.Sutured

end
