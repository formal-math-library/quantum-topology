/-
The moduli space of rank two and genus two with its hyperplane bundle.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.AffineVolume
import Canon.Lemmas.FurtherNotions.HolomorphicInverse
import Canon.Lemmas.QuantumRep.HolomorphicLines.HyperplaneSections
import Canon.Lemmas.QuantumRep.HolomorphicPowers

/-!
# The moduli space of rank two and genus two with its hyperplane bundle

The moduli space of flat `SU(2)`-connections on a closed surface of genus two is a complex
projective space.  The holomorphic sections of the powers of its hyperplane bundle are those of the
prequantum line bundle, up to powers of the norm of the homogeneous coordinates.  Continuous
functions that are holomorphic on the irreducible locus are holomorphic.

## Main results

* `QuantumRep.SUn.exists_isHyperplaneBundle_moduli`: the hyperplane bundle.
* `QuantumRep.SUn.mem_holomorphicSections_iff_mem_globalSections`: its sections.
* `QuantumRep.SUn.differentiableAt_of_isHolomorphicFunctionAt`: holomorphic functions.
* `QuantumRep.SUn.isPowerFrame_zpow_mul`: frames of its powers.
-/

open FurtherTheory.Faithful Filter FlatConnection FurtherNotions FurtherNotions.HitchinOperator Set
  StatementNotions Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace QuantumRep.SUn

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} (F : ProjectiveFrame Q h hh 4)

/-- **The hyperplane bundle** of the moduli space. -/
theorem exists_isHyperplaneBundle_moduli :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim 2 2))) (SpecialUnitaryModuli 2 2 0))
      (_ : IsManifold (𝓡 (moduliDim 2 2)) ∞ (SpecialUnitaryModuli 2 2 0))
      (L : PositiveLine (moduliDim 2 2) 3 (SpecialUnitaryModuli 2 2 0) Q.Total)
      (i : SpecialUnitaryModuli 2 2 0 → Fin 4), L.proj = Q.proj ∧
        IsHyperplaneBundle L F.toFun i := by
  have := nonempty_irrTotal Q
  have Λ : (Fin 3 → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (moduliDim 2 2)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [moduliDim, Module.finrank_pi_fintype, Complex.finrank_real_complex])
  refine exists_isHyperplaneBundle Λ (isOpenQuotientMap_proj Q) F.continuous_toFun F.ne_zero
    (F.exists_eq_smul rfl) (fun p q a h => HitchinFormula.proj_eq_of_toFun_eq F h) fun p q h => ?_
  obtain ⟨c, rfl⟩ := (Q.proj_eq_iff _ _).1 h
  exact ⟨_, F.toFun_smul rfl c q⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim 2 2))) (SpecialUnitaryModuli 2 2 0)]
  {L : PositiveLine (moduliDim 2 2) 3 (SpecialUnitaryModuli 2 2 0) Q.Total}
  {i : SpecialUnitaryModuli 2 2 0 → Fin 4}

/-- **The holomorphic sections** of the powers of the hyperplane bundle are those of the powers of
the prequantum line bundle, up to the norm of the homogeneous coordinates. -/
theorem mem_holomorphicSections_iff_mem_globalSections (hL : IsHyperplaneBundle L F.toFun i)
    (k : ℕ+) (f : Q.Total → ℂ) : f ∈ L.holomorphicSections k ↔
      (fun p => (√(∑ j, ‖F.toFun p j‖ ^ 2) : ℂ) ^ (k : ℕ) * f p) ∈ Q.globalSections k h hh := by
  have := nonempty_irrTotal Q
  have := compactSpace_moduli (g := 2) (n := 2) (d := 0)
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · obtain ⟨P, hP, hPf⟩ := hL.exists_isHomogeneous F.ne_zero (F.exists_eq_smul rfl) k.ne_zero hf
    simpa only [hPf] using F.eval_mem_globalSections hP
  · obtain ⟨P, hP, hPf⟩ := F.exists_isHomogeneous rfl hf.2
    have h1 := Continuous.ext_on (F.dense_irreducible rfl) hf.1
      ((MvPolynomial.continuous_eval P).comp F.continuous_toFun) fun p hp => hPf ⟨p, hp⟩
    convert hL.eval_mem_holomorphicSections F.ne_zero hP using 2 with p
    have h2 : (√(∑ j, ‖F.toFun p j‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (sqrt_sum_norm_sq_pos (F.ne_zero p)).ne'
    rw [eq_div_iff (pow_ne_zero _ h2), mul_comm]
    exact congrFun h1 p

/-- **Riemann's extension theorem** on the moduli space: a continuous function that is holomorphic
on the irreducible locus is holomorphic. -/
theorem differentiableAt_of_isHolomorphicFunctionAt (hL : IsHyperplaneBundle L F.toFun i)
    (hp : L.proj = Q.proj) {U : Set (SpecialUnitaryModuli 2 2 0)} (hU : IsOpen U)
    {a : SpecialUnitaryModuli 2 2 0 → ℂ} (ha : ContinuousOn a U)
    (ha' : letI := Q.charted
      ∀ m : irreducibleModuli 2 2 0, m.1 ∈ U → IsHolomorphicFunctionAt (𝓡 (moduliDim 2 2))
        (Q.complexStructure h hh) (fun m' : irreducibleModuli 2 2 0 => a m'.1) m)
    (x : SpecialUnitaryModuli 2 2 0) {z : Fin 3 → ℂ} (hz : (L.chart x).symm z ∈ U) :
    DifferentiableAt ℂ (fun w => a ((L.chart x).symm w)) z := by
  let := Q.charted
  obtain ⟨c, hc⟩ := exists_isAffineChart F (i x)
  obtain ⟨P, hP, hPc⟩ := hc.exists_mem_target F
  have hV := (L.chart x).isOpen_inter_preimage_symm hU
  rw [hL.target_chart, univ_inter] at hV
  have hcont : ContinuousOn (fun w => a ((L.chart x).symm w)) ((L.chart x).symm ⁻¹' U) := by
    have h1 := (L.chart x).continuousOn_symm
    rw [hL.target_chart] at h1
    exact ha.comp (h1.mono (subset_univ _)) fun w hw => hw
  have hcL : ∀ w ∈ c.target, (L.chart x).symm w = (c.symm w).1 := fun w hw => by
    obtain ⟨p, hpw⟩ := surjective_projIrr Q (c.symm w)
    have h1 := (hc.mem_source_iff p).1 (by rw [hpw]; exact c.map_target hw)
    have h2 := (hL.mem_source_iff x p.1).2 h1
    have h3 : L.chart x (L.proj p.1) = w := by
      rw [hL.chart_proj, ← c.right_inv hw, ← hpw]
      exact (funext (hc.apply_projIrr p)).symm
    rw [← h3, (L.chart x).left_inv h2, h3, ← hpw, hp]
    rfl
  refine (differentiableOn_of_forall_ne_zero (u := fun w => MvPolynomial.eval w P) hV
    (fun w _ => (AnalyticOnNhd.eval_mvPolynomial P _
      (mem_univ _)).differentiableAt.differentiableWithinAt)
    (fun w _ => mem_closure_iff_frequently.1 (dense_eval_ne_zero hP w)) hcont
    fun w hw hw0 => ?_).differentiableAt (hV.mem_nhds hz)
  have hwc := hPc w hw0
  have h1 := hc.isHolomorphicChart.differentiableAt (c.map_target hwc) (ha' (c.symm w) (by
    rw [← hcL w hwc]
    exact hw))
  rw [c.right_inv hwc] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hwc] with w' hw'
  rw [hcL w' hw']

/-- **Frames of the powers** of the hyperplane bundle are frames of the powers of the prequantum
line bundle, up to the norm of the homogeneous coordinates. -/
theorem isPowerFrame_zpow_mul (hL : IsHyperplaneBundle L F.toFun i) (hp : L.proj = Q.proj) {k : ℤ}
    {S : Set (SpecialUnitaryModuli 2 2 0)} {w : Q.Total → ℂ}
    (hw : ∀ x ∈ S, L.IsUnitAt x fun p => w p / L.frame x p ^ k) :
    Q.IsPowerFrame h hh k S fun p => (√(∑ j, ‖F.toFun p j‖ ^ 2) : ℂ) ^ k * w p := by
  let := Q.charted
  have := nonempty_irrTotal Q
  have hN : ∀ p, (√(∑ j, ‖F.toFun p j‖ ^ 2) : ℂ) ≠ 0 := fun p =>
    Complex.ofReal_ne_zero.2 (sqrt_sum_norm_sq_pos (F.ne_zero p)).ne'
  have key : ∀ x ∈ S, ∃ G : (Fin 3 → ℂ) → ℂ, (∀ᶠ z in 𝓝 (L.chart x x), DifferentiableAt ℂ G z) ∧
      ∀ᶠ y in 𝓝 x, ∀ p, Q.proj p = y → F.toFun p (i x) ≠ 0 ∧
        (√(∑ j, ‖F.toFun p j‖ ^ 2) : ℂ) ^ k * w p = G (L.chart x y) * F.toFun p (i x) ^ k := by
    intro x hx
    obtain ⟨⟨G, hG, hGw⟩, -⟩ := hw x hx
    refine ⟨G, hG, ?_⟩
    filter_upwards [hGw, (L.chart x).open_source.mem_nhds (L.mem_source x)] with y h1 h2 p hpy
    subst hpy
    have h3 := (hL.mem_source_iff x p).1 (hp ▸ h2)
    have h4 := hN p
    refine ⟨h3, ?_⟩
    rw [← h1 p (by rw [hp]), hL.frame_eq, div_zpow]
    field_simp
  have hproj : ∀ (c : Circle) p, Q.proj (c • p) = Q.proj p := fun c p =>
    ((Q.proj_eq_iff _ _).2 ⟨c, rfl⟩).symm
  have hcont : Continuous Q.proj := Q.isQuotientMap_proj.continuous
  choose! G hG hGw using key
  choose c hc using exists_isAffineChart F
  have hL2 (j) : (fun m : irreducibleModuli 2 2 0 => L.chart j m.1) = c (i j) := funext fun m => by
    obtain ⟨q, rfl⟩ := surjective_projIrr Q m
    rw [show (Q.projIrr q).1 = L.proj q.1 by rw [hp]; rfl, hL.chart_proj]
    exact (funext ((hc (i j)).apply_projIrr q)).symm
  have hφ (p : Q.CircleBundle) (hpS : Q.proj p.1 ∈ S) : IsHolomorphicFunctionAt
      (𝓡 (moduliDim 2 2)) (Q.complexStructure h hh)
        (fun m => G (Q.proj p.1) (c (i (Q.proj p.1)) m)) (Q.projIrr p) := by
    refine ((hc _).isHolomorphicChart.eventually_comp
      (((hc _).mem_source_iff p).2 ((hGw _ hpS).self_of_nhds p.1 rfl).1) ?_).self_of_nhds
    obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.1 (hG _ hpS)
    rw [← congrFun (hL2 _)]
    exact StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hUo
      (fun c hc => (hU c hc).differentiableWithinAt) _ hmU
  have hloc (p : Q.CircleBundle) (hpS : Q.proj p.1 ∈ S) :=
    QuantumModuli.contMDiffAt_linear_of_zpow (k := k)
      (w := fun p => (√(∑ j, ‖F.toFun p j‖ ^ 2) : ℂ) ^ k * w p) (hφ p hpS)
      ((F.mem_verlindeFibre (i (Q.proj p.1))).1.1 p) ((hGw _ hpS).self_of_nhds p.1 rfl).1
      ((F.mem_verlindeFibre (i (Q.proj p.1))).2.1 p) (by
        filter_upwards [(hcont.comp continuous_subtype_val).continuousAt.eventually (hGw _ hpS)]
          with q hq
        rw [(hq q.1 rfl).2]
        exact congrArg (fun z => G _ z * _) (congrFun (hL2 _) (Q.projIrr q)))
  refine ⟨fun p hpS => ?_, fun p hpS => mul_ne_zero (zpow_ne_zero _ (hN p))
    (div_ne_zero_iff.1 ((hw _ hpS).2 p (by rw [hp]))).1, fun c p hpS => ?_,
    fun p hpS => (hloc p hpS).1, fun p hpS => (hloc p hpS).2⟩
  · have h1 := ((hGw _ hpS).self_of_nhds p rfl).1
    have h2 : ContinuousAt (fun q => G (Q.proj p) (L.chart (Q.proj p) (Q.proj q)) *
        F.toFun q (i (Q.proj p)) ^ k) p :=
      (ContinuousAt.comp (f := fun q => L.chart (Q.proj p) (Q.proj q))
        (hG _ hpS).self_of_nhds.continuousAt
        (((L.chart _).continuousAt (L.mem_source _)).comp hcont.continuousAt)).mul
        (((continuous_apply _).comp F.continuous_toFun).continuousAt.zpow₀ k (Or.inl h1))
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [hcont.continuousAt.eventually (hGw _ hpS)] with q hq using (hq q rfl).2.symm
  · have h1 := ((hGw _ hpS).self_of_nhds p rfl).2
    have h2 := ((hGw _ hpS).self_of_nhds (c • p) (hproj c p)).2
    rw [h1, h2, mul_assoc, ← mul_zpow, congrFun (F.toFun_smul rfl c p) (i (Q.proj p)),
      Pi.smul_apply, smul_eq_mul, mul_comm (c : ℂ)]

end QuantumRep.SUn
