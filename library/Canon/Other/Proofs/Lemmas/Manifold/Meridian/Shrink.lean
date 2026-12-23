import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Homotopy.Basic

/-!
# Small meridians

Every meridian of a piece of a set can be shrunk, off the set, into a small ball about a point of
the piece, where it is a meridian also when a closed set missed by the piece is added, and bounds
a disc off that closed set.

## Main results

* `Canon.IsMeridianLoop.exists_near`, `Canon.IsMeridianLoop.exists_avoiding`
* `Canon.IsMeridianLoop.restrict`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def squeeze₃ (δ : ℝ) (x : E3) : E3 := δ • OpenPartialHomeomorph.univUnitBall x

private lemma squeeze₃_apply (δ : ℝ) (x : E3) :
    squeeze₃ δ x = (δ * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
  rw [squeeze₃, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]

private lemma isLocalDiffeomorph_squeeze₃ {δ : ℝ} (hδ : δ ≠ 0) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (squeeze₃ δ) := fun w ↦ by
  have hball : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (OpenPartialHomeomorph.univUnitBall : E3 → E3) w :=
    ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
       open_source := isOpen_univ
       open_target := isOpen_ball
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
      mem_univ _, fun _ _ ↦ rfl⟩
  exact hball.comp _ _
    ((LinearEquiv.smulOfUnit (Units.mk0 δ hδ) : E3 ≃ₗ[ℝ] _)
      |>.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)

private lemma isOrientationPreserving_squeeze₃ {δ : ℝ} (hδ : 0 < δ) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (squeeze₃ δ) := by
  have hl := isLocalDiffeomorph_squeeze₃ hδ.ne'
  have hg : HasFDerivAt (fun x : E3 ↦ δ * (√(1 + ‖x‖ ^ 2))⁻¹) (0 : E3 →L[ℝ] ℝ) 0 := by
    have h1 := ((hasFDerivAt_id (0 : E3)).norm_sq.const_add 1).sqrt (by simp)
    have h2 := ((hasDerivAt_inv (x := √(1 + ‖(0 : E3)‖ ^ 2))
      (by simp)).comp_hasFDerivAt (0 : E3) h1).const_mul δ
    refine h2.congr_fderiv ?_
    ext v; simp
  have hd : HasFDerivAt (squeeze₃ δ) (δ • ContinuousLinearMap.id ℝ E3) 0 := by
    rw [show squeeze₃ δ = fun x ↦ (δ * (√(1 + ‖x‖ ^ 2))⁻¹) • x from funext (squeeze₃_apply δ)]
    refine (hg.smul (hasFDerivAt_id 0)).congr_fderiv ?_
    ext v; simp
  have h0 :
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (squeeze₃ δ) 0 := by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv, hd.fderiv]
    show 0 < LinearMap.det (δ • LinearMap.id : E3 →ₗ[ℝ] _)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  exact fun v ↦ h0.of_isPreconnected isPreconnected_univ
    (fun y _ ↦ (hl y).contMDiffAt.of_le (by simp))
    (fun y _ ↦ bijective_differential (hl y) (by simp)) (mem_univ 0) (mem_univ v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {K C : Set M} {a : ℝ → M} {D : Set ℝ}

/-- A meridian has a middle: any closed set that misses the middle can be added, the meridian
shrunk off the set being one along the parameters off the closed set, and that one is
null-homotopic off the closed set. -/
theorem IsMeridianLoop.exists_near {γ : C(Circle, ↥Kᶜ)} (hγ : IsMeridianLoop o K a D γ) :
    ∃ t ∈ D, ∀ C : Set M, IsClosed C → a t ∉ C →
      ∃ γ' : C(Circle, ↥(K ∪ C)ᶜ), IsMeridianLoop o (K ∪ C) a {u | u ∈ D ∧ a u ∉ C} γ' ∧
      ((ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)).comp γ').Homotopic γ ∧
      ∃ c, ((ContinuousMap.inclusion (compl_subset_compl.2 subset_union_right)).comp γ').Homotopic
        (ContinuousMap.const _ c) := by
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x =>
    (hloc x).contMDiffAt.continuousAt
  refine ⟨s 0, (hsa 0).1, fun C hC ha => ?_⟩
  have h0 : φ 0 ∉ C := by
    rwa [← (hsa 0).2, show (!₂[0, 0, 0] : E3) = 0 by ext k; fin_cases k <;> simp] at ha
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 (hC.isOpen_compl.preimage hφc) 0 h0
  have hlt : ∀ x, squeeze₃ δ x ∈ ball (0 : E3) δ := fun x => by
    have h : ‖OpenPartialHomeomorph.univUnitBall x‖ < 1 :=
      mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x))
    rw [mem_ball_zero_iff, squeeze₃, norm_smul, Real.norm_of_nonneg hδ.le]
    exact (mul_lt_mul_of_pos_left h hδ).trans_eq (mul_one δ)
  have hfac : ∀ x : E3, 0 < δ * (√(1 + ‖x‖ ^ 2))⁻¹ := fun x => by positivity
  have haxis : ∀ x, φ (squeeze₃ δ x) ∈ K ∪ C ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    rw [mem_union, or_iff_left (hball (hlt x)), hK, squeeze₃_apply]
    simp [(hfac x).ne']
  let p : Circle → E3 := fun w => !₂[(w : ℂ).re, (w : ℂ).im, 0]
  have hp : Continuous p :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
  have hp0 : ∀ w, ¬ ((p w) 0 = 0 ∧ (p w) 1 = 0) := fun w ⟨a, b⟩ => by
    simp [p] at a b
    exact Circle.coe_ne_zero w (Complex.ext a b)
  have hloc' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (squeeze₃ δ) := isLocalDiffeomorph_squeeze₃ hδ.ne'
  have hmem : ∀ w, φ (squeeze₃ δ (p w)) ∈ (K ∪ C)ᶜ := fun w h => hp0 w ((haxis _).1 h)
  let γ' : C(Circle, ↥(K ∪ C)ᶜ) := ⟨fun w => ⟨_, hmem w⟩,
    (hφc.comp ((continuous_iff_continuousAt.2 fun x =>
      (hloc' x).contMDiffAt.continuousAt).comp hp)).subtype_mk hmem⟩
  have hnorm : ∀ w, ‖p w‖ ^ 2 = 1 := fun w => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have := Circle.normSq_coe w
    rw [Complex.normSq_apply] at this
    simp [p]; linarith
  set ρ : ℝ := δ * (√2)⁻¹ with hρ
  have hρpos : 0 < ρ := by positivity
  have hγ' : ∀ w, (γ' w : M) = φ (ρ • p w) := fun w => by
    show φ (squeeze₃ δ (p w)) = _
    rw [squeeze₃_apply, hnorm, one_add_one_eq_two]
  have hoff : ∀ z, a (s (squeeze₃ δ !₂[0, 0, z] 2)) ∉ C := fun z => by
    rw [← (hsa _).2]
    convert hball (hlt !₂[0, 0, z]) using 3
    rw [squeeze₃_apply]
    ext k; fin_cases k <;> simp
  refine ⟨γ', ⟨φ ∘ squeeze₃ δ, fun x => (hloc' x).comp _ _ (hloc _),
    hinj.comp fun x y e => OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
      (smul_right_injective _ hδ.ne' e),
    IsOrientationPreserving.comp (fun x => hor x) (isOrientationPreserving_squeeze₃ hδ)
      (fun y => (hloc y).mdifferentiableAt (by simp))
      (fun y => (hloc' y).mdifferentiableAt (by simp)),
    haxis, ⟨fun z => s (squeeze₃ δ !₂[0, 0, z] 2), ?_, ?_,
      fun z => ⟨⟨(hsa _).1, hoff z⟩, ?_⟩⟩,
    fun w => rfl⟩, ?_, ?_⟩
  · refine hs.comp fun z z' hzz => ?_
    have key : StrictMono fun u : ℝ => u / √(1 + u ^ 2) := strictMono_of_deriv_pos fun u => by
      have hu : (0 : ℝ) < 1 + u ^ 2 := by positivity
      have hsq := ((hasDerivAt_pow 2 u).const_add 1).sqrt hu.ne'
      rw [show deriv (fun u : ℝ => u / √(1 + u ^ 2)) u = _ from
        ((hasDerivAt_id u).div hsq (Real.sqrt_pos.2 hu).ne').deriv]
      have h2 := Real.mul_self_sqrt hu.le
      refine div_pos ?_ (by positivity)
      field_simp
      simp
      nlinarith
    have hval : ∀ u : ℝ, squeeze₃ δ !₂[0, 0, u] 2 = δ * (u / √(1 + u ^ 2)) := fun u => by
      rw [squeeze₃_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [div_eq_mul_inv]; ring
    rw [hval, hval]
    exact mul_lt_mul_of_pos_left (key hzz) hδ
  · exact hsc.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((continuous_iff_continuousAt.2 fun x => (hloc' x).contMDiffAt.continuousAt).comp
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop))))
  · show φ (squeeze₃ δ _) = _
    rw [← (hsa _).2]
    refine congrArg φ ?_
    rw [squeeze₃_apply]
    ext k; fin_cases k <;> simp
  · let sc : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * ρ + t
    have hsc' : ∀ t, 0 < sc t := fun t => by
      rcases t.2.1.lt_or_eq with h | h
      · have : 0 ≤ (1 - (t : ℝ)) * ρ := mul_nonneg (by linarith [t.2.2]) hρpos.le
        simp only [sc]; linarith
      · simp only [sc, ← h]; simpa using hρpos
    have hm : ∀ z : unitInterval × Circle, φ (sc z.1 • p z.2) ∈ Kᶜ := fun z h => by
      obtain ⟨a, b⟩ := (hK _).1 h
      simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, (hsc' z.1).ne', false_or] at a b
      exact hp0 _ ⟨a, b⟩
    let R : C(unitInterval × Circle, ↥Kᶜ) := ⟨fun z => ⟨_, hm z⟩,
      (hφc.comp (Continuous.smul (f := fun z => sc z.1) (by fun_prop)
        (hp.comp continuous_snd))).subtype_mk hm⟩
    exact ⟨{ toContinuousMap := R
             map_zero_left := fun w => Subtype.ext (by
               show φ (sc 0 • p w) = (γ' w : M)
               simp [sc, hγ'])
             map_one_left := fun w => Subtype.ext (by
               show φ (sc 1 • p w) = (γ w : M)
               simp [sc, hw, p]) }⟩
  · have hm : ∀ z : unitInterval × Circle, φ (((1 - (z.1 : ℝ)) * ρ) • p z.2) ∈ Cᶜ := fun z => by
      refine hball (mem_ball_zero_iff.2 ?_)
      have h1 : ‖p z.2‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg (p z.2)), hnorm, Real.sqrt_one]
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (mul_nonneg (by linarith [z.1.2.2]) hρpos.le)]
      refine (mul_le_of_le_one_left hρpos.le (by linarith [z.1.2.1])).trans_lt ?_
      exact mul_lt_of_lt_one_right hδ (inv_lt_one_of_one_lt₀
        (Real.lt_sqrt_of_sq_lt (by norm_num)))
    let R : C(unitInterval × Circle, ↥Cᶜ) := ⟨fun z => ⟨_, hm z⟩,
      (hφc.comp (Continuous.smul (f := fun z : unitInterval × Circle => (1 - (z.1 : ℝ)) * ρ)
        (by fun_prop)
        (hp.comp continuous_snd))).subtype_mk hm⟩
    exact ⟨⟨φ 0, h0⟩, ⟨{ toContinuousMap := R
                         map_zero_left := fun w => Subtype.ext (by
                           show φ (((1 - ((0 : unitInterval) : ℝ)) * ρ) • p w) = (γ' w : M)
                           simp [hγ'])
                         map_one_left := fun w => Subtype.ext (by
                           show φ (((1 - ((1 : unitInterval) : ℝ)) * ρ) • p w) = φ 0
                           simp) }⟩⟩

/-- A meridian is homotopic off the set to one that is a meridian also with a closed set added
that the piece misses, and that one is null-homotopic off the closed set. -/
theorem IsMeridianLoop.exists_avoiding {γ : C(Circle, ↥Kᶜ)} (hγ : IsMeridianLoop o K a D γ)
    (hC : IsClosed C) (ha : ∀ t ∈ D, a t ∉ C) :
    ∃ γ' : C(Circle, ↥(K ∪ C)ᶜ), IsMeridianLoop o (K ∪ C) a D γ' ∧
      ((ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)).comp γ').Homotopic γ ∧
      ∃ c, ((ContinuousMap.inclusion (compl_subset_compl.2 subset_union_right)).comp γ').Homotopic
        (ContinuousMap.const _ c) := by
  obtain ⟨t, ht, hnear⟩ := hγ.exists_near
  obtain ⟨γ', ⟨φ, hl, hi, ho, hK, ⟨s, hs, hsc, hsa⟩, hw⟩, h, h'⟩ := hnear C hC (ha t ht)
  exact ⟨γ', ⟨φ, hl, hi, ho, hK, ⟨s, hs, hsc, fun z => ⟨(hsa z).1.1, (hsa z).2⟩⟩, hw⟩, h, h'⟩

/-- A meridian is one in a smaller set that contains its piece. -/
theorem IsMeridianLoop.restrict {γ : C(Circle, ↥Kᶜ)} (h : IsMeridianLoop o K a D γ) (hCK : C ⊆ K)
    (ha : ∀ t ∈ D, a t ∈ C) (f : C(↥Kᶜ, ↥Cᶜ)) (hf : ∀ x, (f x : M) = x) :
    IsMeridianLoop o C a D (f.comp γ) := by
  obtain ⟨φ, h1, h2, h3, h4, ⟨s, hs, hsc, hsa⟩, h6⟩ := h
  refine ⟨φ, h1, h2, h3, fun x => ⟨fun hx => (h4 x).1 (hCK hx), fun hx => ?_⟩,
    ⟨s, hs, hsc, hsa⟩, fun w => (hf _).trans (h6 w)⟩
  rw [show x = !₂[0, 0, x 2] by ext k; fin_cases k <;> simp [hx.1, hx.2], (hsa _).2]
  exact ha _ (hsa _).1

end Canon

end
