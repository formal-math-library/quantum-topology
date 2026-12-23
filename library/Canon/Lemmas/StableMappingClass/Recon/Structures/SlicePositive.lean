/-
Immersions into fibres that preserve orientation.
-/
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Agreement
import Canon.Lemmas.StableMappingClass.Recon.Structures.SliceMetric

/-!
# Orientation of immersions into fibres

An immersion of an oriented surface into a fibre of a ball family is positive when in fibred
charts its differential preserves orientation; the chart does not matter, as two of them differ by
a complex factor.  In a smooth family of immersions over a connected set of parameters all are
positive as soon as one is.

## Main definitions

* `StableMappingClass.Recon.IsPositiveSlice o η`.

## Main results

* `StableMappingClass.Recon.IsPositiveSlice.det_coordDeriv_pos`: in every fibred chart.
* `StableMappingClass.Recon.isPositiveSlice_of_isPreconnected`: along connected families.
-/

open Set Metric Filter Topology Function Complex StableMappingClass.Moduli
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ} {B : BallFamilyData g n d}
  {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  (o : Manifold.Orientation (𝓡 2) X)

/-- A map into the fibres preserves orientation, read in fibred charts. -/
def IsPositiveSlice (η : X → B.total) : Prop :=
  ∀ x, 0 < (coordDeriv o (fun x' => (fibredChartAt B (η x) (η x')).1) x).det

variable {η : X → B.total} {b : Fin d → ℂ} {x : X}
  {Φ Φ' : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))}

variable {o}

/-- **The sign of the determinant does not depend on the fibred chart.** -/
theorem det_coordDeriv_pos_iff (hΦ : IsFibredChartAt B Φ) (hΦ' : IsFibredChartAt B Φ')
    (hb : ∀ x', B.proj (η x') = b) (hη : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)
    (hinj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)) (hx : η x ∈ Φ.source)
    (hx' : η x ∈ Φ'.source) :
    0 < (coordDeriv o (fun x' => (Φ' (η x')).1) x).det ↔
      0 < (coordDeriv o (fun x' => (Φ (η x')).1) x).det := by
  obtain ⟨c, hc, hcu⟩ := exists_sliceDeriv_eq_mul hΦ hΦ' hb hη hinj hx hx'
  have e : coordDeriv o (fun x' => (Φ' (η x')).1) x =
      (ContinuousLinearMap.mul ℝ ℂ c).comp (coordDeriv o (fun x' => (Φ (η x')).1) x) := by
    ext1 v
    exact hcu _
  have hdet : ((ContinuousLinearMap.mul ℝ ℂ c).comp (coordDeriv o (fun x' => (Φ (η x')).1) x)).det =
      (ContinuousLinearMap.mul ℝ ℂ c).det * (coordDeriv o (fun x' => (Φ (η x')).1) x).det :=
    LinearMap.det_comp _ _
  rw [e, hdet, det_mulCLM]
  exact mul_pos_iff_of_pos_left (normSq_pos.2 hc)

/-- A positive immersion has positive determinant in every fibred chart. -/
theorem IsPositiveSlice.det_coordDeriv_pos (h : IsPositiveSlice o η) (hΦ : IsFibredChartAt B Φ)
    (hb : ∀ x', B.proj (η x') = b) (hη : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)
    (hinj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)) (hx : η x ∈ Φ.source) :
    0 < (coordDeriv o (fun x' => (Φ (η x')).1) x).det :=
  (det_coordDeriv_pos_iff (fibredChartAt_spec (η x)).1 hΦ hb hη hinj
    (fibredChartAt_spec (η x)).2 hx).2 (h x)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
  {H : P × X → B.total} {c : P → Fin d → ℂ}

/-- At a point the determinant of a smooth family is positive near a parameter exactly when it is
positive at it. -/
theorem eventually_det_coordDeriv_pos_iff (hU : IsOpen U)
    (hH : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ H (U ×ˢ univ))
    (hb : ∀ p ∈ U, ∀ x, B.proj (H (p, x)) = c p)
    (hinj : ∀ p ∈ U, ∀ x,
      Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x' => H (p, x')) x))
    {p₁ : P} (hp₁ : p₁ ∈ U) (x : X) :
    ∀ᶠ p in 𝓝 p₁,
      (0 < (coordDeriv o (fun x' => (fibredChartAt B (H (p, x)) (H (p, x'))).1) x).det) ↔
      (0 < (coordDeriv o (fun x' => (fibredChartAt B (H (p₁, x)) (H (p₁, x'))).1) x).det) := by
  obtain ⟨hΨ, hyΨ⟩ := fibredChartAt_spec (B := B) (H (p₁, x))
  set Ψ := fibredChartAt B (H (p₁, x))
  set φ := extChartAt (𝓡 2) x
  have hz : φ x ∈ φ.target := mem_extChartAt_target x
  have hx : φ.symm (φ x) = x := extChartAt_to_inv x
  have hd : ∀ p ∈ U, MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x' => H (p, x')) x :=
    fun p hp => ((hH.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hcont : ContinuousAt (fun p => H (p, x)) p₁ :=
    (hH.continuousOn.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hp₁, trivial⟩)).comp
      (f := fun p => (p, x)) (continuousAt_id.prodMk continuousAt_const)
  let G : P × Plane → ℂ := fun w => (Ψ (H (w.1, φ.symm w.2))).1
  have hG : ContDiffAt ℝ ∞ G (p₁, φ x) := by
    have h1 : ContMDiffAt 𝓘(ℝ, P × Plane) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
        (fun w : P × Plane => H (w.1, φ.symm w.2)) (p₁, φ x) :=
      ContMDiffAt.comp (g := H) (p₁, φ x)
        (hH.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp₁, trivial⟩))
        (contDiff_fst.contMDiff.contMDiffAt.prodMk
          (((contMDiffOn_extChartAt_symm x).contMDiffAt
            ((isOpen_extChartAt_target x).mem_nhds hz)).comp (p₁, φ x)
              contDiff_snd.contMDiff.contMDiffAt))
    refine (contDiff_fst.contMDiff.contMDiffAt.comp (p₁, φ x) (ContMDiffAt.comp (p₁, φ x)
      (hΨ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds ?_)) h1)).contDiffAt
    change H (p₁, φ.symm (φ x)) ∈ Ψ.source
    rwa [hx]
  let A : P → Plane →L[ℝ] ℂ := fun p => fderiv ℝ (fun z' => G (p, z')) (φ x)
  have hA : ContinuousAt A p₁ := by
    refine (ContDiffAt.fderiv (n := ∞) (m := (0 : WithTop ℕ∞)) (f := fun p z' => G (p, z'))
      ?_ contDiffAt_const (by simp)).continuousAt
    exact hG
  have hval : ∀ᶠ p in 𝓝 p₁, p ∈ U ∧ H (p, x) ∈ Ψ.source ∧
      coordDeriv o (fun x' => (Ψ (H (p, x'))).1) x =
        (A p).comp ((orientedModel o x).symm : ℂ →L[ℝ] Plane) := by
    filter_upwards [hU.mem_nhds hp₁, hcont.preimage_mem_nhds (Ψ.open_source.mem_nhds hyΨ)]
      with p hp hpΨ
    refine ⟨hp, hpΨ, ?_⟩
    obtain ⟨-, D, L, -, hL, hD, -⟩ := sliceDeriv_spec hΨ (hb p hp) (hd p hp) (hinj p hp x) hpΨ
    have hF := ((hasMFDerivAt_iff_hasFDerivAt.2
      (ContinuousLinearMap.fst ℝ ℂ (Fin d → ℂ)).hasFDerivAt).comp x (hD.comp x hL))
    have hm : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x' => (Ψ (H (p, x'))).1) x :=
      hF.mdifferentiableAt
    have e : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x' => (Ψ (H (p, x'))).1) x = A p := by
      rw [MDifferentiableAt.mfderiv hm]
      simp [A, G, writtenInExtChartAt, φ, comp_def]
      rfl
    rw [coordDeriv, e]
    rfl
  have hpos : ContinuousAt
      (fun p => ((A p).comp ((orientedModel o x).symm : ℂ →L[ℝ] Plane)).det) p₁ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (hA.clm_comp continuousAt_const)
  have hne : ((A p₁).comp ((orientedModel o x).symm : ℂ →L[ℝ] Plane)).det ≠ 0 := by
    rw [← hval.self_of_nhds.2.2]
    obtain ⟨hbij, -⟩ := sliceDeriv_spec hΨ (hb p₁ hp₁) (hd p₁ hp₁) (hinj p₁ hp₁ x) hyΨ
    exact (LinearEquiv.ofBijective
      (coordDeriv o (fun x' => (Ψ (H (p₁, x'))).1) x).toLinearMap
      (hbij.comp (orientedModel o x).symm.bijective)).isUnit_det'.ne_zero
  have hsign : ∀ᶠ p in 𝓝 p₁, (0 < ((A p).comp ((orientedModel o x).symm : ℂ →L[ℝ] Plane)).det) ↔
      0 < ((A p₁).comp ((orientedModel o x).symm : ℂ →L[ℝ] Plane)).det := by
    rcases hne.lt_or_gt with hneg | hp
    · filter_upwards [hpos.eventually (gt_mem_nhds hneg)] with p h
      exact iff_of_false (by linarith) (by linarith)
    · filter_upwards [hpos.eventually (lt_mem_nhds hp)] with p h
      exact iff_of_true h hp
  filter_upwards [hval, hsign] with p hp hps
  obtain ⟨hpU, hpΨ, hpe⟩ := hp
  rw [det_coordDeriv_pos_iff hΨ (fibredChartAt_spec _).1 (hb p hpU) (hd p hpU) (hinj p hpU x)
    hpΨ (fibredChartAt_spec _).2, hpe, hps, ← hval.self_of_nhds.2.2]

/-- **Along a connected family all immersions are positive if one is.** -/
theorem isPositiveSlice_of_isPreconnected (hU : IsOpen U) (hUc : IsPreconnected U)
    (hH : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ H (U ×ˢ univ))
    (hb : ∀ p ∈ U, ∀ x, B.proj (H (p, x)) = c p)
    (hinj : ∀ p ∈ U, ∀ x,
      Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x' => H (p, x')) x))
    {p₀ : P} (hp₀ : p₀ ∈ U) (h₀ : IsPositiveSlice o fun x => H (p₀, x)) {p : P} (hp : p ∈ U) :
    IsPositiveSlice o fun x => H (p, x) := fun x => by
  classical
  let s : P → Bool := fun q =>
    decide (0 < (coordDeriv o (fun x' => (fibredChartAt B (H (q, x)) (H (q, x'))).1) x).det)
  have hs : ContinuousOn s U := fun q hq => by
    refine (continuousAt_const.congr (f := fun _ => s q) ?_).continuousWithinAt
    filter_upwards [eventually_det_coordDeriv_pos_iff (o := o) hU hH hb hinj hq x] with q' hq'
    exact decide_eq_decide.2 hq'.symm
  have h := hUc.constant hs hp hp₀
  exact of_decide_eq_true (h.trans (decide_eq_true (h₀ x)))

end StableMappingClass.Recon
