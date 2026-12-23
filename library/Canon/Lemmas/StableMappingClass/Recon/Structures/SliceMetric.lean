/-
The metrics of a smooth family of surfaces in the fibres of a ball family.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibredChart
import Canon.Lemmas.StableMappingClass.Recon.Framed.Fields
import Canon.Lemmas.StableMappingClass.Recon.Framed.Trivialisation
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Coordinate
import Canon.Lemmas.StableMappingClass.Recon.Structures.Normalise

/-!
# Metrics of surfaces in fibres

An immersion of an oriented surface into a fibre of a ball family turns multiplication by `i` of
the tangent line of the fibre into a rotation of the tangent plane of the surface.  Adding to a
metric its pullback by the rotation gives a metric for which the coordinates of the fibre are
isothermal where the immersion preserves orientation, smooth in the parameters of the immersion.

## Main definitions

* `StableMappingClass.Recon.sliceDeriv Φ η`: an immersion read in a fibred chart.
* `StableMappingClass.Recon.sliceMetric h η`: the metric.

## Main results

* `StableMappingClass.Recon.exists_sliceDeriv_eq_mul`: the reading in two fibred charts.
* `StableMappingClass.Recon.isIsothermalAt_sliceMetric`: fibre coordinates are isothermal.
* `StableMappingClass.Recon.isMetricFamilyOn_sliceMetric`: smoothness.
-/

open Set Metric Filter Topology Function Complex StableMappingClass.Moduli
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

variable {B : BallFamilyData g n d}

variable (B) in
/-- Fibred charts cover the total space. -/
theorem exists_isFibredChartAt (y : B.total) :
    ∃ Φ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ)),
      IsFibredChartAt B Φ ∧ y ∈ Φ.source := by
  obtain ⟨Φ, h1, -, -, h2, h3, h4⟩ := exists_fibredChart (U := univ) isOpen_univ
    (B.mdifferentiable_proj.mdifferentiableOn) (mem_univ y) (B.surjective_mfderiv y) (by simp)
  exact ⟨Φ, ⟨h2, h3, h4⟩, h1⟩

variable (B) in
/-- A chosen fibred chart at a point. -/
def fibredChartAt (y : B.total) : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ)) :=
  (exists_isFibredChartAt B y).choose

/-- Its properties. -/
theorem fibredChartAt_spec (y : B.total) :
    IsFibredChartAt B (fibredChartAt B y) ∧ y ∈ (fibredChartAt B y).source :=
  (exists_isFibredChartAt B y).choose_spec

variable {Φ Φ' : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))}

/-- A fibred chart is smooth for the real structures. -/
theorem IsFibredChartAt.contMDiffOn (hΦ : IsFibredChartAt B Φ) :
    ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ × (Fin d → ℂ)) ∞ Φ Φ.source :=
  contMDiffOn_real_of_mdifferentiableOn Φ.open_source hΦ.mdifferentiableOn

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  (o : Manifold.Orientation (𝓡 2) X)

variable (Φ) in
/-- The differential of a map into the total space followed by the fibre coordinate of a chart. -/
def sliceDeriv (η : X → B.total) (x : X) : Plane →L[ℝ] ℂ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x' => (Φ (η x')).1) x

variable {η : X → B.total} {b : Fin d → ℂ} {x : X}

omit [IsManifold (𝓡 2) ∞ X] in
/-- A map into a fibre which is an immersion at a point has bijective differential in a fibred
chart, and is determined by it there. -/
theorem sliceDeriv_spec (hΦ : IsFibredChartAt B Φ) (hb : ∀ x', B.proj (η x') = b)
    (hη : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)
    (hinj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)) (hx : η x ∈ Φ.source) :
    Bijective (sliceDeriv Φ η x) ∧
      ∃ (D : (Fin (d + 1) → ℂ) →L[ℂ] ℂ × (Fin d → ℂ)) (L : Plane →L[ℝ] Fin (d + 1) → ℂ),
        Injective D ∧
        HasMFDerivAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x L ∧
        HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ × (Fin d → ℂ)) Φ (η x)
          (D.restrictScalars ℝ) ∧
        ∀ u, D (L u) = (sliceDeriv Φ η x u, 0) := by
  obtain ⟨D, hD⟩ : ∃ D : (Fin (d + 1) → ℂ) →L[ℂ] ℂ × (Fin d → ℂ),
      D = mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) Φ (η x) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Plane →L[ℝ] Fin (d + 1) → ℂ,
      HasMFDerivAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x L := ⟨_, hη.hasMFDerivAt⟩
  have hm := hΦ.mdifferentiableOn.mdifferentiableAt (Φ.open_source.mem_nhds hx)
  have hs := hΦ.mdifferentiableOn_symm.mdifferentiableAt
    (Φ.open_target.mem_nhds (Φ.map_source hx))
  obtain ⟨D', hD'⟩ : ∃ D' : ℂ × (Fin d → ℂ) →L[ℂ] Fin (d + 1) → ℂ,
      D' = mfderiv 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Φ.symm (Φ (η x)) := ⟨_, rfl⟩
  have hDinj : Injective D := by
    have hid : id =ᶠ[𝓝 (η x)] Φ.symm ∘ Φ :=
      eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy => (Φ.left_inv hy).symm
    have hc := ((hs.hasMFDerivAt.comp (η x) hm.hasMFDerivAt).congr_of_eventuallyEq
      hid).mfderiv.symm.trans mfderiv_id
    rw [← hD, ← hD'] at hc
    exact LeftInverse.injective (g := D') fun v => DFunLike.congr_fun hc v
  have hr := hasMFDerivAt_real hm hD
  have hc := hr.comp x hL
  -- the two coordinates
  have h1 : ∀ u, sliceDeriv Φ η x u = (D (L u)).1 := fun u => by
    have h := ((hasMFDerivAt_iff_hasFDerivAt.2
      (ContinuousLinearMap.fst ℝ ℂ (Fin d → ℂ)).hasFDerivAt).comp x hc).mfderiv
    exact DFunLike.congr_fun h u
  have h2 : ∀ u, (D (L u)).2 = 0 := fun u => by
    have hconst : (fun _ : X => b) =ᶠ[𝓝 x] fun x' => (Φ (η x')).2 :=
      eventually_of_mem (hη.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hx))
        fun y hy => ((hΦ.snd_eq _ hy).trans (hb y)).symm
    have h := (((hasMFDerivAt_iff_hasFDerivAt.2
      (ContinuousLinearMap.snd ℝ ℂ (Fin d → ℂ)).hasFDerivAt).comp x hc).congr_of_eventuallyEq
        hconst).mfderiv.symm.trans mfderiv_const
    exact DFunLike.congr_fun h u
  have hLinj : Injective L := by
    rwa [hL.mfderiv] at hinj
  have hdet : ∀ u, D (L u) = (sliceDeriv Φ η x u, 0) := fun u =>
    Prod.ext (h1 u).symm (h2 u)
  have hi : Injective (sliceDeriv Φ η x) := fun u v h =>
    hLinj (hDinj (by rw [hdet, hdet, h]))
  have hdim : Module.finrank ℝ Plane = Module.finrank ℝ ℂ := by
    simp [Complex.finrank_real_complex]
  exact ⟨⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (sliceDeriv Φ η x).toLinearMap) hdim).1 hi⟩, D, L, hDinj, hL, hr, hdet⟩

omit [IsManifold (𝓡 2) ∞ X] in
/-- **Two fibred charts read an immersion into a fibre up to a complex factor.** -/
theorem exists_sliceDeriv_eq_mul (hΦ : IsFibredChartAt B Φ) (hΦ' : IsFibredChartAt B Φ')
    (hb : ∀ x', B.proj (η x') = b) (hη : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)
    (hinj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)) (hx : η x ∈ Φ.source)
    (hx' : η x ∈ Φ'.source) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u, sliceDeriv Φ' η x u = c * sliceDeriv Φ η x u := by
  obtain ⟨hA, D, L, hD, hL, -, hDL⟩ := sliceDeriv_spec hΦ hb hη hinj hx
  obtain ⟨hA', D', L', -, hL', -, hDL'⟩ := sliceDeriv_spec hΦ' hb hη hinj hx'
  obtain rfl : L' = L := hasMFDerivAt_unique hL' hL
  obtain ⟨u₁, hu₁⟩ := hA.2 1
  refine ⟨sliceDeriv Φ' η x u₁, fun h => ?_, fun u => ?_⟩
  · have : u₁ = 0 := hA'.1 (h.trans (map_zero _).symm)
    rw [this, map_zero] at hu₁
    exact zero_ne_one hu₁
  · have hline : L' u = sliceDeriv Φ η x u • L' u₁ := hD (by
      rw [map_smul, hDL, hDL, hu₁, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one])
    have h := congrArg (fun v => (D' v).1) hline
    simpa [hDL', mul_comm] using h

/-- The rotation of the tangent plane by multiplication by `i` in the fibre. -/
def sliceRot (η : X → B.total) (x : X) : Plane →L[ℝ] Plane :=
  (sliceDeriv (fibredChartAt B (η x)) η x).inverse.comp
    ((ContinuousLinearMap.mul ℝ ℂ I).comp (sliceDeriv (fibredChartAt B (η x)) η x))

omit [IsManifold (𝓡 2) ∞ X] in
/-- The rotation is read as multiplication by `i` in every fibred chart. -/
theorem sliceDeriv_sliceRot (hΦ : IsFibredChartAt B Φ) (hb : ∀ x', B.proj (η x') = b)
    (hη : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)
    (hinj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)) (hx : η x ∈ Φ.source)
    (u : Plane) : sliceDeriv Φ η x (sliceRot η x u) = I * sliceDeriv Φ η x u := by
  obtain ⟨hΦ₀, hx₀⟩ := fibredChartAt_spec (B := B) (η x)
  set A := sliceDeriv (fibredChartAt B (η x)) η x with hA
  have hbij := (sliceDeriv_spec hΦ₀ hb hη hinj hx₀).1
  have hinvA : A.IsInvertible :=
    ⟨(LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv, by ext v; rfl⟩
  obtain ⟨c, -, hc⟩ := exists_sliceDeriv_eq_mul hΦ₀ hΦ hb hη hinj hx₀ hx
  have hrot : A (sliceRot η x u) = I * A u := by
    change A (A.inverse (ContinuousLinearMap.mul ℝ ℂ I (A u))) = I * A u
    rw [hinvA.self_apply_inverse]
    rfl
  rw [hc, hc, hrot]
  ring

/-- The metric of an immersion into fibres: a metric with its pullback by the rotation. -/
def sliceMetric (h : MetricField X) (η : X → B.total) : MetricField X := fun x =>
  h x + (h x).bilinearComp (sliceRot η x) (sliceRot η x)

/-- A form made invariant under multiplication by `i` is a multiple of the standard one. -/
theorem add_apply_mul_I (β : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hs : ∀ u v, β u v = β v u)
    (w z : ℂ) : β w z + β (I * w) (I * z) = (β 1 1 + β I I) * (conj w * z).re := by
  rw [form_eq_of_values hs w z, form_eq_of_values hs (I * w) (I * z)]
  simp only [mul_re, mul_im, I_re, I_im, conj_re, conj_im]
  ring

/-- **Fibre coordinates are isothermal for the metric** where the immersion preserves
orientation. -/
theorem isIsothermalAt_sliceMetric {h : MetricField X} (hs : ∀ u v, h x u v = h x v u)
    (hp : ∀ u, u ≠ 0 → 0 < h x u u) (hΦ : IsFibredChartAt B Φ) (hb : ∀ x', B.proj (η x') = b)
    (hη : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)
    (hinj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) η x)) (hx : η x ∈ Φ.source)
    (hdet : 0 < (coordDeriv o (fun x' => (Φ (η x')).1) x).det) :
    IsIsothermalAt o (sliceMetric h η) (fun x' => (Φ (η x')).1) x := by
  obtain ⟨hA, D, L, -, hL, hD, -⟩ := sliceDeriv_spec hΦ hb hη hinj hx
  let Ae : Plane ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (sliceDeriv Φ η x).toLinearMap hA).toContinuousLinearEquiv
  set β : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
    (h x).bilinearComp (Ae.symm : ℂ →L[ℝ] Plane) (Ae.symm : ℂ →L[ℝ] Plane) with hβ
  have hβs : ∀ u v, β u v = β v u := fun u v => hs _ _
  have hpos : 0 < β 1 1 + β I I := add_pos
    (hp _ fun e => one_ne_zero (Ae.symm.injective (e.trans (map_zero _).symm)))
    (hp _ fun e => I_ne_zero (Ae.symm.injective (e.trans (map_zero _).symm)))
  have hval : ∀ u v, sliceMetric h η x u v = (β 1 1 + β I I) *
      (conj (sliceDeriv Φ η x u) * sliceDeriv Φ η x v).re := fun u v => by
    have hrot : ∀ u, Ae.symm (I * sliceDeriv Φ η x u) = sliceRot η x u := fun u => by
      rw [← sliceDeriv_sliceRot hΦ hb hη hinj hx u]
      exact Ae.symm_apply_apply _
    have he : ∀ u, Ae.symm (sliceDeriv Φ η x u) = u := Ae.symm_apply_apply
    rw [← add_apply_mul_I β hβs]
    change h x u v + h x (sliceRot η x u) (sliceRot η x v) =
      h x (Ae.symm (sliceDeriv Φ η x u)) (Ae.symm (sliceDeriv Φ η x v)) +
        h x (Ae.symm (I * sliceDeriv Φ η x u)) (Ae.symm (I * sliceDeriv Φ η x v))
    rw [he, he, hrot, hrot]
  refine ⟨?_, hdet, _, hpos, fun u v => hval _ _⟩
  exact ((hasMFDerivAt_iff_hasFDerivAt.2
    (ContinuousLinearMap.fst ℝ ℂ (Fin d → ℂ)).hasFDerivAt).comp x
      (hD.comp x hL)).mdifferentiableAt

omit [IsManifold (𝓡 2) ∞ X] in
/-- The sum of a metric and its pullback by the rotation is a metric at each point. -/
theorem sliceMetric_symm_pos {h : MetricField X} (hs : ∀ u v, h x u v = h x v u)
    (hp : ∀ u, u ≠ 0 → 0 < h x u u) :
    (∀ u v, sliceMetric h η x u v = sliceMetric h η x v u) ∧
      ∀ u, u ≠ 0 → 0 < sliceMetric h η x u u := by
  refine ⟨fun u v => ?_, fun u hu => ?_⟩
  · change h x u v + h x _ _ = h x v u + h x _ _
    exact congrArg₂ (· + ·) (hs u v) (hs _ _)
  · change 0 < h x u u + h x (sliceRot η x u) (sliceRot η x u)
    refine add_pos_of_pos_of_nonneg (hp u hu) ?_
    by_cases h0 : sliceRot η x u = 0
    · simp [h0]
    · exact (hp _ h0).le

set_option maxSynthPendingDepth 3 in
/-- **The metrics of a smooth family of immersions are a family of metrics.** -/
theorem isMetricFamilyOn_sliceMetric {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (hU : IsOpen U) {h : MetricField X}
    (hh : IsMetricFamilyOn U fun _ => h) {H : P × X → B.total} {c : P → Fin d → ℂ}
    (hH : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ H (U ×ˢ univ))
    (hb : ∀ p ∈ U, ∀ x, B.proj (H (p, x)) = c p)
    (hinj : ∀ p ∈ U, ∀ x,
      Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x' => H (p, x')) x)) :
    IsMetricFamilyOn U fun p => sliceMetric h fun x => H (p, x) := by
  refine ⟨fun x₀ => ?_, fun p hp x => (sliceMetric_symm_pos (hh.symm p hp x) (hh.pos p hp x)).1,
    fun p hp x => (sliceMetric_symm_pos (hh.symm p hp x) (hh.pos p hp x)).2⟩
  rintro ⟨p, z⟩ ⟨hp, hz⟩
  refine ContDiffAt.contDiffWithinAt ?_
  set φ := extChartAt (𝓡 2) x₀
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = H (p, φ.symm z) := ⟨_, rfl⟩
  obtain ⟨hΨ, hyΨ⟩ := fibredChartAt_spec (B := B) y₀
  set Ψ := fibredChartAt B y₀
  -- the family read in the chart and the fibred chart
  have hH₁ : ∀ q ∈ U, ∀ w ∈ φ.target, ContMDiffAt 𝓘(ℝ, P × Plane) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
      (fun w : P × Plane => H (w.1, φ.symm w.2)) (q, w) := fun q hq w hw =>
    ContMDiffAt.comp (g := H) (q, w)
      (hH.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩))
      (contDiff_fst.contMDiff.contMDiffAt.prodMk
        (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hw)).comp (q, w)
            contDiff_snd.contMDiff.contMDiffAt))
  have hsrc : ∀ᶠ w in 𝓝 (p, z), (w.1 ∈ U ∧ w.2 ∈ φ.target) ∧ H (w.1, φ.symm w.2) ∈ Ψ.source :=
    ((hU.prod (isOpen_extChartAt_target x₀)).eventually_mem ⟨hp, hz⟩).and
      ((hH₁ p hp z hz).continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds (hy₀ ▸ hyΨ)))
  let G : P × Plane → ℂ := fun w => (Ψ (H (w.1, φ.symm w.2))).1
  have hG : ContDiffAt ℝ ∞ G (p, z) :=
    (contDiff_fst.contMDiff.contMDiffAt.comp (p, z)
      ((hΨ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hy₀ ▸ hyΨ))).comp
        (f := fun w : P × Plane => H (w.1, φ.symm w.2)) (p, z) (hH₁ p hp z hz))).contDiffAt
  let A : P × Plane → Plane →L[ℝ] ℂ := fun w => fderiv ℝ (fun z' => G (w.1, z')) w.2
  have hA : ContDiffAt ℝ ∞ A (p, z) := by
    refine ContDiffAt.fderiv (f := fun (w : P × Plane) z' => G (w.1, z')) ?_ contDiffAt_snd
      (le_of_eq rfl)
    exact ContDiffAt.comp (g := G) (f := fun v : (P × Plane) × Plane => (v.1.1, v.2)) ((p, z), z)
      hG ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  have hkey : ∀ᶠ w in 𝓝 (p, z), (A w).IsInvertible ∧
      ∀ u, A w u = sliceDeriv Ψ (fun x => H (w.1, x)) (φ.symm w.2)
        (planeDeriv φ.symm w.2 u) := by
    filter_upwards [hsrc] with w hw
    obtain ⟨⟨hw1, hw2⟩, hws⟩ := hw
    have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x => H (w.1, x)) (φ.symm w.2) :=
      ((hH.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hw1, trivial⟩)).comp (φ.symm w.2)
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    obtain ⟨hbij, D, L, -, hL, hD, -⟩ := sliceDeriv_spec hΨ (hb _ hw1) hd (hinj _ hw1 _) hws
    have hF := ((hasMFDerivAt_iff_hasFDerivAt.2
      (ContinuousLinearMap.fst ℝ ℂ (Fin d → ℂ)).hasFDerivAt).comp (φ.symm w.2)
        (hD.comp (φ.symm w.2) hL))
    have hc := hF.comp w.2 (mdifferentiableAt_extChartAt_symm x₀ hw2).hasMFDerivAt
    have e : ∀ u, A w u = sliceDeriv Ψ (fun x => H (w.1, x)) (φ.symm w.2)
        (planeDeriv φ.symm w.2 u) := fun u => by
      have h1 := hc.mfderiv
      rw [mfderiv_eq_fderiv] at h1
      exact (DFunLike.congr_fun h1 u).trans (DFunLike.congr_fun hF.mfderiv _).symm
    have hAb : Bijective (A w) := by
      rw [show ⇑(A w) = fun u => sliceDeriv Ψ (fun x => H (w.1, x)) (φ.symm w.2)
        (planeDeriv φ.symm w.2 u) from funext e]
      exact hbij.comp (bijective_planeDeriv_symm x₀ hw2)
    exact ⟨⟨(LinearEquiv.ofBijective (A w).toLinearMap hAb).toContinuousLinearEquiv,
      by ext v; rfl⟩, e⟩
  let K : P × Plane → Plane →L[ℝ] Plane := fun w =>
    (A w).inverse.comp ((ContinuousLinearMap.mul ℝ ℂ I).comp (A w))
  have hK : ContDiffAt ℝ ∞ K (p, z) :=
    ((hkey.self_of_nhds.1.contDiffAt_map_inverse (n := ∞)).comp (p, z) hA).clm_comp
      (contDiffAt_const.clm_comp hA)
  have hM : ContDiffAt ℝ ∞ (fun w : P × Plane => metricInChart h x₀ w.2) (p, z) :=
    (hh.contDiffOn x₀).contDiffAt ((hU.prod (isOpen_extChartAt_target x₀)).mem_nhds ⟨hp, hz⟩)
  refine (hM.add (contDiffAt_bilinearComp hM hK)).congr_of_eventuallyEq ?_
  filter_upwards [hsrc, hkey] with w hw hwk
  obtain ⟨⟨hw1, hw2⟩, hws⟩ := hw
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x => H (w.1, x)) (φ.symm w.2) :=
    ((hH.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hw1, trivial⟩)).comp (φ.symm w.2)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  obtain ⟨hbij, -⟩ := sliceDeriv_spec hΨ (hb _ hw1) hd (hinj _ hw1 _) hws
  have hrot : ∀ u, planeDeriv φ.symm w.2 (K w u) =
      sliceRot (fun x => H (w.1, x)) (φ.symm w.2) (planeDeriv φ.symm w.2 u) := fun u => by
    refine hbij.1 ?_
    rw [sliceDeriv_sliceRot hΨ (hb _ hw1) hd (hinj _ hw1 _) hws, ← hwk.2, ← hwk.2]
    change A w ((A w).inverse (ContinuousLinearMap.mul ℝ ℂ I (A w u))) = _
    rw [hwk.1.self_apply_inverse]
    rfl
  ext u v
  simp only [metricInChart, pullbackField, sliceMetric,
    ContinuousLinearMap.bilinearComp_apply, add_apply]
  rw [← hrot, ← hrot]

end StableMappingClass.Recon
