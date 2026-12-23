/-
Other coordinates on charts of holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart

/-!
# Changes of charts

We consider other coordinates of charts with an almost complex structure, in particular affine
changes of the coordinates, and the coefficients of the linearised equation in them. If the almost
complex structure is that of a plane, the coefficient of order zero depends on the frame of the
normal directions only.

## Main results

* `SeibergWitten.VortexSurface.IsComplexChart.comp`: other coordinates.
* `SeibergWitten.VortexSurface.IsSurfaceChart.affine`: affine changes of a chart of a curve.
* `SeibergWitten.VortexSurface.mul_curveTerm_eq`: the coefficient of order zero.
-/

open Complex Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {N : Set (ℂ × ℂ)} {G : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- The derivative of coordinates after a change of the plane. -/
theorem IsComplexChart.mfderiv_comp (hG : IsComplexChart he v N G J) {H : ℂ × ℂ → ℂ × ℂ}
    {x : ℂ × ℂ} (hx : H x ∈ N) (hH : DifferentiableAt ℝ H x) (a : ℂ × ℂ) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => G (H x)) x a =
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (H x) (fderiv ℝ H x a) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (H x) :=
    (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  exact congrArg (· a) (h1.hasMFDerivAt.comp x hH.hasFDerivAt.hasMFDerivAt).mfderiv

/-- **Other coordinates of a chart.** -/
theorem IsComplexChart.comp (hG : IsComplexChart he v N G J) {N' : Set (ℂ × ℂ)} (hN' : IsOpen N')
    {H : ℂ × ℂ → ℂ × ℂ} (hH : ContDiffOn ℝ ∞ H N') (hHN : MapsTo H N' N)
    {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hJ' : ContDiffOn ℝ ∞ J' N')
    (h : ∀ x ∈ N', ∀ a, fderiv ℝ H x (J' x a) = J (H x) (fderiv ℝ H x a)) :
    IsComplexChart he v N' (fun x => G (H x)) J' where
  isOpen := hN'
  contMDiffOn := hG.contMDiffOn.comp hH.contMDiffOn hHN
  contDiffOn := hJ'
  leftMul_apply x hx a := by
    have h1 := (hH.contDiffAt (hN'.mem_nhds hx)).differentiableAt (by simp)
    rw [hG.mfderiv_comp (hHN hx) h1, hG.mfderiv_comp (hHN hx) h1, h x hx]
    exact hG.leftMul_apply _ (hHN hx) _

/-- The plane with its real axis turned round for `τ = -1`. -/
def reSign (τ : ℝ) : ℂ →L[ℝ] ℂ := (τ • reCLM).smulRight 1 + imCLM.smulRight I

theorem reSign_apply (τ : ℝ) (z : ℂ) : reSign τ z = ⟨τ * z.re, z.im⟩ := by
  apply Complex.ext <;> simp [reSign]

/-- Affine changes of the coordinates of a chart, and the coefficients of the linearised
equation. -/
theorem IsComplexChart.exists_affine (hG : IsComplexChart he v N G J) {τ l : ℝ} (hτ : τ ^ 2 = 1)
    (hl : 0 < l) (t : ℂ) {u : ℂ} (hu : u ≠ 0) :
    let H (x : ℂ × ℂ) : ℂ × ℂ := (t + l * reSign τ x.1, u * x.2)
    ContDiff ℝ ∞ H ∧ (∀ x a, fderiv ℝ H x a = (l * reSign τ a.1, u * a.2)) ∧
    ∃ J', IsComplexChart he v (H ⁻¹' N) (fun x => G (H x)) J' ∧ ∀ z, H (z, 0) ∈ N → ∀ b,
      let w := t + l * reSign τ z
      curveLead J' z b = u⁻¹ * curveLead J w (u * b) ∧ curveTurn J' z b = τ * curveTurn J w b ∧
        curveTerm J' z b = τ * l * u⁻¹ * curveTerm J w (u * b) := by
  intro H
  let A : ℂ × ℂ →L[ℝ] ℂ × ℂ := (l • reSign τ).prodMap (.mul ℝ ℂ u)
  let B : ℂ × ℂ →L[ℝ] ℂ × ℂ := (l⁻¹ • reSign τ).prodMap (.mul ℝ ℂ u⁻¹)
  have hAB (a : ℂ × ℂ) : A (B a) = a := by
    refine Prod.ext ?_ ?_
    · apply Complex.ext
      · simp [A, B, reSign_apply]
        field_simp
        rw [hτ, one_mul]
      · simp [A, B, reSign_apply]
        field_simp
    · simp [A, B]
      field_simp
  have hHA : H = fun x => (t, 0) + A x := funext fun x => Prod.ext (by simp [H, A]) (by simp [H, A])
  have hH (x : ℂ × ℂ) : HasFDerivAt H A x := hHA ▸ A.hasFDerivAt.const_add _
  have hHc : ContDiff ℝ ∞ H := hHA ▸ contDiff_const.add A.contDiff
  refine ⟨hHc, fun x a => by rw [(hH x).fderiv]; exact Prod.ext (by simp [A]) (by simp [A]),
    fun x => B.comp ((J (H x)).comp A), hG.comp (hG.isOpen.preimage hHc.continuous)
    hHc.contDiffOn (mapsTo_preimage _ _) ?_ fun x hx a => ?_, fun z hz b => ?_⟩
  · exact contDiffOn_const.clm_comp ((hG.contDiffOn.comp hHc.contDiffOn
      (mapsTo_preimage _ _)).clm_comp contDiffOn_const)
  · rw [(hH x).fderiv]
    exact hAB _
  · have h1 : A (1, 0) = (τ * l) • ((1, 0) : ℂ × ℂ) := by
      refine Prod.ext ?_ ?_
      · apply Complex.ext <;> simp [A, reSign_apply, mul_comm]
      · simp [A]
    have h2 : A (0, b) = (0, u * b) := by simp [A]
    have h3 (y : ℂ × ℂ) : B y = (l⁻¹ * reSign τ y.1, u⁻¹ * y.2) :=
      Prod.ext (by simp [B]) (by simp [B])
    have h4 : H (z, 0) = (t + l * reSign τ z, 0) := by simp [H]
    have h5 : HasFDerivAt (fun x => B.comp ((J (H x)).comp A)) _ (z, 0) :=
      (hasFDerivAt_const B (z, (0 : ℂ))).clm_comp ((((hG.contDiffOn.contDiffAt
        (hG.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp (z, 0)
          (hH _)).clm_comp (hasFDerivAt_const A _))
    have h6 (y : ℂ) : reSign τ ((τ * l : ℝ) • y) = ⟨l * y.re, τ * l * y.im⟩ := by
      rw [reSign_apply]
      apply Complex.ext
      · simp only [smul_re, smul_eq_mul]
        linear_combination l * y.re * hτ
      · simp
    have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    intro w
    refine ⟨?_, ?_, ?_⟩
    · change (B (J (H (z, 0)) (A (0, b)))).2 - (B (J (H (z, 0)) (A (1, 0)))).1.re • b = _
      rw [h1, h2, h3, h3, h4, map_smul, Prod.smul_fst, h6]
      simp [curveLead, w]
      field_simp
    · change -(B (J (H (z, 0)) (A (1, 0)))).1.im • b = _
      rw [h1, h3, h4, map_smul, Prod.smul_fst, h6]
      simp [curveTurn, w]
      field_simp
    · have h7 : fderiv ℝ (fun x => B.comp ((J (H x)).comp A)) (z, 0) (0, b) (1, 0) =
          B (fderiv ℝ J (H (z, 0)) (A (0, b)) (A (1, 0))) := by
        rw [h5.fderiv]
        simp
      change (fderiv ℝ (fun x => B.comp ((J (H x)).comp A)) (z, 0) (0, b) (1, 0)).2 = _
      rw [h7, h1, h2, h3, h4, map_smul]
      simp [curveTerm, w]
      ring

/-- Charts of curves are smooth. -/
theorem IsSurfaceChart.contMDiffOn {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y}
    {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsSurfaceChart he v K U F E A A' C) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U := fun z hz => by
  obtain ⟨N, G, J, hG, hzN, hN⟩ := h.exists_isComplexChart z hz
  have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fun x : ℂ => (x, (0 : ℂ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine (((hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hzN)).comp z
    h1.contMDiffAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h1.continuous.continuousAt.preimage_mem_nhds (hG.isOpen.mem_nhds hzN)] with x hx
  exact (hN x hx).2.1.symm

/-- **Affine changes of a chart of a curve.** -/
theorem IsSurfaceChart.affine {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsSurfaceChart he v K U F E A A' C) {τ l k : ℝ}
    (hτ : τ ^ 2 = 1) (hl : 0 < l) (t : ℂ) {u : ℂ} (hu : u ≠ 0) (hK : 0 ≤ K)
    (hlk : l ≤ k ∧ l⁻¹ ≤ k) (huk : ‖u‖ ≤ k ∧ ‖u‖⁻¹ ≤ k) :
    let w (z : ℂ) : ℂ := t + l * reSign τ z
    let m (u : ℂ) : ℂ →L[ℝ] ℂ := .mul ℝ ℂ u
    IsSurfaceChart he v (k * K) (w ⁻¹' U) (fun z => F (w z)) (fun z => E (w z) ∘L m u)
      (fun z => m u⁻¹ ∘L A (w z) ∘L m u) (fun z => τ • A' (w z))
      (fun z => (τ * l) • m u⁻¹ ∘L C (w z) ∘L m u) := by
  intro w m
  have hw (z : ℂ) : HasFDerivAt w (l • reSign τ) z := by
    have h1 := ((l • reSign τ).hasFDerivAt (x := z)).const_add t
    exact h1.congr_of_eventuallyEq (.of_forall fun x => by simp [w])
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun z => (hw z).continuousAt
  have hn (z : ℂ) : ‖reSign τ z‖ = ‖z‖ := by
    rw [reSign_apply, Complex.norm_def, Complex.norm_def, normSq_mk, normSq_apply]
    congr 1
    linear_combination z.re ^ 2 * hτ
  have hk0 : 0 < k := hl.trans_le hlk.1
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  refine ⟨h.isOpen.preimage hwc, fun z hz z' hz' hzz => ?_, fun z hz => ?_,
    fun z hz a b h' ha => ?_⟩
  · have h1 := h.injOn hz hz' hzz
    have h2 : reSign τ (z - z') = 0 := by
      have h3 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      rw [map_sub, sub_eq_zero]
      exact mul_left_cancel₀ h3 (add_left_cancel h1)
    rwa [← norm_eq_zero, hn, norm_eq_zero, sub_eq_zero] at h2
  · obtain ⟨N, G, J, hG, hzN, hN⟩ := h.exists_isComplexChart (w z) hz
    obtain ⟨hH, hHd, J', hJ', h1⟩ := hG.exists_affine hτ hl t hu
    refine ⟨_, _, J', hJ', by simpa using hzN, fun x hx => ?_⟩
    have hx' : (w x, 0) ∈ N := by simpa using hx
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hN (w x) hx'
    refine ⟨h2, by simpa using h3, fun b => ?_, ?_, ?_, ?_⟩
    · have h8 (y : ℂ × ℂ) (hy : y = (w x, 0)) :
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G y ((0 : ℂ), u * b) =
            tangentVector e (F (w x)) (E (w x) (u * b)) := by
        rw [hy]
        exact h4 _
      refine (hG.mfderiv_comp hx (hH.differentiable (by simp) _) _).trans ((congrArg _ ?_).trans
        (h8 (t + l * reSign τ x, u * 0) (by simp [w])))
      rw [hHd, map_zero, mul_zero]
    all_goals
      ext1 b
      obtain ⟨h8, h9, h10⟩ := h1 x hx b
    · rw [h8, h5]
      rfl
    · rw [h9, h6]
      simp [w]
    · rw [h10, h7]
      simp [m, w]
      ring
  · have h1 := (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
    have h2 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => F (w z)) z a =
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F (w z) (l • reSign τ a) :=
      congrArg (· a) (h1.hasMFDerivAt.comp z (hw z).hasMFDerivAt).mfderiv
    obtain ⟨h3, h4⟩ := h.norm_le (w z) hz _ (u * b) h' (h2.symm.trans ha)
    have h5 : ‖(l • reSign τ a, u * b)‖ = max (l * ‖a‖) (‖u‖ * ‖b‖) := by
      rw [Prod.norm_mk, norm_smul, hn, norm_mul, Real.norm_of_nonneg hl.le]
    rw [h5] at h3 h4
    have h6 : ‖(a, b)‖ ≤ k * max (l * ‖a‖) (‖u‖ * ‖b‖) := by
      rw [Prod.norm_mk, mul_max_of_nonneg _ _ hk0.le]
      refine max_le_max ?_ ?_
      · have h7 := mul_le_mul_of_nonneg_right hlk.2 (mul_nonneg hl.le (norm_nonneg a))
        rwa [inv_mul_cancel_left₀ hl.ne'] at h7
      · have h7 := mul_le_mul_of_nonneg_right huk.2 (mul_nonneg hu0.le (norm_nonneg b))
        rwa [inv_mul_cancel_left₀ hu0.ne'] at h7
    have h7 : max (l * ‖a‖) (‖u‖ * ‖b‖) ≤ k * ‖(a, b)‖ := by
      rw [Prod.norm_mk, mul_max_of_nonneg _ _ hk0.le]
      exact max_le_max (mul_le_mul_of_nonneg_right hlk.1 (norm_nonneg a))
        (mul_le_mul_of_nonneg_right huk.1 (norm_nonneg b))
    exact ⟨h6.trans ((mul_le_mul_of_nonneg_left h3 hk0.le).trans_eq (mul_assoc k K _).symm),
      h4.trans ((mul_le_mul_of_nonneg_left h7 hK).trans_eq (by ring))⟩

/-- **The coefficient of order zero** in coordinates in which the almost complex structure is that
of the plane `ℂ²`: it is given by the frame `g` of the normal directions. -/
theorem mul_curveTerm_eq {H : ℂ × ℂ → ℂ × ℂ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {g : ℂ → ℂ} {z j : ℂ}
    (hH : ContDiffAt ℝ 2 H (z, 0)) (hJ : DifferentiableAt ℝ J (z, 0))
    (h : ∀ᶠ x in 𝓝 (z, 0), ∀ a, fderiv ℝ H x (J x a) = I • fderiv ℝ H x a)
    (hj : J (z, 0) (1, 0) = (j, 0))
    (hg : ∀ᶠ x in 𝓝 z, ∀ b, fderiv ℝ H (x, 0) (0, b) = (0, g x * b))
    (h1 : ∀ a, (fderiv ℝ H (z, 0) (a, 0)).1 = 0 → a = 0) (b : ℂ) :
    g z * curveTerm J z b = (I * fderiv ℝ g z 1 - fderiv ℝ g z j) * b := by
  have hD : DifferentiableAt ℝ (fderiv ℝ H) (z, 0) :=
    (hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hs : IsSymmSndFDerivAt ℝ H (z, 0) := hH.isSymmSndFDerivAt (by simp)
  -- the derivative of the frame
  have h2 (b : ℂ) : HasFDerivAt (fun x : ℂ => fderiv ℝ H (x, 0) (0, b))
      ((ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((0, b) : ℂ × ℂ)).comp
        ((fderiv ℝ (fderiv ℝ H) (z, 0)).comp (.inl ℝ ℂ ℂ))) z :=
    (ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((0, b) : ℂ × ℂ)).hasFDerivAt.comp z
      (HasFDerivAt.comp (f := fun x : ℂ => (x, (0 : ℂ))) z hD.hasFDerivAt
        (hasFDerivAt_prodMk_left z 0))
  have hgd : DifferentiableAt ℝ g z := by
    refine ((ContinuousLinearMap.snd ℝ ℂ ℂ).differentiableAt.comp z
      (h2 1).differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [hg] with x hx
    simp [hx 1]
  have h3 (a b : ℂ) : fderiv ℝ (fderiv ℝ H) (z, 0) (a, 0) (0, b) = (0, fderiv ℝ g z a * b) := by
    have h4 : HasFDerivAt (fun x : ℂ => ((0 : ℂ), g x * b)) _ z :=
      (hasFDerivAt_const (0 : ℂ) z).prodMk (hgd.hasFDerivAt.mul_const b)
    have h5 := (h2 b).unique (h4.congr_of_eventuallyEq (hg.mono fun x hx => hx b))
    simpa [mul_comm b] using congrArg (· a) h5
  -- the derivative of the equation
  have h4 : HasFDerivAt (fun x => fderiv ℝ H x (J x (1, 0))) _ (z, 0) :=
    hD.hasFDerivAt.clm_apply ((ContinuousLinearMap.apply ℝ (ℂ × ℂ)
      ((1, 0) : ℂ × ℂ)).hasFDerivAt.comp (z, 0) hJ.hasFDerivAt)
  have h5 : HasFDerivAt (fun x => I • fderiv ℝ H x (1, 0)) _ (z, 0) :=
    ((ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((1, 0) : ℂ × ℂ)).hasFDerivAt.comp (z, 0)
      hD.hasFDerivAt).const_smul I
  have h6 := congrArg (· (0, b))
    (h4.unique (h5.congr_of_eventuallyEq (h.mono fun x hx => hx (1, 0))))
  have h7 : fderiv ℝ H (z, 0) (fderiv ℝ J (z, 0) (0, b) (1, 0)) +
      fderiv ℝ (fderiv ℝ H) (z, 0) (0, b) (J (z, 0) (1, 0)) =
        I • fderiv ℝ (fderiv ℝ H) (z, 0) (0, b) (1, 0) := h6
  rw [hj, hs.eq (0, b) (j, 0), hs.eq (0, b) (1, 0), h3, h3] at h7
  obtain ⟨⟨r, q⟩, hr⟩ : ∃ x, x = fderiv ℝ J (z, 0) (0, b) (1, 0) := ⟨_, rfl⟩
  have h8 : fderiv ℝ H (z, 0) (r, q) = fderiv ℝ H (z, 0) (r, 0) + (0, g z * q) := by
    rw [← hg.self_of_nhds q, ← map_add]
    simp
  rw [← hr, h8] at h7
  have h9 := congrArg Prod.fst h7
  simp at h9
  rw [h1 r h9, Prod.mk_zero_zero, map_zero, zero_add] at h7
  have h10 := congrArg Prod.snd h7
  simp at h10
  have h11 : curveTerm J z b = q := congrArg Prod.snd hr.symm
  rw [h11]
  linear_combination h10

end SeibergWitten.VortexSurface
