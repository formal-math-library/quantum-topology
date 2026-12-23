/-
Smooth families of complex structures by their multiplication by `i`.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Family

/-!
# Smoothness and multiplication by `i`

A complex structure on a surface multiplies the tangent vectors by `i`.  A family of complex
structures has local holomorphic coordinates that depend smoothly on the parameter exactly when
this multiplication depends smoothly on the parameter and the tangent vector.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.isSmoothFamily_iff_contMDiff_multiplication`:
  smooth families of complex structures.
* `FarTopology.ConformalBlocks.PointedCurve.isSmoothPath_iff_contMDiff_multiplication`: smooth
  paths of pointed curves.
-/

open BordismB Complex Set Filter Topology Function
open StableMappingClass.Moduli FarTopology.Beltrami
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

namespace ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2}

/-- A chart of a complex structure has bijective differentials. -/
theorem bijective_coordinateDifferential_chart (C : ComplexStructure S) (e : atlas ℂ C.Curve)
    {x : S.carrier} (hx : x ∈ (C.carrierChart e).source) :
    Bijective (coordinateDifferential (C.carrierChart e) x) :=
  bijective_coordinateDifferential_of_preservesAt (C.preservesAt_chart e.1 e.2 x hx)

/-- The differential of a function by its Wirtinger derivatives in a chart. -/
theorem coordinateDifferential_eq_wirtinger (C₀ : ComplexStructure S) (e : atlas ℂ C₀.Curve)
    {f : S.carrier → ℂ} {x : S.carrier} (hx : x ∈ (C₀.carrierChart e).source)
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f x) (v : TangentSpace (𝓡 2) x) :
    coordinateDifferential f x v =
      wirtinger (f ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x) *
          coordinateDifferential (C₀.carrierChart e) x v +
        wirtingerBar (f ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x) *
          conj (coordinateDifferential (C₀.carrierChart e) x v) := by
  set ψ := C₀.carrierChart e
  have hd := C₀.differentiableAt_comp_chart_symm e (ψ.map_source hx)
    ((ψ.left_inv hx).symm ▸ hf)
  have hev : f =ᶠ[𝓝 x] (f ∘ ψ.symm) ∘ ψ := by
    filter_upwards [ψ.open_source.mem_nhds hx] with y hy
    exact congrArg f (ψ.left_inv hy).symm
  rw [← fderiv_apply_eq]
  change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f x v = _
  rw [hev.mfderiv_eq]
  exact DFunLike.congr_fun (hd.hasFDerivAt.hasMFDerivAt.comp x
    ((C₀.contMDiffAt_chart e hx).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v

/-- **Multiplication by `i` in a chart of another structure**, by the Beltrami coefficient. -/
theorem forall_differential_eq_I_mul_iff (C₀ C : ComplexStructure S) (e : atlas ℂ C₀.Curve)
    {x : S.carrier} (hx : x ∈ (C₀.carrierChart e).source) {v w : TangentSpace (𝓡 2) x}
    {μ a b : ℂ} (hμ : μ = coefficientOf (C₀.change C) e (C₀.carrierChart e x))
    (ha : a = coordinateDifferential (C₀.carrierChart e) x v)
    (hb : b = coordinateDifferential (C₀.carrierChart e) x w) :
    (∀ f : S.carrier → ℂ, C.IsHolomorphicOn f {x} →
      coordinateDifferential f x w = I * coordinateDifferential f x v) ↔
      b + μ * conj b = I * (a + μ * conj a) := by
  have hform (f : S.carrier → ℂ) (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f x) :
      ∃ A : ℂ, ∀ u, coordinateDifferential f x u =
        A * (coordinateDifferential (C₀.carrierChart e) x u +
          μ * conj (coordinateDifferential (C₀.carrierChart e) x u)) := by
    have hs := C.mdifferentiableAt_of_mdifferentiableAt_curve hf
    refine ⟨wirtinger (f ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x), fun u => ?_⟩
    rw [C₀.coordinateDifferential_eq_wirtinger e hx hs u,
      (C₀.mdifferentiableAt_iff_beltrami C hs e hx).1 hf, ← hμ]
    ring
  refine ⟨fun h => ?_, fun h f hf => ?_⟩
  · let κ : atlas ℂ C.Curve := ⟨_, chart_mem_atlas ℂ (M := C.Curve) x⟩
    have hκ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (C.carrierChart κ) x :=
      mdifferentiableAt_atlas κ.2 (C.mem_preferredChart_source x)
    obtain ⟨A, hA⟩ := hform _ hκ
    have hA0 : A ≠ 0 := fun h0 => by
      obtain ⟨u, hu⟩ := (C.bijective_coordinateDifferential_chart κ
        (C.mem_preferredChart_source x)).2 1
      rw [hA, h0, zero_mul] at hu
      exact zero_ne_one hu
    have h1 := h _ fun y hy => hy ▸ hκ
    rw [hA, hA, ← ha, ← hb] at h1
    exact mul_left_cancel₀ hA0 (h1.trans (by ring))
  · obtain ⟨A, hA⟩ := hform f (hf x rfl)
    rw [hA, hA, ← ha, ← hb, h]
    ring

/-- The equation of multiplication by `i` for a Beltrami coefficient, solved. -/
theorem add_mul_conj_eq_iff {μ a b : ℂ} (hμ : ‖μ‖ < 1) :
    b + μ * conj b = I * (a + μ * conj a) ↔
      b = I * ((1 + μ * conj μ) * a + 2 * μ * conj a) / (1 - μ * conj μ) := by
  have h0 : 1 - μ * conj μ ≠ 0 := fun h => by
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, norm_conj] at h1
    nlinarith [norm_nonneg μ]
  have h0' : 1 - conj μ * μ ≠ 0 := mul_comm μ (conj μ) ▸ h0
  rw [eq_div_iff h0]
  refine ⟨fun h => ?_, fun h => mul_left_cancel₀ h0 ?_⟩
  · have h1 := congrArg conj h
    simp only [map_add, map_mul, conj_conj, conj_I] at h1
    linear_combination h - μ * h1
  · have h1 := congrArg conj h
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, conj_conj, conj_I] at h1
    linear_combination h + μ * h1

/-- Multiplication by `i` depends smoothly on the Beltrami coefficient and the vector. -/
theorem contDiffAt_multiplication {q : ℂ × ℂ} (hq : ‖q.1‖ < 1) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
      I * ((1 + q.1 * conj q.1) * q.2 + 2 * q.1 * conj q.2) / (1 - q.1 * conj q.1)) q := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => conj q.1 := conjCLE.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => conj q.2 := conjCLE.contDiff.comp contDiff_snd
  simp only [div_eq_mul_inv]
  refine ContDiffAt.mul (by fun_prop) (ContDiffAt.inv (by fun_prop) fun h => ?_)
  have h3 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_mul, norm_conj] at h3
  nlinarith [norm_nonneg q.1]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The differential of a chart is a smooth function of the tangent vector. -/
theorem contMDiffAt_coordinateDifferential (C : ComplexStructure S) (e : atlas ℂ C.Curve)
    {v : TangentBundle (𝓡 2) S.carrier} (hv : v.proj ∈ (C.carrierChart e).source) :
    ContMDiffAt (𝓡 2).tangent 𝓘(ℝ, ℂ) ∞ (fun v : TangentBundle (𝓡 2) S.carrier =>
      coordinateDifferential (C.carrierChart e) v.proj v.2) v := by
  have ho := (C.carrierChart e).open_source
  have hs := (ho.preimage (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2)))).mem_nhds hv
  refine ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).contMDiffAt.comp v
    (((C.contMDiffOn_chart e.1 e.2).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      ho.uniqueMDiffOn).contMDiffAt hs)).congr_of_eventuallyEq ?_
  filter_upwards [hs] with w hw
  exact DFunLike.congr_fun (mfderivWithin_of_isOpen ho hw).symm w.2

/-- The vector at a point of the plane, carried to the surface by a chart, depends smoothly on
both. -/
theorem contMDiffAt_mfderiv_chart_symm (C : ComplexStructure S) (e : atlas ℂ C.Curve)
    {q : ℂ × ℂ} (hq : q.1 ∈ (C.carrierChart e).target) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 2).tangent ∞ (fun q : ℂ × ℂ =>
      (⟨(C.carrierChart e).symm q.1, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (C.carrierChart e).symm q.1 q.2⟩ :
        TangentBundle (𝓡 2) S.carrier)) q := by
  have ho := (C.carrierChart e).open_target
  have hs : (fun q : ℂ × ℂ => q.1) ⁻¹' (C.carrierChart e).target ∈ 𝓝 q :=
    (ho.preimage continuous_fst).mem_nhds hq
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun q : ℂ × ℂ => (⟨q.1, q.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) q := by
    refine Bundle.contMDiffAt_totalSpace.2 ⟨contDiff_fst.contMDiff.contMDiffAt, ?_⟩
    simpa using contDiff_snd.contMDiff.contMDiffAt
  refine (((C.contMDiffOn_symm e).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    ho.uniqueMDiffOn).contMDiffAt ((ho.preimage (FiberBundle.continuous_proj ℂ
      (TangentSpace 𝓘(ℝ, ℂ)))).mem_nhds hq) |>.comp q h1).congr_of_eventuallyEq ?_
  filter_upwards [hs] with w hw
  exact Bundle.TotalSpace.ext rfl
    (heq_of_eq (DFunLike.congr_fun (mfderivWithin_of_isOpen ho hw).symm w.2))

/-- A chart and its inverse undo each other on tangent vectors of the plane. -/
theorem coordinateDifferential_mfderiv_chart_symm (C : ComplexStructure S) (e : atlas ℂ C.Curve)
    {u : ℂ} (hu : u ∈ (C.carrierChart e).target) (w : ℂ) :
    coordinateDifferential (C.carrierChart e) ((C.carrierChart e).symm u)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (C.carrierChart e).symm u w) = w := by
  set ψ := C.carrierChart e
  have hψ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ψ (ψ.symm u) :=
    (C.contMDiffAt_chart e (ψ.map_target hu)).mdifferentiableAt (by simp)
  have hψs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) ψ.symm u :=
    ((C.contMDiffOn_symm e).contMDiffAt (ψ.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply u hψ hψs w
  have h2 : (ψ ∘ ψ.symm) =ᶠ[𝓝 u] id := by
    filter_upwards [ψ.open_target.mem_nhds hu] with y hy using ψ.right_inv hy
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  exact h1.symm

/-- A chart and its inverse undo each other on tangent vectors of the surface. -/
theorem mfderiv_chart_symm_coordinateDifferential (C : ComplexStructure S) (e : atlas ℂ C.Curve)
    {x : S.carrier} (hx : x ∈ (C.carrierChart e).source) (v : TangentSpace (𝓡 2) x) :
    (⟨(C.carrierChart e).symm (C.carrierChart e x), mfderiv 𝓘(ℝ, ℂ) (𝓡 2)
      (C.carrierChart e).symm (C.carrierChart e x)
        (coordinateDifferential (C.carrierChart e) x v)⟩ : TangentBundle (𝓡 2) S.carrier) =
      ⟨x, v⟩ := by
  set ψ := C.carrierChart e
  have hψ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ψ x :=
    (C.contMDiffAt_chart e hx).mdifferentiableAt (by simp)
  have hψs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) ψ.symm (ψ x) :=
    ((C.contMDiffOn_symm e).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hx))).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply x hψs hψ v
  have h2 : (ψ.symm ∘ ψ) =ᶠ[𝓝 x] id := by
    filter_upwards [ψ.open_source.mem_nhds hx] with y hy using ψ.left_inv hy
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  exact Bundle.TotalSpace.ext (ψ.left_inv hx) (heq_of_eq h1.symm)

/-- **A family of complex structures is smooth exactly when multiplication by `i` on the tangent
spaces depends smoothly on the parameter and the vector.** -/
theorem isSmoothFamily_iff_contMDiff_multiplication [FiniteDimensional ℝ P]
    {C : P → ComplexStructure S} :
    IsSmoothFamily C ↔
      ∃ J : P → ∀ x : S.carrier, TangentSpace (𝓡 2) x → TangentSpace (𝓡 2) x,
        (∀ p x v, ∀ f : S.carrier → ℂ, (C p).IsHolomorphicOn f {x} →
          coordinateDifferential f x (J p x v) = I * coordinateDifferential f x v) ∧
        ContMDiff (𝓘(ℝ, P).prod (𝓡 2).tangent) (𝓡 2).tangent ∞
          fun q : P × TangentBundle (𝓡 2) S.carrier =>
            (⟨q.2.1, J q.1 q.2.1 q.2.2⟩ : TangentBundle (𝓡 2) S.carrier) := by
  let C₀ := C 0
  refine ⟨fun hC => ?_, ?_⟩
  · have hμ := C₀.isSmoothFamilyOn_coefficientOf hC
    let F (m a : ℂ) : ℂ := I * ((1 + m * conj m) * a + 2 * m * conj a) / (1 - m * conj m)
    let k (x : S.carrier) : atlas ℂ C₀.Curve := ⟨_, chart_mem_atlas ℂ (M := C₀.Curve) x⟩
    have hk (x : S.carrier) : x ∈ (C₀.carrierChart (k x)).source := C₀.mem_preferredChart_source x
    have hlt (p : P) (e : atlas ℂ C₀.Curve) {x : S.carrier} (hx : x ∈ (C₀.carrierChart e).source) :
        ‖coefficientOf (C₀.change (C p)) e (C₀.carrierChart e x)‖ < 1 :=
      (C₀.isBeltramiField_coefficientOf (C p)).norm_lt e _ ((C₀.carrierChart e).map_source hx)
    choose J hJ using fun (p : P) (x : S.carrier) (v : TangentSpace (𝓡 2) x) =>
      (C₀.bijective_coordinateDifferential_chart (k x) (hk x)).2
        (F (coefficientOf (C₀.change (C p)) (k x) (C₀.carrierChart (k x) x))
          (coordinateDifferential (C₀.carrierChart (k x)) x v))
    have hspec (p : P) (x : S.carrier) (v : TangentSpace (𝓡 2) x) :=
      (C₀.forall_differential_eq_I_mul_iff (C p) (k x) (hk x) (v := v) rfl rfl rfl).2
        ((add_mul_conj_eq_iff (hlt p _ (hk x))).2 (hJ p x v))
    refine ⟨J, hspec, fun q₀ => ?_⟩
    set e := k q₀.2.1
    let m (q : P × TangentBundle (𝓡 2) S.carrier) : ℂ :=
      coefficientOf (C₀.change (C q.1)) e (C₀.carrierChart e q.2.1)
    let a (q : P × TangentBundle (𝓡 2) S.carrier) : ℂ :=
      coordinateDifferential (C₀.carrierChart e) q.2.1 q.2.2
    have he : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2).tangent) 𝓘(ℝ, ℂ) ∞
        (fun q : P × TangentBundle (𝓡 2) S.carrier => C₀.carrierChart e q.2.1) q₀ :=
      (C₀.contMDiffAt_chart e (hk q₀.2.1)).comp q₀
        ((Bundle.contMDiff_proj (TangentSpace (𝓡 2))).contMDiffAt.comp q₀ contMDiffAt_snd)
    have ha : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2).tangent) 𝓘(ℝ, ℂ) ∞ a q₀ :=
      (C₀.contMDiffAt_coordinateDifferential e (hk q₀.2.1)).comp q₀ contMDiffAt_snd
    have hm : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2).tangent) 𝓘(ℝ, ℂ) ∞ m q₀ := by
      have h1 := ((hμ e).contDiffAt ((isOpen_univ.prod (C₀.carrierChart e).open_target).mem_nhds
        (show (q₀.1, C₀.carrierChart e q₀.2.1) ∈ univ ×ˢ (C₀.carrierChart e).target from
          ⟨trivial, (C₀.carrierChart e).map_source (hk q₀.2.1)⟩))).contMDiffAt
      exact h1.comp q₀ (contMDiffAt_fst.prodMk_space he)
    have hF : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2).tangent) 𝓘(ℝ, ℂ) ∞ (fun q => F (m q) (a q)) q₀ :=
      (contDiffAt_multiplication (q := (m q₀, a q₀)) (hlt q₀.1 e (hk q₀.2.1))).contMDiffAt.comp q₀
        (hm.prodMk_space ha)
    refine ((C₀.contMDiffAt_mfderiv_chart_symm e (q := (C₀.carrierChart e q₀.2.1, F (m q₀) (a q₀)))
      ((C₀.carrierChart e).map_source (hk q₀.2.1))).comp q₀
        (he.prodMk_space hF)).congr_of_eventuallyEq ?_
    filter_upwards [((C₀.carrierChart e).open_source.preimage ((FiberBundle.continuous_proj
      (EuclideanSpace ℝ (Fin 2)) (TangentSpace (M := S.carrier) (𝓡 2))).comp
        continuous_snd)).mem_nhds (hk q₀.2.1)] with q hq
    replace hq : q.2.1 ∈ (C₀.carrierChart e).source := hq
    have h1 : coordinateDifferential (C₀.carrierChart e) q.2.1 (J q.1 q.2.1 q.2.2) =
        F (m q) (a q) := (add_mul_conj_eq_iff (hlt q.1 e hq)).1
      ((C₀.forall_differential_eq_I_mul_iff (C q.1) e hq rfl rfl rfl).1 (hspec q.1 q.2.1 q.2.2))
    refine (C₀.mfderiv_chart_symm_coordinateDifferential e hq _).symm.trans ?_
    rw [h1]
    rfl
  · rintro ⟨J, hJ, hs⟩
    refine isSmoothFamily_of_coefficient (C₀ := C₀)
      (M := fun p => coefficientOf (C₀.change (C p)))
      (fun p => C₀.isBeltramiField_coefficientOf (C p)) (fun e q hq => ?_) fun p e => eqOn_refl _ _
    set ψ := C₀.carrierChart e
    let s (q : P × ℂ) : ℂ := coordinateDifferential ψ (ψ.symm q.2)
      (J q.1 (ψ.symm q.2) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ.symm q.2 (1 : ℂ)))
    have hs1 : ContDiffAt ℝ ∞ s q := by
      have h1 := (C₀.contMDiffAt_mfderiv_chart_symm e (q := (q.2, 1)) hq.2).comp q
        (contDiff_snd.prodMk contDiff_const).contMDiff.contMDiffAt
      exact ((C₀.contMDiffAt_coordinateDifferential e (ψ.map_target hq.2)).comp q
        (hs.contMDiffAt.comp q (contDiff_fst.contMDiff.contMDiffAt.prodMk h1))).contDiffAt
    have hkey (r : P × ℂ) (hr : r.2 ∈ ψ.target) :
        s r + coefficientOf (C₀.change (C r.1)) e r.2 * conj (s r) =
          I * (1 + coefficientOf (C₀.change (C r.1)) e r.2) := by
      have h1 := (C₀.forall_differential_eq_I_mul_iff (C r.1) e (ψ.map_target hr) rfl
        (C₀.coordinateDifferential_mfderiv_chart_symm e hr 1).symm rfl).1 (hJ r.1 _ _)
      rwa [ψ.right_inv hr, map_one, mul_one] at h1
    have hne (r : P × ℂ) (hr : r.2 ∈ ψ.target) : conj (s r) - I ≠ 0 := fun h => by
      have h1 := hkey r hr
      have h2 : s r = -I := by
        rw [← conj_conj (s r), sub_eq_zero.1 h, conj_I]
      rw [sub_eq_zero.1 h, h2] at h1
      exact I_ne_zero (by linear_combination -h1 / 2)
    have hs2 : ContDiffAt ℝ ∞ (fun r => (I - s r) * (conj (s r) - I)⁻¹) q :=
      (contDiffAt_const.sub hs1).mul (((conjCLE.contDiff.contDiffAt.comp q hs1).sub
        contDiffAt_const).inv (hne q hq.2))
    refine hs2.contDiffWithinAt.congr (fun r hr => ?_) ?_
    · rw [eq_mul_inv_iff_mul_eq₀ (hne r hr.2)]
      linear_combination hkey r hr.2
    · rw [eq_mul_inv_iff_mul_eq₀ (hne q hq.2)]
      linear_combination hkey q hq.2

end ComplexStructure

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- **A path of pointed curves is smooth exactly when multiplication by `i` on the tangent spaces
of its curves is a smooth function of the time and the vector**, and the coordinate at each of the
points is near it defined for the nearby times and smooth. -/
theorem isSmoothPath_iff_contMDiff_multiplication (c : ℝ → PointedCurve S m) :
    IsSmoothPath c ↔
      (∃ J : ℝ → ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x → TangentSpace (𝓡 2) x,
        (∀ t x v, ∀ f : S.surface.carrier → ℂ, (c t).complexStructure.IsHolomorphicOn f {x} →
          coordinateDifferential f x (J t x v) = I * coordinateDifferential f x v) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2).tangent) (𝓡 2).tangent ∞
          fun q : ℝ × TangentBundle (𝓡 2) S.surface.carrier =>
            (⟨q.2.1, J q.1 q.2.1 q.2.2⟩ : TangentBundle (𝓡 2) S.surface.carrier)) ∧
      ∀ t i, ∃ U ∈ 𝓝 (t, (c t).point i), (∀ q ∈ U, q.2 ∈ (c q.1).coordDomain i) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × S.surface.carrier => (c q.1).coord i q.2) U :=
  and_congr_left fun _ => ComplexStructure.isSmoothFamily_iff_contMDiff_multiplication

end PointedCurve

end FarTopology.ConformalBlocks

end
