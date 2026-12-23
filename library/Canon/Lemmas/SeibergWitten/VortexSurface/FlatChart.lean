/-
Coordinates near the cylinders over the cores of flat tubes.
-/
import Canon.Lemmas.EmbeddedContact.Ends.TubeCover
import Canon.Lemmas.EmbeddedContact.Ends.TubeExistence
import Canon.Lemmas.EmbeddedContact.Flat.TubeData
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Chart
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding
import Canon.Lemmas.Manifold3.ConleyZehnder
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeFlow

/-!
# Flat tubes are fibred charts

In a tube about a closed orbit in which the frame is linear, left multiplication by the Reeb field
is an almost complex structure that is affine across the cylinder over the orbit. So the coordinates
of the tube are a fibred chart. The covers of the orbit are nondegenerate in it, and if the flow is
a rotation its speed gives the rotation number.

## Main definitions

* `SeibergWitten.VortexSurface.flatStructure T c`: the structure in the coordinates.
* `SeibergWitten.VortexSurface.flatChart T c m`: the coordinates.

## Main results

* `SeibergWitten.VortexSurface.isFibredChart_flatChart`: they are a fibred chart.
* `SeibergWitten.VortexSurface.exists_isFibredChart_tube`: flat tubes are fibred charts.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function Manifold Manifold3 Set Topology
open SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The almost complex structure of the frame in a linear tube, with `c` as unit of length and
time. -/
def flatStructure (T : LinearTube e) (c : ℝ) (p : ℝ × ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  Flat.reebStructure (1, c * flow (T.rotation (c * p.1)) (T.shear (c * p.1)) p.2)

variable {T : LinearTube e} {c : ℝ}

theorem flatStructure_apply (p : ℝ × ℂ) (a b : ℝ) (w : ℂ) : flatStructure T c p (a, b, w) =
    (-b, a, a * (c * flow (T.rotation (c * p.1)) (T.shear (c * p.1)) p.2) +
      I * (w - b * (c * flow (T.rotation (c * p.1)) (T.shear (c * p.1)) p.2))) := by
  simp [flatStructure, Flat.reebStructure_apply]

theorem contDiff_flatStructure : ContDiff ℝ ∞ (flatStructure T c) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => flow (T.rotation (c * p.1)) (T.shear (c * p.1)) p.2 :=
    (LinearTube.contDiff_field (T := T) 0).snd.comp
      (f := fun p : ℝ × ℂ => ((c * p.1, p.2) : ℝ × ℂ)) (by fun_prop)
  exact Flat.contDiffOn_reebStructure.comp_contDiff (contDiff_const.prodMk (contDiff_const.mul h1))
    fun p => one_ne_zero

/-- The linear part of the structure across the cylinder. -/
theorem normalTerm_flatStructure (θ : ℝ) (w : ℂ) : normalTerm (flatStructure T c) θ w =
    -(I * (c * flow (T.rotation (c * θ)) (T.shear (c * θ)) w)) := by
  have h1 := (hasFDerivAt_normalTerm (contDiff_flatStructure (T := T) (c := c))
    θ).comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const w) (by simp)
  rw [one_smul] at h1
  refine h1.unique ?_
  have h2 := (hasDerivAt_id (0 : ℝ)).smul_const
    (-(I * (c * flow (T.rotation (c * θ)) (T.shear (c * θ)) w)))
  rw [one_smul] at h2
  refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp [flatStructure_apply, flow]
  ring

theorem isFibredTube_flatStructure {k : ℤ} (hc : c = k * T.period) :
    IsFibredTube (flatStructure T c) := by
  have h1 (θ : ℝ) (w : ℂ) : flatStructure T c (θ + 1, w) = flatStructure T c (θ, w) := by
    have h2 : Periodic T.rotation T.period := T.rotation_add
    have h3 : Periodic T.shear T.period := T.shear_add
    have h4 : c * (θ + 1) = c * θ + k * T.period := by rw [mul_add_one, hc]
    simp only [flatStructure, h4, h2.int_mul k _, h3.int_mul k _]
  refine ⟨⟨contDiff_flatStructure, h1, fun p v => ?_, fun θ => ?_, fun θ h => ?_,
    contDiff_normalTerm contDiff_flatStructure, periodic_normalTerm h1, fun t v w => ?_⟩,
    fun p h => ?_⟩
  · obtain ⟨a, b, w⟩ := v
    rw [flatStructure_apply, flatStructure_apply]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp
    linear_combination (w - b * (c * flow (T.rotation (c * p.1)) (T.shear (c * p.1)) p.2)) * I_mul_I
  · simp [flatStructure_apply, flow]
  · simp [flatStructure_apply]
  · rw [normalTerm_flatStructure, normalTerm_flatStructure]
    simp [inner, flow]
    ring
  · simp [flatStructure_apply]

/-- The covers of the core are nondegenerate if the linear flow has no periodic solutions. -/
theorem isNondegenerateTube_flatStructure (hT : ∀ k : ℕ, 0 < k → ∀ w : ℝ → ℂ,
    (∀ t, HasDerivAt w (flow (T.rotation t) (T.shear t) (w t)) t) →
      (∀ t, w (t + k * T.period) = w t) → w = 0) (ς : ℤˣ) (N : ℕ) :
    IsNondegenerateTube N (flatStructure T ((ς : ℤ) * T.period)) := by
  rintro m hm - hS
  have hς : ((ς : ℤ) : ℝ) * (ς : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self ς
  have hc : (m : ℝ) * ((ς : ℤ) * T.period) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hm.ne')
    (mul_ne_zero (left_ne_zero_of_mul_eq_one hς) T.period_pos.ne')
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h1 (t : ℝ) : HasDerivAt (f : ℝ → ℂ) (m * ((ς : ℤ) * T.period) *
      flow (T.rotation (m * ((ς : ℤ) * T.period) * t)) (T.shear (m * ((ς : ℤ) * T.period) * t))
        ((f : ℝ → ℂ) t)) t := by
    refine (differentiable_loop f t).hasDerivAt.congr_deriv ?_
    have h2 : -I * deriv (f : ℝ → ℂ) t - normalTerm (pulledBack m (flatStructure T
      ((ς : ℤ) * T.period))) t ((f : ℝ → ℂ) t) = 0 := congrFun (congrArg Subtype.val hf) t
    have h3 : (ς : ℤ) * T.period * ((m : ℤ) * t) = m * ((ς : ℤ) * T.period) * t := by
      push_cast
      ring
    rw [normalTerm_pulledBack (isFibredTube_flatStructure rfl).toIsTubeStructure, smul_apply,
      normalTerm_flatStructure, h3, real_smul] at h2
    push_cast at h2
    linear_combination I * h2 + (deriv (f : ℝ → ℂ) t - m * ((ς : ℤ) * T.period) *
      flow (T.rotation (m * ((ς : ℤ) * T.period) * t)) (T.shear (m * ((ς : ℤ) * T.period) * t))
        ((f : ℝ → ℂ) t)) * I_mul_I
  have h2 := hT m hm (fun s => (f : ℝ → ℂ) (s / (m * ((ς : ℤ) * T.period)))) (fun s => ?_)
    fun s => ?_
  · refine Subtype.ext (funext fun t => ?_)
    have h3 := congrFun h2 (t * (m * ((ς : ℤ) * T.period)))
    rwa [mul_div_cancel_right₀ _ hc] at h3
  · have h3 := (h1 (s / (m * ((ς : ℤ) * T.period)))).scomp s
      ((hasDerivAt_id s).div_const (m * ((ς : ℤ) * T.period)))
    refine h3.congr_deriv ?_
    have h4 : (m : ℂ) * ((ς : ℤ) * T.period) ≠ 0 := by exact_mod_cast hc
    rw [mul_div_cancel₀ _ hc, real_smul]
    push_cast
    rw [one_div, inv_mul_cancel_left₀ h4]
  · have h3 : Periodic (f : ℝ → ℂ) 1 := periodic_loop f
    have h4 : (s + m * T.period) / (m * ((ς : ℤ) * T.period)) =
        s / (m * ((ς : ℤ) * T.period)) + (ς : ℤ) * 1 := by
      rw [add_div, mul_one, add_right_inj, div_eq_iff hc]
      linear_combination (-m * T.period) * hς
    rw [h4, h3.int_mul]

/-- A tube without shear has the *rotation number* given by its speed. -/
theorem hasRotation_flatStructure {ν : ℝ} (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (c : ℝ) :
    HasRotation (flatStructure T c) (c * ν / (2 * Real.pi)) := by
  refine ⟨fun t => exp ((c * ν * t : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ, by simp, fun t => ?_,
    fun k hk => ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => exp ((c * ν * t : ℝ) * I))
        (exp ((c * ν * t : ℝ) * I) * ((c * ν : ℝ) * I)) t := by
      simpa using (((hasDerivAt_id t).const_mul (c * ν)).ofReal_comp.mul_const I).cexp
    refine (h1.smul_const (ContinuousLinearMap.id ℝ ℂ)).congr_deriv (ContinuousLinearMap.ext
      fun w => ?_)
    simp [normalTerm_flatStructure, flow, hν]
    linear_combination (c * ν * exp (c * ν * t * I) * w * I) * I_mul_I
  · have h1 : ∀ v ∈ Metric.sphere (0 : ℂ) 1, turns
        (fun t => exp ((c * ν * t : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ) k v =
          k * (c * ν / (2 * Real.pi)) := fun v hv => by
      rw [turns_eq k.cast_nonneg (φ := fun t => c * ν * t + arg v) (by fun_prop) fun t _ =>
        ⟨‖v‖, norm_pos_iff.2 (Metric.ne_of_mem_sphere hv one_ne_zero), ?_⟩]
      · ring
      · rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ofReal_add, add_mul, exp_add,
          mul_left_comm, norm_mul_exp_arg_mul_I]
    rw [conleyZehnderIndex, image_congr h1, Nonempty.image_const ⟨1, by simp⟩, csInf_singleton,
      csSup_singleton]

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The differential of the coordinates in terms of the frame. -/
theorem modelDeriv_tube {q : ℝ × ℂ} (hq : ‖q.2‖ < T.radius) (b : ℝ) (h : ℂ) :
    modelDeriv T q (b, h) = ∑ k, (![b, (h - b * flow (T.rotation q.1) (T.shear q.1) q.2).re,
      (h - b * flow (T.rotation q.1) (T.shear q.1) q.2).im] : Fin 3 → ℝ) k •
        (show EuclideanSpace ℝ (Fin 3) from e k (T q)) := by
  have h1 (k : Fin 3) : (show EuclideanSpace ℝ (Fin 3) from e k (T q)) =
      modelDeriv T q (T.field k q) := (LinearTube.mfderiv_field hq k).symm
  rw [Fin.sum_univ_three, h1, h1, h1, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  refine Prod.ext (by simp [LinearTube.field]) (Complex.ext ?_ ?_) <;> simp [LinearTube.field]

/-- The structure of the frame in the coordinates of the tube. -/
theorem leftMul_modelDeriv {q : ℝ × ℂ} (hq : ‖q.2‖ < T.radius) (hv : v (T q) = ![1, 0, 0])
    (a b : ℝ) (h : ℂ) : leftMul he v (T q) (a, modelDeriv T q (b, h)) =
      (-b, modelDeriv T q (a, a * flow (T.rotation q.1) (T.shear q.1) q.2 +
        I * (h - b * flow (T.rotation q.1) (T.shear q.1) q.2))) := by
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ (T q))
  have h1 : (B.repr (modelDeriv T q (b, h)) : Fin 3 → ℝ) =
      ![b, (h - b * flow (T.rotation q.1) (T.shear q.1) q.2).re,
        (h - b * flow (T.rotation q.1) (T.shear q.1) q.2).im] := by
    refine (congrArg (fun x => (B.repr x : Fin 3 → ℝ)) ((modelDeriv_tube hq b h).trans
      (Finset.sum_congr rfl fun k _ => ?_))).trans (B.repr_sum_self _)
    exact congrArg _ (he.toBasisAt_coe (mem_univ (T q)) k).symm
  rw [leftMul_apply, modelDeriv_tube hq a]
  refine (congrArg (fun c : Fin 3 → ℝ =>
    ((-(v (T q) ⬝ᵥ c), ∑ k, (a * v (T q) k + (v (T q) ⨯₃ c) k) • e k (T q)) :
      ℝ × EuclideanSpace ℝ (Fin 3))) h1).trans ?_
  rw [hv, cross_apply]
  refine Prod.ext (by simp) ?_
  dsimp only
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  fin_cases k <;> simp

/-- The coordinates near the cylinder over the core of a linear tube, with `c` as unit of length and
time, and with the map `m` of the plane across the cylinder. -/
def flatChart (T : LinearTube e) (c : ℝ) (m : ℂ → ℂ) (p : ℝ × ℝ × ℂ) : ℝ × Y :=
  (c * p.1, T (c * p.2.1, m p.2.2))

variable {m : ℂ → ℂ} {r : ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
theorem chartDeriv_flatChart {p : ℝ × ℝ × ℂ} (hp : ‖m p.2.2‖ < T.radius)
    (hm : m =ᶠ[𝓝 p.2.2] fun z => r * z) (w : ℝ × ℝ × ℂ) : chartDeriv (flatChart T c m) p w =
      (c * w.1, modelDeriv T (c * p.2.1, m p.2.2) (c * w.2.1, r * w.2.2)) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℂ => ((c * p.2.1, m p.2.2) : ℝ × ℂ))
      (((c • ContinuousLinearMap.id ℝ ℝ).prodMap (r • ContinuousLinearMap.id ℝ ℂ)).comp
        (.snd ℝ ℝ (ℝ × ℂ))) p :=
    (((c • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := p.2.1)).prodMap (p := p.2)
      ((r • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq
        (hm.trans (.of_forall fun z => by simp)))).comp p hasFDerivAt_snd
  have h2 := ((LinearTube.contMDiffAt (T := T) (p := (c * p.2.1, m p.2.2)) hp).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p h1.hasMFDerivAt
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul c
  exact Prod.ext (DFunLike.congr_fun h3.fderiv w) ((DFunLike.congr_fun h2.mfderiv w).trans
    (congrArg (modelDeriv T _) (Prod.ext rfl real_smul)))

/-- **A linear tube gives a fibred chart**, if the Reeb field is the first field of the frame. -/
theorem isFibredChart_flatChart {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsReebFrame o he α v)
    (hv : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → v (T p) = ![1, 0, 0]) (ς : ℤˣ) (hr : r ≠ 0)
    (hm : ContDiff ℝ ∞ m) (hmT : ∀ z, ‖m z‖ < T.radius) (hm1 : ∀ z, ‖z‖ < 1 → m z = r * z) :
    IsFibredChart α (leftMul he v) ς T.orbit (flatStructure T ((ς : ℤ) * T.period))
      (flatChart T ((ς : ℤ) * T.period) m) := by
  have hς : ((ς : ℤ) : ℝ) * (ς : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self ς
  have hc : ((ς : ℤ) : ℝ) * T.period ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one hς) T.period_pos.ne'
  have hm2 {z : ℂ} (hz : ‖z‖ < 1) : m =ᶠ[𝓝 z] fun z => r * z :=
    ((isOpen_lt continuous_norm continuous_const).eventually_mem hz).mono fun z hz => hm1 z hz
  have hm0 : m 0 = 0 := by rw [hm1 0 (by simp), mul_zero]
  refine ⟨isFibredTube_flatStructure rfl, ?_, fun p => ?_, ⟨fun t => T (t, 0), T.period,
    LinearTube.isReebOrbit hα hv, ?_, fun s t => ?_, fun a p => ?_⟩, fun p p' hp hp' h => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · refine ContMDiff.prodMk (contDiff_const.mul contDiff_fst).contMDiff fun p => ?_
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => (((ς : ℤ) * T.period * p.2.1, m p.2.2) : ℝ × ℂ) :=
      (contDiff_const.mul contDiff_snd.fst).prodMk (hm.comp contDiff_snd.snd)
    exact ContMDiffAt.comp p (LinearTube.contMDiffAt (hmT _)) h1.contMDiff.contMDiffAt
  · refine Prod.ext (by simp [flatChart]) ((T.eq_iff _ _ (hmT _) (hmT _)).2 ⟨by simp, -ς, ?_⟩)
    simp
    ring
  · ext y
    simp [LinearTube.orbit]
  · simp [flatChart, hm0]
  · refine Prod.ext ?_ (by simp [flatChart, raise])
    simp [flatChart, raise]
    ring
  · obtain ⟨h1, k, h2⟩ := (T.eq_iff _ _ (hmT _) (hmT _)).1 (congrArg Prod.snd h)
    have h3 : p.1 = p'.1 := mul_left_cancel₀ hc (congrArg Prod.fst h)
    refine ⟨ς * k, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp [h3]
    · refine mul_left_cancel₀ hc (h2.trans ?_)
      simp
      linear_combination (-k * T.period) * hς
    · have h4 := h1
      simp only [hm1 _ hp, hm1 _ hp'] at h4
      simpa using (mul_left_cancel₀ (ofReal_ne_zero.2 hr) h4).symm
  · intro w w' h
    rw [chartDeriv_flatChart (hmT _) (hm2 hp), chartDeriv_flatChart (hmT _) (hm2 hp)] at h
    have h1 := (LinearTube.isInvertible_mfderiv (he := he) (T := T) (hmT p.2.2)).injective
      (congrArg Prod.snd h)
    exact Prod.ext (mul_left_cancel₀ hc (congrArg Prod.fst h)) (Prod.ext
      (mul_left_cancel₀ hc (congrArg Prod.fst h1))
      (mul_left_cancel₀ (ofReal_ne_zero.2 hr) (congrArg Prod.snd h1)))
  · refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨a, b, w⟩ := w
    refine (congrArg (chartDeriv _ p) (flatStructure_apply p.2 a b w)).trans
      ((chartDeriv_flatChart (hmT _) (hm2 hp) _).trans (Eq.trans ?_
        (congrArg (leftMul he v _) (chartDeriv_flatChart (hmT _) (hm2 hp) _)).symm))
    refine Eq.trans ?_ (leftMul_modelDeriv (hmT p.2.2) (hv (_, m p.2.2) (hmT _)) _ _ _).symm
    refine Prod.ext (by simp) (congrArg (modelDeriv T _) (Prod.ext rfl ?_))
    simp [hm1 _ hp, flow]
    ring

/-- **Flat tubes are fibred charts.** -/
theorem exists_isFibredChart_tube {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {L : ℝ} {ι : Type*}
    {T : ι → LinearTube e} (hα : IsReebFrame o he α v) (hL : IsFlatBelow v L T) (i : ι) (ς : ℤˣ)
    {r : ℝ} (hr : 0 < r) (hr' : r < (T i).radius) :
    ∃ (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (Φ : ℝ × ℝ × ℂ → ℝ × Y),
      Ends.IsFibredChart α (leftMul he v) ς (T i).orbit K Φ ∧
      (∀ N, Ends.IsNondegenerateTube N K) ∧
      (∀ ν : ℝ, (∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0) →
        Ends.HasRotation K ((ς : ℤ) * ν * (T i).period / (2 * Real.pi))) ∧
      ∀ (s t : ℝ) (z : ℂ), ‖z‖ < 1 → Φ (s, t, z) =
        ((ς : ℤ) * (T i).period * s, T i ((ς : ℤ) * (T i).period * t, r * z)) := by
  let f : ContDiffBump (0 : ℂ) := ⟨1, (T i).radius / r, one_pos, (one_lt_div hr).2 hr'⟩
  have h1 (z : ℂ) (hz : ‖z‖ < 1) : f z * (r * z) = r * z := by
    rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz.le), ofReal_one, one_mul]
  refine ⟨_, _, isFibredChart_flatChart (m := fun z => f z * (r * z)) hα (hL.field_eq i) ς hr.ne'
    ?_ (fun z => ?_) h1, isNondegenerateTube_flatStructure (hL.isNondegenerate i) ς, fun ν hν => ?_,
    fun s t z hz => ?_⟩
  · exact (ofRealCLM.contDiff.comp f.contDiff).mul (contDiff_const.mul contDiff_id)
  · obtain h2 | h2 := lt_or_ge ‖z‖ ((T i).radius / r)
    · rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg f.nonneg,
        Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_left (by positivity) f.le_one).trans_lt ((lt_div_iff₀' hr).1 h2)
    · rw [f.zero_of_le_dist (by simpa using h2), ofReal_zero, zero_mul, norm_zero]
      exact (T i).radius_pos
  · rw [mul_right_comm]
    exact hasRotation_flatStructure hν _
  · simp only [flatChart, h1 z hz]

end SeibergWitten.VortexSurface
