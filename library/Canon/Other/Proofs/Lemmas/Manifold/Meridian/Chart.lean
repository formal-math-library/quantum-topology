import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Winding
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Meridians of one curve are homologous

A meridian is the unit circle of a copy of space whose vertical axis runs forwards along the
curve. Slid along the axis and shrunk, it lies inside any other such copy that meets the same
point of the curve, and winds once about its axis there. So two meridians are homologous in the
complement as soon as every point of the curve has such a copy.

## Main definitions

* `Canon.IsMeridianChart`

## Main results

* `Canon.IsMeridianChart.exists_union`: such copies shrink off a closed set.
* `Canon.IsMeridianChart.loopHomologyClass_eq`
* `Canon.IsMeridianLoop.loopHomologyClass_eq`
* `Canon.isOrientationPreserving_univBall`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of space over `p` at height `z`. -/
private def pt (p : ℂ) (z : ℝ) : E3 := !₂[p.re, p.im, z]

private lemma continuous_pt : Continuous fun q : ℂ × ℝ => pt q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

private lemma pt_zero (z : ℝ) : pt 0 z = !₂[0, 0, z] := by simp [pt]

section Squeeze

/-- Space squeezed into the ball of radius `δ`. -/
private lemma univBall_eq {δ : ℝ} (hδ : 0 < δ) (x : E3) :
    OpenPartialHomeomorph.univBall (0 : E3) δ x = (δ * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hδ]
  show δ • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) +ᵥ (0 : E3) = _
  simp [smul_smul]

private lemma norm_univBall_lt {δ : ℝ} (hδ : 0 < δ) (x : E3) :
    ‖OpenPartialHomeomorph.univBall (0 : E3) δ x‖ < δ := by
  have h := (OpenPartialHomeomorph.univBall (0 : E3) δ).map_source (x := x)
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  rw [OpenPartialHomeomorph.univBall_target _ hδ] at h
  exact mem_ball_zero_iff.1 h

private lemma univBall_injective (δ : ℝ) :
    Injective (OpenPartialHomeomorph.univBall (0 : E3) δ) := fun a b h =>
  (OpenPartialHomeomorph.univBall (0 : E3) δ).injOn
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial) h

private lemma hasFDerivAt_univBall {δ : ℝ} (hδ : 0 < δ) :
    HasFDerivAt (OpenPartialHomeomorph.univBall (0 : E3) δ)
      (δ • ContinuousLinearMap.id ℝ E3) 0 := by
  have hc : DifferentiableAt ℝ (fun x : E3 => δ * (√(1 + ‖x‖ ^ 2))⁻¹) 0 :=
    ((((contDiff_norm_sq ℝ (n := ∞)).differentiable (by simp) 0).const_add 1).sqrt (by simp)
      |>.inv (by simp)).const_mul δ
  refine ((hc.hasFDerivAt.smul (hasFDerivAt_id (0 : E3))).congr_fderiv (by simp)
    ).congr_of_eventuallyEq (.of_forall fun x => univBall_eq hδ x)

/-- Space squeezed into a ball is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_univBall {δ : ℝ} (hδ : 0 < δ) (x : E3) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (OpenPartialHomeomorph.univBall (0 : E3) δ) x := by
  set b := OpenPartialHomeomorph.univBall (0 : E3) δ
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    { toPartialEquiv := b.toPartialEquiv
      open_source := b.open_source
      open_target := b.open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        show ContMDiffOn (𝓡 3) (𝓡 3) ∞ b.symm b.target
        rw [OpenPartialHomeomorph.univBall_target _ hδ]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }
  exact ⟨Φ, show x ∈ b.source by simp [b], fun q _ => rfl⟩

/-- Space squeezed into a ball keeps its orientation. -/
theorem isOrientationPreserving_univBall {δ : ℝ} (hδ : 0 < δ) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (OpenPartialHomeomorph.univBall (0 : E3) δ) := fun x => by
  refine PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
    (fun y _ => (isLocalDiffeomorphAt_univBall hδ y).contMDiffAt.of_le (by simp))
    (fun y _ => bijective_differential (isLocalDiffeomorphAt_univBall hδ y) (by simp))
    (mem_univ 0) ?_ (mem_univ x)
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [differential, mfderiv_eq_fderiv, (hasFDerivAt_univBall hδ).fderiv]
  show 0 < LinearMap.det (δ • (LinearMap.id : E3 →ₗ[ℝ] E3))
  simp
  positivity

end Squeeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- A positive copy of space in a manifold that meets `K` in its vertical axis alone, which runs
forwards along the curve `a` by the parameter `s`. -/
structure IsMeridianChart (o : ManifoldOrientation J M) (K : Set M) (a : ℝ → M) (φ : E3 → M)
    (s : ℝ → ℝ) : Prop where
  localDiffeomorph : ∀ x, IsLocalDiffeomorphAt (𝓡 3) J ∞ φ x
  injective : Injective φ
  oriented : IsOrientationPreserving (standardOrientation 3) o φ
  mem_iff : ∀ x, φ x ∈ K ↔ x 0 = 0 ∧ x 1 = 0
  strictMono : StrictMono s
  continuous_param : Continuous s
  axis : ∀ z, φ !₂[0, 0, z] = a (s z)

variable {o : ManifoldOrientation J M} {K : Set M} {a : ℝ → M}

/-- A meridian loop is the unit circle of such a copy of space. -/
theorem isMeridianLoop_univ_iff {γ : C(Circle, ↥Kᶜ)} :
    IsMeridianLoop o K a univ γ ↔ ∃ φ s, IsMeridianChart o K a φ s ∧
      ∀ w : Circle, (γ w : M) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0] :=
  ⟨fun ⟨φ, hl, hi, ho, hm, ⟨s, hs, hsc, ha⟩, hw⟩ =>
    ⟨φ, s, ⟨hl, hi, ho, hm, hs, hsc, fun z => (ha z).2⟩, hw⟩,
  fun ⟨φ, s, h, hw⟩ => ⟨φ, h.localDiffeomorph, h.injective, h.oriented, h.mem_iff,
    ⟨s, h.strictMono, h.continuous_param, fun z => ⟨mem_univ _, h.axis z⟩⟩, hw⟩⟩

namespace IsMeridianChart

variable {φ : E3 → M} {s : ℝ → ℝ}

lemma continuous (h : IsMeridianChart o K a φ s) : Continuous φ :=
  continuous_iff_continuousAt.2 fun x => (h.localDiffeomorph x).contMDiffAt.continuousAt

/-- The unit circle of the copy of space is a meridian. -/
theorem exists_loop (h : IsMeridianChart o K a φ s) :
    ∃ γ : C(Circle, ↥Kᶜ), IsMeridianLoop o K a univ γ ∧
      ∀ w : Circle, (γ w : M) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0] := by
  have hK : ∀ w : Circle, φ (pt w 0) ∉ K := fun w hw => by
    obtain ⟨h0, h1⟩ := (h.mem_iff _).1 hw
    simp [pt] at h0 h1
    exact Circle.coe_ne_zero w (Complex.ext h0 h1)
  let γ : C(Circle, ↥Kᶜ) := ⟨fun w => ⟨φ (pt w 0), hK w⟩,
    Continuous.subtype_mk (h.continuous.comp
      (continuous_pt.comp (continuous_subtype_val.prodMk continuous_const))) _⟩
  exact ⟨γ, isMeridianLoop_univ_iff.2 ⟨φ, s, h, fun w => rfl⟩, fun w => rfl⟩

/-- The copy of space shrinks radially off a closed set that misses the point at the origin. -/
theorem exists_union (h : IsMeridianChart o K a φ s) {C : Set M} (hC : IsClosed C)
    (h0 : φ 0 ∉ C) : ∃ φ' s', IsMeridianChart o (K ∪ C) a φ' s' ∧ s' 0 = s 0 ∧
      ∃ c : E3 → ℝ, Continuous c ∧
        ∀ x, 0 < c x ∧ φ' x = φ (c x • x) ∧ ∀ y ∈ Icc 0 (c x), φ (y • x) ∉ C := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hC.isOpen_compl.preimage h.continuous) 0 h0
  set b := OpenPartialHomeomorph.univBall (0 : E3) δ
  have hb : ∀ x, b x = (δ * (√(1 + ‖x‖ ^ 2))⁻¹) • x := univBall_eq hδ
  have hbC : ∀ x, φ (b x) ∉ C := fun x => hball (mem_ball_zero_iff.2 (norm_univBall_lt hδ x))
  have hcpos : ∀ x : E3, 0 < δ * (√(1 + ‖x‖ ^ 2))⁻¹ := fun x => by positivity
  have haxis : ∀ z, b !₂[0, 0, z] = !₂[0, 0, b !₂[0, 0, z] 2] := fun z => by
    ext i
    fin_cases i <;> simp [hb]
  set k : ℝ → ℝ := fun z => b !₂[0, 0, z] 2
  have hkc : Continuous k := ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).comp
    ((OpenPartialHomeomorph.continuous_univBall (0 : E3) δ).comp
      ((continuous_pt.comp (continuous_const (y := (0 : ℂ)).prodMk continuous_id)).congr
        fun z => pt_zero z))
  have hki : Injective k := fun z z' e => by
    have := univBall_injective δ ((haxis z).trans ((congrArg (fun u => !₂[0, 0, u]) e).trans
      (haxis z').symm))
    simpa using congrArg (fun x : E3 => x 2) this
  have hk0 : k 0 = 0 := by simp [k, hb]
  have hk : StrictMono k := (hkc.strictMono_of_inj hki).resolve_right fun hanti => by
    have h1 : k 1 < k 0 := hanti one_pos
    have h2 : 0 < k 1 := by simp [k, hb]; positivity
    linarith
  refine ⟨φ ∘ b, s ∘ k, ⟨fun x => (isLocalDiffeomorphAt_univBall hδ x).comp (K := J) (P := M)
      (h.localDiffeomorph _), h.injective.comp (univBall_injective δ), fun x => ?_, fun x => ?_,
      h.strictMono.comp hk, h.continuous_param.comp hkc, fun z => ?_⟩, by simp [hk0],
    fun x => δ * (√(1 + ‖x‖ ^ 2))⁻¹, continuous_const.mul ((by fun_prop : Continuous
      fun x : E3 => √(1 + ‖x‖ ^ 2)).inv₀ fun x => by positivity),
    fun x => ⟨hcpos x, congrArg φ (hb x), fun y hy => hball (mem_ball_zero_iff.2 ?_)⟩⟩
  · exact PreservesOrientationAt.comp (f := b) (g := φ) (h.oriented (b x))
      (isOrientationPreserving_univBall hδ x)
      ((h.localDiffeomorph _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_univBall hδ x).mdifferentiableAt (by simp))
  · show φ (b x) ∈ K ∪ C ↔ _
    rw [mem_union, or_iff_left (hbC x), h.mem_iff, hb]
    simp [(hcpos x).ne']
  · show φ (b !₂[0, 0, z]) = a (s (k z))
    rw [haxis z]
    exact h.axis _
  · refine lt_of_le_of_lt ?_ (norm_univBall_lt hδ x)
    rw [hb, norm_smul, norm_smul, Real.norm_of_nonneg hy.1, Real.norm_of_nonneg (hcpos x).le]
    exact mul_le_mul_of_nonneg_right hy.2 (norm_nonneg x)

/-- The circles of two copies of space whose axes meet are homologous in the complement, if the
curve is traced once in each period. -/
theorem loopHomologyClass_eq {φ₁ φ₂ : E3 → M} {s₁ s₂ : ℝ → ℝ}
    (h₁ : IsMeridianChart o K a φ₁ s₁) (h₂ : IsMeridianChart o K a φ₂ s₂)
    (ha : ∀ t t', a t = a t' → ∃ k : ℤ, t' = t + k) {z₁ z₂ : ℝ}
    (hz : φ₁ !₂[0, 0, z₁] = φ₂ !₂[0, 0, z₂]) {γ₁ γ₂ : C(Circle, ↥Kᶜ)}
    (e₁ : ∀ w : Circle, (γ₁ w : M) = φ₁ !₂[(w : ℂ).re, (w : ℂ).im, 0])
    (e₂ : ∀ w : Circle, (γ₂ w : M) = φ₂ !₂[(w : ℂ).re, (w : ℂ).im, 0]) :
    loopHomologyClass γ₁ = loopHomologyClass γ₂ := by
  set g : M → E3 := invFun φ₂
  have hgφ : ∀ y, g (φ₂ y) = y := leftInverse_invFun h₂.injective
  have hgs : ∀ y, range φ₂ ∈ 𝓝 (φ₂ y) ∧ ContMDiffAt J (𝓡 3) ∞ g (φ₂ y) := fun y => by
    have hl := h₂.localDiffeomorph y
    have hN : hl.localInverse.source ∈ 𝓝 (φ₂ y) :=
      hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source
    refine ⟨mem_of_superset hN fun p hp => ⟨_, hl.localInverse_right_inv hp⟩,
      hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [hN] with p hp
    exact (congrArg g (hl.localInverse_right_inv hp).symm).trans (hgφ _)
  -- the second copy holds a small ball about the point where the axes meet
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (h₁.continuous.continuousAt.preimage_mem_nhds
    (show range φ₂ ∈ 𝓝 (φ₁ (pt 0 z₁)) by rw [pt_zero, hz]; exact (hgs _).1))
  have hin : ∀ x : E3, ‖x‖ < r → φ₂ (g (φ₁ (pt 0 z₁ + x))) = φ₁ (pt 0 z₁ + x) := fun x hx => by
    obtain ⟨y, hy⟩ := hball (show pt 0 z₁ + x ∈ Metric.ball (pt 0 z₁) r by simpa using hx)
    rw [← hy, hgφ]
  have hgc : ∀ x : E3, ‖x‖ < r → ContMDiffAt J (𝓡 3) ∞ g (φ₁ (pt 0 z₁ + x)) := fun x hx => by
    rw [← hin x hx]
    exact (hgs _).2
  have hoff : ∀ x : E3, ‖x‖ < r → g (φ₁ (pt 0 z₁ + x)) 0 = 0 → g (φ₁ (pt 0 z₁ + x)) 1 = 0 →
      x 0 = 0 ∧ x 1 = 0 := fun x hx e0 e1 => by
    have := (h₁.mem_iff (pt 0 z₁ + x)).1 (hin x hx ▸ (h₂.mem_iff _).2 ⟨e0, e1⟩)
    simpa [pt] using this
  set G : E3 → E3 := fun x => g (φ₁ (pt 0 z₁ + x)) with hG
  have hG0 : G 0 = pt 0 z₂ := by simp [hG, pt_zero, hz, hgφ]
  have hGd : DifferentiableAt ℝ G 0 := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := J) (0 : E3)
      (f := fun x => φ₁ (pt 0 z₁ + x)) ((hgc 0 (by simpa using hr)).mdifferentiableAt (by simp))
      (MDifferentiableAt.comp (I' := 𝓡 3) (0 : E3) (f := fun x => pt 0 z₁ + x)
        ((h₁.localDiffeomorph _).mdifferentiableAt (by simp))
        (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.const_add _))))
  set D := fderiv ℝ G 0
  -- it keeps the orientation
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    have htr : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
        (fun x : E3 => pt 0 z₁ + x) 0 := by
      refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      have hd : HasFDerivAt (fun x : E3 => pt 0 z₁ + x) (ContinuousLinearMap.id ℝ E3) 0 :=
        (hasFDerivAt_id 0).const_add _
      rw [differential, mfderiv_eq_fderiv, hd.fderiv]
      simp
    have hd1 : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x : E3 => pt 0 z₁ + x) 0 :=
      mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.const_add _)
    have hcomp : PreservesOrientationAt (standardOrientation 3) o
        (φ₁ ∘ fun x => pt 0 z₁ + x) 0 :=
      PreservesOrientationAt.comp (f := fun x => pt 0 z₁ + x) (g := φ₁) (h₁.oriented _) htr
        ((h₁.localDiffeomorph _).mdifferentiableAt (by simp)) hd1
    have he : φ₂ ∘ G =ᶠ[𝓝 0] φ₁ ∘ fun x => pt 0 z₁ + x := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) hr] with x hx
      exact hin x (by simpa using hx)
    have hp := PreservesOrientationAt.of_comp_left (f := G) (g := φ₂) (h₂.oriented (G 0))
      (PreservesOrientationAt.congr hcomp he)
      ((h₂.localDiffeomorph _).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.2 hGd)
    have := (preservesOrientation_self_iff_det_pos _ _).1 hp
    rwa [differential, mfderiv_eq_fderiv] at this
  -- it takes the axis forwards to the axis
  have hline : HasDerivAt (fun z : ℝ => pt 0 z) (pt 0 1) 0 := by
    have := (hasDerivAt_id (0 : ℝ)).smul_const (pt 0 1)
    simp only [one_smul, id] at this
    exact this.congr_of_eventuallyEq (.of_forall fun z => by ext i; fin_cases i <;> simp [pt])
  have hpt0 : pt 0 0 = (0 : E3) := by ext i; fin_cases i <;> simp [pt]
  have hGz : ∀ i, HasDerivAt (fun z : ℝ => G (pt 0 z) i) (D (pt 0 1) i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      ((hpt0 ▸ hGd.hasFDerivAt : HasFDerivAt G D (pt 0 0)).comp_hasDerivAt 0 hline)
  have hnear : ∀ᶠ z : ℝ in 𝓝 0, ‖pt 0 z‖ < r := by
    refine (continuous_norm.comp (continuous_pt.comp
      (continuous_const.prodMk continuous_id))).continuousAt.eventually (Iio_mem_nhds ?_)
    simp [hpt0, hr]
  have hGaxis : ∀ᶠ z : ℝ in 𝓝 0, G (pt 0 z) 0 = 0 ∧ G (pt 0 z) 1 = 0 ∧
      a (s₂ (G (pt 0 z) 2)) = a (s₁ (z₁ + z)) := by
    filter_upwards [hnear] with z hz'
    have e : pt 0 z₁ + pt 0 z = !₂[0, 0, z₁ + z] := by ext i; fin_cases i <;> simp [pt]
    have hm : φ₂ (G (pt 0 z)) = a (s₁ (z₁ + z)) := (hin _ hz').trans (by rw [e, h₁.axis])
    obtain ⟨c0, c1⟩ := (h₂.mem_iff _).1 (hm ▸ h₁.axis (z₁ + z) ▸ (h₁.mem_iff _).2 (by simp))
    refine ⟨c0, c1, ?_⟩
    rw [← h₂.axis, ← hm]
    congr 1
    ext i; fin_cases i <;> simp [c0, c1]
  have hD01 : D (pt 0 1) 0 = 0 ∧ D (pt 0 1) 1 = 0 :=
    ⟨(hGz 0).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (hGaxis.mono fun z hz' => hz'.1)),
      (hGz 1).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (hGaxis.mono fun z hz' => hz'.2.1))⟩
  have hl : 0 ≤ D (pt 0 1) 2 := by
    obtain ⟨k₀, hk₀⟩ := ha _ _ hGaxis.self_of_nhds.2.2
    have hd : ∀ᶠ z : ℝ in 𝓝 0, s₁ (z₁ + z) = s₂ (G (pt 0 z) 2) + k₀ := by
      have hcont : ContinuousAt (fun z : ℝ => s₁ (z₁ + z) - s₂ (G (pt 0 z) 2)) 0 :=
        (h₁.continuous_param.comp (continuous_const.add continuous_id)).continuousAt.sub
          (h₂.continuous_param.continuousAt.comp (hGz 2).continuousAt)
      filter_upwards [hGaxis, hcont.eventually (Metric.ball_mem_nhds _ one_pos)] with z hz' hlt
      obtain ⟨k, hk⟩ := ha _ _ hz'.2.2
      have hdist : |((k : ℝ) - k₀)| < 1 := by
        change dist _ _ < _ at hlt
        rw [Real.dist_eq] at hlt
        convert hlt using 2
        linarith
      have : k = k₀ := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast hdist))
      rw [hk, this]
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hGz 2)).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun z (hz' : 0 < z) => hz'.ne')) ?_
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz'
      (hpos : 0 < z)
    rw [slope_def_field]
    refine div_nonneg (sub_nonneg.2 (h₂.strictMono.le_iff_le.1 ?_)) (by linarith)
    have := h₁.strictMono (show z₁ + 0 < z₁ + z by linarith)
    have h0 := hd.self_of_nhds
    linarith
  -- a small circle about the axis winds once
  set b := OpenPartialHomeomorph.univBall (0 : E3) r
  let P : E3 →L[ℝ] ℂ := ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight (1 : ℂ)) +
    (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight Complex.I
  have hP : ∀ y, P y = ⟨y 0, y 1⟩ := fun y => by
    apply Complex.ext <;> simp [P]
  have hf : HasLogShift (fun t => P (G (b (horizontalCircle t)))) 1 := by
    refine hasLogShift_horizontalCircle (f := fun x => P (G (b x)))
      (L := P.comp (D.comp (r • ContinuousLinearMap.id ℝ E3))) ?_ ?_ ?_ ?_ ?_
    · refine P.continuous.comp (continuous_iff_continuousAt.2 fun x => ?_)
      exact ContinuousAt.comp (g := g) (f := fun x => φ₁ (pt 0 z₁ + b x))
        (hgc _ (norm_univBall_lt hr x)).continuousAt (h₁.continuous.comp (continuous_const.add
          (OpenPartialHomeomorph.continuous_univBall (0 : E3) r))).continuousAt
    · have hb0 : b 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
      exact P.hasFDerivAt.comp (0 : E3) ((show HasFDerivAt G D (b 0) by
        rw [hb0]; exact hGd.hasFDerivAt).comp 0 (hasFDerivAt_univBall hr))
    · show P (G (b 0)) = 0
      rw [show b 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero _ _, hG0, hP]
      simp [pt, Complex.ext_iff]
    · intro x hx
      rw [hP, Complex.ext_iff] at hx
      have := hoff _ (norm_univBall_lt hr x) hx.1 hx.2
      rw [univBall_eq hr] at this
      simpa [show r * (√(1 + ‖x‖ ^ 2))⁻¹ ≠ 0 by positivity] using this
    · have k : ∀ j, D (EuclideanSpace.single j 1) =
          ![D !₂[1, 0, 0], D !₂[0, 1, 0], D (pt 0 1)] j := fun j => by
        fin_cases j <;> exact congrArg D (by ext i; fin_cases i <;> simp [pt])
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at hdet
      simp only [Matrix.det_fin_three, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, k] at hdet
      simp [hD01.1, hD01.2] at hdet
      have hblock : 0 < (D !₂[1, 0, 0]) 0 * (D !₂[0, 1, 0]) 1 -
          (D !₂[0, 1, 0]) 0 * (D !₂[1, 0, 0]) 1 :=
        pos_of_mul_pos_left (b := D (pt 0 1) 2) (by linarith) hl
      simp [hP]
      nlinarith [mul_pos (mul_pos hr hr) hblock]
  obtain ⟨θ, hθc, hθe, hθp⟩ := hf
  -- the loop of the small circle, in the coordinates of the second copy
  set q : ℝ := r * (√2)⁻¹
  have hq : 0 < q := by positivity
  have hqr : q < r := mul_lt_of_lt_one_right hr (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)
  have hnorm : ∀ w : Circle, ‖pt ((q : ℂ) * w) 0‖ < r := fun w => by
    have h2 := Circle.normSq_coe w
    rw [Complex.normSq_apply] at h2
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hr]
    simp [pt, Fin.sum_univ_three]
    nlinarith [mul_lt_mul hqr hqr.le hq hr.le]
  have hadd : ∀ p : ℂ, pt 0 z₁ + pt p 0 = pt p z₁ := fun p => by
    ext i; fin_cases i <;> simp [pt]
  let c : C(Circle, E3) := ⟨fun w => g (φ₁ (pt ((q : ℂ) * w) z₁)),
    continuous_iff_continuousAt.2 fun w => by
      refine ((hgc _ (hnorm w)).continuousAt.comp_of_eq
        (h₁.continuous.comp (continuous_pt.comp ((continuous_const.mul
          continuous_subtype_val).prodMk continuous_const))).continuousAt ?_)
      simp [hadd]⟩
  have hexp : ∀ w : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = w := fun w =>
    ⟨Complex.arg w / (2 * π), by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  have hcθ : ∀ t, P (c (Circle.exp (2 * π * t))) = Complex.exp (θ t) := fun t => by
    rw [hθe]
    show P (g (φ₁ _)) = P (g (φ₁ (pt 0 z₁ + b (horizontalCircle t))))
    rw [← hadd, univBall_eq hr, norm_horizontalCircle]
    congr 3
    have hre : (Circle.exp (2 * π * t) : ℂ).re = Real.cos (2 * π * t) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : (Circle.exp (2 * π * t) : ℂ).im = Real.sin (2 * π * t) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    ext i
    fin_cases i <;> norm_num [pt, q, horizontalCircle, hre, him, -Circle.coe_exp] <;>
      exact .inl (.inl Real.sqrt_div_self)
  have hψp : Periodic (fun t : ℝ => θ t - t * (2 * π * Complex.I)) 1 := fun t => by
    simp only [hθp]; push_cast; ring
  let ψ : C(Circle, ℂ) := ⟨hψp.lift ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
    (QuotientAddGroup.isQuotientMap_mk _ |>.continuous_iff.2
      (show Continuous fun t : ℝ => θ t - t * (2 * π * Complex.I) by fun_prop)).comp
      (AddCircle.homeomorphCircle one_ne_zero).symm.continuous⟩
  have hψ : ∀ w : Circle, P (c w) = Complex.exp (ψ w) * w := fun w => by
    obtain ⟨t, rfl⟩ := hexp w
    have : (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm (Circle.exp (2 * π * t)) =
        (t : AddCircle (1 : ℝ)) := by
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
        div_one]
    have hψt : ψ (Circle.exp (2 * π * t)) = θ t - t * (2 * π * Complex.I) := by
      show hψp.lift ((AddCircle.homeomorphCircle _).symm _) = _
      rw [this, Periodic.lift_coe]
    rw [hψt, hcθ, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    push_cast; ring
  -- the homotopies
  have hK₁ : ∀ p : ℂ, p ≠ 0 → ∀ z, φ₁ (pt p z) ∉ K := fun p hp z hm => by
    obtain ⟨c0, c1⟩ := (h₁.mem_iff _).1 hm
    simp [pt] at c0 c1
    exact hp (Complex.ext c0 c1)
  have hK₂ : ∀ p : ℂ, p ≠ 0 → ∀ z, φ₂ (pt p z) ∉ K := fun p hp z hm => by
    obtain ⟨c0, c1⟩ := (h₂.mem_iff _).1 hm
    simp [pt] at c0 c1
    exact hp (Complex.ext c0 c1)
  have hrad : ∀ u : unitInterval, 0 < 1 - (u : ℝ) + u * q := fun u => by
    rcases eq_or_lt_of_le u.2.2 with h | h
    · rw [h]; linarith
    · nlinarith [u.2.1]
  let m : C(Circle, ↥Kᶜ) := ⟨fun w => ⟨φ₁ (pt ((q : ℂ) * w) z₁),
      hK₁ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hq.ne') (Circle.coe_ne_zero w)) _⟩,
    Continuous.subtype_mk (h₁.continuous.comp (continuous_pt.comp
      ((continuous_const.mul continuous_subtype_val).prodMk continuous_const))) _⟩
  have H₁ : γ₁.Homotopic m := ⟨{
    toFun := fun p => ⟨φ₁ (pt (((1 - (p.1 : ℝ) + p.1 * q : ℝ) : ℂ) * p.2) (p.1 * z₁)),
      hK₁ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hrad p.1).ne') (Circle.coe_ne_zero _)) _⟩
    continuous_toFun := Continuous.subtype_mk (h₁.continuous.comp (continuous_pt.comp
      (show Continuous fun p : unitInterval × Circle =>
        ((((1 - (p.1 : ℝ) + p.1 * q : ℝ) : ℂ) * p.2, (p.1 : ℝ) * z₁) : ℂ × ℝ) by fun_prop))) _
    map_zero_left := fun w => Subtype.ext (by simp [e₁, pt])
    map_one_left := fun w => Subtype.ext (by simp [m]; rfl) }⟩
  have hmc : ∀ w : Circle, (m w : M) = φ₂ (pt (P (c w)) (c w 2)) := fun w => by
    show φ₁ _ = _
    have := hin _ (hnorm w)
    rw [hadd] at this
    rw [← this]
    congr 1
    ext i; fin_cases i <;> simp [pt, hP, c]
  have H₂ : m.Homotopic γ₂ := ⟨{
    toFun := fun p => ⟨φ₂ (pt (Complex.exp (((1 - (p.1 : ℝ) : ℝ) : ℂ) * ψ p.2) * p.2)
        ((1 - (p.1 : ℝ)) * c p.2 2)),
      hK₂ _ (mul_ne_zero (Complex.exp_ne_zero _) (Circle.coe_ne_zero _)) _⟩
    continuous_toFun := Continuous.subtype_mk (h₂.continuous.comp (continuous_pt.comp
      (show Continuous fun p : unitInterval × Circle =>
        ((Complex.exp (((1 - (p.1 : ℝ) : ℝ) : ℂ) * ψ p.2) * p.2, (1 - (p.1 : ℝ)) * c p.2 2) :
          ℂ × ℝ) by fun_prop))) _
    map_zero_left := fun w => Subtype.ext (by simp [hmc, hψ])
    map_one_left := fun w => Subtype.ext (by simp [e₂, pt]) }⟩
  rw [loopHomologyClass_eq_map γ₁, loopHomologyClass_eq_map γ₂]
  exact Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic (H₁.trans H₂) _

end IsMeridianChart

/-- If every point of a curve, traced once in each period, lies on the axis of a copy of space
about it, any two meridians of the curve are homologous in the complement. -/
theorem IsMeridianLoop.loopHomologyClass_eq (ha : ∀ t t', a t = a t' → ∃ k : ℤ, t' = t + k)
    (hex : ∀ t, ∃ φ s, IsMeridianChart o K a φ s ∧ s 0 = t) {γ₁ γ₂ : C(Circle, ↥Kᶜ)}
    (h₁ : IsMeridianLoop o K a univ γ₁) (h₂ : IsMeridianLoop o K a univ γ₂) :
    loopHomologyClass γ₁ = loopHomologyClass γ₂ := by
  choose φ s hch hs0 using hex
  choose γ hγ hγe using fun t => (hch t).exists_loop
  have key : ∀ {ψ σ} {δ : C(Circle, ↥Kᶜ)}, IsMeridianChart o K a ψ σ →
      (∀ w : Circle, (δ w : M) = ψ !₂[(w : ℂ).re, (w : ℂ).im, 0]) →
      ∀ z, loopHomologyClass δ = loopHomologyClass (γ (σ z)) := fun hψ hδ z =>
    hψ.loopHomologyClass_eq (hch _) ha (z₁ := z) (z₂ := 0)
      (by rw [hψ.axis, (hch _).axis, hs0]) hδ (hγe _)
  have hloc : IsLocallyConstant fun t => loopHomologyClass (γ t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hlo : s t (-1) < t := by
      simpa [hs0] using (hch t).strictMono (show (-1 : ℝ) < 0 by norm_num)
    have hhi : t < s t 1 := by simpa [hs0] using (hch t).strictMono (one_pos (α := ℝ))
    filter_upwards [Ioo_mem_nhds hlo hhi] with t' ht'
    obtain ⟨z, -, rfl⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num)
      (hch t).continuous_param.continuousOn ht'
    exact (key (hch t) (hγe t) z).symm
  obtain ⟨φ₁, σ₁, c₁, e₁⟩ := isMeridianLoop_univ_iff.1 h₁
  obtain ⟨φ₂, σ₂, c₂, e₂⟩ := isMeridianLoop_univ_iff.1 h₂
  exact (key c₁ e₁ 0).trans ((hloc.apply_eq_of_preconnectedSpace _ _).trans (key c₂ e₂ 0).symm)

end Canon

end
