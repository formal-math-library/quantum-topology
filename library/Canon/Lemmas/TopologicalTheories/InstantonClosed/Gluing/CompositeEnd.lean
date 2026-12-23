/-
The end of a contraction at the composite: signs and half-lines.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSignTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SolutionPathSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.SectionsFrame

/-!
# The composite end of a contraction

The sign of a path of operators does not depend on the frame of the orientation sections, so the
sign of a solution of the reversed data is the sign of its path seen from the first frame.  Hence
operators glued from those of two solutions of index zero have the product of their signs, and a
rigid solution at the composite end gives a half-line of the moduli space along which the
increasing parameter has its sign.

* `FarTopology.InstantonClosed.isPathSign_frame`: signs do not depend on the frame.
* `FarTopology.InstantonClosed.eventually_isPathSign_composite`: the product of the signs.
* `FarTopology.InstantonClosed.exists_halfLine_composite_end`: the half-line and its sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e e' : OrientedFrame o} {L : ℝ → Pair M → Pair M}
  {fα fβ b : Border (PairPath M) (PairPath M)}

/-- The orientation sections of two frames are one linear space. -/
theorem orientationSubmodule_frame_eq (e e' : OrientedFrame o) :
    orientationSubmodule e = orientationSubmodule e' :=
  SetLike.coe_injective (by
    rw [coe_orientationSubmodule, coe_orientationSubmodule, orientationSections_frame_eq e e'])

/-- The framings of a path of operators do not depend on the frame. -/
theorem isPathFraming_frame (h : IsPathFraming e L b) (e' : OrientedFrame o) :
    IsPathFraming e' L b := by
  simp only [IsPathFraming, orientationSubmodule_frame_eq e' e]
  exact h

/-- **The sign of a path of operators does not depend on the frame.** -/
theorem isPathSign_frame {s : ℤ} (h : IsPathSign e L b fα fβ s) (e' : OrientedFrame o) :
    IsPathSign e' L b fα fβ s := by
  simp only [IsPathSign, IsPathComplexFraming, orientationSubmodule_frame_eq e' e]
  exact h

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a z : IrreducibleCriticalClass P π} {a' : IrreducibleCriticalClass P' π'}

/-- The operators along a solution of interpolating data and along its transform correspond. -/
theorem operatorAt_gaugeConj (H : Homotopy P π P' π') {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (t : ℝ) (v : Pair M) (hv : IsSmoothPair v) :
    H.operatorAt t (gaugeTransform (H.frame t) g (A t))
        (fun x => (g x)⁻¹ * v.1 x * g x, fun i x => (g x)⁻¹ * v.2 i x * g x) =
      (fun x => (g x)⁻¹ * (H.operatorAt t (A t) v).1 x * g x,
        fun i x => (g x)⁻¹ * (H.operatorAt t (A t) v).2 i x * g x) := by
  simp only [Homotopy.operatorAt, inv_eq_star_of_mem_gaugeGroup hg]
  rw [extendedHessian_gaugeTransform (H.frame t) hg (A t) hv, matForm_conj]
  refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_)
  · simp [mul_add, add_mul]
  · simp [deriv_homotopyGradient_gaugeTransform H hg t (hA t) hv.2.2, mul_add, add_mul]

/-- **Glued solutions have the product of the signs.**  Let `A` solve `H` and `A'` the reversed
data `K`, each with one sign, and let operators be glued from those along `A` and along the
transform of `A'` through the end of `A`.  Their framings without unknowns eventually have the
product of the signs. -/
theorem eventually_isPathSign_composite {X : Type*} {l : Filter X} {A A' : ℝ → Form M}
    {g g' : M → ℍ[ℝ]} (hA : (A, g) ∈ H.indexZeroSolutions d d' a a')
    (hA' : (A', g') ∈ K.indexZeroSolutions d' d a' z)
    {x₁ x₂ : Border (PairPath M) (PairPath M)} (hm₁ : x₁.m = 0) (hn₁ : x₁.n = 0)
    (hm₂ : x₂.m = 0) (hn₂ : x₂.n = 0) {t t' : ℤ} (ht : ∀ σ, H.IsSolutionSign d d' a a' A σ → σ = t)
    (ht' : ∀ σ, K.IsSolutionSign d' d a' z A' σ → σ = t')
    (hb₁ : IsPathFraming e (fun s => H.operatorAt s (A s)) x₁)
    (hb₂ : IsPathFraming e (fun s => K.operatorAt s (A' s)) x₂)
    (h₁ : IsSwitchable e (fun s => H.operatorAt s (A s)) (d.framing a)
      ((gaugeBorderEquiv e hA.1).push (d'.framing a')))
    (h₂ : IsSwitchable e (fun s => K.operatorAt s (A' s)) (d'.framing a')
      ((gaugeBorderEquiv e hA'.1).push (d.framing z)))
    {L : X → ℝ → Pair M → Pair M} {ρ₀ ρ₁ : X → ℝ}
    (h : IsGluedPath e l (fun s => H.operatorAt s (A s))
      (fun s => K.operatorAt s (gaugeTransform (K.frame s) g (A' s))) L ρ₀ ρ₁ (d.framing a)
      ((gaugeBorderEquiv e hA.1).push (d'.framing a'))
      ((gaugeBorderEquiv e hA.1).push ((gaugeBorderEquiv e hA'.1).push (d.framing z)))) :
    ∀ᶠ x in l,
      IsPathFraming e (L x)
        (gluedBorder ((gaugeBorderEquiv e hA.1).push x₂) x₁ (ρ₁ x, ρ₀ x)) ∧
      IsPathSign e (L x) (gluedBorder ((gaugeBorderEquiv e hA.1).push x₂) x₁ (ρ₁ x, ρ₀ x))
        (d.framing a)
        ((gaugeBorderEquiv e hA.1).push ((gaugeBorderEquiv e hA'.1).push (d.framing z)))
        (t * t') := by
  have hpush : ∀ {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (f : OrientedFrame o)
      (b : Border (PairPath M) (PairPath M)),
      (gaugeBorderEquiv f hg).push b = b.transport (gaugeConj g) (gaugeConj g⁻¹) :=
    fun hg f b => by obtain ⟨m, n, φ, R, N⟩ := b; rfl
  obtain ⟨s, hsu, hs⟩ := h₁.exists_isPathSign hb₁
  obtain rfl := ht s (isSolutionSign_of_isPathSign hA hm₁ hn₁ hb₁ (by
    rw [← hpush hA.1 e]
    exact hs))
  obtain ⟨s', hsu', hs'⟩ := h₂.exists_isPathSign hb₂
  obtain rfl := ht' s' (isSolutionSign_of_isPathSign hA' hm₂ hn₂ (isPathFraming_frame hb₂ e') (by
    rw [← hpush hA'.1 e]
    exact isPathSign_frame hs' e'))
  have hcov := operatorAt_gaugeConj K hA.1 hA'.2.1.1
  exact h.eventually_isPathSign hb₁ (hb₂.gaugeConj_of_covariant hA.1 hcov) hs
    (hs'.gaugeConj_of_covariant hA.1 hcov) hsu hsu'

variable {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}

omit [CompactSpace M] in
/-- **The half-line of a rigid solution at the composite end**, along each point of which the
increasing parameter has the sign of the solution. -/
theorem exists_halfLine_composite_end [Nonempty M] (hF : ∀ r ≤ 1 / 4, F r = F 0)
    (hc : ∀ r ≤ 1 / 4, c r = 0) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {B : ℝ → Form M}
    (hB : IsPathSolution e (F 0) (contractionGradient H K T c 0) (d.rep a)
      (gaugeTransform e g (d.rep z)) B)
    (hinj : ∀ u ∈ sections e,
      pathLinearization e (F 0) (contractionGradient H K T c 0) B u = 0 → u = 0)
    (hm : b.m = 0) (hn : b.n = 0)
    (hb : IsPathFraming e
      (fun t => pathOperatorAt e (F 0) (contractionGradient H K T c 0) t (B t)) b)
    (h : IsSwitchable e (fun t => pathOperatorAt e (F 0) (contractionGradient H K T c 0) t (B t))
      (d.framing a) ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹)))
    {s : ℤ} (hs : IsPathSign e
      (fun t => pathOperatorAt e (F 0) (contractionGradient H K T c 0) t (B t)) b
      (d.framing a) ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹)) s) :
    ∃ f : ℝ → parametrisedModuli H K T c F d a z,
      (∀ τ, (f τ).1.1 = (max τ 5)⁻¹ ∧ ∀ t x i, (f τ).1.2 (t, x) i = B t i x) ∧
      ContinuousOn f (Ici 5) ∧ InjOn f (Ici 5) ∧
      (∀ S, IsCompact S → ∀ᶠ τ in atTop, f τ ∉ S) ∧
      ∀ τ, IsParameterSign e
        (fun t => pathOperatorAt e (F (f τ).1.1) (contractionGradient H K T c (f τ).1.1) t (B t))
        (parameterColumn e F (contractionGradient H K T c) (f τ).1.1 B)
        (d.framing a) ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹)) 1 0 s := by
  have h5 : ∀ τ : ℝ, 0 < (max τ 5)⁻¹ ∧ (max τ 5)⁻¹ < 1 / 4 := fun τ => by
    have h1 : (5 : ℝ) ≤ max τ 5 := le_max_right _ _
    refine ⟨inv_pos.2 (lt_of_lt_of_le (by norm_num) h1), ?_⟩
    refine (inv_anti₀ (by norm_num) h1).trans_lt ?_
    norm_num
  have hG : ∀ r ∈ Iio (1 / 4 : ℝ),
      contractionGradient H K T c r = contractionGradient H K T c 0 := fun r hr =>
    contractionGradient_congr H K (contractionStep_eq_of_notMem.1 (le_of_lt hr))
      ((hc r (le_of_lt hr)).trans (hc 0 (by norm_num)).symm)
  have hlim : Tendsto (fun τ : ℝ => (max τ 5)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun τ : ℝ => le_max_left τ 5) tendsto_id)
  obtain ⟨f, hf, hfc, hfi, hleave⟩ := exists_halfLine_of_rigid (U := Iio (1 / 4 : ℝ)) (T₀ := 5)
    isOpen_Iio (fun r hr => hF r (le_of_lt hr)) hG hg hB hinj
    ((continuous_id.max continuous_const).inv₀ fun τ =>
      (lt_of_lt_of_le (by norm_num) (le_max_right τ 5)).ne').continuousOn
    (fun x hx y hy hxy => by
      have hx' : (5 : ℝ) ≤ x := hx
      have hy' : (5 : ℝ) ≤ y := hy
      simpa [max_eq_left hx', max_eq_left hy'] using hxy)
    (fun τ => ⟨(h5 τ).2, (h5 τ).1, (h5 τ).2.trans (by norm_num)⟩) (l := 0)
    (fun h0 => lt_irrefl _ h0.1) hlim
  refine ⟨f, hf, hfc, hfi, hleave, fun τ => ?_⟩
  have hr : (f τ).1.1 ∈ Iio (1 / 4 : ℝ) := (hf τ).1 ▸ (h5 τ).2
  have hev : ∀ᶠ s in 𝓝 (f τ).1.1, F s = F (f τ).1.1 ∧
      contractionGradient H K T c s = contractionGradient H K T c (f τ).1.1 := by
    filter_upwards [isOpen_Iio.mem_nhds hr] with s hs
    exact ⟨(hF s (le_of_lt hs)).trans (hF _ (le_of_lt hr)).symm, (hG s hs).trans (hG _ hr).symm⟩
  have hcol : parameterColumn e F (contractionGradient H K T c) (f τ).1.1 B ∈
      orientationSubmodule e := by
    have h0 : parameterColumn e F (contractionGradient H K T c) (f τ).1.1 B = 0 := by
      funext t
      simp only [parameterColumn, deriv_pathField_eq_zero_of_eventually hev]
      exact neg_zero
    rw [h0]
    exact Submodule.zero_mem _
  rw [hF _ (le_of_lt hr), hG _ hr]
  exact isParameterSign_of_rigid h hcol hm hn hb hs

end FarTopology.InstantonClosed

end
