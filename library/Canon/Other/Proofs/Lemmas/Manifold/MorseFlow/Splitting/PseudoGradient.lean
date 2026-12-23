import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Defs

/-!
# Pseudo-gradients of Morse functions

At a critical point of a Morse function some chart makes the linear field of the index a field
along which the function increases. So Morse functions have pseudo-gradients, and a pseudo-gradient
can be made linear near the critical points without changing it elsewhere.

## Main results

* `IsMorseFunction.exists_isNormalChart`: a chart in which the linear field increases the function;
* `IsPseudoGradient.convexComb`: pseudo-gradients of a function form a convex set;
* `IsMorseFunction.exists_isPseudoGradient`: a Morse function has a pseudo-gradient;
* `IsPseudoGradient.exists_isLinearChart`: a pseudo-gradient made linear near the critical points.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- The linear field with `i` rates `-1` and the others `1`. -/
def linField (i : ℕ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun l => morseSign i l * y l

theorem linField_apply (i : ℕ) (y : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    linField i y l = morseSign i l * y l := rfl

theorem contDiff_linField (i : ℕ) :
    ContDiff ℝ ∞ (linField i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  unfold linField; fun_prop

theorem norm_linField (i : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ‖linField i y‖ = ‖y‖ := by
  simp only [EuclideanSpace.norm_eq, linField_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases morseSign_eq_or i l with h | h <;> simp [h]

/-- A symmetric form whose quadratic form is twice that of index `i` pairs a vector with its
linear field to twice the square of the length. -/
theorem apply_linField_self {i : ℕ}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hs : ∀ u v, H u v = H v u) (hq : ∀ y, H y y = 2 * morseForm i y)
    (y : EuclideanSpace ℝ (Fin n)) : H y (linField i y) = 2 * ‖y‖ ^ 2 := by
  have h := hq (y + linField i y)
  simp only [map_add, add_apply, hs (linField i y) y, hq] at h
  have key : morseForm i (y + linField i y) - morseForm i y - morseForm i (linField i y) =
      2 * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp only [morseForm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PiLp.add_apply, linField_apply, Real.norm_eq_abs, sq_abs]
    rcases morseSign_eq_or i l with h | h <;> rw [h] <;> ring
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M}

/-- A chart centred at `p` in which `f` increases along the linear field of index `i`. -/
structure IsNormalChart (f : M → ℝ) (p : M) (i : ℕ)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop where
  mem_atlas : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M
  mem_source : p ∈ e.source
  map_center : e p = 0
  not_critical : ∀ x ∈ e.source, x ≠ p → ¬IsCriticalPoint (𝓡 n) f x
  fderiv_pos : ∀ x ∈ e.source, x ≠ p →
    0 < fderiv ℝ (f ∘ e.symm) (e x) (linField i (e x))

omit [IsManifold (𝓡 n) ∞ M] in
/-- A normal chart restricted to a neighbourhood of its centre is normal. -/
theorem IsNormalChart.restr {i : ℕ} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (h : IsNormalChart f p i e) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    IsNormalChart f p i (e.restr U) where
  mem_atlas := restr_mem_maximalAtlas _ h.mem_atlas hU
  mem_source := by rw [e.restr_source' U hU]; exact ⟨h.mem_source, hp⟩
  map_center := h.map_center
  not_critical x hx := h.not_critical x (by rw [e.restr_source' U hU] at hx; exact hx.1)
  fderiv_pos x hx := h.fderiv_pos x (by rw [e.restr_source' U hU] at hx; exact hx.1)

/-- At a critical point of a Morse function there is a normal chart, and its index is that of the
second derivative. -/
theorem IsMorseFunction.exists_isNormalChart (hf : IsMorseFunction (𝓡 n) f)
    (hp : IsCriticalPoint (𝓡 n) f p) :
    ∃ (i : ℕ) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))), i ≤ n ∧
      IsNormalChart f p i e ∧
      ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ v, chartHessian (𝓡 n) f p v v = 2 * morseForm i (A v) := by
  set E := EuclideanSpace ℝ (Fin n)
  set χ := chartAt E p
  set c := χ p
  have hc : c ∈ χ.target := χ.map_source (mem_chart_source E p)
  have hext : ∀ x, chartHessian (𝓡 n) f x = fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm))
      (chartAt E x x) := fun x => by simp [chartHessian]
  have hnd := hf.2 p hp
  have hg₀ : ContDiffOn ℝ ∞ (f ∘ χ.symm) χ.target :=
    (hf.1.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
  have hg₀2 : ∀ z ∈ χ.target, ContDiffAt ℝ 2 (f ∘ χ.symm) z := fun z hz =>
    (hg₀.contDiffAt (χ.open_target.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have h0 : fderiv ℝ (f ∘ χ.symm) c = 0 := by
    have := (isCriticalPoint_iff_fderiv_eq_zero BoundarylessManifold.isInteriorPoint hp.1).1 hp
    simpa using this
  have hsym := hnd.chartHessian_symm
  have hinj : Injective (chartHessian (𝓡 n) f p) :=
    (injective_iff_map_eq_zero _).2 fun u hu => hnd.2.2.2 u fun v => by simp [hu]
  obtain ⟨i, A, hi, hA⟩ := exists_linearEquiv_morseForm _ hsym hinj
  set T : E ≃ₜ E := (Homeomorph.addRight (-c)).trans A.toHomeomorph
  set φ : E → E := fun y => A.symm y + c
  have hT : ∀ y, T.symm y = φ y := fun y => by
    change A.symm y + - -c = A.symm y + c
    rw [neg_neg]
  have hφd : ∀ y, HasFDerivAt φ (A.symm : E →L[ℝ] E) y := fun y => A.symm.hasFDerivAt.add_const c
  have hφc : ContDiff ℝ ∞ φ := A.symm.contDiff.add contDiff_const
  set g : E → ℝ := (f ∘ χ.symm) ∘ φ
  have hφ0 : φ 0 = c := by simp [φ]
  have hg2 : ContDiffAt ℝ 2 g 0 :=
    (hφ0 ▸ hg₀2 c hc : ContDiffAt ℝ 2 (f ∘ χ.symm) (φ 0)).comp 0
      (hφc.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  set H := fderiv ℝ (fderiv ℝ g) 0
  have hH : ∀ u v, H u v = chartHessian (𝓡 n) f p (A.symm u) (A.symm v) := fun u v => by
    change fderiv ℝ (fderiv ℝ g) 0 u v = _
    rw [fderiv_fderiv_comp_apply (hφ0 ▸ hg₀2 c hc) (hφc.of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffAt (hφ0 ▸ h0), (hφd 0).fderiv, hφ0, hext]
    rfl
  have hg0 : fderiv ℝ g 0 = 0 := by
    rw [fderiv_comp 0 ((hφ0 ▸ hg₀2 c hc : ContDiffAt ℝ 2 (f ∘ χ.symm) (φ 0)).differentiableAt
      (by simp)) (hφd 0).differentiableAt, hφ0, h0, ContinuousLinearMap.zero_comp]
  have hHq : ∀ y, H y (linField i y) = 2 * ‖y‖ ^ 2 := by
    refine apply_linField_self (fun u v => by rw [hH, hH, hsym]) fun y => ?_
    have := hA (A.symm y)
    rw [A.apply_symm_apply] at this
    rw [hH, this]
    ring
  have hev : ∀ᶠ y in 𝓝 (0 : E), y ≠ 0 → 0 < fderiv ℝ g y (linField i y) := by
    have hd : HasFDerivAt (fderiv ℝ g) H 0 :=
      ((hg2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
    have := hd.isLittleO.def one_pos
    filter_upwards [this] with y hy hy0
    rw [sub_zero, hg0, sub_zero, one_mul] at hy
    have h1 := ((fderiv ℝ g y - H y).le_opNorm (linField i y)).trans
      (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    rw [norm_linField, sub_apply, hHq, Real.norm_eq_abs] at h1
    have := neg_abs_le (fderiv ℝ g y (linField i y) - 2 * ‖y‖ ^ 2)
    have := mul_self_pos.2 (norm_ne_zero_iff.2 hy0)
    nlinarith
  set e₁ := χ.transHomeomorph T
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff (IsManifold.chart_mem_maximalAtlas p) T
      (A.contDiff.comp (contDiff_id.add contDiff_const))
      (by rw [show (T.symm : E → E) = φ from funext hT]; exact hφc)
  have hps : p ∈ e₁.source := mem_chart_source E p
  have hp0 : e₁ p = 0 := by simp [e₁, T, c]
  have hg : f ∘ e₁.symm = g := by
    funext y
    simp [e₁, g, ← hT]
  have hlim : Tendsto e₁ (𝓝 p) (𝓝 0) := by
    have := (e₁.continuousAt hps).tendsto
    rwa [hp0] at this
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1
    ((hlim.eventually hev).and
      (eventually_nhdsWithin_iff.1 (hnd.eventually_not_isCriticalPoint hf.1)))
  refine ⟨i, e₁.restr U, hi, ⟨restr_mem_maximalAtlas _ he₁ hUo, ?_, hp0, ?_, ?_⟩, A, fun v => ?_⟩
  · rw [e₁.restr_source' U hUo]; exact ⟨hps, hpU⟩
  · intro x hx hxp
    rw [e₁.restr_source' U hUo] at hx
    exact (hU x hx.2).2 hxp
  · intro x hx hxp
    rw [e₁.restr_source' U hUo] at hx
    have := (hU x hx.2).1 fun h0' => hxp (e₁.injOn hx.1 hps (h0'.trans hp0.symm))
    rw [← hg] at this
    exact this
  · rw [hA v]; ring

omit [IsManifold (𝓡 n) ∞ M] in
/-- At the centre of a normal chart the function is critical if it is critical there; elsewhere
in the domain it is not. -/
theorem IsNormalChart.eq_of_isCriticalPoint {i : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (h : IsNormalChart f p i e) {x : M}
    (hx : x ∈ e.source) (hc : IsCriticalPoint (𝓡 n) f x) : x = p :=
  by_contra fun hne => h.not_critical x hx hne hc

namespace IsPseudoGradient

variable {X Y : M → EuclideanSpace ℝ (Fin n)}

/-- The zeros of a pseudo-gradient are the critical points. -/
theorem eq_zero_iff (h : IsPseudoGradient f X) {x : M} :
    X x = 0 ↔ IsCriticalPoint (𝓡 n) f x := by
  refine ⟨fun h0 => by_contra fun hc => ?_, h.eq_zero x⟩
  have := h.pos x hc
  rw [h0, map_zero] at this
  exact lt_irrefl _ this

/-- Pseudo-gradients of a function form a convex set. -/
theorem convexComb (hX : IsPseudoGradient f X) (hY : IsPseudoGradient f Y) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) : IsPseudoGradient f fun x => (1 - u) • X x + u • Y x where
  contMDiff_field := (hX.contMDiff_field.const_smul_section).add_section
    (hY.contMDiff_field.const_smul_section)
  eq_zero p hp := by simp [hX.eq_zero p hp, hY.eq_zero p hp]
  pos x hx := by
    rw [map_add, map_smul, map_smul]
    exact convex_Ioi (0 : ℝ) (hX.pos x hx) (hY.pos x hx) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 u)

variable [T2Space M] {φ : ℝ → M → M}

/-- The flow fixes the critical points. -/
theorem flow_eq_self (h : IsPseudoGradient f X) (hφ : IsFlowOf φ X) {x : M}
    (hx : IsCriticalPoint (𝓡 n) f x) (t : ℝ) : φ t x = x :=
  hφ.eq_self_of_field_eq_zero h.contMDiff_field (h.eq_zero x hx) t

omit [T2Space M] in
/-- The height never decreases along an orbit. -/
theorem monotone_height (h : IsPseudoGradient f X) (hφ : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) : Monotone fun t => f (φ t x) := by
  refine monotone_of_hasDerivAt_nonneg (hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x)
    fun t => ?_
  by_cases hc : IsCriticalPoint (𝓡 n) f (φ t x)
  · simp [h.eq_zero _ hc]
  · exact (h.pos _ hc).le

/-- The height increases strictly along an orbit which is not at rest. -/
theorem strictMono_height (h : IsPseudoGradient f X) (hφ : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : ¬IsCriticalPoint (𝓡 n) f x) :
    StrictMono fun t => f (φ t x) :=
  strictMono_of_hasDerivAt_pos (hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x)
    fun t => h.pos _ fun hc => hx <| by
      have := h.flow_eq_self hφ hc (-t)
      rw [hφ.neg_apply] at this
      exact this ▸ hc

end IsPseudoGradient

/-- At a critical point of a Morse function on a three-manifold, low means index at most one. -/
theorem isLowCritical_iff_le_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {p : M} {i : ℕ}
    {A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hp : IsCriticalPoint (𝓡 3) f p) (hi : i ≤ 3)
    (hA : ∀ v, chartHessian (𝓡 3) f p v v = 2 * morseForm i (A v)) :
    IsLowCritical f p ↔ i ≤ 1 := by
  refine ⟨fun ⟨_, L, hL⟩ => ?_, fun h1 => ⟨hp, ?_⟩⟩
  · by_contra h2
    set a := A (L (EuclideanSpace.single 0 1))
    set b := A (L (EuclideanSpace.single 1 1))
    obtain ⟨w, hw, hw2⟩ : ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ A (L w) 2 = 0 := by
      by_cases ha : a 2 = 0
      · exact ⟨EuclideanSpace.single 0 1, by simp, ha⟩
      · refine ⟨b 2 • EuclideanSpace.single 0 1 - a 2 • EuclideanSpace.single 1 1,
          fun h => ha ?_, ?_⟩
        · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
        · simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a, b]
          ring
    have := hL w hw
    rw [hA] at this
    simp only [morseForm, Fin.sum_univ_three, hw2, morseSign] at this
    interval_cases i <;> simp at this <;> nlinarith [sq_nonneg (A (L w) 0), sq_nonneg (A (L w) 1)]
  · refine ⟨(A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))),
      fun v hv => ?_⟩
    rw [hA]
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      exact hv (by ext l; fin_cases l <;> simp [h.1, h.2])
    simp only [morseForm, Fin.sum_univ_three, morseSign, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    interval_cases i <;> simp <;>
      rcases hv' with h | h <;> nlinarith [mul_self_pos.2 h, sq_nonneg (v 0), sq_nonneg (v 1)]

variable [T2Space M]

/-- A field that increases `f` where local ones exist: linear on given compact sets in normal
charts and equal to a given field on a given set. -/
theorem exists_linearField (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) [CompactSpace M]
    {ι : Type*} [Finite ι] {c : ι → M} {i : ι → ℕ}
    {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ∀ q, IsNormalChart f (c q) (i q) (e q)) (hcrit : ∀ q, IsCriticalPoint (𝓡 n) f (c q))
    (hcov : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ q, c q = p)
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source)
    {K : ι → Set M} (hKc : ∀ q, IsClosed (K q)) (hK : ∀ q, K q ⊆ (e q).source)
    (hcK : ∀ q, c q ∈ K q) {L : Set M} (hL : ∀ q, Disjoint (e q).source L)
    (X₀ : M → EuclideanSpace ℝ (Fin n))
    (hloc : ∀ x₀, ¬IsCriticalPoint (𝓡 n) f x₀ → ∃ W ∈ 𝓝 x₀, ∃ V : (x : M) → TangentSpace (𝓡 n) x,
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) W ∧
      ∀ y ∈ W, (¬IsCriticalPoint (𝓡 n) f y → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (V y)) ∧
        (y ∈ L → V y = X₀ y)) :
    ∃ Z, IsPseudoGradient f Z ∧ EqOn Z X₀ L ∧
      ∀ q, ∀ x ∈ K q, differential (𝓡 n) (𝓡 n) (e q) x (Z x) = linField (i q) (e q x) := by
  let t : (x : M) → Set (TangentSpace (𝓡 n) x) := fun x =>
    {v | (¬ IsCriticalPoint (𝓡 n) f x → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x v) ∧
      (x ∈ L → v = X₀ x) ∧
      ∀ q, x ∈ K q → differential (𝓡 n) (𝓡 n) (e q) x v = linField (i q) (e q x)}
  have key : ∀ {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (a b : ℝ) (u v : EuclideanSpace ℝ (Fin n)),
      L (a • u + b • v) = a • L u + b • L v := fun L a b u v => by simp
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab =>
    ⟨fun hx => lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu.1 hx) (hv.1 hx) ha hb hab)
        (key _ a b u v).symm,
      fun hx => (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin n) => a • p + b • q) (hu.2.1 hx)
          (hv.2.1 hx)).trans (Convex.combo_self hab _),
      fun q hq => (key _ a b u v).trans (by
        rw [hu.2.2 q hq, hv.2.2 q hq, ← add_smul, hab, one_smul])⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := ⊤)
    (TangentSpace (𝓡 n) : M → Type _) t ht fun x₀ => by
    by_cases h₀ : ∃ q, x₀ ∈ K q
    · obtain ⟨q, hq⟩ := h₀
      obtain ⟨V, hV, hVd⟩ := exists_chartField (he q).mem_atlas (contDiff_linField (i q))
      refine ⟨(e q).source, (e q).open_source.mem_nhds (hK q hq), V, hV, fun y hy =>
        ⟨fun hyc => ?_, fun hyL => absurd hyL ((hL q).notMem_of_mem_left hy), fun q' hq' => ?_⟩⟩
      · rw [(hVd y hy).2 f (hf.mdifferentiableAt (by simp))]
        exact (he q).fderiv_pos y hy fun h => hyc (h ▸ hcrit q)
      · obtain rfl : q' = q := by_contra fun hne =>
          (hdis q' q hne).notMem_of_mem_left (hK q' hq') hy
        exact (hVd y hy).1
    · push Not at h₀
      obtain ⟨W, hW, V, hV, hVp⟩ := hloc x₀ fun h => by
        obtain ⟨q, rfl⟩ := hcov x₀ h
        exact h₀ q (hcK q)
      have hKn : ∀ᶠ x in 𝓝 x₀, ∀ q, x ∉ K q :=
        eventually_all.2 fun q => (hKc q).isOpen_compl.mem_nhds (h₀ q)
      exact ⟨_, Filter.inter_mem hW hKn, V, hV.mono inter_subset_left,
        fun y hy => ⟨(hVp y hy.1).1, (hVp y hy.1).2, fun q hq => absurd hq (hy.2 q)⟩⟩
  refine ⟨fun x => s x, ⟨s.contMDiff, fun p hp => ?_, fun x => (hs x).1⟩, fun x => (hs x).2.1,
    fun q x => (hs x).2.2 q⟩
  obtain ⟨q, rfl⟩ := hcov p hp
  have h := (hs (c q)).2.2 q (hcK q)
  rw [(he q).map_center, show linField (i q) (0 : EuclideanSpace ℝ (Fin n)) = 0 by
    ext; simp [linField]] at h
  have h' := MorseDynamics.mfderiv_symm_differential (he q).mem_atlas (he q).mem_source (s (c q))
  rw [h, map_zero] at h'
  exact h'.symm

variable [CompactSpace M]

/-- Normal charts at the critical points can be chosen with disjoint domains missing a given
closed set without critical points. -/
theorem IsMorseFunction.exists_normalCharts (hf : IsMorseFunction (𝓡 n) f) {L : Set M}
    (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ (i : {p // IsCriticalPoint (𝓡 n) f p} → ℕ)
      (e : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      (∀ q, i q ≤ n ∧ IsNormalChart f q.1 (i q) (e q) ∧
        ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          ∀ v, chartHessian (𝓡 n) f q.1 v v = 2 * morseForm (i q) (A v)) ∧
      (∀ q q', q ≠ q' → Disjoint (e q).source (e q').source) ∧
      ∀ q, Disjoint (e q).source L := by
  obtain ⟨U, hU, hdis⟩ := hf.finite_setOf_isCriticalPoint.t2_separation
  choose i e hi he hA using fun q : {p // IsCriticalPoint (𝓡 n) f p} =>
    hf.exists_isNormalChart q.2
  have ho : ∀ q : {p // IsCriticalPoint (𝓡 n) f p}, IsOpen (U q.1 ∩ Lᶜ) := fun q =>
    (hU q.1).2.inter hLc.isOpen_compl
  have hs : ∀ q, ((e q).restr (U q.1 ∩ Lᶜ)).source = (e q).source ∩ (U q.1 ∩ Lᶜ) := fun q =>
    (e q).restr_source' _ (ho q)
  refine ⟨i, fun q => (e q).restr (U q.1 ∩ Lᶜ),
    fun q => ⟨hi q, (he q).restr (ho q) ⟨(hU q.1).1, hL _ q.2⟩, hA q⟩, fun q q' hne => ?_,
    fun q => ?_⟩
  · simp only [hs]
    exact (hdis q.2 q'.2 fun h => hne (Subtype.ext h)).mono (fun _ h => h.2.1) fun _ h => h.2.1
  · simp only [hs]
    exact Set.disjoint_left.2 fun x hx => hx.2.2

/-- A pseudo-gradient can be made linear near the critical points without changing it on a given
set away from the domains of the charts. -/
theorem IsPseudoGradient.exists_isLinearChart {X : M → EuclideanSpace ℝ (Fin n)}
    (h : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 n) f)
    {i : {p // IsCriticalPoint (𝓡 n) f p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ∀ q, IsNormalChart f q.1 (i q) (e q))
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source)
    {K : {p // IsCriticalPoint (𝓡 n) f p} → Set M} (hKc : ∀ q, IsClosed (K q))
    (hK : ∀ q, K q ⊆ (e q).source) (hqK : ∀ q, q.1 ∈ interior (K q))
    {L : Set M} (hL : ∀ q, Disjoint (e q).source L) :
    ∃ Z, IsPseudoGradient f Z ∧ EqOn Z X L ∧
      ∀ q, IsLinearChart Z q.1 (i q) ((e q).restr (interior (K q))) := by
  have : Finite {p // IsCriticalPoint (𝓡 n) f p} := hf.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨Z, hZ, hZL, hZK⟩ := exists_linearField hf.1 he (fun q => q.2) (fun p hp => ⟨⟨p, hp⟩, rfl⟩)
    hdis hKc hK (fun q => interior_subset (hqK q)) hL X fun x₀ _ =>
      ⟨univ, univ_mem, X, h.contMDiff_field.contMDiffOn, fun y _ => ⟨h.pos y, fun _ => rfl⟩⟩
  refine ⟨Z, hZ, hZL, fun q => ⟨restr_mem_maximalAtlas _ (he q).mem_atlas isOpen_interior, ?_,
    (he q).map_center, fun x hx l => ?_⟩⟩
  · rw [(e q).restr_source' _ isOpen_interior]
    exact ⟨(he q).mem_source, hqK q⟩
  · rw [(e q).restr_source' _ isOpen_interior] at hx
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z l) (hZK q x (interior_subset hx.2))

/-- A Morse function on a closed manifold has a pseudo-gradient. -/
theorem IsMorseFunction.exists_isPseudoGradient (hf : IsMorseFunction (𝓡 n) f) :
    ∃ X : M → EuclideanSpace ℝ (Fin n), IsPseudoGradient f X := by
  have : Finite {p // IsCriticalPoint (𝓡 n) f p} := hf.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨i, e, he, hdis, -⟩ := hf.exists_normalCharts isClosed_empty fun _ _ => notMem_empty _
  obtain ⟨Z, hZ, -, -⟩ := exists_linearField hf.1 (fun q => (he q).2.1) (fun q => q.2)
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩) hdis (K := fun q => {q.1}) (fun q => isClosed_singleton)
    (fun q => singleton_subset_iff.2 (he q).2.1.mem_source) (fun q => rfl)
    (L := ∅) (fun _ => disjoint_bot_right) (fun _ => 0) fun x₀ hx => by
      obtain ⟨W, hW, V, hV, hp⟩ := exists_local_field_pos hf.1 hx
      exact ⟨W, hW, V, hV, fun y hy => ⟨fun _ => hp y hy, fun h => h.elim⟩⟩
  exact ⟨Z, hZ⟩

end Canon
