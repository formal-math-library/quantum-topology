/-
The root with its base point at a branchpoint of an elliptic curve.
-/
import Canon.Lemmas.Links2.Hyperelliptic.Involution
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Elliptic
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.GenusOne
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Root

/-!
# The root with its base point at a branchpoint of an elliptic curve

Let the smooth model of the curve of `x = m²` and `ℓ` be `y² = P(x)`, for a polynomial `P` of degree
four without multiple roots, and let the involution be `ι (x, y) = (1 / x, y / x²)`.  The exchange
of the sheets is `(x, y) ↦ (x, -y)`, the branchpoints are its fixed points, and both involutions act
as `-1` on the holomorphic forms.  So the finite parts of the integrals from a branchpoint are half
of ordinary integrals, and there are no constants.

## Main results

* `TopologicalRecursion.PalindromicCurve.exists_isSheetInvolution`: the exchange of the sheets.
* `TopologicalRecursion.PalindromicCurve.sq_eq_of_isRamifiedRoot`: the root.
-/

noncomputable section

open Polynomial Filter Set FurtherTheory Published2.Hyperelliptic
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The inverse of a chart near its centre. -/
theorem tendsto_extChartAt_symm_nhdsNE (p : X) :
    Tendsto (extChartAt 𝓘(ℂ) p).symm (𝓝[≠] (extChartAt 𝓘(ℂ) p p)) (𝓝[≠] p) := by
  have h := continuousAt_extChartAt_symm (I := 𝓘(ℂ)) p
  rw [ContinuousAt, extChartAt_to_inv] at h
  refine tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) p)] with w hw hw' h1
  exact hw (((extChartAt 𝓘(ℂ) p).right_inv hw').symm.trans (congrArg _ h1))

variable [RiemannSurface X] {x y u v ℓ : X → ℂ} {σ : X → X} {g : ℕ} {A B : Fin g → ℝ → X}

/-- At a ramification point `m²` has neither a zero nor a pole. -/
theorem meromorphicOrderAt_eq_zero_of_mem_ramification [CompactSpace X] [ConnectedSpace X]
    (S : EynardOrantin.SpectralCurve x ℓ A B) {a : X} (ha : a ∈ S.ramification) :
    meromorphicOrderAt (x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) = 0 := by
  obtain ⟨-, -, -, -, h1, -, h2⟩ := S.isDeckInvolution_conj a ha
  set f := x ∘ (extChartAt 𝓘(ℂ) a).symm
  set c := extChartAt 𝓘(ℂ) a a
  have h3 : chartCoeff S.du a =ᶠ[𝓝 c] fun w => logDeriv f w / 2 := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a] with w hw
    rw [← chartCoeff_dlog x hw]
    exact div_mul_eq_mul_div _ _ _
  have h4 : AnalyticAt ℂ (logDeriv f) c := ((analyticAt_const (v := 2)).fun_mul h1).congr
    (h3.mono fun w hw => by
      change 2 * chartCoeff S.du a w = _
      rw [hw, mul_div_cancel₀ _ two_ne_zero])
  by_contra h5
  by_cases h6 : meromorphicOrderAt f c = ⊤
  · have h7 : ∀ᶠ w in 𝓝[≠] c, chartCoeff S.du a w ≠ 0 :=
      h1.differentiableAt.hasDerivAt.eventually_ne h2
    obtain ⟨w, h8, h9, h10⟩ := ((meromorphicOrderAt_eq_top_iff.1 h6).and
      (h7.and (mem_nhdsWithin_of_mem_nhds h3))).exists
    exact h9 (h10.trans (by simp [logDeriv_apply, h8]))
  · have h7 := h4.meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_logDeriv_eq_neg_one (S.meromorphic a).1 h5 h6] at h7
    exact absurd h7 (by decide)

namespace PalindromicCurve

section Model

variable {n : ℕ} {E : Equation n} {U V : Set X} (h : IsModel E U V x y u v)

include h

/-- The function `x` has poles at the points that are not on the affine curve. -/
theorem tendsto_inv_and_eventually {p : X} (hp : p ∉ U) :
    Tendsto (fun q => (x q)⁻¹) (𝓝[≠] p) (𝓝 0) ∧ ∀ᶠ q in 𝓝[≠] p, x q ≠ 0 := by
  have hV := h.infinity.isOpen.mem_nhds (h.mem_infinity hp)
  have h1 : ∀ᶠ q in 𝓝[≠] p, q ∈ U ∧ q ∈ V := by
    filter_upwards [nhdsNE_le_cofinite p h.finite_compl.compl_mem_cofinite,
      mem_nhdsWithin_of_mem_nhds hV] with q hq hq' using ⟨not_not.1 hq, hq'⟩
  have h2 : Tendsto u (𝓝[≠] p) (𝓝 0) := by
    rw [← h.u_eq_zero hp]
    exact ((h.infinity.mdifferentiableOn_x p (h.mem_infinity hp)).continuousWithinAt.continuousAt
      hV).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨h2.congr' (h1.mono fun q hq => (h.eq_change q hq).1),
    h1.mono fun q hq => (h.mem_iff q hq.1).1 hq.2⟩

/-- The inversion of `x` asks for the value `0` at the poles. -/
theorem x_eq_zero (hσ : IsInversion x ℓ σ) {p : X} (hp : p ∉ U) : x p = 0 := by
  obtain ⟨h1, h2⟩ := tendsto_inv_and_eventually h hp
  have hσ1 : Tendsto σ (𝓝[≠] p) (𝓝[≠] (σ p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hσ.contMDiff.continuous.tendsto p).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq using hσ.involutive.injective.ne hq
  have h3 : Tendsto (fun q => x (σ q)) (𝓝[≠] p) (𝓝 0) := by simpa only [hσ.map_x] using h1
  have h4 := (tendsto_extChartAt_symm_nhdsNE p).neBot
  by_cases hσp : σ p ∈ U
  · have h5 : ContinuousAt x (σ p) := (h.affine.mdifferentiableOn_x _
      hσp).continuousWithinAt.continuousAt (h.affine.isOpen.mem_nhds hσp)
    have h6 := tendsto_nhds_unique (h5.tendsto.comp (hσ1.mono_right nhdsWithin_le_nhds)) h3
    rwa [hσ.map_x, inv_eq_zero] at h6
  · have h5 := ((tendsto_inv_and_eventually h hσp).1.comp hσ1).mul h3
    rw [mul_zero] at h5
    refine absurd (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h5) (one_ne_zero (α := ℂ))
    filter_upwards [h2] with q hq
    simp [hσ.map_x, hq]

/-- **The exchange of the sheets** changes the sign of `y`. -/
theorem exists_isSheetInvolution (hσ : IsInversion x ℓ σ) :
    ∃ j, IsSheetInvolution x j ∧ ∀ p ∈ U, j p ∈ U ∧ y (j p) = -y p := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h.exists_involution
  refine ⟨j, ⟨h1, h2, fun h5 => ?_, fun p => ?_⟩, fun p hp => ⟨(h3 p hp).1, (h3 p hp).2.2⟩⟩
  · obtain ⟨s, hs⟩ : ∃ s, E.1.eval s ≠ 0 := by
      by_contra! h6
      exact E.2.1.ne_zero (Polynomial.funext fun s => by rw [h6, eval_zero])
    obtain ⟨p, hp, rfl⟩ := h.exists_x_eq s
    have h6 := (h3 p hp).2.2
    rw [h5, id, self_eq_neg] at h6
    have h7 : y p ^ 2 = E.1.eval (x p) := h.affine.mem p hp
    exact hs (by rw [← h7, h6, zero_pow two_ne_zero])
  · by_cases hp : p ∈ U
    · exact (h3 p hp).2.1
    · rw [x_eq_zero h hσ hp, x_eq_zero h hσ (h4 p hp)]

variable [CompactSpace X] [ConnectedSpace X]

/-- The genus of a surface with hyperelliptic coordinates. -/
theorem genus_eq : Surface.genus X = n := by
  obtain ⟨η, hη, hb⟩ := h.exists_basis
  rw [← StableMappingClass.Moduli.finrank_holomorphicOneForms, Marking.finrank_eq_of_basis hη hb]

/-- The ramification points are points of the affine curve with `y = 0`. -/
theorem mem_and_eq_zero_of_mem_ramification (S : EynardOrantin.SpectralCurve x ℓ A B) {a : X}
    (ha : a ∈ S.ramification) : a ∈ U ∧ y a = 0 := by
  obtain ⟨c, hc, h1⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (S.meromorphic a).1).2
    (meromorphicOrderAt_eq_zero_of_mem_ramification S ha)
  have h2 : a ∈ U := by_contra fun h2 => inv_ne_zero hc (tendsto_nhds_unique (h1.inv₀ hc)
    ((tendsto_inv_and_eventually h h2).1.comp (tendsto_extChartAt_symm_nhdsNE a)))
  have h3 := ((h.affine.mdifferentiableOn_x a h2).continuousWithinAt.continuousAt
    (h.affine.isOpen.mem_nhds h2)).tendsto.comp
      ((tendsto_extChartAt_symm_nhdsNE a).mono_right nhdsWithin_le_nhds)
  exact ⟨h2, (mem_ramification_iff_eq_zero S h.affine h2 (tendsto_nhds_unique h3 h1 ▸ hc)).1 ha⟩

end Model

variable [CompactSpace X] [ConnectedSpace X] {E : Equation 1} {U V : Set X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ}

/-- The exchange of the sheets of an elliptic curve acts as `-1` on the holomorphic forms. -/
theorem actsAsNeg_of_isSheetInvolution (h : IsModel E U V x y u v) (hη : IsPeriodData A B η τ)
    {j : X → X} (hj : IsSheetInvolution x j) (hy : ∀ p ∈ U, j p ∈ U ∧ y (j p) = -y p) :
    ActsAsNeg η j := by
  refine actsAsNeg_of_genus_eq_one (genus_eq h) hj.contMDiff hj.involutive hj.ne_id ?_
    hη.holomorphic
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root E.1 (degree_ne_of_natDegree_ne (n := 0) (by
    have := E.2.2
    omega))
  obtain ⟨p, hp, rfl⟩ := h.exists_x_eq s
  have h1 : y p ^ 2 = E.1.eval (x p) := h.affine.mem p hp
  rw [hs.eq_zero, pow_eq_zero_iff two_ne_zero] at h1
  exact ⟨p, h.affine.bijOn.injOn (hy p hp).1 hp
    (Prod.ext (hj.map_x p) (by rw [(hy p hp).2, h1, neg_zero]))⟩

/-- The inversion `(x, y) ↦ (1 / x, y / x²)` of an elliptic curve acts as `-1` on them. -/
theorem actsAsNeg_of_isInversion (h : IsModel E U V x y u v) (hη : IsPeriodData A B η τ)
    (hσ : IsInversion x ℓ σ) (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2) :
    ActsAsNeg η σ := by
  refine actsAsNeg_of_genus_eq_one (genus_eq h) hσ.contMDiff hσ.involutive (fun h1 => ?_) ?_
    hη.holomorphic
  · obtain ⟨p, -, hp⟩ := h.exists_x_eq 2
    have h2 := hσ.map_x p
    rw [h1, id, hp] at h2
    norm_num at h2
  · obtain ⟨p, hp, h1⟩ := h.exists_x_eq 1
    have h2 := hσ.map_x p
    rw [h1, inv_one] at h2
    have h3 : σ p ∈ U := by_contra fun h3 => one_ne_zero (h2.symm.trans (x_eq_zero h hσ h3))
    exact ⟨p, h.affine.bijOn.injOn h3 hp (Prod.ext (h2.trans h1.symm) (by
      rw [hσy p hp (h1 ▸ one_ne_zero), h1, one_pow, div_one]))⟩

/-- **The root with its base point at a branchpoint of an elliptic curve.**  Let the smooth model of
the curve of `x = m²` and `ℓ` be the elliptic curve `y² = P(x)`, with the involution
`ι (x, y) = (1 / x, y / x²)`, and let the base point `o = γ 0` of `J^np(p) = r T` be any
branchpoint.  Then `T` is given by ordinary integrals: those over the chain from `o`, `ι(o)` to `p`,
`ι(p)` are half of the integrals over any path `δ` from `(x, -y)` to `p = (x, y)` that avoids the
branchpoints, and over its image.  So the constants `C_i` vanish. -/
theorem sq_eq_of_isRamifiedRoot (h : IsModel E U V x y u v)
    (S : EynardOrantin.SpectralCurve x ℓ A B) (hη : IsPeriodData A B η τ) (hσ : IsInversion x ℓ σ)
    (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2) (hB : ∀ i s, B i s ∉ S.ramification)
    {vA vB : Fin g → ℝ → ℂ} {μ ν ζ : Fin g → ℂ} {γ δ : ℝ → X} {w z : ℝ → ℂ} {ħ r : ℂ}
    {T : PowerSeries ℂ} (H : IsRamifiedRoot S hη hσ vA vB μ ν γ w z ħ r T)
    (h0 : γ 0 ∈ S.ramification)
    (hζ : ζ = thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
      (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ)
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (hδS : ∀ s ∈ Icc (0 : ℝ) 1, δ s ∉ S.ramification)
    (hδ1 : δ 1 = γ 1) (hδU : δ 0 ∈ U ∧ δ 1 ∈ U) (hx : x (δ 0) = x (δ 1))
    (hy : y (δ 0) = -y (δ 1)) :
    T ^ 2 = thetaMean τ μ ν ζ (fun p => chainSeries S (Sum.elim (fun _ => 1 / 2) p)
      (Sum.elim ![δ, σ ∘ δ] B)) * (thetaMean τ μ ν ζ fun p => chainSeries S p B)⁻¹ := by
  obtain ⟨j, hj, hjy⟩ := exists_isSheetInvolution h hσ
  have h1 : δ 0 = j (γ 1) := by
    rw [← hδ1]
    exact h.affine.bijOn.injOn hδU.1 (hjy _ hδU.2).1
      (Prod.ext (hx.trans (hj.map_x _).symm) (hy.trans (hjy _ hδU.2).2.symm))
  have h2 (a : X) (ha : a ∈ S.ramification) : j a = a := by
    obtain ⟨h3, h4⟩ := mem_and_eq_zero_of_mem_ramification h S ha
    exact h.affine.bijOn.injOn (hjy a h3).1 h3
      (Prod.ext (hj.map_x a) (by rw [(hjy a h3).2, h4, neg_zero]))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h3⟩ := (isRamifiedRoot_iff_halfChain S hη hσ
    (actsAsNeg_of_isInversion h hη hσ hσy) hj (actsAsNeg_of_isSheetInvolution h hη hj hjy) h2 hB h0
      hδ h1 hδ1 hδS hζ).1 H
  exact h3

end PalindromicCurve

end TopologicalRecursion
