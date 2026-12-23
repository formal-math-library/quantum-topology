/-
Rescaled symplectic parallel transport by the vector fields of the source.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Tangent
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Rescaled parallel transport over a path

Let a holomorphic map `π` of a Hermitian space be a submersion along its fibres over a smooth path
`γ`.  The parallel transport field `H` projects to the velocity of the path and is orthogonal to the
fibres, and the Liouville field `Z` is the gradient along the fibres of the potential `‖·‖² / 4`.
Rescaled parallel transport follows `H - σ Z` over the path and then `Z` in the last fibre.

## Main results

* `EmbeddedKahler.isTransportLine_preimage_iff`, `EmbeddedKahler.isLiouvilleLine_preimage_iff`,
  `EmbeddedKahler.isRescaledTransport_preimage_iff`: the definitions by these fields agree with
  those by the fibres alone.
-/

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace EmbeddedKahler

namespace TransportFields

/-- A vector over the velocity of a path in the base is the velocity of a curve over the path. -/
theorem exists_curve_over {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {π : E → W} {π' : E →L[ℝ] W}
    {γ : ℝ → W} {s : ℝ} {y V : E} (hπ : ∀ x, ContDiffAt ℝ 1 π x) (hy : HasFDerivAt π π' y)
    (hs : Surjective π') (hγ : ContDiff ℝ 1 γ) (h0 : π y = γ s) (hV : π' V = deriv γ s) :
    ∃ u : ℝ → E, u s = y ∧ HasDerivAt u V s ∧ ∀ᶠ r in 𝓝 s, π (u r) = γ r := by
  have := FiniteDimensional.complete ℝ W
  obtain ⟨R, hR⟩ := π'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hR' : ∀ w, π' (R w) = w := fun w => DFunLike.congr_fun hR w
  let a : ℝ × W → E := fun p => y + (p.1 - s) • V + R p.2
  let a' : ℝ × W →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ W).smulRight V + R ∘L .snd ℝ ℝ W
  have ha0 : a (s, 0) = y := by simp [a]
  have ha : HasStrictFDerivAt a a' (s, 0) := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × W => (p.1 - s) • V)
        ((ContinuousLinearMap.fst ℝ ℝ W).smulRight V) (s, 0) :=
      (hasStrictFDerivAt_fst.sub_const s).smul_const V
    exact (h1.const_add y).add (R.hasStrictFDerivAt.comp (s, (0 : W)) hasStrictFDerivAt_snd)
  have hπ' : HasStrictFDerivAt π π' (a (s, 0)) :=
    (ha0 ▸ hπ y : ContDiffAt ℝ 1 π (a (s, 0))).hasStrictFDerivAt' (ha0 ▸ hy) (by simp)
  obtain ⟨D, hD⟩ : ∃ D : ℝ × W →L[ℝ] W, D = π' ∘L a' - (fderiv ℝ γ s) ∘L .fst ℝ ℝ W := ⟨_, rfl⟩
  have hf : HasStrictFDerivAt (fun p : ℝ × W => π (a p) - γ p.1) D (s, 0) := by
    rw [hD]
    exact (hπ'.comp _ ha).sub
      ((hγ.contDiffAt.hasStrictFDerivAt (by simp)).comp (s, (0 : W)) hasStrictFDerivAt_fst)
  have hi : (D ∘L .inr ℝ ℝ W).IsInvertible :=
    ⟨.refl ℝ W, ContinuousLinearMap.ext fun w => by simp [hD, a', hR']⟩
  let ψ := hf.implicitFunctionOfProdDomain hi
  have hψ0 : ψ s = 0 :=
    (hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.1 rfl
  have hψ : HasDerivAt ψ 0 s := by
    refine HasDerivAt.congr_deriv
      (hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.hasDerivAt ?_
    have h2 : D (1, 0) = 0 := by simp [hD, a', hV]
    change -(D ∘L .inr ℝ ℝ W).inverse (D (1, 0)) = 0
    rw [h2, map_zero, neg_zero]
  refine ⟨fun r => a (r, ψ r), ?_, ?_, ?_⟩
  · simp [hψ0, ha0]
  · have h3 : HasFDerivAt a a' (s, ψ s) := by
      rw [hψ0]
      exact ha.hasFDerivAt
    have h4 : HasDerivAt (fun r => (r, ψ r)) (1, 0) s := HasDerivAt.prodMk (hasDerivAt_id s) hψ
    exact (HasFDerivAt.comp_hasDerivAt s h3 h4).congr_deriv (g' := V) (by simp [a'])
  · filter_upwards [hf.eventually_apply_implicitFunctionOfProdDomain hi] with r hr
    have h3 : π (a (r, ψ r)) - γ r = π (a (s, 0)) - γ s := hr
    rw [ha0, h0, sub_self, sub_eq_zero] at h3
    exact h3

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ E] in
/-- The derivative of the potential. -/
theorem fderiv_potential {ψ : E → ℝ} (hψ : ∀ y, ψ y = ‖y‖ ^ 2 / 4) (y v : E) :
    fderiv ℝ ψ y v = RCLike.re ⟪y, v⟫_ℂ / 2 := by
  have h := ((RCLike.reCLM (K := ℂ)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).inner ℂ (hasFDerivAt_id y))).mul_const (1 / 4)
  have h1 : ψ = fun x => (RCLike.reCLM (K := ℂ) ∘ fun t => ⟪id t, id t⟫_ℂ) x * (1 / 4) :=
    funext fun x => by
      rw [Function.comp_apply, RCLike.reCLM_apply, id, inner_self_eq_norm_sq, hψ]
      ring
  rw [h1, h.fderiv]
  have h2 := inner_re_symm (𝕜 := ℂ) v y
  simp only [RCLike.re_to_complex] at h2
  simp [h2]
  ring

section Fibres

variable {π : E → W} {γ : ℝ → W}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
/-- The fibres over a path of a holomorphic map that is a submersion along them are regular. -/
theorem isRegularFibre (hπ : ContDiff ℝ ∞ π) (hd : Differentiable ℂ π) {x : W}
    (hr : ∀ y, π y = x → Surjective (fderiv ℂ π y)) :
    SeidelSmith.IsRegularFibre (fun y => π y - x) (π ⁻¹' {x}) where
  contDiff := hπ.sub contDiff_const
  differentiable := hd.sub_const _
  surjective y hy := by
    rw [fderiv_sub_const]
    exact hr y hy
  mem_iff y := sub_eq_zero.symm

/-- The tangent spaces of the fibres. -/
theorem mem_tangent_iff (hπ : ContDiff ℝ ∞ π) (hd : Differentiable ℂ π) {x : W}
    (hr : ∀ y, π y = x → Surjective (fderiv ℂ π y)) {y w : E} (hy : π y = x) :
    w ∈ tangent (π ⁻¹' {x}) y ↔ fderiv ℂ π y w = 0 := by
  rw [(isRegularFibre hπ hd hr).mem_tangent_iff hy, fderiv_sub_const]

omit [FiniteDimensional ℂ E] in
/-- Where the map is a submersion, its fibres over the path form a smooth family. -/
theorem isSmoothFamilyAt (hπ : ContDiff ℝ ∞ π) (hd : Differentiable ℂ π) (hγ : ContDiff ℝ ∞ γ)
    {s : ℝ} {y : E} (hy : Surjective (fderiv ℂ π y)) (I : Set ℝ) :
    IsSmoothFamilyAt (fun s => π ⁻¹' {γ s}) I s y := by
  let e : W ≃L[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : ContDiff ℝ ∞ e := e.contDiff.restrict_scalars ℝ
  refine ⟨_, fun p => e (π p.2 - γ p.1), .of_forall fun p => ⟨?_, ?_, fun _ => ?_⟩, ?_⟩
  · exact (he.comp ((hπ.comp contDiff_snd).sub (hγ.comp contDiff_fst))).contDiffAt
  · exact e.differentiableAt.comp p.2 ((hd p.2).sub_const (γ p.1))
  · rw [map_eq_zero_iff e e.injective, sub_eq_zero]
    rfl
  · have h1 : HasFDerivAt (fun x => e (π x - γ s)) _ y :=
      e.hasFDerivAt.comp y ((hd y).hasFDerivAt.sub_const (γ s))
    rw [h1.fderiv]
    exact e.surjective.comp hy

omit [NormedSpace ℂ W] [FiniteDimensional ℂ W] in
/-- The points of bounded norm over the path form a compact set. -/
theorem isCompact_sublevel (hπ : Continuous π) (hγ : Continuous γ) (a : ℝ) :
    IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ π ⁻¹' {γ p.1} ∧ ‖p.2‖ ^ 2 / 4 ≤ a} := by
  have := FiniteDimensional.proper ℂ E
  have h1 : IsClosed {p : ℝ × E | π p.2 = γ p.1} :=
    isClosed_eq (hπ.comp continuous_snd) (hγ.comp continuous_fst)
  have h2 : IsClosed {p : ℝ × E | ‖p.2‖ ^ 2 / 4 ≤ a} := isClosed_le (by fun_prop) continuous_const
  refine (isCompact_Icc.prod (isCompact_closedBall (0 : E) (a + 1))).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter (h1.inter h2)) fun p hp => ⟨hp.1, ?_⟩
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_nonneg (‖p.2‖ - 2), hp.2.2]

/-- A curve over a path with a given velocity. -/
theorem exists_curve (hπ : ContDiff ℝ ∞ π) (hd : Differentiable ℂ π) (hγ : ContDiff ℝ ∞ γ)
    {s : ℝ} {y V : E} (hy : Surjective (fderiv ℂ π y)) (h0 : π y = γ s)
    (hV : fderiv ℂ π y V = deriv γ s) :
    ∃ u : ℝ → E, u s = y ∧ HasDerivAt u V s ∧ ∀ᶠ r in 𝓝 s, π (u r) = γ r := by
  have := FiniteDimensional.complexToReal W
  have := FiniteDimensional.complete ℂ E
  exact exists_curve_over (fun x => (hπ.of_le (by simp)).contDiffAt)
    ((hd y).hasFDerivAt.restrictScalars ℝ) hy (hγ.of_le (by simp)) h0 hV

/-- If the critical values of the potential on the fibres over a path are bounded, then all fibres
have points if one has. -/
theorem nonempty_fibre (hπ : ContDiff ℝ ∞ π) (hd : Differentiable ℂ π) (hγ : ContDiff ℝ ∞ γ)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → Surjective (fderiv ℂ π y)) {c : ℝ}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s →
      (∀ w, fderiv ℂ π y w = 0 → RCLike.re ⟪y, w⟫_ℂ = 0) → ‖y‖ ^ 2 / 4 < c)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : E} (hy : π y = γ s) {r : ℝ} (hr' : r ∈ Icc (0 : ℝ) 1) :
    ∃ x, π x = γ r := by
  have := FiniteDimensional.proper ℂ E
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  have h1 : {t : Icc (0 : ℝ) 1 | ∃ x, π x = γ t} = Subtype.val ⁻¹' (Prod.fst ''
      {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ π ⁻¹' {γ p.1} ∧ ‖p.2‖ ^ 2 / 4 ≤ c}) := by
    refine Set.ext fun t => ⟨fun ⟨x, hx⟩ => ?_, fun ⟨p, hp, hpt⟩ => ⟨p.2, hpt ▸ hp.2.1⟩⟩
    -- the point nearest to the origin is critical
    have hF : IsClosed (π ⁻¹' {γ t}) := isClosed_singleton.preimage hπ.continuous
    obtain ⟨m, hm, hmin⟩ := hF.exists_infDist_eq_dist ⟨x, hx⟩ 0
    refine ⟨(t, m), ⟨t.2, hm, (hc t t.2 m hm fun w hw => ?_).le⟩, rfl⟩
    obtain ⟨u, hu0, hu, hu'⟩ := exists_curve (γ := fun _ => γ t) (s := 0) hπ hd contDiff_const
      (hr t t.2 m hm) hm (by rw [hw, deriv_const])
    have h2 : HasDerivAt (fun q => ‖u q‖ ^ 2 / 4) (RCLike.re ⟪m, w⟫_ℂ / 2) 0 := by
      rw [← fderiv_potential (fun y => rfl) m w]
      exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((contDiff_norm_sq ℂ).div_const (4 : ℝ)).differentiable (n := ∞) (by simp)
          m).hasFDerivAt hu hu0.symm
    have h3 : IsLocalMin (fun q => ‖u q‖ ^ 2 / 4) 0 := hu'.mono fun q hq => by
      have h4 := Metric.infDist_le_dist_of_mem (x := (0 : E)) (show u q ∈ π ⁻¹' {γ t} from hq)
      rw [hmin, dist_zero_left, dist_zero_left] at h4
      simpa [hu0] using
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg m) h4 2) (by simp)
    have h4 := IsLocalMin.hasDerivAt_eq_zero h3 h2
    linarith
  have h2 : IsClopen {t : Icc (0 : ℝ) 1 | ∃ x, π x = γ t} := by
    refine ⟨h1 ▸ ((isCompact_sublevel hπ.continuous hγ.continuous c).image
      continuous_fst).isClosed.preimage continuous_subtype_val,
      isOpen_iff_mem_nhds.2 fun t ⟨x, hx⟩ => ?_⟩
    obtain ⟨V, hV⟩ := hr t t.2 x hx (deriv γ t)
    obtain ⟨u, -, -, hu⟩ := exists_curve hπ hd hγ (hr t t.2 x hx) hx hV
    exact ((continuous_subtype_val.tendsto t).eventually hu).mono fun q hq => ⟨_, hq⟩
  rcases isClopen_iff.1 h2 with h3 | h3
  · exact (eq_empty_iff_forall_notMem.1 h3 ⟨s, hs⟩ ⟨y, hy⟩).elim
  · exact eq_univ_iff_forall.1 h3 ⟨r, hr'⟩

end Fibres

section Fields

variable {π : E → W} {ψ : E → ℝ} {y H Z : E}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
/-- The gradient along a fibre is the projection of half the position. -/
theorem inner_gradient_sub (hψ : ∀ y, ψ y = ‖y‖ ^ 2 / 4)
    (hZ : ∀ w, fderiv ℂ π y w = 0 → RCLike.re ⟪Z, w⟫_ℂ = fderiv ℝ ψ y w) {w : E}
    (hw : fderiv ℂ π y w = 0) : ⟪Z - ((1 / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0 := by
  have h2 : ∀ w, fderiv ℂ π y w = 0 →
      RCLike.re ⟪Z - ((1 / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0 := fun w hw => by
    rw [inner_sub_left, map_sub, hZ w hw, fderiv_potential hψ, inner_smul_left, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    ring
  refine Complex.ext (h2 w hw) ?_
  have h3 := h2 (Complex.I • w) (by rw [map_smul, hw, smul_zero])
  rw [inner_smul_right] at h3
  simpa using h3

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
/-- A velocity over that of the path is orthogonal as the transport asks if it is that of the
field. -/
theorem forall_inner_iff (hψ : ∀ y, ψ y = ‖y‖ ^ 2 / 4) {σ : ℝ}
    (hH : ∀ w, fderiv ℂ π y w = 0 → ⟪H, w⟫_ℂ = 0)
    (hZ : fderiv ℂ π y Z = 0 ∧
      ∀ w, fderiv ℂ π y w = 0 → RCLike.re ⟪Z, w⟫_ℂ = fderiv ℝ ψ y w) {V : E}
    (hV : fderiv ℂ π y V = fderiv ℂ π y H) :
    (∀ w, fderiv ℂ π y w = 0 → ⟪V + ((σ / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0) ↔ V = H - σ • Z := by
  have h2 : ∀ w, fderiv ℂ π y w = 0 → ⟪H - σ • Z + ((σ / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0 :=
    fun w hw => by
      have h3 : H - σ • Z + ((σ / 2 : ℝ) : ℂ) • y =
          H - (σ : ℂ) • (Z - ((1 / 2 : ℝ) : ℂ) • y) := by
        rw [← Complex.coe_smul]
        push_cast
        module
      rw [h3, inner_sub_left, inner_smul_left, hH w hw, inner_gradient_sub hψ hZ.2 hw, mul_zero,
        sub_zero]
  refine ⟨fun h => ?_, ?_⟩
  · have h3 : fderiv ℂ π y (V - (H - σ • Z)) = 0 := by
      rw [map_sub, map_sub, hV, ← Complex.coe_smul, map_smul, hZ.1, smul_zero, sub_zero, sub_self]
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    have h6 : V - (H - σ • Z) = V + ((σ / 2 : ℝ) : ℂ) • y -
        (H - σ • Z + ((σ / 2 : ℝ) : ℂ) • y) := by abel
    nth_rw 1 [h6]
    rw [inner_sub_left, h _ h3, h2 _ h3, sub_zero]
  · rintro rfl w hw
    exact h2 w hw

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
/-- The velocity of a curve over a path lies over that of the path. -/
theorem fderiv_velocity {γ : ℝ → W} (hd : Differentiable ℂ π) (hγ : Differentiable ℝ γ) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {u : ℝ → E} (hu : ∀ s ∈ I, π (u s) = γ s) {s : ℝ} (hs : s ∈ I) {V : E}
    (hV : HasDerivWithinAt u V I s) : fderiv ℂ π (u s) V = deriv γ s := by
  have h2 : HasDerivWithinAt (π ∘ u) (fderiv ℂ π (u s) V) I s :=
    ((hd (u s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt s hV
  exact (hI s hs).eq_deriv _ h2 ((hγ s).hasDerivAt.hasDerivWithinAt.congr hu (hu s hs))

end Fields

end TransportFields

open TransportFields

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Symplectic parallel transport.**  Let the holomorphic map `π` be a submersion along its fibres
over the path `γ`, and let `ψ = ‖·‖² / 4`.  The parallel transport field `H` projects to the
velocity of the path and is orthogonal to the fibres, and `Z` is the gradient of `ψ` along the
fibres.  Then the transport lines are the integral curves of `H - σ Z` over the path. -/
theorem isTransportLine_preimage_iff {π : E → W} (hπ : ContDiff ℝ ∞ π) (hd : Differentiable ℂ π)
    {γ : ℝ → W} (hγ : Differentiable ℝ γ) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hr : ∀ s ∈ I, ∀ y, π y = γ s → Surjective (fderiv ℂ π y))
    {ψ : E → ℝ} (hψ : ∀ y, ψ y = ‖y‖ ^ 2 / 4) {H : ℝ → E → E} {Z : E → E}
    (hH : ∀ s ∈ I, ∀ y, π y = γ s → fderiv ℂ π y (H s y) = deriv γ s ∧
      ∀ w, fderiv ℂ π y w = 0 → ⟪H s y, w⟫_ℂ = 0)
    (hZ : ∀ s ∈ I, ∀ y, π y = γ s → fderiv ℂ π y (Z y) = 0 ∧
      ∀ w, fderiv ℂ π y w = 0 → RCLike.re ⟪Z y, w⟫_ℂ = fderiv ℝ ψ y w) {σ : ℝ} {u : ℝ → E} :
    IsTransportLine (fun s => π ⁻¹' {γ s}) σ u I ↔
      ∀ s ∈ I, π (u s) = γ s ∧ HasDerivWithinAt u (H s (u s) - σ • Z (u s)) I s := by
  have hV : ∀ s ∈ I, ∀ y, π y = γ s → ∀ V, fderiv ℂ π y V = deriv γ s →
      ((∀ w ∈ tangent (π ⁻¹' {γ s}) y, ⟪V + ((σ / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0) ↔
        V = H s y - σ • Z y) := fun s hs y hy V hV => by
    simp_rw [mem_tangent_iff hπ hd (hr s hs) hy]
    exact forall_inner_iff hψ (hH s hs y hy).2 (hZ s hs y hy) (hV.trans (hH s hs y hy).1.symm)
  refine ⟨fun h s hs => ?_, fun h s hs => ?_⟩
  · obtain ⟨hus, V, hV', ho⟩ := h s hs
    have h2 := fderiv_velocity hd hγ hI (fun s hs => (h s hs).1) hs hV'
    exact ⟨hus, (hV s hs _ hus V h2).1 ho ▸ hV'⟩
  · refine ⟨(h s hs).1, _, (h s hs).2, (hV s hs _ (h s hs).1 _ ?_).2 rfl⟩
    exact fderiv_velocity hd hγ hI (fun s hs => (h s hs).1) hs (h s hs).2

/-- **The Liouville flow.**  Let the holomorphic map `π` be a submersion along the fibre over `x`,
and let `Z` be the gradient of `ψ = ‖·‖² / 4` along this fibre.  Then the Liouville lines of the
fibre are the integral curves of `Z` in it. -/
theorem isLiouvilleLine_preimage_iff {π : E → W} (hπ : ContDiff ℝ ∞ π) (hd : Differentiable ℂ π)
    {x : W} (hr : ∀ y, π y = x → Surjective (fderiv ℂ π y)) {ψ : E → ℝ}
    (hψ : ∀ y, ψ y = ‖y‖ ^ 2 / 4) {Z : E → E} (hZ : ∀ y, π y = x → fderiv ℂ π y (Z y) = 0 ∧
      ∀ w, fderiv ℂ π y w = 0 → RCLike.re ⟪Z y, w⟫_ℂ = fderiv ℝ ψ y w) {u : ℝ → E} {I : Set ℝ} :
    IsLiouvilleLine (π ⁻¹' {x}) u I ↔ ∀ s ∈ I, π (u s) = x ∧ HasDerivWithinAt u (Z (u s)) I s := by
  refine forall₂_congr fun s _ => and_congr_right fun hus => ⟨?_, fun h => ?_⟩
  · rintro ⟨V, hVt, hV, ho⟩
    have h2 : V = Z (u s) := by
      have h3 := (mem_tangent_iff hπ hd hr hus).1 hVt
      have h4 : fderiv ℂ π (u s) (V - Z (u s)) = 0 := by
        rw [map_sub, h3, (hZ _ hus).1, sub_zero]
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
      have h5 : V - Z (u s) = V - ((1 / 2 : ℝ) : ℂ) • u s -
          (Z (u s) - ((1 / 2 : ℝ) : ℂ) • u s) := by abel
      nth_rw 1 [h5]
      rw [inner_sub_left, ho _ ((mem_tangent_iff hπ hd hr hus).2 h4),
        inner_gradient_sub hψ (hZ _ hus).2 h4, sub_zero]
    exact h2 ▸ hV
  · exact ⟨_, (mem_tangent_iff hπ hd hr hus).2 (hZ _ hus).1, h, fun w hw =>
      inner_gradient_sub hψ (hZ _ hus).2 ((mem_tangent_iff hπ hd hr hus).1 hw)⟩

/-- **Rescaled symplectic parallel transport.**  Let the holomorphic map `π` be a submersion along
its fibres over the path `γ`, and let `ψ = ‖·‖² / 4`.  The parallel transport field `H` projects to
the velocity of the path and is orthogonal to the fibres, and `Z` is the gradient of `ψ` along the
fibres.  Then `U` is rescaled transport at the level `c`, which is above the critical values of `ψ`
on the fibres, exactly if `H - σ Z` lowers `ψ` where `ψ = c`, and each `U y` follows this field for
times in `[0, 1]` and then `Z` for the time `σ`. -/
theorem isRescaledTransport_preimage_iff {π : E → W} (hπ : ContDiff ℝ ∞ π) (hd : Differentiable ℂ π)
    {γ : ℝ → W} (hγ : ContDiff ℝ ∞ γ)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → Surjective (fderiv ℂ π y))
    {ψ : E → ℝ} (hψ : ∀ y, ψ y = ‖y‖ ^ 2 / 4) {H : ℝ → E → E} {Z : E → E}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → fderiv ℂ π y (H s y) = deriv γ s ∧
      ∀ w, fderiv ℂ π y w = 0 → ⟪H s y, w⟫_ℂ = 0)
    (hZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → fderiv ℂ π y (Z y) = 0 ∧
      ∀ w, fderiv ℂ π y w = 0 → RCLike.re ⟪Z y, w⟫_ℂ = fderiv ℝ ψ y w) {c σ : ℝ} {U : E → ℝ → E} :
    IsRescaledTransport (fun s => π ⁻¹' {γ s}) c σ U ↔
      0 < c ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s →
        (∀ w, fderiv ℂ π y w = 0 → fderiv ℝ ψ y w = 0) → ψ y < c) ∧
      0 < σ ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → ψ y = c →
        fderiv ℝ ψ y (H s y - σ • Z y) < 0) ∧
      ∀ y, π y = γ 0 → ψ y ≤ c → U y 0 = y ∧
        (∀ s ∈ Icc (0 : ℝ) 1, π (U y s) = γ s ∧
          HasDerivWithinAt (U y) (H s (U y s) - σ • Z (U y s)) (Icc 0 1) s) ∧
        ∀ s ∈ Icc 1 (1 + σ), π (U y s) = γ 1 ∧
          HasDerivWithinAt (U y) (Z (U y s)) (Icc 1 (1 + σ)) s := by
  have hψ' : ∀ y v, fderiv ℝ ψ y v = RCLike.re ⟪y, v⟫_ℂ / 2 := fderiv_potential hψ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → ∀ w,
      w ∈ tangent (π ⁻¹' {γ s}) y ↔ fderiv ℂ π y w = 0 := fun s hs y hy w =>
    mem_tangent_iff hπ hd (hr s hs) hy
  have hV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → ∀ V, fderiv ℂ π y V = deriv γ s →
      ((∀ w ∈ tangent (π ⁻¹' {γ s}) y, ⟪V + ((σ / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0) ↔
        V = H s y - σ • Z y) := fun s hs y hy V hV => by
    simp_rw [hT s hs y hy]
    exact forall_inner_iff hψ (hH s hs y hy).2 (hZ s hs y hy) (hV.trans (hH s hs y hy).1.symm)
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hγ' : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hline : ∀ u : ℝ → E, IsTransportLine (fun s => π ⁻¹' {γ s}) σ u (Icc 0 1) ↔
      ∀ s ∈ Icc (0 : ℝ) 1, π (u s) = γ s ∧
        HasDerivWithinAt u (H s (u s) - σ • Z (u s)) (Icc 0 1) s := fun u =>
    isTransportLine_preimage_iff hπ hd hγ' hU hr hψ hH hZ
  have hliou : ∀ (u : ℝ → E) (I : Set ℝ), IsLiouvilleLine (π ⁻¹' {γ 1}) u I ↔
      ∀ s ∈ I, π (u s) = γ 1 ∧ HasDerivWithinAt u (Z (u s)) I s := fun u I =>
    isLiouvilleLine_preimage_iff hπ hd (hr 1 h1) hψ (hZ 1 h1)
  have hcrit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s →
      ((∀ w ∈ tangent (π ⁻¹' {γ s}) y, RCLike.re ⟪y, w⟫_ℂ = 0) ↔
        ∀ w, fderiv ℂ π y w = 0 → fderiv ℝ ψ y w = 0) := fun s hs y hy => by
    refine forall_congr' fun w => ?_
    rw [hT s hs y hy w, hψ', div_eq_zero_iff, or_iff_left (by simp)]
  constructor
  · intro h
    refine ⟨h.level_pos, fun s hs y hy hc => ?_, h.rescaling_pos, fun s hs y hy hyc => ?_,
      fun y hy hyc => ?_⟩
    · rw [hψ]
      exact h.critical_lt s hs y hy ((hcrit s hs y hy).2 hc)
    · have hf : ∀ r : Icc (0 : ℝ) 1, ∃ x, π x = γ r := fun r =>
        nonempty_fibre hπ hd hγ hr (fun s hs y hy h2 => h.critical_lt s hs y hy fun w hw =>
          h2 w ((hT s hs y hy w).1 hw)) hs hy r.2
      have hVy : fderiv ℂ π y (H s y - σ • Z y) = deriv γ s := by
        rw [map_sub, (hH s hs y hy).1, ← Complex.coe_smul, map_smul, (hZ s hs y hy).1, smul_zero,
          sub_zero]
      obtain ⟨u, hus, hu, hu'⟩ := exists_curve hπ hd hγ (hr s hs y hy) hy hVy
      choose x hx using hf
      classical
      let v : ℝ → E := fun r => if π (u r) = γ r then u r else
        if hr : r ∈ Icc (0 : ℝ) 1 then x ⟨r, hr⟩ else 0
      have hv1 : v =ᶠ[𝓝 s] u := hu'.mono fun r hr => if_pos hr
      have hvs : v s = y := hv1.self_of_nhds.trans hus
      have hv2 : ∀ r ∈ Icc (0 : ℝ) 1, v r ∈ π ⁻¹' {γ r} := fun r hr => by
        by_cases h2 : π (u r) = γ r
        · simp [v, h2]
        · simpa [v, h2, hr.1, hr.2] using hx ⟨r, hr⟩
      have h2 := h.isInwardAtLevel v hv2 s hs (by rw [hvs, ← hψ, hyc]) _
        (hu.congr_of_eventuallyEq hv1).hasDerivWithinAt (by
          rw [hvs]
          exact (hV s hs y hy _ hVy).2 rfl)
      rw [hvs] at h2
      rw [hψ']
      linarith
    · rw [hψ] at hyc
      exact ⟨h.start y hy hyc, (hline _).1 (h.isTransportLine y hy hyc),
        (hliou _ _).1 (h.isLiouvilleLine y hy hyc)⟩
  · rintro ⟨hc, hcr, hσ, hin, hUy⟩
    refine ⟨fun s hs y hy => isSmoothFamilyAt hπ hd hγ (hr s hs y hy) _,
      isCompact_sublevel hπ.continuous hγ.continuous, hc, fun s hs y hy h => ?_, hσ, ?_,
      fun y hy hyc => (hUy y hy (by rwa [hψ])).1,
      fun y hy hyc => (hline _).2 (hUy y hy (by rwa [hψ])).2.1,
      fun y hy hyc => (hliou _ _).2 (hUy y hy (by rwa [hψ])).2.2⟩
    · rw [← hψ]
      exact hcr s hs y hy ((hcrit s hs y hy).1 h)
    · intro u hu s hs huc V hV' ho
      have h2 := (hV s hs _ (hu s hs) V (fderiv_velocity hd hγ' hU hu hs hV')).1 ho
      have h3 := hin s hs (u s) (hu s hs) (by rw [hψ, huc])
      rw [← h2, hψ'] at h3
      linarith

end EmbeddedKahler
