/-
Perturbations that tend to a given one are near to it near compact sets.
-/
import Canon.Lemmas.MonopoleFloer.Limits.NearReducible
import Canon.Lemmas.MonopoleFloer.Limits.Triples

/-!
# Small terms of perturbations

Let perturbations tend to a given one, with hills whose radii tend to zero.  Near a compact set of
triples they do so uniformly, in the norm of the second order.  A hill vanishes where the spinor is
not small in order zero, and near a compact set the spinor is then small in the second order, too.

## Main result

* `MonopoleFloer.TendsToPerturbation.exists_norm_le`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- Near a compact set the images under `S` are small where they are small under an injective map
`R`. -/
private theorem exists_norm_lt_or_lt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set H} (hK : IsCompact K) {R S : H →L[ℝ] H} (hR : Function.Injective R) {σ : ℝ}
    (hσ : 0 < σ) : ∃ d > 0, ∀ x ∈ K, ‖S x‖ < σ ∨ d < ‖R (S x)‖ := by
  obtain ⟨d, hd, h⟩ := (hK.inter_right (isClosed_le continuous_const S.continuous.norm)
    (t := {x | σ ≤ ‖S x‖})).exists_forall_le' (f := fun x => ‖R (S x)‖) (a := 0)
    (by fun_prop) fun x hx => norm_pos_iff.2 fun h0 => by
      have h1 : S x = 0 := (map_eq_zero_iff R hR).1 h0
      exact hσ.not_ge (by simpa [h1] using hx.2)
  refine ⟨d / 2, half_pos hd, fun x hx => ?_⟩
  obtain h1 | h1 := lt_or_ge ‖S x‖ σ
  · exact .inl h1
  · exact .inr ((half_lt_self hd).trans_le (h x ⟨hx, h1⟩))

private theorem mul_div_le_half {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) :
    M * (σ / (2 * (M + 1))) ≤ σ / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {Q : TameFamily e.isFrame u E} {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ}
  {q' : ℕ → Field Y → Field Y}
include hu hu0 hq

omit [ConnectedSpace Y] in
/-- **Small terms**: near a compact set the perturbations tend to the limit in the second order. -/
theorem TendsToPerturbation.exists_norm_le (h : TendsToPerturbation Q k q ε δ q')
    {K : Set (Completion (FrameFields e.isFrame SpinorPair))} (hK : IsCompact K) {σ : ℝ}
    (hσ : 0 < σ) : ∃ r > 0, ∀ᶠ n in atTop, ∀ w z : FrameFields e.isFrame SpinorPair,
      (∃ y ∈ K, ‖hT.embed 2 w - y‖ ≤ r) → ⇑z = extendedSection
        (0, q' n (extendedSection.symm ⇑w).2 - q (extendedSection.symm ⇑w).2) →
      ‖hT.embed 2 z‖ ≤ σ := by
  obtain ⟨S, hS⟩ := exists_spinorProjection hu0 hT
  obtain ⟨P, hP, hPv⟩ :=
    exists_contDiff_familyMap (isJetScale_freeOperator hu hu0 hn hT) hq Q le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.contDiff.continuous.continuousOn
  have hk (x : ℝ) (hx : 0 ≤ x) : |k x| ≤ |M| := by
    obtain h1 | h1 := le_total x 1
    · exact (hM x ⟨hx, h1⟩).trans (le_abs_self M)
    · rw [h.eq_zero x h1, abs_zero]
      exact abs_nonneg M
  obtain ⟨d, hd, hdK⟩ := exists_norm_lt_or_lt hK (S := S) (hT.injective_inclusion_pow 2)
    (show 0 < σ / (2 * (|M| + 1)) by positivity)
  let U : Set (E × Completion (FrameFields e.isFrame SpinorPair)) :=
    {p | ‖P p - P (0, p.2)‖ < σ / 2 ∧
      (‖S p.2‖ < σ / (2 * (|M| + 1)) ∨ d < ‖(hT.inclusion ^ 2) (S p.2)‖)}
  have hU : IsOpen U := by
    have h1 := hP.continuous.sub
      (hP.continuous.comp ((continuous_const (y := (0 : E))).prodMk continuous_snd))
    have h2 := S.continuous.comp (continuous_snd (X := E))
    exact (isOpen_lt h1.norm continuous_const).inter ((isOpen_lt h2.norm continuous_const).union
      (isOpen_lt continuous_const ((hT.inclusion ^ 2).continuous.comp h2).norm))
  obtain ⟨ρ, hρ, hρU⟩ := ((isCompact_singleton (x := (0 : E))).prod
    hK).exists_thickening_subset_open hU fun p ⟨h1, h2⟩ => by
      obtain ⟨ε, x⟩ := p
      obtain rfl : ε = 0 := h1
      exact ⟨by simpa using hσ, hdK x h2⟩
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  filter_upwards [h.tendsto_parameter.norm.eventually_lt_const (u := ρ) (by simpa using hρ),
    h.tendsto_radius.eventually_lt_const hd] with n h1 h2 w z ⟨y, hy, hwy⟩ hz
  obtain ⟨h3, h4⟩ : (ε n, hT.embed 2 w) ∈ U :=
    hρU (Metric.mem_thickening_iff.2 ⟨(0, y), ⟨rfl, hy⟩, by
    rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
    exact max_lt h1 (hwy.trans_lt (half_lt_self hρ))⟩)
  have hw := (isSmoothExtended_symm w.contMDiff).2
  have hsec (ε : E) : IsSmoothField ((q + Q.map ε) (extendedSection.symm ⇑w).2) :=
    isSmoothField_apply (isTame_add hu hu0 hq (Q.isTame ε)).smooth hw
  let a (ε : E) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, (q + Q.map ε) (extendedSection.symm ⇑w).2)) ⟨contMDiff_const, hsec ε⟩)
  let w₀ : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, 0, (extendedSection.symm ⇑w).2.2)) ⟨contMDiff_const, contMDiff_const, hw.2⟩)
  -- the hill at the triple
  set κ := k ((∫ y, ‖(extendedSection.symm ⇑w).2.2 y‖ ^ 2 ∂frameVolume e.toFun) / δ n ^ 2)
  have hz' : z = a (ε n) - a 0 + κ • w₀ := by
    refine FrameFields.ext' ?_
    rw [hz, h.eq_add, FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_smul]
    simp only [a, w₀, FrameFields.coe_mk, ← map_sub, ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext (by simp) ?_)
    simp [radialTerm, κ]
    abel
  have h5 : |κ| * ‖S (hT.embed 2 w)‖ ≤ σ / 2 := by
    have h6 : (0 : ℝ) ≤ ∫ y, ‖(extendedSection.symm ⇑w).2.2 y‖ ^ 2 ∂frameVolume e.toFun :=
      integral_nonneg fun y => sq_nonneg _
    obtain h4 | h4 := h4
    · exact (mul_le_mul (hk _ (div_nonneg h6 (sq_nonneg (δ n)))) h4.le (norm_nonneg _)
        (abs_nonneg M)).trans (mul_div_le_half hσ.le (abs_nonneg M))
    · have h7 : κ = 0 := h.eq_zero _ ((one_le_div (pow_pos (h.pos n) 2)).2 ?_)
      · rw [h7, abs_zero, zero_mul]
        exact (half_pos hσ).le
      · rw [hS w w₀ rfl, inclusion_pow_embed_self, Completion.norm_coe] at h4
        have h8 : ‖w₀‖ ^ 2 = ∫ y, ‖(extendedSection.symm ⇑w).2.2 y‖ ^ 2 ∂frameVolume e.toFun := by
          rw [norm_sq_extendedSection (x := (0, 0, (extendedSection.symm ⇑w).2.2)) rfl]
          simp
        rw [← h8]
        exact pow_le_pow_left₀ (h.pos n).le (h2.le.trans h4.le) 2
  rw [hz', map_add, map_sub, map_smul, ← hPv (ε n) w (a (ε n)) rfl, ← hPv 0 w (a 0) rfl,
    ← hS w w₀ rfl]
  refine (norm_add_le _ _).trans ((add_le_add h3.le ?_).trans_eq (add_halves σ))
  rwa [norm_smul, Real.norm_eq_abs]

end MonopoleFloer
