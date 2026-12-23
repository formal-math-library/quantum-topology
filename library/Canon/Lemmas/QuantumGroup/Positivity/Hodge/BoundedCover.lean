/-
Weights of parametrisations from a cover by bounded parameters.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Parametrised

/-!
# Parametrisations covered by bounded parameters

If the pairs of parameters of one point in two parametrisations form a closed set and every point
has parameters of norm at most `1` somewhere, a cut-off of the sum of the squared norms of the
parameters is a smooth weight: it vanishes near every point without parameters, since such pairs
with bounded parameters project to a closed set.

* `HodgeRiemann.Parametrisation.ofBounded`: the parametrisation with these weights.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HodgeRiemann.Parametrisation

variable {ι : Type} {d : ℕ} {P : Type*} (param : ι → (Fin d → ℂ) → P)

open Classical in
/-- The cut-off of the parameters of a point, zero if it has none. -/
def boundedWeight (σ : ι) (p : P) : ℝ :=
  if p ∈ range (param σ) then
    Real.smoothTransition ((d + 2 : ℝ) - ∑ k, Complex.normSq (Function.invFun (param σ) p k))
  else 0

/-- The points with parameters in a closed ball of radius `√(d + 2)` in one parametrisation, in
another one. -/
def boundedSet (σ τ : ι) : Set (Fin d → ℂ) :=
  {u | ∃ w, ∑ k, Complex.normSq (w k) ≤ (d + 2 : ℝ) ∧ param τ u = param σ w}

theorem isCompact_normSq_le :
    IsCompact {w : Fin d → ℂ | ∑ k, Complex.normSq (w k) ≤ (d + 2 : ℝ)} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := 0) (r := (d + 2 : ℝ))).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  have h1 : Complex.normSq (w k) ≤ (d + 2 : ℝ) := le_trans
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (w j)) (Finset.mem_univ k)) hw
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (w k)]

theorem isClosed_boundedSet {σ τ : ι}
    (hclosed : IsClosed {uw : (Fin d → ℂ) × (Fin d → ℂ) | param τ uw.1 = param σ uw.2}) :
    IsClosed (boundedSet param σ τ) := by
  have : CompactSpace {w : Fin d → ℂ // ∑ k, Complex.normSq (w k) ≤ (d + 2 : ℝ)} :=
    isCompact_iff_compactSpace.1 isCompact_normSq_le
  have h : boundedSet param σ τ = Prod.fst ''
      ((fun uw : (Fin d → ℂ) × {w : Fin d → ℂ // ∑ k, Complex.normSq (w k) ≤ (d + 2 : ℝ)} =>
        (uw.1, (uw.2 : Fin d → ℂ))) ⁻¹'
          {uw : (Fin d → ℂ) × (Fin d → ℂ) | param τ uw.1 = param σ uw.2}) := by
    ext u
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨(u, ⟨w, hw⟩), h, rfl⟩
    · rintro ⟨⟨u', w⟩, h, rfl⟩
      exact ⟨w, w.2, h⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ (hclosed.preimage (by fun_prop))

variable [Fintype ι]

/-- The parametrisation with the cut-off weights. -/
def ofBounded (injective : ∀ σ, Function.Injective (param σ))
    (isOpen_preimage : ∀ σ τ, IsOpen (param σ ⁻¹' range (param τ)))
    (holomorphic : ∀ σ τ, ∃ g : (Fin d → ℂ) → (Fin d → ℂ),
      ContDiffOn ℂ ∞ g (param σ ⁻¹' range (param τ)) ∧
        ∀ z ∈ param σ ⁻¹' range (param τ), param τ (g z) = param σ z)
    (closed : ∀ σ τ, IsClosed {uw : (Fin d → ℂ) × (Fin d → ℂ) | param τ uw.1 = param σ uw.2})
    (cover : ∀ τ u, ∃ σ w, (∀ k, ‖w k‖ ≤ 1) ∧ param σ w = param τ u) :
    Parametrisation ι d P where
  param := param
  weight := boundedWeight param
  injective := injective
  isOpen_preimage := isOpen_preimage
  holomorphic := holomorphic
  weight_nonneg σ p := by
    unfold boundedWeight
    split_ifs
    exacts [Real.smoothTransition.nonneg _, le_rfl]
  weight_smooth σ τ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ param τ ⁻¹' range (param σ)
    · obtain ⟨g, hg, hgz⟩ := holomorphic τ σ
      have heq : (fun z => boundedWeight param σ (param τ z)) =ᶠ[nhds u] fun z =>
          Real.smoothTransition ((d + 2 : ℝ) - ∑ k, Complex.normSq (g z k)) := by
        filter_upwards [(isOpen_preimage τ σ).mem_nhds hu] with z hz
        rw [boundedWeight, if_pos (show param τ z ∈ range (param σ) from hz), ← hgz z hz,
          Function.leftInverse_invFun (injective σ) (g z)]
      refine ContDiffAt.congr_of_eventuallyEq ?_ heq
      have hg' : ContDiffAt ℝ ∞ g u :=
        (hg.contDiffAt ((isOpen_preimage τ σ).mem_nhds hu)).restrict_scalars ℝ
      refine Real.smoothTransition.contDiff.contDiffAt.comp u
        (contDiffAt_const.sub (ContDiffAt.sum fun k _ => ?_))
      have hk : ContDiffAt ℝ ∞ (fun z => g z k) u := (contDiffAt_pi.1 hg') k
      simp only [Complex.normSq_apply]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp u hk).mul
        (Complex.reCLM.contDiff.contDiffAt.comp u hk)).add
        ((Complex.imCLM.contDiff.contDiffAt.comp u hk).mul
          (Complex.imCLM.contDiff.contDiffAt.comp u hk))
    · have hnot : u ∉ boundedSet param σ τ := fun ⟨w, _, hw⟩ => hu ⟨w, hw.symm⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_boundedSet param (closed σ τ)).isOpen_compl.mem_nhds hnot]
        with z hz
      unfold boundedWeight
      split_ifs with hr
      · refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (le_of_lt (not_le.1 fun h => ?_)))
        exact hz ⟨_, h, (Function.invFun_eq hr).symm⟩
      · rfl
  exists_weight_pos τ u := by
    obtain ⟨σ, w, hw, hwu⟩ := cover τ u
    refine ⟨σ, ?_⟩
    rw [← hwu, boundedWeight, if_pos (mem_range_self w),
      Function.leftInverse_invFun (injective σ) w]
    refine Real.smoothTransition.pos_of_pos (sub_pos.2 ?_)
    calc ∑ k, Complex.normSq (w k) ≤ ∑ _k : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          rw [Complex.normSq_eq_norm_sq]
          exact pow_le_one₀ (norm_nonneg _) (hw k)
      _ < (d + 2 : ℝ) := by simp
  weight_compact σ := by
    refine HasCompactSupport.intro isCompact_normSq_le fun w hw => ?_
    rw [boundedWeight, if_pos (mem_range_self w), Function.leftInverse_invFun (injective σ) w]
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (le_of_lt (not_le.1 hw)))
  tsupport_weight σ τ := by
    refine (closure_minimal (fun z hz => ?_) (isClosed_boundedSet param (closed σ τ))).trans
      fun z ⟨w, _, hw⟩ => ⟨w, hw.symm⟩
    simp only [Function.mem_support, boundedWeight, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨hr, hne⟩ := hz
    refine ⟨_, le_of_lt (sub_pos.1 (not_le.1 fun h => hne ?_)), (Function.invFun_eq hr).symm⟩
    exact Real.smoothTransition.zero_of_nonpos h

end HodgeRiemann.Parametrisation
