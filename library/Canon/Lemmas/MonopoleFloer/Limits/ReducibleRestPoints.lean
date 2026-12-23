/-
Reducible rest points are isolated.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.FlowExists
import Canon.Lemmas.MonopoleFloer.Limits.RestPointLines
import Canon.Lemmas.MonopoleFloer.Limits.Windows

/-!
# Reducible rest points

If the critical points on the blow-up are nondegenerate, then the rest points without a spinor are
isolated.  So the bounded ones are finitely many, and the bounded rest points with a spinor form a
compact set.

## Main results

* `MonopoleFloer.exists_eq_of_norm_embed_sub_le`: reducible rest points are isolated.
* `MonopoleFloer.finite_reducible_restPoints`: the bounded ones are finitely many.
* `MonopoleFloer.isCompact_irreducible_restPoints`: the bounded irreducible ones are compact.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
variable [ConnectedSpace Y] {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (A : ℝ)
include hu hu0 hq

variable (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
include hc

/-- **Reducible rest points are isolated.** -/
theorem exists_eq_of_norm_embed_sub_le {x : FrameFields e.isFrame SpinorPair}
    (hx : pairField e.isFrame u q (extendedSection.symm ⇑x) = 0)
    (hx0 : (extendedSection.symm ⇑x).2.2 = 0) : ∃ ρ > 0, ∀ y : FrameFields e.isFrame SpinorPair,
      pairField e.isFrame u q (extendedSection.symm ⇑y) = 0 →
        ‖hT.embed 2 y - hT.embed 2 x‖ ≤ ρ → y = x := by
  have h1 := (pairField_eq_zero_iff hu hu0 hq (isSmoothExtended_symm x.contMDiff)).1 hx
  have h2 : extendedSection.symm ⇑x = (0, (extendedSection.symm ⇑x).2.1, 0) :=
    Prod.ext h1.1 (Prod.ext rfl hx0)
  obtain ⟨C, μ, hμ, ρ, hρ, H⟩ := exists_norm_le_exp_near hu hu0 (hT := hT) hq ℝ 0 hc (h2 ▸ hx)
    (x := x) ((LinearEquiv.eq_symm_apply _).1 h2.symm).symm
  refine ⟨ρ, hρ, fun y hy hyx => hT.embed_injective 2 (sub_eq_zero.1 (norm_le_zero_iff.1
    (le_of_forall_pos_le_add fun σ hσ => ?_)))⟩
  obtain ⟨Q, hQ⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨r, hr, hn⟩ := H {hT.embed 2 y} isCompact_singleton Q _ _ _ _ hQ σ hσ
  obtain ⟨n, hn⟩ := hn.exists
  have h3 : Tendsto (fun T => Real.exp (-μ * T)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
  have h4 := ((h3.add h3).const_mul C).add_const σ
  rw [add_zero, mul_zero] at h4
  refine ge_of_tendsto h4 ((eventually_ge_atTop 0).mono fun T hT => ?_)
  simpa using hn (fun _ => y) (-T) T (isFiniteLine_const hu hu0 hq hy _)
    (fun τ _ => ⟨hyx, _, rfl, by simpa using hr.le⟩) 0 ⟨neg_nonpos.2 hT, hT⟩

/-- **Bounded reducible rest points** are finitely many. -/
theorem finite_reducible_restPoints : {x : FrameFields e.isFrame SpinorPair |
    pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧ (extendedSection.symm ⇑x).2.2 = 0 ∧
      ‖x‖ ≤ A}.Finite := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨Q, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hJ⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  set S := {x : FrameFields e.isFrame SpinorPair |
    pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧ (extendedSection.symm ⇑x).2.2 = 0 ∧
      ‖x‖ ≤ A}
  have hS : hT.embed 2 '' S = {y | ∃ x : FrameFields e.isFrame SpinorPair,
      pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧ ‖x‖ ≤ A ∧ hT.embed 2 x = y} ∩
        J ⁻¹' {0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨x, h1, h3, rfl⟩, (hJ.apply_embed_eq_zero_iff hu0 2 x).2 h2⟩
    · rintro ⟨⟨x, h1, h3, rfl⟩, h2⟩
      exact ⟨x, ⟨h1, (hJ.apply_embed_eq_zero_iff hu0 2 x).1 h2, h3⟩, rfl⟩
  have hSc := (isCompact_restPoints hu hu0 hq A (hT := hT)).inter_right
    (isClosed_singleton.preimage J.continuous : IsClosed (J ⁻¹' {0}))
  rw [← hS] at hSc
  have h1 : ∀ y ∈ hT.embed 2 '' S, {z | z ∈ hT.embed 2 '' S → z = y} ∈ 𝓝 y := by
    rintro _ ⟨x, ⟨hx, hx0, -⟩, rfl⟩
    obtain ⟨ρ, hρ, H⟩ := exists_eq_of_norm_embed_sub_le hu hu0 hq hc hx hx0 (hT := hT)
    filter_upwards [Metric.closedBall_mem_nhds (hT.embed 2 x) hρ]
    rintro _ h2 ⟨z, ⟨hz, -⟩, rfl⟩
    rw [H z hz (mem_closedBall_iff_norm.1 h2)]
  obtain ⟨t, ht, hSt⟩ := hSc.elim_nhds_subcover _ h1
  refine Finite.of_finite_image (f := hT.embed 2) (t.finite_toSet.subset fun z hz => ?_)
    (hT.embed_injective 2).injOn
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hSt hz)
  rwa [hzy hz]

/-- **Bounded irreducible rest points** form a compact set. -/
theorem isCompact_irreducible_restPoints : IsCompact {y | ∃ x : FrameFields e.isFrame SpinorPair,
    pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧ (extendedSection.symm ⇑x).2.2 ≠ 0 ∧
      ‖x‖ ≤ A ∧ hT.embed 2 x = y} := by
  choose! ρ hρ H using fun (x : FrameFields e.isFrame SpinorPair)
    (hx : pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧
      (extendedSection.symm ⇑x).2.2 = 0) =>
        exists_eq_of_norm_embed_sub_le hu hu0 hq hc hx.1 hx.2 (hT := hT)
  have h1 : IsClosed (⋂ x ∈ {x : FrameFields e.isFrame SpinorPair |
      pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧ (extendedSection.symm ⇑x).2.2 = 0},
        {y | ρ x ≤ ‖y - hT.embed 2 x‖}) := isClosed_biInter fun x _ =>
    isClosed_le continuous_const (by fun_prop)
  convert (isCompact_restPoints hu hu0 hq A (hT := hT)).inter_right h1 using 1
  ext y
  constructor
  · rintro ⟨x, hx, hx0, hxA, rfl⟩
    refine ⟨⟨x, hx, hxA, rfl⟩, mem_iInter₂.2 fun z hz => ?_⟩
    by_contra h2
    rw [← H z hz x hx (not_le.1 h2).le] at hz
    exact hx0 hz.2
  · rintro ⟨⟨x, hx, hxA, rfl⟩, h2⟩
    refine ⟨x, hx, fun hx0 => (hρ x ⟨hx, hx0⟩).not_ge ?_, hxA, rfl⟩
    simpa using mem_iInter₂.1 h2 x ⟨hx, hx0⟩

end MonopoleFloer
