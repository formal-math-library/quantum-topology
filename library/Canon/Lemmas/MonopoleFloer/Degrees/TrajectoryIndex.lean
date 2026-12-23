/-
The index of the linearised equation along a trajectory of monopoles.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.IndexBasis
import Canon.Lemmas.MonopoleFloer.Degrees.PointTerm
import Canon.Lemmas.MonopoleFloer.Signs.Surjectivity

/-!
# The index along a trajectory

Let a trajectory run between non-degenerate critical points of the blow-up.  The relative index of
the terms of the two points counts the solutions of the linearised equation with gauge fixing along
the trajectory, minus the number of right hand sides which are missing.

## Main result

* `MonopoleFloer.exists_basis_relativeIndex_eq`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot Module UniformSpace Asymptotics
open FarTopology.InstantonClosed (FrameFields)
open FurtherProofs.InstantonKnot (IsOrderZero SolvesPath norm_le_of_forall_norm_le)
open SeibergWitten (direction contMDiff_direction)
open SemilinearFlow
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

omit [ConnectedSpace Y] in
include hu hu0 in
/-- Slow paths of sections grow less than every exponential. -/
private theorem isBigO_of_mem_range {p : ℝ → FrameFields he SpinorPair}
    (hp : p ∈ LinearMap.range (slowSections he 0)) :
    Continuous (fun t => (p t : Completion (FrameFields he SpinorPair))) ∧ ∀ s > 0,
      ((fun t => (p t : Completion (FrameFields he SpinorPair))) =O[atBot]
        fun t => Real.exp (-s * t)) ∧
      (fun t => (p t : Completion (FrameFields he SpinorPair))) =O[atTop]
        fun t => Real.exp (s * t) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 (contMDiff_direction e.isFrame u hu hu0)
  obtain ⟨h1, ⟨r, hr, C, hC⟩, h3⟩ := (mem_range_slowSections_iff e.isFrame 0).1 hp
  have hle {t a b C : ℝ} (hab : a ≤ b) (h : ∀ y, ‖p t y‖ ≤ C * Real.exp a) :
      ‖(p t : Completion (FrameFields e.isFrame SpinorPair))‖ ≤
        √((frameVolume e.toFun).real univ) * |C| * ‖Real.exp b‖ := by
    rw [Completion.norm_coe, mul_assoc, Real.norm_eq_abs, Real.abs_exp]
    exact norm_le_of_forall_norm_le (by positivity) fun y => (h y).trans
      (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 hab) (Real.exp_pos a).le (abs_nonneg C))
  refine ⟨by simpa only [hT.embed_zero] using
    (isJetScale_freeOperator hu hu0 _ hT).continuous_embed h1 0, fun s hs => ⟨?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := h3 s hs
    exact .of_bound _ ((eventually_le_atBot 0).mono fun t ht => hle le_rfl (hC t ht))
  · exact .of_bound _ ((eventually_ge_atTop 0).mono fun t ht => hle (by nlinarith) (hC t ht))

omit [T2Space Y] [ConnectedSpace Y] in
/-- The operators of points tend to the terms of limits. -/
private theorem eq_of_haveOperators {δ : EReal → BlownUp Y}
    {K : EReal → End ℝ (FrameFields he SpinorPair)} (h : HaveOperators q δ hn 0 K) {x : EReal}
    {A A' : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hA : IsPointTerm hn q (δ x) A)
    (hA' : ∀ v : FrameFields he SpinorPair, A' v =
      (K x v : Completion (FrameFields he SpinorPair))) : A' = A := by
  obtain ⟨Q, -, hQ, -, hv⟩ := hA
  refine eq_of_forall_coe fun v => ?_
  have h1 := h x v
  simp only [deformedHessian, zero_div, sub_zero, one_smul, zero_smul, add_zero] at h1
  rw [hA', hQ, sub_left_injective (DFunLike.coe_injective (h1.symm.trans (hv v)))]

variable (hq : IsTame he u q) {c c' : BlownUp Y}
  {B B' : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') (hB : IsPointTerm hn q c B)
  (hB' : IsPointTerm hn q c' B')

include hu hu0 hq hγ h₀ h₁ hB hB'

/-- The terms along a trajectory. -/
private theorem exists_isOrderZero_of_isTrajectory (hT : SolvableOperator (freeOperator hn))
    (hc : IsCriticalPoint he u q c) (hc' : IsCriticalPoint he u q c') :
    ∃ (K : ℝ → End ℝ (FrameFields he SpinorPair)) (b : _), IsOrderZero hT K b ∧
      Tendsto b atBot (𝓝 B) ∧ Tendsto b atTop (𝓝 B') ∧
      ∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q 0 (γ t)
        (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v) := by
  obtain ⟨δ, rfl, rfl, ht, K, hK, h⟩ : ∃ δ : EReal → BlownUp Y, δ ⊥ = c ∧ δ ⊤ = c' ∧
      (∀ t : ℝ, δ t = γ t) ∧ ∃ K ∈ convergingTerms hT, HaveOperators q δ hn 0 K :=
    ⟨_, rfl, rfl, fun _ => rfl,
      exists_mem_convergingTerms_haveOperators hu hu0 hq hT hγ hc hc' h₀ h₁ 0⟩
  obtain ⟨B₀, B₁, hB₀, hB₁, hv₀, hv₁⟩ := exists_tendsto_termExtension (hT := hT) ⟨K, hK⟩
  obtain rfl := eq_of_haveOperators h hB hv₀
  obtain rfl := eq_of_haveOperators h hB' hv₁
  exact ⟨_, _, isOrderZero_termExtension ⟨K, hK⟩, hB₀, hB₁, fun t => ht t ▸ h t⟩

/-- **The index along a trajectory**: if finitely many paths `ψ` complete the values of the operator
along a trajectory, then the relative index of the terms of the two ends is the dimension of the
kernel minus the number of the paths `ψ`. -/
theorem exists_basis_relativeIndex_eq (hc : IsNondegenerate he u q c)
    (hc' : IsNondegenerate he u q c') {m : ℕ} {ψ : Fin m → ExtendedPath Y}
    (hψ : ∀ j, ψ j ∈ weightedPaths Y)
    (hon : ∀ f ∈ weightedPaths Y, (∃ R : ℝ, ∀ t, R ≤ |t| → f t = 0) →
      ∃ w ∈ weightedPaths Y, ∃ p : Fin m → ℝ,
        pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = f)
    (h0 : ∀ w ∈ weightedPaths Y, ∀ p : Fin m → ℝ,
      pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = 0 → p = 0) :
    ∃ (n : ℕ) (w : Fin n → ExtendedPath Y), LinearIndependent ℝ w ∧
      (∀ j, w j ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w j) = 0) ∧
      (∀ v ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) v = 0 →
        v ∈ Submodule.span ℝ (range w)) ∧ relativeIndex (freeOperator hn) B B' = n - m := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨K, b, hK, hb, hb', hP⟩ :=
    exists_isOrderZero_of_isTrajectory hu hu0 hq hγ h₀ h₁ hB hB' hT hc.1 hc'.1
  -- the operator
  let P : slowPaths Y 0 →ₗ[ℝ] ExtendedPath Y :=
    (isLinearMap_pathOperator_trajectory hu hu0 hq hγ hc hc' h₀ h₁).mk' _
  have hPs (v w : slowPaths Y 0) : P v = w ↔ SolvesPath (freeOperator hn) K
      (slowSections e.isFrame 0 w) (slowSections e.isFrame 0 v) := pathOperator_eq_iff hu hu0 hP v w
  -- right hand sides which vanish far out
  choose w hw g hg hg0 hwg using fun j =>
    exists_pathOperator_add_eq hu hu0 hq hγ hc hc' h₀ h₁ (hψ j)
  let w' (j : Fin m) : slowPaths Y 0 := ⟨w j, hw j⟩
  let g' (j : Fin m) : slowPaths Y 0 := ⟨g j, hg j⟩
  have hsum (p : Fin m → ℝ) :
      ∑ j, p j • ψ j = P (∑ j, p j • w' j) + (∑ j, p j • g' j : slowPaths Y 0) := by
    rw [map_sum, Submodule.coe_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Submodule.coe_smul, ← smul_add]
    exact congrArg (p j • ·) (hwg j).symm
  have hsum' (p : Fin m → ℝ) : ∑ j, p j • slowSections e.isFrame 0 (g' j) =
      slowSections e.isFrame 0 (∑ j, p j • g' j) := by
    simp only [map_sum, map_smul]
  have h2 := SemilinearFlow.exists_basis_relativeIndex_eq hcore hK
    (hB.hasGap hu hu0 hq hc) (hB'.hasGap hu hu0 hq hc') hb hb'
    (W := LinearMap.range (slowSections e.isFrame 0))
    (fun r hr => weightedPaths_le_range_slowSections hu hu0 hr)
    (fun p hp => isBigO_of_mem_range hu hu0 hp)
    (ψ := fun j => slowSections e.isFrame 0 (g' j)) (fun j s => ?_) (fun f hf => ?_) ?_
  · obtain ⟨n, v, hv, hvW, hspan, hind⟩ := h2
    choose v' hv' using fun j => (hvW j).1
    obtain rfl : (fun j => slowSections e.isFrame 0 (v' j)) = v := funext hv'
    have h3 := hv.of_comp (slowSections e.isFrame 0)
    refine ⟨n, fun j => (v' j : ExtendedPath Y), h3.map' (slowPaths Y 0).subtype
      (Submodule.ker_subtype _), fun j => ⟨(v' j).2, (hPs (v' j) 0).2 ?_⟩, fun x hx h => ?_, hind⟩
    · rw [map_zero]
      exact (hvW j).2
    · have h4 := hspan _ ⟨⟨x, hx⟩, rfl⟩ (by
        rw [← map_zero (slowSections e.isFrame 0), ← hPs]
        exact h)
      obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h4
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨p, ?_⟩
      have h5 := injective_slowSections e.isFrame 0 (a₁ := ∑ j, p j • v' j) (a₂ := ⟨x, hx⟩) (by
        simpa only [map_sum, map_smul] using hp)
      simpa using congrArg Subtype.val h5
  · obtain ⟨R, hR⟩ := hg0 j
    refine mem_weightedPaths_of_eq_zero ((hJ.isSmoothFamily_iff hcore).1
      (isSmoothFamily_slowSections (g' j))) (R := R) (fun t ht => FrameFields.ext' ?_) _ _
    rw [coe_slowSections]
    exact (congrArg extendedSection (hR t ht)).trans (map_zero _)
  · obtain ⟨f, rfl⟩ := weightedPaths_le_range_slowSections hu hu0 one_pos (hf 1)
    obtain ⟨x, hx, p, hp⟩ := exists_pathOperator_add_sum_eq hu hu0 hq hγ hc hc' h₀ h₁ f.2 hon
    refine ⟨_, ⟨⟨x, hx⟩ + ∑ j, p j • w' j, rfl⟩, p, ?_⟩
    rw [hsum', ← map_sub, ← hPs, map_add, Submodule.coe_sub, ← hp, hsum, ← add_assoc]
    exact (add_sub_cancel_right _ _).symm
  · rintro _ ⟨x, rfl⟩ p hp
    rw [hsum', ← hPs] at hp
    refine h0 (-(x + ∑ j, p j • w' j) : slowPaths Y 0) (Subtype.prop _) p ?_
    rw [hsum, ← hp, add_comm (P _), ← map_add]
    exact (congrArg (· + _) (map_neg P _)).trans (neg_add_cancel _)

end MonopoleFloer
