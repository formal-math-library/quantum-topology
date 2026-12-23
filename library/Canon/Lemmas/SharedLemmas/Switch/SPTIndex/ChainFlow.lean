/-
The time-one flow of a symmetric path of interactions on the chain, and its factorisation at a cut.
-/
import Canon.Lemmas.SharedLemmas.Switch.SPTIndex.RegionFlow
import Canon.Lemmas.Quantum.Lattice.ChainInteraction

/-!
# The time-one flow of a symmetric chain path

A symmetric path of interactions on the chain has exactly one time-one flow.  The terms across
the cut between `-1` and `0` are norm-summable, so on the right half chain this flow is an
automorphism of the half chain that commutes with the symmetry, followed by the conjugation by one
symmetric unitary.

* `SharedLemmas.existsUnique_isTimeOneFlow`: existence and uniqueness.
* `SharedLemmas.exists_isAutOn_factorisation`: the factorisation.
-/

open Set Filter Finset LatticeDynamics Quantum.Lattice
open scoped Topology CStarAlgebra

namespace SharedLemmas

/-- The intervals `[-p₁, p₂]` exhaust the chain. -/
theorem tendsto_Icc_neg_atTop :
    Tendsto (fun p : ℕ × ℕ => Finset.Icc (-(p.1 : ℤ)) p.2) atTop atTop := by
  refine tendsto_atTop.2 fun Λ => ?_
  refine eventually_atTop.2 ⟨(Λ.sup Int.natAbs, Λ.sup Int.natAbs), fun p hp x hx => ?_⟩
  have hx' : x.natAbs ≤ Λ.sup Int.natAbs := Finset.le_sup hx
  have h1 : Λ.sup Int.natAbs ≤ p.1 := hp.1
  have h2 : Λ.sup Int.natAbs ≤ p.2 := hp.2
  rw [Finset.mem_Icc]
  omega

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
include hι

/-- A solution of the equation in a volume gives the propagator of the interval terms. -/
theorem eqOn_map_solution {Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => n) X} {F : ℤ → ℤ → ℝ}
    {b : Finset ℤ → ℝ} (hΨ : IsDominatedPath (localRange ι) F b (intervalTerm ι Φ)) (l r : ℤ)
    {U : ℝ → ℝ → A} (hU : IsVolumePropagator (intervalTerm ι Φ) (Finset.Icc l r) U)
    {V : ℝ → VolumeOp (fun _ => n) (Finset.Icc l r)} (hV0 : V 0 = 1)
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V
      (Complex.I • (volumeHamiltonian (Φ s) _ * V s)) (Set.Icc 0 1) s) :
    Set.EqOn (fun t => ι _ (V t)) (U 0) (Set.Icc 0 1) := by
  refine hΨ.eqOn_propagator hU (fun t ht => ?_) (by rw [hV0, map_one])
  refine (({ (ι (Finset.Icc l r)).toAlgHom.toLinearMap.restrictScalars ℝ with
    cont := map_continuous (ι _) } : VolumeOp (fun _ => n) (Finset.Icc l r) →L[ℝ] A).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hV t ht)).congr_deriv ?_
  show ι _ (Complex.I • (volumeHamiltonian (Φ t) _ * V t)) = _
  rw [map_smul, map_mul, generatorField, sum_intervalTerm hι, clamp_of_mem ht]
  simp

variable {G : Type*} {β : G → A ≃⋆ₐ[ℂ] A} {Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => n) X}
  (hΦ : IsSymmetricChainPath hι β Φ)
include hΦ

/-- The data of the flow: propagators of the interval terms and the limit automorphism, which is
the only time-one flow. -/
theorem exists_flow_data : ∃ (b : Finset ℤ → ℝ) (U : Finset ℤ → ℝ → ℝ → A) (α : A ≃⋆ₐ[ℂ] A),
    IsDominatedPath (localRange ι) chainWeight b (intervalTerm ι Φ) ∧
    (Summable fun Y : Finset ℤ => if (∀ x ∈ Y, x < 0) ∨ (∀ x ∈ Y, 0 ≤ x) then 0 else b Y) ∧
    (∀ Λ, IsVolumePropagator (intervalTerm ι Φ) Λ (U Λ)) ∧
    (∀ a, Tendsto (fun Λ => star (U Λ 0 1) * a * U Λ 0 1) atTop (𝓝 (α a))) ∧
    hι.IsTimeOneFlow Φ α ∧ ∀ α', hι.IsTimeOneFlow Φ α' → α' = α := by
  obtain ⟨b, hΨ, hsum⟩ := exists_isDominatedPath hι hΦ
  choose U hU using fun Λ => hΨ.exists_isVolumePropagator Λ
  obtain ⟨α, hα, -⟩ := exists_volumeFlow hι.isLocalNet_localRange (dense_localRange hι)
    isSummableWeight_chainWeight hΨ hU
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  refine ⟨b, U, α 0 1, hΨ, hsum, hU, fun a => hα 0 h01 1 h11 a, ?_, fun α' hα' => ?_⟩
  · have hexists : ∀ p : ℕ × ℕ, ∃ V : ℝ → VolumeOp (fun _ => n) (Finset.Icc (-(p.1 : ℤ)) p.2),
        V 0 = 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V
          (Complex.I • (volumeHamiltonian (Φ s) _ * V s)) (Set.Icc 0 1) s := fun p => by
      set L := Finset.Icc (-(p.1 : ℤ)) p.2
      set D : ℝ → VolumeOp (fun _ => n) L := fun r => -volumeHamiltonian (Φ (clamp r)) L
      have hterm : ∀ X : ↥L.powerset, Continuous fun r =>
          includeOp (Finset.mem_powerset.1 X.2) (Φ (clamp r) X) := fun X => by
        simp only [← includeHom_apply]
        exact (map_continuous (includeHom _)).comp
          ((hΦ.continuousOn _).comp_continuous continuous_clamp clamp_mem)
      have hc : Continuous D := (continuous_finsetSum _ fun X _ => hterm X).neg
      have hDι : ∀ r, ι L (D r) = -∑ Y ∈ L.powerset, intervalTerm ι Φ Y r := fun r => by
        simp only [D, L, map_neg, sum_intervalTerm hι]
      have hsa : ∀ r, IsSelfAdjoint (D r) := fun r => hι.injective L (by
        rw [map_star, hDι]
        exact (hΨ.isSelfAdjoint_generator L r).star_eq)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hc.continuousOn (s := Set.Icc (0 : ℝ) 1))
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Set.left_mem_Icc.2 zero_le_one))
      have hbd : ∀ r, ‖D r‖ ≤ ((⟨C, hC0⟩ : NNReal) : ℝ) := fun r => by
        have h := hC _ (clamp_mem r)
        simp only [D, clamp_of_mem (clamp_mem r)] at h ⊢
        exact h
      obtain ⟨V, hV1, -, hV, -, -⟩ := exists_propagator hc hsa hbd
      refine ⟨V 0, hV1 0, fun s hs => ((hV 0 s).congr_deriv ?_).hasDerivWithinAt⟩
      refine hι.injective L ?_
      simp only [generatorField, D, clamp_of_mem hs, map_neg, map_smul, map_mul, neg_mul, smul_neg,
        neg_neg]
    choose V hV0 hV using hexists
    refine ⟨V, hV0, hV, fun a => ?_, hΦ.isSelfAdjoint⟩
    refine ((hα 0 h01 1 h11 a).comp tendsto_Icc_neg_atTop).congr fun p => ?_
    have h := eqOn_map_solution hι hΨ _ _ (hU _) (hV0 p) (hV p) h11
    simp only [Function.comp_apply, ← h]
  · obtain ⟨V, hV0, hV, hlim, -⟩ := hα'
    refine StarAlgEquiv.ext fun a => tendsto_nhds_unique (hlim a) ?_
    refine ((hα 0 h01 1 h11 a).comp tendsto_Icc_neg_atTop).congr fun p => ?_
    have h := eqOn_map_solution hι hΨ _ _ (hU _) (hV0 p) (hV p) h11
    simp only [Function.comp_apply, ← h]

/-- **A symmetric chain path has exactly one time-one flow.** -/
theorem existsUnique_isTimeOneFlow : ∃! α, hι.IsTimeOneFlow Φ α := by
  obtain ⟨b, U, α, -, -, -, -, hα, huniq⟩ := exists_flow_data hι hΦ
  exact ⟨α, hα, huniq⟩

/-- The symmetry fixes the interval terms. -/
theorem map_intervalTerm (g : G) (Y : Finset ℤ) (t : ℝ) :
    β g (intervalTerm ι Φ Y t) = intervalTerm ι Φ Y t := by
  rw [intervalTerm, map_sum]
  exact sum_congr rfl fun Z _ => hΦ.invariant g _ (clamp_mem t) Z

/-- **Factorisation of the flow at the cut.** On the right half chain the flow is an automorphism
of the half chain that commutes with the symmetry, followed by the conjugation by a symmetric
unitary. -/
theorem exists_isAutOn_factorisation {α : A ≃⋆ₐ[ℂ] A} (hα : hι.IsTimeOneFlow Φ α) :
    ∃ W ∈ unitary A, (∀ g, β g W = W) ∧ ∃ η : A ≃⋆ₐ[ℂ] A, hι.IsAutOn (Set.Ici 0) η ∧
      (∀ g a, η (β g a) = β g (η a)) ∧
        ∀ a ∈ hι.regionAlgebra (Set.Ici 0), α a = star W * η a * W := by
  classical
  obtain ⟨b, U, α₀, hΨ, hsum, hU, hlim, -, huniq⟩ := exists_flow_data hι hΦ
  obtain rfl := huniq α hα
  set q : Finset ℤ → Prop := fun Y => (∀ x ∈ Y, x < 0) ∨ ∀ x ∈ Y, 0 ≤ x
  have hΨ' := hΨ.restrict q
  choose U' hU' using fun Λ => hΨ'.exists_isVolumePropagator Λ
  obtain ⟨W, hWu, hW⟩ := exists_interactionPicture hι.isLocalNet_localRange
    isSummableWeight_chainWeight hΨ q hsum hU hU'
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hfix' : ∀ g Y t, β g (if q Y then intervalTerm ι Φ Y t else 0) =
      if q Y then intervalTerm ι Φ Y t else 0 := fun g Y t => by
    split_ifs
    · exact map_intervalTerm hι hΦ g Y t
    · exact map_zero _
  -- without the terms across the cut the flow is that conjugated back by `W`
  have hflow : ∀ a, Tendsto (fun Λ => star (U' Λ 0 1) * a * U' Λ 0 1) atTop
      (𝓝 (W * α a * star W)) := fun a => by
    refine ((hW.mul (hlim a)).mul hW.star).congr fun Λ => ?_
    have hu : U Λ 0 1 * star (U Λ 0 1) = 1 :=
      Unitary.mul_star_self_of_mem ((hU Λ).mem_unitary 0 1)
    calc star (U' Λ 0 1) * U Λ 0 1 * (star (U Λ 0 1) * a * U Λ 0 1) *
          star (star (U' Λ 0 1) * U Λ 0 1)
        = star (U' Λ 0 1) * (U Λ 0 1 * star (U Λ 0 1)) * a *
            (U Λ 0 1 * star (U Λ 0 1)) * U' Λ 0 1 := by
          simp only [star_mul, star_star, mul_assoc]
      _ = _ := by rw [hu, mul_one, mul_one]
  obtain ⟨η, hη, hηa, hηβ⟩ := exists_isAutOn_flow hι hΨ' (Γ := Set.Ici 0)
    isSummableWeight_chainWeight (fun Y t hY hd => if_neg fun hq => hq.elim
      (fun h => hd (Set.disjoint_left.2 fun y hy => not_le.2 (h y hy))) fun h => hY h) hU' hflow
  refine ⟨W, hWu, fun g => ?_, η, hη, fun g => hηβ (β g) (hfix' g), fun a ha => ?_⟩
  · have hcont : Continuous (β g) := (StarAlgEquiv.isometry (β g)).continuous
    refine tendsto_nhds_unique ((hcont.tendsto W).comp hW) (hW.congr fun Λ => ?_)
    have h : β g (U Λ 0 1) = U Λ 0 1 :=
      hΨ.map_propagator (hU Λ) (β g : A →⋆ₐ[ℂ] A) (map_intervalTerm hι hΦ g) h11
    have h' : β g (U' Λ 0 1) = U' Λ 0 1 :=
      hΨ'.map_propagator (hU' Λ) (β g : A →⋆ₐ[ℂ] A) (hfix' g) h11
    simp [h, h', map_star]
  · have hWW : star W * W = 1 := Unitary.star_mul_self_of_mem hWu
    rw [← hηa a ha, mul_assoc, mul_assoc, hWW, mul_one, ← mul_assoc, hWW, one_mul]

end SharedLemmas
