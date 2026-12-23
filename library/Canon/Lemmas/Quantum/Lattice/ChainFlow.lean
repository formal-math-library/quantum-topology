/-
The time-one flow of a symmetric path of interactions on the chain, and its factorisation at a cut.
-/
import Canon.Lemmas.Quantum.Lattice.ChainInteraction
import Canon.Lemmas.Quantum.Lattice.FlowConvergence
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Lemmas.Quantum.Lattice.VolumeFlow

/-!
# The time-one flow of a symmetric chain path

A symmetric path of interactions on the chain has exactly one time-one flow.  The terms across
the cut between `-1` and `0` are norm-summable, so this flow is conjugation by one symmetric
unitary after an automorphism that maps the algebra of the right half chain onto itself and
commutes there with the symmetry.

* `Quantum.Lattice.IsQuasiLocalAlgebra.existsUnique_isTimeOneFlow`: existence and uniqueness.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_factorisation`: the factorisation.
-/

open Set Filter Finset LatticeDynamics
open scoped Topology CStarAlgebra

namespace Quantum.Lattice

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

namespace IsQuasiLocalAlgebra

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
  obtain ⟨α, hα, -⟩ := exists_volumeFlow hι.isLocalNet_localRange hι.dense_localRange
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
    have h := hι.eqOn_map_solution hΨ _ _ (hU _) (hV0 p) (hV p) h11
    simp only [Function.comp_apply, ← h]
  · obtain ⟨V, hV0, hV, hlim, -⟩ := hα'
    refine StarAlgEquiv.ext fun a => tendsto_nhds_unique (hlim a) ?_
    refine ((hα 0 h01 1 h11 a).comp tendsto_Icc_neg_atTop).congr fun p => ?_
    have h := hι.eqOn_map_solution hΨ _ _ (hU _) (hV0 p) (hV p) h11
    simp only [Function.comp_apply, ← h]

/-- **A symmetric chain path has exactly one time-one flow.** -/
theorem existsUnique_isTimeOneFlow : ∃! α, hι.IsTimeOneFlow Φ α := by
  obtain ⟨b, U, α, -, -, -, -, hα, huniq⟩ := hι.exists_flow_data hΦ
  exact ⟨α, hα, huniq⟩

/-- The symmetry fixes the interval terms. -/
theorem map_intervalTerm (g : G) (Y : Finset ℤ) (t : ℝ) :
    β g (intervalTerm ι Φ Y t) = intervalTerm ι Φ Y t := by
  rw [intervalTerm, map_sum]
  exact sum_congr rfl fun Z _ => hΦ.invariant g _ (clamp_mem t) Z

/-- **Factorisation of the flow at the cut.** The flow is conjugation by a symmetric unitary after
an automorphism whose restriction to the right half chain is an automorphism commuting with the
symmetry. -/
theorem exists_factorisation {α : A ≃⋆ₐ[ℂ] A} (hα : hι.IsTimeOneFlow Φ α) :
    ∃ W ∈ unitary A, (∀ g, β g W = W) ∧
      ∃ αR : hι.regionAlgebra (Set.Ici 0) ≃⋆ₐ[ℂ] hι.regionAlgebra (Set.Ici 0),
        (∀ g (a b : hι.regionAlgebra (Set.Ici 0)), (b : A) = β g a →
          (αR b : A) = β g (αR a : A)) ∧
        ∀ a : hι.regionAlgebra (Set.Ici 0), α (a : A) = star W * (αR a : A) * W := by
  classical
  obtain ⟨b, U, α₀, hΨ, hsum, hU, hlim, -, huniq⟩ := hι.exists_flow_data hΦ
  obtain rfl := huniq α hα
  set Ψ := intervalTerm ι Φ with hΨdef
  set q : Finset ℤ → Prop := fun Y => (∀ x ∈ Y, x < 0) ∨ ∀ x ∈ Y, 0 ≤ x
  set R : Set ℤ := Set.Ici 0
  have hΨ' := hΨ.restrict q
  have hΨR := hΨ'.restrict fun Y : Finset ℤ => (Y : Set ℤ) ⊆ R
  choose U' hU' using fun Λ => hΨ'.exists_isVolumePropagator Λ
  choose UR hUR using fun Λ => hΨR.exists_isVolumePropagator Λ
  obtain ⟨W, hWu, hW⟩ := exists_interactionPicture hι.isLocalNet_localRange
    isSummableWeight_chainWeight hΨ q hsum hU hU'
  obtain ⟨α', hα', hinv⟩ := exists_volumeFlow hι.isLocalNet_localRange hι.dense_localRange
    isSummableWeight_chainWeight hΨ' hU'
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hblock : ∀ (Y : Finset ℤ) t, ¬(Y : Set ℤ) ⊆ R → ¬Disjoint (Y : Set ℤ) R →
      (if q Y then Ψ Y t else 0) = 0 := fun Y t hY hd =>
    if_neg fun hq => hq.elim (fun h => hd (Set.disjoint_left.2 fun y hy => not_le.2 (h y hy)))
      fun h => hY h
  have hregion : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ a ∈ hι.regionAlgebra R, α' s t a ∈ hι.regionAlgebra R := fun s hs t ht a ha => by
    refine (hι.isClosed_regionAlgebra R).mem_of_tendsto (hα' s hs t ht a)
      (Eventually.of_forall fun Λ => ?_)
    have hm := hι.propagator_mem_regionAlgebra hΨR (Γ := R) (fun Y _ h => if_neg h) (hUR Λ) hs ht
    rw [hι.conj_propagator_eq_of_block hΨ' hblock (hU' Λ) (hUR Λ) hs ht ha]
    exact mul_mem (mul_mem (star_mem hm) ha) hm
  have hfix' : ∀ g Y t, β g (if q Y then Ψ Y t else 0) = if q Y then Ψ Y t else 0 :=
      fun g Y t => by
    split_ifs
    · exact hι.map_intervalTerm hΦ g Y t
    · exact map_zero _
  have hfix : ∀ g Λ, β g (U Λ 0 1) = U Λ 0 1 ∧ β g (U' Λ 0 1) = U' Λ 0 1 := fun g Λ =>
    ⟨hΨ.map_propagator (hU Λ) (β g : A →⋆ₐ[ℂ] A) (hι.map_intervalTerm hΦ g) h11,
      hΨ'.map_propagator (hU' Λ) (β g : A →⋆ₐ[ℂ] A) (hfix' g) h11⟩
  have hcont : ∀ g, Continuous (β g) := fun g => (StarAlgEquiv.isometry (β g)).continuous
  have hβW : ∀ g, β g W = W := fun g => by
    refine tendsto_nhds_unique (((hcont g).tendsto W).comp hW) (hW.congr fun Λ => ?_)
    simp [hfix g Λ, map_star]
  have hβα : ∀ g a, α' 0 1 (β g a) = β g (α' 0 1 a) := fun g a =>
    hΨ'.flow_map hU' (hα' 0 h01 1 h11) (β g) (hfix' g) a
  have hfac : ∀ a, α a = star W * α' 0 1 a * W := fun a => by
    refine tendsto_nhds_unique (hlim a) ((((hW.star.mul (hα' 0 h01 1 h11 a)).mul hW)).congr
      fun Λ => ?_)
    have huu : U' Λ 0 1 * star (U' Λ 0 1) = 1 :=
      Unitary.mul_star_self_of_mem ((hU' Λ).mem_unitary 0 1)
    calc star (star (U' Λ 0 1) * U Λ 0 1) * (star (U' Λ 0 1) * a * U' Λ 0 1) *
          (star (U' Λ 0 1) * U Λ 0 1)
        = star (U Λ 0 1) * (U' Λ 0 1 * star (U' Λ 0 1)) * a *
            (U' Λ 0 1 * star (U' Λ 0 1)) * U Λ 0 1 := by
          simp only [star_mul, star_star, mul_assoc]
      _ = _ := by rw [huu, mul_one, mul_one]
  refine ⟨W, hWu, hβW,
    { toFun := fun a => ⟨α' 0 1 a, hregion 0 h01 1 h11 a a.2⟩
      invFun := fun a => ⟨α' 1 0 a, hregion 1 h11 0 h01 a a.2⟩
      left_inv := fun a => Subtype.ext ((α' 0 1).injective (hinv _))
      right_inv := fun a => Subtype.ext (hinv _)
      map_mul' := fun a c => Subtype.ext (map_mul (α' 0 1) (a : A) c)
      map_add' := fun a c => Subtype.ext (map_add (α' 0 1) (a : A) c)
      map_star' := fun a => Subtype.ext (map_star (α' 0 1) (a : A))
      map_smul' := fun z a => Subtype.ext (map_smul (α' 0 1) z (a : A)) },
    fun g a c h => ?_, fun a => hfac a⟩
  show α' 0 1 (c : A) = β g (α' 0 1 a)
  rw [h, hβα]

end IsQuasiLocalAlgebra

end Quantum.Lattice
