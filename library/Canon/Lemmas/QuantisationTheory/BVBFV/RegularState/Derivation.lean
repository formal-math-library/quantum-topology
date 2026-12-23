/-
The derivation of regular functionals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Gluing
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Partition
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TreeStokes

/-!
# The derivation of regular functionals

The derivation of the fields by the de Rham differential turns the integral of a smooth form on the
compactified configurations against fields into integrals of the same kind, by Stokes' theorem: one
of the differential of the form, and others over the faces.  On a face several points have come
together; their fields sit at one of them, and the others stay as points without a field.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationSum_functionDerivation`: **the derivation of a regular
  functional is regular.**
-/

open Module Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d D k : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oN : Manifold.Orientation (𝓡 n) N} {ε : N → EuclideanSpace ℝ (Fin D)} {ι : Type} {aPart : Set N}

/-- The derivation of the integral of a form supported in a tree chart. -/
theorem TreeChart.isConfigurationSum_functionDerivation (C : TreeChart (n := n) ε m)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hΘc : HasCompactSupport Θ) (hsupp : tsupport Θ ⊆ C.domain) (hA : IsClopen aPart)
    (p : Fin k → Fin m) (c : Fin k → WordKind ι) :
    IsConfigurationSum (aPart := aPart) oN c
      (functionDerivation (placedValue oN p (blowupPull ε Θ) c)) := by
  obtain ⟨Ξ, hΞ, hst⟩ := C.exists_faceForm h₁ h₂ h₃ oN hΘ hΘc hsupp
  have hsm : ∀ {d : ℕ} {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ}, ContDiff ℝ ∞ Θ →
      IsSmoothOnCompactification (n := n) (blowupPull ε Θ) :=
    isSmoothOnCompactification_blowupPull h₁ h₂ h₃
  have hdΘ := placedValue_congr (aPart := aPart) (oN := oN) p
    (fun y hy => kernelDifferential_blowupPull (n := n) h₁ h₂ hΘ hy) c
  have hsum : functionDerivation (placedValue (aPart := aPart) oN p (blowupPull ε Θ) c) =
      fun q β => -(-1) ^ (m * n) * (placedValue oN p (blowupPull ε (extDeriv Θ)) c q β +
        ∑ S, placedValue oN (fun a => C.tree.collapse S (p a)) (blowupPull ε (Ξ S)) c q β) := by
    funext q β
    by_cases hd : d + 1 + ∑ a, q a = m * n
    · have h := functionDerivation_placedValue_add (oN := oN) hA
        (isLogForm_of_isSmoothOnCompactification (hsm hΘ)) p (β := β) rfl (by omega) ?_
      · rw [hdΘ] at h
        have hS : ∑ S, placedValue oN (fun a => C.tree.collapse S (p a)) (blowupPull ε (Ξ S)) c q
            β = _ := (Finset.mul_sum _ _ _).symm
        rw [eq_sub_of_add_eq h, hst p (fun a => (β a).2.1) rfl, hS]
        simp only [mul_neg, neg_mul]
        ring!
      · refine (configurationIntegral_congr fun x y _ hy _ w => ?_).1.2
          (isConfigurationIntegrable_placed (oN := oN) p
            (isLogForm_of_isSmoothOnCompactification (hsm (contDiff_extDeriv hΘ)))
              (fun a => (c a).inDegree (q a)) β)
        rw [kernelDifferential_blowupPull h₁ h₂ hΘ hy]
    · rw [functionDerivation_placedValue_of_degree_ne _ _ _ hd,
        placedValue_eq_zero_of_degree_ne _ _ _ _ _ hd,
        Finset.sum_eq_zero fun S _ => placedValue_eq_zero_of_degree_ne _ _ _ _ _ hd, add_zero,
        mul_zero]
  rw [hsum]
  exact ((isConfigurationSum_placed (.smooth (hsm (contDiff_extDeriv hΘ))) c).add
    (isConfigurationSum_finsetSum _ fun S _ =>
      isConfigurationSum_placed (.smooth (hsm (hΞ S))) c)).const_mul _

/-- **A smooth form is a sum of forms supported in tree charts**, on configurations. -/
theorem exists_treeChart_sum (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ (J : Type) (_ : Fintype J) (C : J → TreeChart (n := n) ε m)
      (Θ' : J → BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ),
      (∀ j, ContDiff ℝ ∞ (Θ' j) ∧ HasCompactSupport (Θ' j) ∧ tsupport (Θ' j) ⊆ (C j).domain) ∧
        ∀ y, Injective y → blowupPull (n := n) ε Θ y = blowupPull ε (∑ j, Θ' j) y := by
  set K := closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y})
  have hchart : ∀ z : K, ∃ C : TreeChart (n := n) ε m, z.1 ∈ C.domain := fun z => by
    choose c hc using exists_eq_of_mem_closure h₁.continuous z.2
    obtain ⟨T, hnodes, haxes, -⟩ := exists_tree h₁ h₂ h₃ z.2 hc
    obtain ⟨C, hz, -⟩ := exists_treeChart h₁ h₂ h₃ z.2 hc T hnodes haxes
    exact ⟨C, hz⟩
  choose C hC using hchart
  set U := fun z : K => (C z).domain ∩ Metric.ball z.1 1
  have hU : ∀ z, IsOpen (U z) := fun z => (C z).isOpen_domain.inter Metric.isOpen_ball
  obtain ⟨t, ht⟩ := (isCompact_closure_blowup h₁.continuous).elim_finite_subcover U hU fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, hC _, Metric.mem_ball_self one_pos⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, BlowupSpace D m)
    (isClosed_closure : IsClosed K) (fun l : t => U l.1) (fun _ => hU _)
    (ht.trans (iUnion₂_subset fun l hl => subset_iUnion (fun l : t => U l.1) ⟨l, hl⟩))
  have hsupp : ∀ l : t, tsupport (fun z => ψ l z • Θ z) ⊆ U l.1 := fun l =>
    (tsupport_smul_subset_left _ _).trans (hψ l)
  refine ⟨t, inferInstance, fun l => C l.1, fun l z => ψ l z • Θ z, fun l =>
    ⟨(contMDiff_iff_contDiff.1 (ψ l).contMDiff).smul hΘ,
      (isCompact_closedBall l.1.1 1).of_isClosed_subset (isClosed_tsupport _)
        ((hsupp l).trans (inter_subset_right.trans Metric.ball_subset_closedBall)),
      (hsupp l).trans inter_subset_left⟩, fun y hy => ?_⟩
  rw [blowupPull, blowupPull, Finset.sum_apply, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
    ψ.sum_eq_one (subset_closure ⟨y, hy, rfl⟩), one_smul]

/-- The derivation of the integral of a smooth form on the compactified configurations. -/
theorem isConfigurationSum_functionDerivation_placedValue (hA : IsClopen aPart)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ)
    (p : Fin k → Fin m) (c : Fin k → WordKind ι) :
    IsConfigurationSum (aPart := aPart) oN c (functionDerivation (placedValue oN p κ c)) := by
  classical
  obtain ⟨D, ε, h₁, h₂, h₃⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  obtain ⟨Θ, hΘ, hv⟩ := hκ D ε h₁ h₂.isEmbedding h₃
  obtain ⟨J, _, C, Θ', hΘ', hsum⟩ := exists_treeChart_sum h₁ h₂.isEmbedding h₃ hΘ
  rw [placedValue_congr p fun y hy => (ContinuousAlternatingMap.ext (hv y hy)).trans (hsum y hy)]
  have hlog : ∀ {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ}, ContDiff ℝ ∞ Θ →
      IsLogForm (n := n) (blowupPull ε Θ) := fun hΘ =>
    isLogForm_of_isSmoothOnCompactification
      (isSmoothOnCompactification_blowupPull h₁ h₂.injective h₃ hΘ)
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty =>
    refine cast (congrArg _ (funext₂ fun q β => ?_)) (isConfigurationSum_zero oN c)
    exact (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ (placedValue_zero _ _ _ _)).symm
  | insert j s hj ih =>
    have hs : ContDiff ℝ ∞ (∑ i ∈ s, Θ' i) := by
      simpa only [Finset.sum_fn] using ContDiff.sum fun i _ => (hΘ' i).1
    rw [Finset.sum_insert hj, show blowupPull ε (Θ' j + ∑ i ∈ s, Θ' i) = blowupPull ε (Θ' j) +
      blowupPull (n := n) ε (∑ i ∈ s, Θ' i) from rfl, placedValue_add p (hlog (hΘ' j).1) (hlog hs),
      functionDerivation_add]
    exact ((C j).isConfigurationSum_functionDerivation h₁ h₂.injective h₃ (hΘ' j).1 (hΘ' j).2.1
      (hΘ' j).2.2 hA p c).add ih

/-- **The derivation of a regular functional is regular.** -/
theorem isConfigurationSum_functionDerivation (hA : IsClopen aPart) {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N aPart c} (h : IsConfigurationSum oN c Φ) :
    IsConfigurationSum oN c (functionDerivation Φ) := by
  obtain ⟨ts, hts⟩ := h
  rw [show Φ = _ from funext₂ hts]
  clear hts
  induction ts with
  | nil =>
    refine cast (congrArg _ (funext₂ fun q β => ?_)) (isConfigurationSum_zero oN c)
    simp [functionDerivation, replaceField]
  | cons t ts ih =>
    have ht : t.value (aPart := aPart) oN c =
        fun q β => t.weight * placedValue oN t.place t.kernel c q β :=
      funext₂ fun q β => mul_assoc _ _ _
    simp only [List.map_cons, List.sum_cons]
    rw [functionDerivation_add, ht, functionDerivation_const_mul]
    exact ((isConfigurationSum_functionDerivation_placedValue hA t.isSmooth t.place c).const_mul
      _).add ih

end QuantisationTheory.BVBFV

end
