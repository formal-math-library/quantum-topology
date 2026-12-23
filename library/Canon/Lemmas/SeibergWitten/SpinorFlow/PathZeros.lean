/-
The number of zeros of a path of spinors.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.PathDegree
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The zeros of a path of spinors

A path of spinors whose ends are smooth and have no zeros has a number of zeros, and this number is
the difference of the degrees of the ends.

## Main result

* `SeibergWitten.SpinorFlow.exists_hasPathZeros`
-/

open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open Module Set Manifold Filter Metric MeasureTheory
open FurtherProofs.PropertyP hiding gaugeGroup
open SignedZeros
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- Smooth functions on the product are smooth in the charts. -/
private theorem smoothAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × M → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) (p : ℝ × M) :
    SmoothAt (cylinderChart e) f p :=
  (ContMDiffAt.comp (cylinderChart e p p) (hf _) (contMDiffAt_cylinderChart_symm e
    ((isOrientedAtlas_cylinderChart e).mem_source p))).contDiffAt

variable [CompactSpace M]

/-- Two spinors without zeros are the ends of a smooth path whose zeros are not degenerate. -/
private theorem exists_regular {φ : Bool → M → ℍ[ℝ]}
    (hφ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ b)) (hφ0 : ∀ b y, φ b y ≠ 0) :
    ∃ v : ℝ × M → ℍ[ℝ], ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧
      (∀ p : ℝ × M, p.1 ≤ 0 → v p = φ false p.2) ∧ (∀ p : ℝ × M, 1 ≤ p.1 → v p = φ true p.2) ∧
      ∀ p, v p = 0 → p.1 ∈ Icc (1 / 3 : ℝ) (2 / 3) ∧
        jacobianSign (cylinderChart e) (fun p => realAndVector (v p)) p ≠ 0 := by
  have hκ := isOrientedAtlas_cylinderChart e
  let T : ℍ[ℝ] ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := realAndVector.toContinuousLinearEquiv
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  let ρ : ℝ → ℝ := fun s => Real.smoothTransition (4 * s) * Real.smoothTransition (4 - 4 * s)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hρ : ContDiff ℝ ∞ ρ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  let w : ℝ × M → ℍ[ℝ] := fun p => φ false p.2 + χ p.1 • (φ true p.2 - φ false p.2)
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ w :=
    ((hφ false).comp contMDiff_snd).add ((hχ.contMDiff.comp contMDiff_fst).smul
      (((hφ true).comp contMDiff_snd).sub ((hφ false).comp contMDiff_snd)))
  have hw0 (p : ℝ × M) (hp : p.1 ≤ 1 / 3) : w p = φ false p.2 := by
    simp [w, χ, Real.smoothTransition.zero_of_nonpos (by linarith : 3 * p.1 - 1 ≤ 0)]
  have hw1 (p : ℝ × M) (hp : 2 / 3 ≤ p.1) : w p = φ true p.2 := by
    simp [w, χ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * p.1 - 1)]
  -- a small regular value
  choose m hm hmφ using fun b => isCompact_univ.exists_forall_le' (a := (0 : ℝ))
    (hφ b).continuous.norm.continuousOn fun y _ => norm_pos_iff.2 (hφ0 b y)
  obtain ⟨c, hc, hcm⟩ := (Measure.dense_of_ae (hκ.ae_regular Measure.addHaar
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))
    fun p _ => smoothAt e (T.contDiff.comp_contMDiff hw) p)).inter_nhds_nonempty
      ((isOpen_lt (T.symm.continuous.norm) continuous_const).mem_nhds
        (show ‖T.symm 0‖ < min (m false) (m true) by simp [hm]))
  have hρ1 (s : ℝ) : |ρ s| ≤ 1 := by
    have h := Real.smoothTransition.nonneg
    rw [abs_of_nonneg (mul_nonneg (h _) (h _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (h _) (Real.smoothTransition.le_one _)
  have hne (b : Bool) (y : M) (s : ℝ) : φ b y - ρ s • T.symm c ≠ 0 := fun h => by
    have h1 := hmφ b y (mem_univ y)
    rw [sub_eq_zero.1 h, norm_smul] at h1
    have h2 : ‖T.symm c‖ < m b := lt_of_lt_of_le hcm (by cases b <;> simp)
    have h3 := mul_le_of_le_one_left (norm_nonneg (T.symm c)) (hρ1 s)
    exact absurd h1 (not_le.2 (h3.trans_lt h2))
  refine ⟨fun p => w p - ρ p.1 • T.symm c,
    hw.sub ((hρ.contMDiff.comp contMDiff_fst).smul contMDiff_const), fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · simp [hw0 p (hp.trans (by norm_num)), ρ, Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp : 4 * p.1 ≤ 0)]
  · simp [hw1 p (le_trans (by norm_num) hp), ρ,
      Real.smoothTransition.zero_of_nonpos
          (sub_nonpos.2 (le_mul_of_one_le_right (by norm_num) hp) : 4 - 4 * p.1 ≤ 0)]
  · have h1 : p.1 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
      by_contra h
      rcases lt_or_ge p.1 (1 / 3) with h' | h'
      · exact hne false p.2 p.1 (hw0 p h'.le ▸ hp)
      · exact hne true p.2 p.1 (hw1 p (not_le.1 fun h'' => h ⟨h', h''⟩).le ▸ hp)
    have h2 : ∀ᶠ q : ℝ × M in 𝓝 p, ρ q.1 = 1 := by
      filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds
        (lt_of_lt_of_le (by norm_num) h1.1 : 1 / 4 < p.1)
            (h1.2.trans_lt (by norm_num) : p.1 < 3 / 4))] with q hq
      simp only [ρ]
      rw [Real.smoothTransition.one_of_one_le (by linarith [hq.1]),
        Real.smoothTransition.one_of_one_le (by linarith [hq.2]), one_mul]
    have h3 : (fun q => realAndVector (w q - ρ q.1 • T.symm c)) =ᶠ[𝓝 p] fun q => T (w q) - c := by
      filter_upwards [h2] with q hq
      rw [hq, one_smul]
      exact (map_sub T _ _).trans (by rw [T.apply_symm_apply])
    refine ⟨h1, ?_⟩
    rw [hκ.jacobianSign_congr h3, jacobianSign_sub_const]
    refine hc p ⟨⟨le_trans (by norm_num) h1.1, h1.2.trans (by norm_num)⟩, mem_univ _⟩
        (sub_eq_zero.1 ?_)
    exact h3.self_of_nhds.symm.trans ((congrArg realAndVector hp).trans (map_zero _))

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **The zeros of a path of spinors** from one spinor without zeros to another: their number is the
difference of the degrees. -/
theorem exists_hasPathZeros {φ : ℝ → M → ℍ[ℝ]}
    (hφ : ContinuousOn (fun p : ℝ × M => φ p.1 p.2) (Icc 0 1 ×ˢ univ))
    (h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ 0)) (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ 1))
    (h0' : ∀ y, φ 0 y ≠ 0) (h1' : ∀ y, φ 1 y ≠ 0) :
    ∃ n : ℤ, HasPathZeros e φ n ∧ (n : ℝ) = spinorDegree e (φ 1) - spinorDegree e (φ 0) := by
  have hκ := isOrientedAtlas_cylinderChart e
  let T : ℍ[ℝ] ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := realAndVector.toContinuousLinearEquiv
  let ψ : Bool → M → ℍ[ℝ] := fun b => cond b (φ 1) (φ 0)
  have hψ (b : Bool) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (ψ b) := by cases b <;> assumption
  have hψ0 (b : Bool) (y : M) : ψ b y ≠ 0 := by cases b <;> apply_assumption
  obtain ⟨v, hv, hv0, hv1, hr⟩ := exists_regular e hψ hψ0
  have hV : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set M)) := isOpen_Ioo.prod isOpen_univ
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hZ : (Ioo (0 : ℝ) 1 ×ˢ (univ : Set M)) ∩ (fun p => T (v p)) ⁻¹' {0} = {p | v p = 0} := by
    ext p
    refine ⟨fun hp => T.map_eq_zero_iff.1 hp.2, fun hp => ⟨⟨?_, mem_univ _⟩, ?_⟩⟩
    · have h := (hr p hp).1
      exact ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans_lt (by norm_num)⟩
    · exact T.map_eq_zero_iff.2 hp
  have hreg (p : ℝ × M) : IsRegularAt (𝓘(ℝ, ℝ).prod (𝓡 3)) v p := fun hp => by
    have h2 := (hr p hp).2
    rw [jacobianSign_eq e ((hv p).mdifferentiableAt (by simp))] at h2
    let D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) v p
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [Quaternion.finrank_eq_four])).2 ?_
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ((Basis.is_basis_iff_det quaternionBasis).2
      (isUnit_iff_ne_zero.2 fun h => h2 (by rw [h, sign_zero]; rfl))).2, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact ⟨cylinderFrame e.toFun l p, rfl⟩
  have hf : {p | v p = 0}.Finite := finite_setOf_eq_zero hv hreg hK fun p hp h => hp
    ⟨⟨le_trans (by norm_num) (hr p h).1.1, (hr p h).1.2.trans (by norm_num)⟩, mem_univ _⟩
  refine ⟨count (cylinderChart e) (fun p => T (v p)) (Ioo 0 1 ×ˢ univ), ?_, ?_⟩
  · have h2 := hκ.hasZeroNumber_of_regular hV (f := fun p => T (v p)) (hZ ▸ hf.isCompact)
      fun p _ hp => ⟨Eventually.of_forall (smoothAt e (T.contDiff.comp_contMDiff hv)),
        (hr p (T.map_eq_zero_iff.1 hp)).2⟩
    let F : ℝ → ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) := fun t p => T (v p + t • (φ p.1 p.2 - v p))
    have hF : ContinuousOn (fun q : ℝ × ℝ × M => F q.1 q.2) (univ ×ˢ (Icc 0 1 ×ˢ univ)) :=
      T.continuous.comp_continuousOn ((hv.continuous.comp continuous_snd).continuousOn.add
        (continuous_fst.continuousOn.smul ((hφ.comp continuous_snd.continuousOn
          fun q hq => hq.2).sub (hv.continuous.comp continuous_snd).continuousOn)))
    have hs (t : ℝ) : {p | (t, p) ∈ (univ : Set ℝ) ×ˢ (Ioo (0 : ℝ) 1 ×ˢ (univ : Set M))} =
        Ioo 0 1 ×ˢ univ := ext fun p => ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    have h3 := hκ.hasZeroNumber_of_homotopy (F := F) (isOpen_univ.prod hV)
      (hF.mono (prod_mono_right (prod_mono_left Ioo_subset_Icc_self))) ?_ (n := count
        (cylinderChart e) (fun p => T (v p)) (Ioo 0 1 ×ˢ univ)) ?_
    · rw [hs] at h3
      refine Eq.subst (motive := fun f => HasZeroNumber (cylinderChart e) _ f _) ?_ h3
      exact funext fun p => by simp [F]; rfl
    · have hK' := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK
      convert hK'.of_isClosed_subset ((hF.mono (prod_mono_left (subset_univ _)))
        |>.preimage_isClosed_of_isClosed hK'.isClosed (isClosed_singleton (x := 0)))
          inter_subset_left using 1
      have hne {b : Bool} {q : ℝ × ℝ × M} (hq : v q.2 = ψ b q.2.2) (hb : φ q.2.1 = ψ b) :
          F q.1 q.2 ≠ 0 := by simp [F, hq, hb, hψ0]
      ext q
      refine ⟨fun hq => ⟨⟨hq.2.1, Ioo_subset_Icc_self hq.1.2.1, mem_univ _⟩, hq.2.2⟩, fun hq =>
        ⟨⟨mem_univ _, ⟨hq.1.2.1.1.lt_of_ne fun h => ?_, hq.1.2.1.2.lt_of_ne fun h => ?_⟩,
          mem_univ _⟩, hq.1.1, hq.2⟩⟩
      · exact hne (b := false) (hv0 q.2 h.symm.le) (by rw [← h]; rfl) hq.2
      · exact hne (b := true) (hv1 q.2 h.ge) (by rw [h]; rfl) hq.2
    · rw [hs]
      exact Eq.subst (motive := fun f => HasZeroNumber (cylinderChart e) _ f _)
        (funext fun p => by simp [F]) h2
  · have h2 := finsum_sign_eq e hv hψ hψ0 hv0 hv1 hreg
    refine Eq.trans ?_ h2
    rw [count, hZ, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
      Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine (congrArg _ (jacobianSign_eq e ((hv p).mdifferentiableAt (by simp)))).trans ?_
    simp

end SeibergWitten.SpinorFlow
