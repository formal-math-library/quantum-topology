/-
Static limits of the linearised Seiberg-Witten equations as operators on paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BelowPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.StartShift

/-!
# Static limits of the linearised equations

Let the operator `1 + b R` on paths be the linearised equation at a pair.  If the pair and the term
`b` converge at an end of the line, then the operator with the limit of `b` is the linearised
equation at the limit of the pair.

## Main result

* `SeibergWitten.VortexSurface.IsPairOperator.tendsto`: **static limits.**
-/

open Filter Manifold MeasureTheory Set Topology
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open ContinuousLinearMap (adjoint)
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Translates of test fields. -/
theorem isTestField_comp_add {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (c : ℝ) :
    IsTestField univ fun t y => V (t + c) y := by
  have h1 : HasCompactSupport fun p : ℝ × Y => V (p.1 + c) p.2 :=
    hV.2.1.comp_homeomorph ((Homeomorph.addRight c).prodCongr (.refl Y))
  exact ⟨hV.1.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd), h1, subset_univ _⟩

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
    ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
  (hadd : ∀ V V', IsTestField univ V → IsTestField univ V' →
    ι (fun t y => V t y + V' t y) = ι V + ι V')
  (hmove : ∀ (c : ℝ) V, IsTestField univ V → ι (fun t y => V (t + c) y) = movePath c (ι V))
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
  (hl : ∀ r : ℝ, Tendsto (fun p : ℝ × ℝ => p.2 + p.1) (l ×ˢ 𝓟 (Icc (-r) r)) l)
  {A φ : ℝ → Y → ℍ[ℝ]} {A' φ' : Y → ℍ[ℝ]}
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hA' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A') (hφ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ')
  (hAl : TendstoUniformly A A' l) (hφl : TendstoUniformly φ φ' l)
include hι hadd hmove hu hu0 hl hA hφ hA' hφ' hAl hφl

/-- One of the two equations of a static limit. -/
private theorem greenOperator_const_eq {R : SquarePaths H →L[ℝ] SquarePaths H} (hR : IsGreen R)
    {b : ℝ →ᵇ H →L[ℝ] H} {β : H →L[ℝ] H} (hb : Tendsto b l (𝓝 β)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : ∀ f V, IsTestField univ V → R f = ι V →
      greenOperator R b f = ι (pathHessian he u s A φ V)) {f : SquarePaths H}
    {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hf : R f = ι V) :
    greenOperator R (.const ℝ β) f =
      ι (pathHessian he u s (fun _ => A') (fun _ => φ') V) := by
  let T (c : ℝ) : ℝ →ᵇ H →L[ℝ] H := b.compContinuous ⟨(· + c), by fun_prop⟩
  let X (c : ℝ) : ℝ → Y → SpinorPair := fun t y => fieldTerm s (direction he u y)
    (A (t + c) y - A' y) (φ (t + c) y - φ' y) (V t y)
  have h1 (t : ℝ) : Tendsto (fun c => T c t) l (𝓝 (BoundedContinuousFunction.const ℝ β t)) := by
    have h : Tendsto (fun c : ℝ => (c, t)) l (l ×ˢ 𝓟 (Icc (-|t|) |t|)) :=
      tendsto_id.prodMk (tendsto_principal.2 (.of_forall fun _ => ⟨neg_abs_le t, le_abs_self t⟩))
    exact hb.comp ((hl |t|).comp h)
  have hX (c : ℝ) : IsTestField univ (X c) :=
    hV.of_eq_zero (contMDiff_fieldTerm hu hu0 (A := fun t y => A (t + c) y - A' y)
      (φ := fun t y => φ (t + c) y - φ' y) ((hA.comp
        ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)).sub (hA'.comp contMDiff_snd))
          ((hφ.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)).sub
            (hφ'.comp contMDiff_snd)) hV.1 s) fun t y h => by
      simp only [X, h]
      simp [fieldTerm]
  have h2 := (tendsto_fibreMul (w := T) (C := ‖b‖) (.of_forall fun c t => b.norm_coe_le_norm _) h1
    (R f)).const_add f
  have h3 (c : ℝ) : f + fibreMul volume 2 (T c) (R f) =
      ι (pathHessian he u s (fun _ => A') (fun _ => φ') V) + ι (X c) := by
    have h4 := hV.pathHessian (he := he) hu hu0 (A := fun t => A (c + t)) (φ := fun t => φ (c + t))
      (hA.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd))
      (hφ.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)) s
    have h5 : pathHessian he u s A φ (fun t y => V (t + -c) y) =
        fun t y => pathHessian he u s (fun t => A (c + t)) (fun t => φ (c + t)) V (t + -c) y := by
      refine funext₂ fun t y => ?_
      have h6 := pathHessian_shift (he := he) (u := u) (A := A) (φ := φ)
        (A' := fun t => A (c + t)) (φ' := fun t => φ (c + t)) (V := fun t y => V (t + -c) y)
        (V' := V) (c := c) (t := t + -c)
        (.of_forall fun s => by simp only [add_neg_cancel_comm]) (fun _ => ⟨rfl, rfl⟩) s y
      rwa [add_comm c, neg_add_cancel_right] at h6
    have h6 : greenOperator R b (movePath (-c) f) = movePath (-c)
        (ι (pathHessian he u s (fun t => A (c + t)) (fun t => φ (c + t)) V)) :=
      (h _ _ (isTestField_comp_add hV (-c))
        (by rw [hR.apply_movePath, hf, hmove _ _ hV])).trans ((congrArg ι h5).trans (hmove _ _ h4))
    refine ((movePath (-c)).injective ((hR.greenOperator_movePath b c f).symm.trans h6)).trans
      (Eq.trans (congrArg ι (funext₂ fun t y => ?_))
        (hadd _ _ (hV.pathHessian (he := he) hu hu0 (hA'.comp contMDiff_snd)
          (hφ'.comp contMDiff_snd) s) (hX c)))
    simp only [X, add_comm t c]
    exact pathHessian_eq_add (fun _ => A') (fun _ => φ') _ _
  have h4 : Tendsto (fun c => ι (X c)) l (𝓝 0) := by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ t y, V t y ≠ 0 → t ∈ Icc (-r) r := by
      obtain ⟨r, hr⟩ := (hV.2.1.isCompact.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
      exact ⟨r, fun t y h => abs_le.1 (mem_closedBall_zero_iff.1
        (hr ⟨(t, y), subset_tsupport _ h, rfl⟩))⟩
    have h0 := pathMean_nonneg (e := e) V
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h5 : 0 < ε / (2 * (pathMean e V + 1)) := by positivity
    filter_upwards [eventually_prod_principal_iff.1 ((hl r).eventually
      ((Metric.tendstoUniformly_iff.1 hAl _ h5).and (Metric.tendstoUniformly_iff.1 hφl _ h5)))]
      with c hc
    have h6 (t : ℝ) (y : Y) : ‖X c t y‖ ≤ ε / (pathMean e V + 1) * ‖V t y‖ := by
      by_cases h : V t y = 0
      · simp only [X, h]
        simp [fieldTerm]
      · obtain ⟨h7, h8⟩ := hc t (hr t y h)
        refine (norm_fieldTerm_le hs (dotProduct_direction_self he u (hu0 y)) _ _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have h7 := (h7 y).le
        have h8 := (h8 y).le
        rw [dist_comm, dist_eq_norm] at h7 h8
        refine (add_le_add h8 h7).trans_eq ?_
        field_simp
        norm_num
    rw [dist_zero_right, norm_eq_pathMean_of_inner hι (hX c)]
    refine (pathMean_le_mul he (by positivity) hV h6).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  simp only [h3] at h2
  refine tendsto_nhds_unique h2 ?_
  simpa using h4.const_add (ι (pathHessian he u s (fun _ => A') (fun _ => φ') V))

/-- **Static limits** of pair operators are the operators at the static limits of the pairs. -/
theorem IsPairOperator.tendsto [CompleteSpace H] {R : SquarePaths H →L[ℝ] SquarePaths H}
    (hR : IsGreen R) {b : ℝ →ᵇ H →L[ℝ] H} (h : IsPairOperator he u ι R b A φ) {β : H →L[ℝ] H}
    (hb : Tendsto b l (𝓝 β)) :
    IsPairOperator he u ι R (.const ℝ β) (fun _ => A') fun _ => φ' := by
  refine ⟨h.dense, fun {f V} hV hf => greenOperator_const_eq hι hadd hmove hu hu0 hl hA hφ hA' hφ'
    hAl hφl hR hb (.inl rfl) (fun f V => h.apply_eq) hV hf, h.dense_adjoint, fun {f V} hV hf => ?_⟩
  have h1 : Tendsto (adjointTerm b) l (𝓝 (adjoint β)) := (adjoint.continuous.tendsto β).comp hb
  have h2 : adjointTerm (.const ℝ β) = .const ℝ (adjoint β) :=
    BoundedContinuousFunction.ext fun _ => rfl
  rw [h2]
  exact greenOperator_const_eq hι hadd hmove hu hu0 hl hA hφ hA' hφ' hAl hφl hR.adjoint h1
    (.inr rfl) (fun f V => h.adjoint_apply_eq) hV hf

end SeibergWitten.VortexSurface
