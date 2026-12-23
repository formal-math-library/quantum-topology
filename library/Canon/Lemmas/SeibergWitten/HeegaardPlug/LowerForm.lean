/-
The one-form of a plug below the Heegaard surface.
-/
import Canon.Lemmas.Manifold.CutAlongExact
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscBoundary
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LowerBox

/-!
# The one-form below the surface

The one-form of the bent lines below a Heegaard surface is standard near the border of the flow box
below the surface.  So it can be joined to the standard one-form of the box.  For both of them the
product of the differentials of the time and of the one-form is positive.

## Main definition

* `SeibergWitten.HeegaardPlug.boxForm`: the standard one-form of a flow box.

## Main result

* `SeibergWitten.HeegaardPlug.Band.exists_form`
-/

open Complex Filter Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The standard one-form of a flow box. -/
def boxForm : (q : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) q [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) Prod.fst discForm

theorem boxForm_apply (q v : ℂ × ℝ) : boxForm q (fun _ => v) = (conj q.1 * v.1).im / 2 := by
  refine (pullback_apply _ discForm q _).trans ((discForm_apply q.1 _).trans ?_)
  rw [mfderiv_eq_fderiv, fderiv_fst]
  rfl

theorem isSmoothForm_boxForm : IsSmoothForm 𝓘(ℝ, ℂ × ℝ) boxForm :=
  isSmoothForm_discForm.pullback contDiff_fst.contMDiff

theorem extDeriv_boxForm (q u v : ℂ × ℝ) :
    extDeriv 𝓘(ℝ, ℂ × ℝ) boxForm q ![u, v] = (conj u.1 * v.1).im := by
  have h := extDeriv_pullback_apply (f := (Prod.fst : ℂ × ℝ → ℂ)) (x := q) (I := 𝓘(ℝ, ℂ × ℝ))
    (I' := 𝓘(ℝ, ℂ)) (Eventually.of_forall fun q => contDiff_fst.contMDiff.contMDiffAt)
      (isSmoothForm_discForm.differentiableWithinAt q.1)
  refine (congrArg (fun A => A ![u, v]) h).trans ((pullback_apply _ _ q _).trans
    (Eq.trans (congrArg (extDeriv 𝓘(ℝ, ℂ) (M := ℂ) discForm q.1) (funext fun i => ?_))
      (extDeriv_discForm q.1 u.1 v.1)))
  rw [mfderiv_eq_fderiv, fderiv_fst]
  fin_cases i <;> rfl

/-- The product of the time with the standard one-form. -/
theorem sum_boxForm (q : ℂ × ℝ) : ∑ k, (lineBasis k).2 *
    extDeriv 𝓘(ℝ, ℂ × ℝ) boxForm q ![lineBasis (k + 1), lineBasis (k + 2)] = 1 := by
  simp only [extDeriv_boxForm, coe_lineBasis, Fin.sum_univ_three]
  simp

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {time : M → ℝ}
  {line : OpenPartialHomeomorph (S × ℝ) M} {a b : Fin g → Circle → S} {N : Set S}
  {c : OpenPartialHomeomorph S ℂ} {P : OpenPartialHomeomorph (ℂ × ℝ) M}

/-- A function of the time does not change the product of the differentials. -/
theorem sum_extDeriv_fun_smul {x : M} (hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) time x) {χ : ℝ → ℝ}
    (hχ : DifferentiableAt ℝ χ (time x)) {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : DifferentiableWithinAt ℝ (formInChartB (𝓡 3) x η) (range (𝓡 3)) (extChartAt (𝓡 3) x x))
    (v : Fin 3 → TangentSpace (𝓡 3) x) :
    ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
      extDeriv (𝓡 3) (fun y => χ (time y) • η y) x ![v (k + 1), v (k + 2)] =
    χ (time x) * ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
      extDeriv (𝓡 3) η x ![v (k + 1), v (k + 2)] := by
  let τ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x
  have h1 (u w : EuclideanSpace ℝ (Fin 3)) :
      extDeriv (𝓡 3) (fun y => χ (time y) • η y) x ![u, w] =
        deriv χ (time x) * (τ u * η x ![w] - τ w * η x ![u]) +
          χ (time x) * extDeriv (𝓡 3) η x ![u, w] := by
    have h2 := (hχ.hasFDerivAt.hasMFDerivAt.comp x hT.hasMFDerivAt)
    have h3 := extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ ℝ) h2.mdifferentiableAt hη
      ![u, w]
    rw [h2.mfderiv, Fin.sum_univ_two] at h3
    refine h3.trans (congrArg₂ (· + ·) ?_ rfl)
    have h4 : Fin.removeNth 0 ![u, w] = ![w] := funext fun i => by fin_cases i; rfl
    have h5 : Fin.removeNth 1 ![u, w] = ![u] := funext fun i => by fin_cases i; rfl
    rw [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, ← sub_eq_add_neg]
    refine (congrArg₂ (fun A B : Fin 1 → EuclideanSpace ℝ (Fin 3) => fderiv ℝ χ (time x) (τ u) *
      η x A - fderiv ℝ χ (time x) (τ w) * η x B) h4 h5).trans ?_
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul]
    have h6 (p q r A B : ℝ) : p * r * A - q * r * B = r * (p * A - q * B) := by ring
    exact h6 _ _ _ _ _
  change ∑ k, τ (v k) * extDeriv (𝓡 3) (fun y => χ (time y) • η y) x ![v (k + 1), v (k + 2)] =
    χ (time x) * ∑ k, τ (v k) * extDeriv (𝓡 3) η x ![v (k + 1), v (k + 2)]
  have h2 (k : Fin 3) : extDeriv (𝓡 3) (fun y => χ (time y) • η y) x ![v (k + 1), v (k + 2)] = _ :=
    h1 _ _
  simp only [h2, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  ring

/-- The one-form of the bent lines near the border of the flow box. -/
theorem Band.pullback_box [IsManifold 𝓘(ℝ, ℂ) ∞ S] {o : Manifold.Orientation (𝓡 3) M} {D : Set S}
    {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} (B : Band o time line a N D μ)
    (hline : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line)
    (hs : line.source = pageDomain a b ∅ (-1) 4)
    (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hN : Disjoint N (c.symm '' closedBall 0 2)) (hμ : IsAreaPrimitive a b c μ)
    (hP : IsLowerBox time line c P) {q : ℂ × ℝ} (hq : 1 / 2 < ‖q.1‖) (hq1 : ‖q.1‖ ≤ 1)
    (ht : q.2 ∈ Ioo (1 / 2) 2) : pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P B.form q = boxForm q := by
  let J (p : ℂ × ℝ) : S × ℝ := (c.symm p.1⁻¹, p.2)
  have h1 : P =ᶠ[𝓝 q] line ∘ J := by
    have ho : IsOpen {p : ℂ × ℝ | 1 / 2 < ‖p.1‖ ∧ p.2 ∈ Ioo (1 / 2) 2} :=
      (isOpen_lt continuous_const continuous_fst.norm).inter (isOpen_Ioo.preimage continuous_snd)
    filter_upwards [ho.mem_nhds ⟨hq, ht⟩] with p hp
    have h2 := hP.apply_inv p.1⁻¹ (inv_ne_zero (norm_pos_iff.1 (one_half_pos.trans hp.1)))
      (by rw [norm_inv]; exact (inv_strictAnti₀ one_half_pos hp.1).trans_eq (by norm_num)) p.2
      ⟨one_half_pos.trans hp.2.1, hp.2.2⟩
    rwa [inv_inv] at h2
  have hqc : c.symm q.1⁻¹ ∈ c.symm '' closedBall 0 2 := by
    refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
    rw [norm_inv]
    exact (inv_anti₀ one_half_pos hq.le).trans_eq (by norm_num)
  have h2 : J q ∈ line.source := by
    rw [hs]
    exact ⟨notMem_empty _, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun _ i hi => disjoint_left.1 (hca i) hi hqc, fun h => absurd h (not_le.2 ht.2)⟩
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) J q :=
    (((contMDiffAt_inv hc hct hq).comp q contDiff_fst.contMDiff.contMDiffAt).prodMk
      contDiff_snd.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => c.symm z⁻¹) q.1 :=
    (contMDiffAt_inv hc hct hq).mdifferentiableAt (by simp)
  calc pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P B.form q
      = pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (line ∘ J) B.form q := pullback_eq_of_eventuallyEq _ h1
    _ = pullback 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) J
          (pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line B.form) q :=
      pullback_comp_apply ((hline.isLocalDiffeomorphAt h2).mdifferentiableAt (by simp)) h3 _
    _ = pullback 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) J
          (pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst μ) q :=
      pullback_apply_congr (B.form_line (J q) (by
        rw [B.bend_source]
        exact ⟨h2, ht.1⟩) (.inl fun h => disjoint_left.1 hN h hqc))
    _ = pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ((fun z : ℂ => c.symm z⁻¹) ∘ Prod.fst) μ q :=
      (pullback_comp_apply mdifferentiableAt_fst h3 μ).symm
    _ = pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) Prod.fst
          (pullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => c.symm z⁻¹) μ) q :=
      pullback_comp_apply h4 differentiableAt_fst.mdifferentiableAt μ
    _ = boxForm q := pullback_apply_congr (hμ.pullback_inv hc hct hq hq1)

/-- A form on the coordinates of a chart is that of a form on the manifold near a compact set. -/
theorem exists_pullback_eq [T2Space M] (hP : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P) {K : Set (ℂ × ℝ)}
    (hK : IsCompact K) (hKP : K ⊆ P.source) {k : ℕ}
    {η : (q : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) q [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm 𝓘(ℝ, ℂ × ℝ) η) :
    ∃ θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) θ ∧
      ∀ q ∈ K, ∀ᶠ q' in 𝓝 q, pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P θ q' = η q' := by
  classical
  obtain ⟨L, hL, hKL, hLP⟩ := exists_compact_between hK P.open_source hKP
  obtain ⟨κ, hκ1, hκ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ × ℝ)
    (n := ⊤) hK.isClosed hKL
  have hκη := IsSmoothForm.fun_smul κ.contMDiff hη
  let θ (x : M) : TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ := if x ∈ P.target then
    pullback (𝓡 3) 𝓘(ℝ, ℂ × ℝ) P.symm (fun q => κ q • η q) x else 0
  have hθ (x : M) (hx : x ∈ P.target) : θ x =
      pullback (𝓡 3) 𝓘(ℝ, ℂ × ℝ) P.symm (fun q => κ q • η q) x := if_pos hx
  refine ⟨θ, isSmoothForm_of_eventually_eq fun x => ?_, fun q hq => ?_⟩
  · by_cases hx : x ∈ P.target
    · exact ⟨θ, hP.contDiffWithinAt_formInChart hκη hθ hx, .of_forall fun _ => rfl⟩
    · refine ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, ?_⟩
      have h1 : x ∉ P '' L := fun ⟨q, hq, hqx⟩ => hx (hqx ▸ P.map_source (hLP hq))
      filter_upwards [(hL.image_of_continuousOn
        (P.continuousOn.mono hLP)).isClosed.isOpen_compl.mem_nhds h1] with y hy
      by_cases hyt : y ∈ P.target
      · refine (hθ y hyt).trans (ContinuousAlternatingMap.ext fun v => ?_)
        have h2 : κ (P.symm y) = 0 := hκ0 _ fun h => hy ⟨_, h, P.right_inv hyt⟩
        rw [pullback_apply, h2, zero_smul]
        rfl
      · exact if_neg hyt
  · filter_upwards [P.open_source.mem_nhds (hKP hq), eventually_nhdsSet_iff_forall.1 hκ1 q hq]
      with q' h1 h2
    refine (pullback_apply_congr (hθ _ (P.map_source h1))).trans
      ((hP.pullback_pullback_symm h1).trans ?_)
    rw [h2, one_smul]

/-- In the coordinates of the flow box the product of the differentials is positive. -/
theorem sum_pos_of_pullback_eq (hT : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) time)
    (hP : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P) (hPt : ∀ q ∈ P.source, time (P q) = q.2) {q : ℂ × ℝ}
    (hq : q ∈ P.source)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : DifferentiableWithinAt ℝ (formInChartB (𝓡 3) (P q) η) (range (𝓡 3))
      (extChartAt (𝓡 3) (P q) (P q)))
    (h : ∀ᶠ q' in 𝓝 q, pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P η q' = boxForm q') :
    0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (P q)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P q (lineBasis k))) * extDeriv (𝓡 3) η (P q)
        ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P q (lineBasis (k + 1)),
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P q (lineBasis (k + 2))] := by
  have h1 : time ∘ P =ᶠ[𝓝 q] Prod.snd :=
    eventually_of_mem (P.open_source.mem_nhds hq) hPt
  refine lt_of_lt_of_eq one_pos ((sum_boxForm q).symm.trans (Eq.trans ?_ (sum_mul_pullback
    ((hP.isLocalDiffeomorphAt hq).mdifferentiableAt (by simp)) (hT _) h1 (extDeriv (𝓡 3) η)
    lineBasis).symm))
  rw [← extDeriv_pullback_apply (hP.eventually_contMDiffAt hq) hη,
    extDeriv_congr_of_eventuallyEq h, mfderiv_eq_fderiv, fderiv_snd]
  rfl

/-- **The one-form below the surface.** -/
theorem Band.exists_form [T2Space M] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {o : Manifold.Orientation (𝓡 3) M}
    {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
    (B : Band o time line a N (c.symm '' ball 0 1) μ) (hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ time)
    (hline : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line)
    (hs : line.source = pageDomain a b ∅ (-1) 4)
    (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hN : Disjoint N (c.symm '' closedBall 0 2)) (hμ : IsAreaPrimitive a b c μ)
    (hP : IsLowerBox time line c P) :
    ∃ θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ x, time x < 2 → ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 3) x θ) (range (𝓡 3))
        (extChartAt (𝓡 3) x x)) ∧
      (∀ x, 5 / 8 ≤ time x → θ x = B.form x) ∧
      (∀ q ∈ cylinder 1 0 2 \ cylinder (1 / 2) (1 / 2) 2, q.2 < 2 → ∀ v : ℂ × ℝ,
        θ (P q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P q v) = (conj q.1 * v.1).im / 2) ∧
      ∀ x, time x < 2 → (∀ i, x ≠ B.saddle i 0) →
        (time x < 1 → x ∈ P '' (closedBall 0 1 ×ˢ Ico 0 1)) →
        (1 / 2 < time x → ∀ q ∈ line.source, q.1 ∈ c.symm '' ball 0 1 → line q ≠ x) →
        ∀ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
          (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x →
          0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
            extDeriv (𝓡 3) θ x ![v (k + 1), v (k + 2)] := by
  have hTd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) time := hT.mdifferentiable (by simp)
  have hPs (q : ℂ × ℝ) : q ∈ P.source ↔ q.2 ∈ Ioo (-1) 2 ∧ (1 ≤ q.2 → 1 / 2 < ‖q.1‖) := by
    rw [hP.source_eq]
    rfl
  -- the standard form
  have hK : cylinder 1 0 (5 / 8) ⊆ P.source := fun q hq => (hPs q).2
    ⟨⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, fun h => by linarith [hq.2.2]⟩
  obtain ⟨θ₁, hθ₁, hθ₁P⟩ := exists_pullback_eq hP.isSmoothChart
    ((isCompact_closedBall 0 1).prod isCompact_Icc) hK isSmoothForm_boxForm
  -- the interpolation
  let χ (t : ℝ) : ℝ := Real.smoothTransition (16 * t - 17 / 2)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 (t : ℝ) (ht : t ≤ 17 / 32) : χ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 (t : ℝ) (ht : 19 / 32 ≤ t) : χ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  let θ₂ (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := χ (time x) • B.form x
  let θ₃ (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := (1 - χ (time x)) • θ₁ x
  have hθ₃ : IsSmoothForm (𝓡 3) θ₃ :=
    IsSmoothForm.fun_smul (contMDiff_const.sub (hχ.contMDiff.comp hT)) hθ₁
  have hθ₂0 (x : M) (hx : time x ≤ 1 / 2) : ∀ᶠ y in 𝓝 x, θ₂ y = 0 := by
    filter_upwards [hT.continuous.continuousAt.eventually (gt_mem_nhds (hx.trans_lt
      (show (1 / 2 : ℝ) < 17 / 32 by norm_num)))] with y hy
    change χ (time y) • B.form y = 0
    rw [hχ0 _ (le_of_lt hy), zero_smul]
  have hθ₂ (x : M) (hx : time x < 2) : ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 3) x θ₂)
      (range (𝓡 3)) (extChartAt (𝓡 3) x x) := by
    refine (LocalCohomology.mem_smoothFormsOn_of_eventuallyEq (P := fun _ _ => ⊤) (U := {x})
      (η := θ₂) ?_ x rfl).1
    intro y hy
    obtain rfl : y = x := hy
    by_cases h : time y ≤ 1 / 2
    · exact ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, trivial, hθ₂0 y h⟩
    · refine ⟨θ₂, (LocalCohomology.fun_smul_mem_smoothFormsOn (P := fun _ _ => ⊤) (U := {y})
        (hχ.contMDiff.comp hT) (fun z hz => ?_) y rfl).1, trivial, .of_forall fun _ => rfl⟩
      obtain rfl : z = y := hz
      exact ⟨B.contDiff_form z ⟨not_le.1 h, hx⟩, trivial⟩
  have hsum (x : M) (hx : time x < 2) (v : Fin 3 → TangentSpace (𝓡 3) x) :
      ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
        extDeriv (𝓡 3) (θ₂ + θ₃) x ![v (k + 1), v (k + 2)] =
      χ (time x) * (∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
        extDeriv (𝓡 3) B.form x ![v (k + 1), v (k + 2)]) +
      (1 - χ (time x)) * ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
        extDeriv (𝓡 3) θ₁ x ![v (k + 1), v (k + 2)] := by
    have h1 := sum_extDeriv_fun_smul (hTd x) (χ := fun t => 1 - χ t)
      ((hχ.differentiable (by simp) _).const_sub 1) (hθ₁.differentiableWithinAt x) v
    rw [← h1, extDeriv_add_apply ((hθ₂ x hx).differentiableWithinAt (by simp))
      (hθ₃.differentiableWithinAt x)]
    have h2 : ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
        extDeriv (𝓡 3) θ₂ x ![v (k + 1), v (k + 2)] =
        χ (time x) * ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
          extDeriv (𝓡 3) B.form x ![v (k + 1), v (k + 2)] := by
      by_cases h : time x ≤ 1 / 2
      · have h3 : extDeriv (𝓡 3) θ₂ x = 0 := (extDeriv_congr_of_eventuallyEq (η' := 0)
          (hθ₂0 x h)).trans (LocalCohomology.extDeriv_zero_apply x)
        rw [hχ0 _ (h.trans (by norm_num)), zero_mul, h3]
        exact Finset.sum_eq_zero fun k _ => mul_zero _
      · exact sum_extDeriv_fun_smul (hTd x) (hχ.differentiable (by simp) _)
          ((B.contDiff_form x ⟨not_le.1 h, hx⟩).differentiableWithinAt (by simp)) v
    rw [← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
  -- the box is positive
  have ho (q : ℂ × ℝ) (hq : q.2 ∈ Ioo (-1) 1) : lineOrientation.PreservesAt o P q := by
    have h0 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    have h1 : ((3 / 4, 3 / 4) : ℂ × ℝ) ∈ P.source :=
      (hPs _).2 ⟨by norm_num, fun h => absurd h (by norm_num)⟩
    have h2 : time (P (3 / 4, 3 / 4)) = 3 / 4 := hP.time_apply _ h1
    have h3 : time (P (3 / 4, 3 / 4)) ∈ Ioo (1 / 2) 2 := by
      rw [h2]
      norm_num
    refine preservesAt_of_sum_pos (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (P (3 / 4, 3 / 4)))
      (extDeriv (𝓡 3) B.form (P (3 / 4, 3 / 4))) hP.isSmoothChart (V := univ ×ˢ Ioo (-1) 1)
      (fun q hq => (hPs q).2
        ⟨⟨hq.2.1, hq.2.2.trans one_lt_two⟩, fun h => absurd h (not_le.2 hq.2.2)⟩)
      (convex_univ.prod (convex_Ioo _ _)).isPreconnected ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, hq⟩
      (sum_pos_of_pullback_eq hTd hP.isSmoothChart hP.time_apply h1
        ((B.contDiff_form _ h3).differentiableWithinAt (by simp)) ?_)
      (B.pos _ h3 (fun i h => ?_) fun q hq hqc h => ?_)
    · have h4 : IsOpen {p : ℂ × ℝ | (1 / 2 < ‖p.1‖ ∧ ‖p.1‖ < 1) ∧ p.2 ∈ Ioo (1 / 2) 2} :=
        ((isOpen_lt continuous_const continuous_fst.norm).inter
          (isOpen_lt continuous_fst.norm continuous_const)).inter
            (isOpen_Ioo.preimage continuous_snd)
      filter_upwards [h4.mem_nhds ⟨by rw [h0]; norm_num, by norm_num⟩] with q hq using
        B.pullback_box hline hs hc hct hca hN hμ hP hq.1.1 hq.1.2.le hq.2
    · rw [h, B.time_saddle i 0 (B.saddle_source i)] at h2
      norm_num at h2
    · have h4 := hP.apply_inv (4 / 3) (by norm_num) (by norm_num) (3 / 4) (by norm_num)
      rw [inv_div] at h4
      have h5 : (4 / 3 : ℂ) ∈ closedBall 0 2 := mem_closedBall_zero_iff.2 (by norm_num)
      have h6 : ((c.symm (4 / 3), 3 / 4) : S × ℝ) ∈ line.source := by
        rw [hs]
        exact ⟨notMem_empty _, by norm_num,
          fun _ i hi => disjoint_left.1 (hca i) hi (mem_image_of_mem _ h5),
          fun h => absurd h (by norm_num)⟩
      obtain ⟨z, hz, hzq⟩ := hqc
      rw [line.injOn hq h6 (h.trans h4)] at hzq
      have h7 := mem_ball_zero_iff.1 hz
      rw [c.symm.injOn (hct (closedBall_subset_closedBall one_le_two (ball_subset_closedBall hz)))
        (hct h5) hzq] at h7
      norm_num at h7
  refine ⟨θ₂ + θ₃, fun x hx => ?_, fun x hx => ?_, fun q hq hq2 v => ?_,
    fun x hx hxs hxP hxl v hv => ?_⟩
  · rw [formInChart_add]
    exact (hθ₂ x hx).add (hθ₃.contDiffWithinAt x)
  · have h1 := hχ1 _ ((show (19 / 32 : ℝ) ≤ 5 / 8 by norm_num).trans hx)
    change χ (time x) • B.form x + (1 - χ (time x)) • θ₁ x = B.form x
    rw [h1, one_smul, sub_self, zero_smul, add_zero]
  · have hq1 : 1 / 2 ≤ q.2 → 1 / 2 < ‖q.1‖ := fun h => not_le.1 fun h' =>
      hq.2 ⟨mem_closedBall_zero_iff.2 h', h, hq2.le⟩
    have hqs : q ∈ P.source := (hPs q).2
      ⟨⟨by linarith [hq.1.2.1], hq2⟩, fun h => hq1 (by linarith)⟩
    have h1 (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
        (h : pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P η q = boxForm q) :
        η (P q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P q v) = (conj q.1 * v.1).im / 2 :=
      (pullback_apply _ η q fun _ => v).symm.trans
        ((congrArg (fun A => A fun _ => v) h).trans (boxForm_apply q v))
    change χ (time (P q)) * B.form (P q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P q v) +
      (1 - χ (time (P q))) * θ₁ (P q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) P q v) = _
    rw [hP.time_apply q hqs]
    rcases le_or_gt q.2 (17 / 32) with h2 | h2
    · rw [hχ0 _ h2, h1 θ₁ (hθ₁P q ⟨hq.1.1, hq.1.2.1, h2.trans (by norm_num)⟩).self_of_nhds]
      ring
    · rw [h1 B.form (B.pullback_box hline hs hc hct hca hN hμ hP (hq1 (by linarith))
        (mem_closedBall_zero_iff.1 hq.1.1) ⟨by linarith, hq2⟩)]
      rcases le_or_gt q.2 (5 / 8) with h3 | h3
      · rw [h1 θ₁ (hθ₁P q ⟨hq.1.1, hq.1.2.1, h3⟩).self_of_nhds]
        ring
      · rw [hχ1 _ (by linarith)]
        ring
  · have hA : 1 / 2 < time x → 0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
        extDeriv (𝓡 3) B.form x ![v (k + 1), v (k + 2)] := fun h => B.pos x ⟨h, hx⟩ hxs (hxl h) v hv
    have hA' : time x < 5 / 8 → 0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
        extDeriv (𝓡 3) θ₁ x ![v (k + 1), v (k + 2)] := by
      intro h
      obtain ⟨q, hq, rfl⟩ := hxP (h.trans (by norm_num))
      have hqs : q ∈ P.source := (hPs q).2
        ⟨⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, fun h => absurd h (not_le.2 hq.2.2)⟩
      rw [hP.time_apply q hqs] at h
      exact (sum_pos_iff_of_preservesAt (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (P q)) (extDeriv (𝓡 3) θ₁ (P q))
        (ho q ⟨by linarith [hq.2.1], hq.2.2⟩) v hv).2 (sum_pos_of_pullback_eq hTd hP.isSmoothChart
          hP.time_apply hqs (hθ₁.differentiableWithinAt _) (hθ₁P q ⟨hq.1, hq.2.1, h.le⟩))
    rw [hsum x hx]
    rcases le_or_gt (time x) (1 / 2) with h1 | h1
    · rw [hχ0 _ (h1.trans (by norm_num)), zero_mul, zero_add, sub_zero, one_mul]
      exact hA' (h1.trans_lt (by norm_num))
    · rcases lt_or_ge (time x) (5 / 8) with h2 | h2
      · have h3 : χ (time x) ≤ 1 := Real.smoothTransition.le_one _
        have h4 : 0 ≤ χ (time x) := Real.smoothTransition.nonneg _
        rcases h4.eq_or_lt with h4 | h4
        · rw [← h4, zero_mul, zero_add, sub_zero, one_mul]
          exact hA' h2
        · exact add_pos_of_pos_of_nonneg (mul_pos h4 (hA h1))
            (mul_nonneg (sub_nonneg.2 h3) (hA' h2).le)
      · rw [hχ1 _ (le_trans (by norm_num) h2), one_mul, sub_self, zero_mul, add_zero]
        exact hA h1

end SeibergWitten.HeegaardPlug
