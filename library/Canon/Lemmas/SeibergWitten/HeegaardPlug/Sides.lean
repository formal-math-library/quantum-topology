/-
The two sides of a Heegaard surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GluedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Strip

/-!
# The two sides of a Heegaard surface

The forms of the lower and of the upper band agree near the surface, so they are one form.

## Main results

* `SeibergWitten.HeegaardPlug.Skeleton.exists_joined_form`: the form.
* `SeibergWitten.HeegaardPlug.Skeleton.mem_interior_iff`: the complement of the lines of a disc.
* `SeibergWitten.HeegaardPlug.Band.saddle_notMem_target`: no line meets a saddle.
* `SeibergWitten.HeegaardPlug.sum_pos_of_reverse`: the sign for the reversed time and orientation.
-/

open Complex Filter Manifold Metric Module Set Topology
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- A form that comes from the surface is the same for the reversed time. -/
theorem pullback_comp_reverseTime {k : ℕ} {f : S × ℝ → M} {q : S × ℝ}
    (hf : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (reverseTime q))
    {τ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    {σ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin k]→L[ℝ] ℝ}
    (h : pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f τ (reverseTime q) =
      pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst σ (reverseTime q)) :
    pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (f ∘ reverseTime) τ q =
      pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst σ q := by
  have hr := (isSmoothChart_reverseTime.isLocalDiffeomorphAt (mem_univ q)).mdifferentiableAt
    (by simp)
  refine (pullback_comp_apply hf hr τ).trans ((pullback_apply_congr h).trans ?_)
  exact (pullback_comp_apply (I'' := 𝓘(ℝ, ℂ)) (g := (Prod.fst : S × ℝ → S))
    (contMDiffAt_fst.mdifferentiableAt (n := ∞) (by simp)) hr σ).symm

variable [IsManifold (𝓡 3) ∞ M] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {o o' : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S} {N N' D D' : Set S}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Each point between the saddles is on a line. -/
theorem Skeleton.mem_target (L : Skeleton o ι a b) {x : M} (hx : L.time x ∈ Ioo 1 2) :
    x ∈ L.line.target := by
  by_contra h
  obtain ⟨i, y, hy, rfl⟩ := L.lower.exists_saddle_eq x ⟨by linarith [hx.1], hx.2⟩ h
  have h1 := L.lower.time_saddle i (0, y) ⟨by simp, hy⟩
  have h2 := hx.1
  rw [h1] at h2
  simp only [norm_zero] at h2
  nlinarith [sq_nonneg y]

/-- The forms of the lower and of the upper band agree near the surface. -/
theorem Skeleton.form_eq (L : Skeleton o ι a b) (lo : Band o L.time L.line a N D μ)
    (up : Band o' (fun x => 3 - L.time x) (reverseTime.trans L.line) b N' D' μ) {x : M}
    (hx : L.time x ∈ Icc (11 / 8) (13 / 8)) : lo.form x = up.form x := by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ L.line.source, L.line q = x :=
    have h := L.mem_target (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨_, L.line.map_target h, L.line.right_inv h⟩
  rw [L.time_line q hq] at hx
  have hl := L.isSmoothChart_line.isLocalDiffeomorphAt hq
  have h1 : q ∈ lo.bend.source := by
    rw [lo.bend_source]
    exact ⟨hq, by linarith [hx.1]⟩
  have h2 : reverseTime q ∈ (reverseTime.trans L.line).source := by
    refine ⟨mem_univ _, ?_⟩
    show reverseTime (reverseTime q) ∈ L.line.source
    rwa [reverseTime_reverseTime]
  have h3 : reverseTime q ∈ up.bend.source := by
    rw [up.bend_source]
    exact ⟨h2, show 1 / 2 < 3 - q.2 by linarith [hx.2]⟩
  have h4 := pullback_comp_reverseTime (f := reverseTime.trans L.line)
    (((isSmoothChart_reverseTime.trans L.isSmoothChart_line).isLocalDiffeomorphAt
      h2).mdifferentiableAt (by simp))
    (up.form_line (reverseTime q) h3 (.inr (show 11 / 8 ≤ 3 - q.2 by linarith [hx.2])))
  have h5 : reverseTime.trans L.line ∘ reverseTime = L.line :=
    funext fun q => congrArg L.line (reverseTime_reverseTime q)
  rw [h5] at h4
  exact eq_of_pullback_eq (hl.mfderivToContinuousLinearEquiv (by simp)).surjective
    ((lo.form_line q h1 (.inr hx.1)).trans h4.symm)


/-- No line meets a saddle. -/
theorem Band.saddle_notMem_target {time : M → ℝ} {line : OpenPartialHomeomorph (S × ℝ) M}
    (B : Band o time line a N D μ) (hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ time)
    (hline : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line)
    (ht : ∀ q ∈ line.source, time (line q) = q.2) (i : Fin g) : B.saddle i 0 ∉ line.target := by
  intro hx
  obtain ⟨q, hq, hqx⟩ : ∃ q ∈ line.source, line q = B.saddle i 0 :=
    ⟨_, line.map_target hx, line.right_inv hx⟩
  have h0 := B.saddle_source i
  have hσ := (B.isSmoothChart_saddle i).isLocalDiffeomorphAt h0
  have hl := hline.isLocalDiffeomorphAt hq
  -- the differential of the time is zero at the saddle
  have h1 (v : ℂ × ℝ) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (B.saddle i 0)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (B.saddle i) 0 v) = (0 : ℝ) := by
    refine (mfderiv_comp_apply (0 : ℂ × ℝ) (hT.mdifferentiable (by simp) _)
      (hσ.mdifferentiableAt (by simp)) v).symm.trans ?_
    have h2 : time ∘ B.saddle i =ᶠ[𝓝 0] fun q => 1 + ‖q.1‖ ^ 2 - q.2 ^ 2 := by
      filter_upwards [(B.saddle i).open_source.mem_nhds h0] with q hq using B.time_saddle i q hq
    refine (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A v) (h2.mfderiv_eq.trans mfderiv_eq_fderiv)).trans
      ((fderiv_saddleTime 0 v).trans (by simp))
  -- but not on a line
  have h2 : (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (B.saddle i 0))
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line q ((0 : ℂ), (1 : ℝ))) = 1 := by
    rw [← hqx]
    refine (mfderiv_comp_apply q (hT.mdifferentiable (by simp) _)
      (hl.mdifferentiableAt (by simp)) ((0 : ℂ), (1 : ℝ))).symm.trans ?_
    have h3 : time ∘ line =ᶠ[𝓝 q] Prod.snd := by
      filter_upwards [line.open_source.mem_nhds hq] with q hq using ht q hq
    refine (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A (0, 1)) h3.mfderiv_eq).trans ?_
    rw [mfderiv_snd]
    rfl
  obtain ⟨v, hv⟩ := (hσ.mfderivToContinuousLinearEquiv (by simp)).surjective
    (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line q ((0 : ℂ), (1 : ℝ)))
  rw [← hv] at h2
  exact zero_ne_one' ℝ ((h1 v).symm.trans h2)

/-- The product is positive if it is positive for the reversed time and orientation. -/
theorem sum_pos_of_reverse {x : M} {time : M → ℝ} (hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) time x)
    {σ : TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = (-o).toFun x →
        0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => 3 - time x) x (v k)) *
          σ ![v (k + 1), v (k + 2)]) (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hv : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) * σ ![v (k + 1), v (k + 2)] := by
  let w : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := v.map (LinearEquiv.neg ℝ)
  have hw (k : Fin 3) : w k = (-1 : ℝ) • v k := (neg_one_smul ℝ (v k)).symm
  have h1 : v.det w = -1 := by
    rw [show ⇑w = fun k => (-1 : ℝ) • v k from funext hw]
    refine (AlternatingMap.map_smul_univ v.det (fun _ => -1) v).trans ?_
    rw [Basis.det_self]
    norm_num
  have h2 := (orientation_reindex_eq_iff (E := EuclideanSpace ℝ (Fin 3))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) w v).not.2 fun h =>
      absurd (h.trans_eq h1) (by norm_num)
  have h3 (u : TangentSpace (𝓡 3) x) : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => 3 - time x) x
      ((-1 : ℝ) • u)) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x u := by
    have h4 := ((hasFDerivAt_id (𝕜 := ℝ) (time x)).const_sub 3).hasMFDerivAt.comp x hT.hasMFDerivAt
    rw [map_smul]
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => (-1 : ℝ) • A u)
      h4.mfderiv).trans ((neg_one_smul ℝ _).trans (neg_neg _))
  have h4 (u v : TangentSpace (𝓡 3) x) : σ ![(-1 : ℝ) • u, (-1 : ℝ) • v] = σ ![u, v] := by
    refine Eq.trans (congrArg σ (funext fun i => ?_))
      ((σ.toAlternatingMap.map_smul_univ (fun _ => -1) ![u, v]).trans ?_)
    · fin_cases i <;> rfl
    · simp
  refine (h w ?_).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  · refine Eq.trans ?_ (Orientation.neg_toFun o x).symm
    rw [← hv]
    exact (Basis.orientation_ne_iff_eq_neg _ _).1 h2
  · rw [hw, hw, hw, h4]
    exact congrArg (· * _) (h3 (v k))


/-- The forms of the lower and of the upper side together. -/
theorem Skeleton.exists_joined_form (L : Skeleton o ι a b) (lo : Band o L.time L.line a N D μ)
    (up : Band o' (fun x => 3 - L.time x) (reverseTime.trans L.line) b N' D' μ)
    {θ₁ θ₂ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h₁ : ∀ x, L.time x < 2 → ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 3) x θ₁) (range (𝓡 3))
      (extChartAt (𝓡 3) x x)) (h₁' : ∀ x, 5 / 8 ≤ L.time x → θ₁ x = lo.form x)
    (h₂ : ∀ x, 3 - L.time x < 2 → ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 3) x θ₂) (range (𝓡 3))
      (extChartAt (𝓡 3) x x)) (h₂' : ∀ x, 5 / 8 ≤ 3 - L.time x → θ₂ x = up.form x) :
    ∃ θ, IsSmoothForm (𝓡 3) θ ∧ (∀ x, L.time x < 13 / 8 → θ x = θ₁ x) ∧
      ∀ x, 11 / 8 < L.time x → θ x = θ₂ x := by
  let θ (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := if L.time x < 3 / 2 then θ₁ x else θ₂ x
  have h (x : M) (h3 : 11 / 8 ≤ L.time x) (h4 : L.time x ≤ 13 / 8) : θ₁ x = θ₂ x :=
    (h₁' x (by linarith)).trans ((L.form_eq lo up ⟨h3, h4⟩).trans (h₂' x (by linarith)).symm)
  have h3 (x : M) (hx : L.time x < 13 / 8) : θ x = θ₁ x := by
    by_cases h3 : L.time x < 3 / 2
    · exact if_pos h3
    · exact (if_neg h3).trans (h x (by linarith) hx.le).symm
  have h4 (x : M) (hx : 11 / 8 < L.time x) : θ x = θ₂ x := by
    by_cases h3 : L.time x < 3 / 2
    · exact (if_pos h3).trans (h x hx.le (by linarith))
    · exact if_neg h3
  have hT := L.contMDiff_time.continuous
  refine ⟨θ, isSmoothForm_of_eventually_eq fun x => ?_, h3, h4⟩
  by_cases hx : L.time x < 13 / 8
  · exact ⟨θ₁, h₁ x (by linarith),
      mem_of_superset ((isOpen_lt hT continuous_const).mem_nhds hx) h3⟩
  · exact ⟨θ₂, h₂ x (by linarith), mem_of_superset ((isOpen_lt continuous_const hT).mem_nhds
      (show 11 / 8 < L.time x by linarith)) h4⟩


omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The interior of the part of the manifold without the lines of a disc. -/
theorem Skeleton.mem_interior_iff [T2Space M] (L : Skeleton o ι a b)
    {c : OpenPartialHomeomorph S ℂ} (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) {C : Set M}
    (hC : ∀ x, L.time x ∈ Ioo (0 : ℝ) 3 → (x ∈ C ↔
      ∀ q ∈ L.line.source, q.1 ∈ c.symm '' ball 0 1 → L.line q ≠ x)) {x : M}
    (hx : L.time x ∈ Ioo (0 : ℝ) 3) : x ∈ interior C ↔
      ∀ q ∈ L.line.source, q.1 ∈ c.symm '' closedBall 0 1 → L.line q ≠ x := by
  have h12 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hs (p : S) (hp : p ∈ c.symm '' closedBall 0 1) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 4) :
      (p, t) ∈ L.line.source := by
    rw [L.line_source]
    exact ⟨notMem_empty p, ht, fun _ i h => disjoint_left.1 (hca i) h (image_mono h12 hp),
      fun _ i h => disjoint_left.1 (hcb i) h (image_mono h12 hp)⟩
  have hT := L.contMDiff_time.continuous
  constructor
  · rintro h ⟨_, t⟩ hq ⟨w, hw, rfl⟩ rfl
    have ht : L.time (L.line (c.symm w, t)) = t := L.time_line _ hq
    rw [ht] at hx
    have h1 : Tendsto (fun s : ℝ => L.line (c.symm (s * w), t)) (𝓝[<] 1)
        (𝓝 (L.line (c.symm w, t))) := by
      have h2 : Tendsto (fun s : ℝ => (s * w : ℂ)) (𝓝 1) (𝓝 w) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact tendsto_nhdsWithin_of_tendsto_nhds ((L.line.continuousAt hq).tendsto.comp
        (((c.continuousAt_symm (hct (h12 hw))).tendsto.comp h2).prodMk_nhds tendsto_const_nhds))
    obtain ⟨s, hs1, hs2⟩ := ((h1.eventually (isOpen_interior.mem_nhds h)).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    have h2 : (s * w : ℂ) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hs2.1.le]
      exact mul_lt_one_of_nonneg_of_lt_one_left hs2.1.le hs2.2 (mem_closedBall_zero_iff.1 hw)
    have h3 := hs _ (mem_image_of_mem c.symm (ball_subset_closedBall h2)) t
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h4 : L.time (L.line (c.symm (s * w), t)) = t := L.time_line _ h3
    exact (hC _ (h4.symm ▸ hx)).1 (interior_subset hs1) _ h3 (mem_image_of_mem c.symm h2) rfl
  · intro h
    let Z := L.line '' ((c.symm '' closedBall 0 1) ×ˢ Icc (L.time x / 2) ((L.time x + 3) / 2))
    have hZ : IsClosed Z := by
      refine IsCompact.isClosed (IsCompact.image_of_continuousOn (IsCompact.prod ?_ isCompact_Icc)
        (L.line.continuousOn.mono ?_))
      · exact (isCompact_closedBall _ _).image_of_continuousOn
          (c.continuousOn_symm.mono (h12.trans hct))
      · rintro ⟨p, t⟩ ⟨hp, ht⟩
        exact hs p hp t ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
    have h1 : x ∉ Z := by
      rintro ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
      exact h _ (hs p hp t ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩) hp rfl
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hZ.isOpen_compl.mem_nhds h1, hT.continuousAt.eventually
      (Ioo_mem_nhds (a := L.time x / 2) (b := (L.time x + 3) / 2) (by linarith [hx.1])
        (by linarith [hx.2]))] with y hy hyt
    refine (hC y ⟨by linarith [hx.1, hyt.1], by linarith [hx.2, hyt.2]⟩).2 ?_
    rintro q hq hqc rfl
    rw [L.time_line q hq] at hyt
    exact hy ⟨q, ⟨image_mono ball_subset_closedBall hqc, Ioo_subset_Icc_self hyt⟩, rfl⟩

end SeibergWitten.HeegaardPlug
