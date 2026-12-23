import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceManifold
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A depth function on a Seifert surface

There is a smooth function of space below `1` that on the surface is non-negative, vanishes
exactly on the link, and grows at a positive rate on entering the surface across the link.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Matrix Topology
open Set Filter Topology

namespace Canon.SeifertSurface

/-- A function whose values on a line are non-negative just to the right of a zero has
non-negative derivative there along the line. -/
lemma fderiv_apply_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {A : E →L[ℝ] ℝ} {a v : E} (h : HasFDerivAt f A a) (h0 : f a = 0)
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f (a + t • v)) : 0 ≤ A v := by
  have hl : HasDerivAt (fun t : ℝ => f (a + t • v)) (A v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := f) 0 (by simpa using h) ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hl).mono_left
    (nhdsWithin_mono _ fun t ht => (ne_of_gt (Set.mem_Ioi.1 ht)))) ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t ht hpos
  simp only [slope_def_field, zero_smul, add_zero, h0, sub_zero]
  exact div_nonneg ht (le_of_lt hpos)

/-- A function that vanishes on a line just to the right of a point has zero derivative there
along the line. -/
lemma fderiv_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {A : E →L[ℝ] ℝ} {a v : E} (h : HasFDerivAt f A a) (h0 : f a = 0)
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (a + t • v) = 0) : A v = 0 := by
  refine le_antisymm ?_ (fderiv_apply_nonneg h h0 (hev.mono fun t ht => ht.ge))
  have := fderiv_apply_nonneg h.neg (by simp [h0]) (hev.mono fun t ht => by
    simp [ht] : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ -f (a + t • v))
  simpa using this

variable {L : Link} (F : SeifertSurface L)

/-- On entering the surface across the link the height of any flattening chart grows at a
positive rate. -/
lemma IsSliceChart.height_deriv_pos {F : SeifertSurface L} {e e' : OpenPartialHomeomorph
    (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (he : F.IsSliceChart e) (he' : F.IsSliceChart e') {p : (EuclideanSpace ℝ (Fin 3))} (hp : p ∈
        L.image)
    (hpe : p ∈ e.source) (hpe' : p ∈ e'.source) :
    0 < fderiv ℝ (fun u => e' (e.symm u) 0) (e p) (EuclideanSpace.single 0 1) := by
  have hpF := F.image_subset hp
  obtain ⟨M, hM, hdet, -⟩ := he.hasFDerivAt_transition he' (e.map_source hpe)
    (by rwa [e.left_inv hpe])
  have hc : ∀ i : Fin 3, HasFDerivAt (fun u => e' (e.symm u) i)
      ((EuclideanSpace.proj i).comp M) (e p) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (e p) hM
  have ha0 : e p 0 = 0 := (he.mem_image_iff hpe hpF).1 hp
  have ha2 : e p 2 = 0 := ((he.mem_iff p hpe).1 hpF).1
  have hF' := (he'.mem_iff p hpe').1 hpF
  have hp0 : e' (e.symm (e p)) 0 = 0 := by
    rw [e.left_inv hpe]; exact (he'.mem_image_iff hpe' hpF).1 hp
  have hp2 : e' (e.symm (e p)) 2 = 0 := by rw [e.left_inv hpe]; exact hF'.1
  have hev : ∀ j : Fin 3, j ≠ 2 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let u := e p + t • EuclideanSpace.single j (1 : ℝ)
      e.symm u ∈ e'.source ∧ e.symm u ∈ F.carrier ∧ (j ≠ 0 → e.symm u ∈ L.image) := by
    intro j hj
    have hl : Continuous fun t : ℝ => e p + t • EuclideanSpace.single j (1 : ℝ) := by fun_prop
    have h1 := (hl.tendsto' 0 (e p) (by simp)).eventually
      (Filter.Eventually.and (e.open_target.mem_nhds (e.map_source hpe))
        ((e.continuousAt_symm (e.map_source hpe)).preimage_mem_nhds
          (e'.open_source.mem_nhds (by rwa [e.left_inv hpe]))))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht0
    have hs := e.map_target ht.1
    have hmem : e.symm (e p + t • EuclideanSpace.single j (1 : ℝ)) ∈ F.carrier := by
      rw [he.mem_iff _ hs, e.right_inv ht.1]
      refine ⟨by simp [ha2, hj.symm], ?_⟩
      by_cases h : j = 0
      · subst h; simpa [ha0] using (le_of_lt ht0)
      · simp [ha0, Ne.symm h]
    refine ⟨ht.2, hmem, fun h => ?_⟩
    rw [he.mem_image_iff hs hmem, e.right_inv ht.1]
    simp [ha0, h.symm]
  have h20 := fderiv_apply_eq_zero (hc 2) hp2
    ((hev 0 (by decide)).mono fun t ht => ((he'.mem_iff _ ht.1).1 ht.2.1).1)
  have h21 := fderiv_apply_eq_zero (hc 2) hp2
    ((hev 1 (by decide)).mono fun t ht => ((he'.mem_iff _ ht.1).1 ht.2.1).1)
  have h01 := fderiv_apply_eq_zero (hc 0) hp0
    ((hev 1 (by decide)).mono fun t ht => (he'.mem_image_iff ht.1 ht.2.1).1 (ht.2.2 (by decide)))
  have h00 := fderiv_apply_nonneg (hc 0) hp0
    ((hev 0 (by decide)).mono fun t ht => ((he'.mem_iff _ ht.1).1 ht.2.1).2)
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h20 h21 h01 h00
  rw [(hc 0).fderiv]
  refine lt_of_le_of_ne h00 fun h => hdet.ne' ?_
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h
  rw [det_three, Matrix.det_fin_three]
  simp [h20, h21, h01, ← h]

/-- A depth for the surface: a smooth function below `1`, non-negative on the surface and zero
there exactly on the link, increasing at a positive rate into the surface from the link. -/
theorem exists_depth :
    ∃ ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ p, ρ p < 1) ∧ (∀ p ∈ F.carrier, 0 ≤
        ρ p) ∧
      (∀ p ∈ F.carrier, ρ p = 0 ↔ p ∈ L.image) ∧
      ∀ e, F.IsSliceChart e → ∀ p ∈ L.image, p ∈ e.source →
        0 < fderiv ℝ (ρ ∘ e.symm) (e p) (EuclideanSpace.single 0 1) := by
  choose E hE hxE hEimage hEpos using fun x : F.carrier => F.exists_sliceChart x.2
  have hR : ∀ x : F.carrier, ∃ χ : ContDiffBump (x.1 : (EuclideanSpace ℝ (Fin 3))),
      Metric.closedBall x.1 χ.rOut ⊆
      (E x).source := fun x => by
    obtain ⟨R, hR, hsub⟩ :=
      (Metric.nhds_basis_closedBall).mem_iff.1 ((E x).open_source.mem_nhds (hxE x))
    exact ⟨⟨R / 2, R, half_pos hR, half_lt_self hR⟩, hsub⟩
  choose χ hχ using hR
  obtain ⟨T, hT⟩ := F.isCompact.elim_finite_subcover (fun x : F.carrier => Metric.ball x.1 (χ
      x).rIn)
    (fun x => Metric.isOpen_ball)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (χ _).rIn_pos⟩
  set ψ : F.carrier → (EuclideanSpace ℝ (Fin 3)) → ℝ := fun x y => χ x y * E x y 0
  have hout : ∀ x y, y ∉ (E x).source → ψ x =ᶠ[𝓝 y] 0 := fun x y hy => by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
      (fun h => hy (hχ x h))] with z hz
    simp only [ψ, Pi.zero_apply]
    rw [(χ x).zero_of_le_dist (le_of_not_ge fun h => hz h), zero_mul]
  have hψ : ∀ x, ContDiff ℝ ∞ (ψ x) := fun x => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ (E x).source
    · exact (χ x).contDiffAt.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin
        3)).contDiff.contDiffAt).comp
        (f := E x) y ((hE x).smooth.contDiffAt ((E x).open_source.mem_nhds hy)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x y hy)
  have hnn : ∀ x, ∀ p ∈ F.carrier, 0 ≤ ψ x p := fun x p hp => by
    by_cases h : p ∈ (E x).source
    · exact mul_nonneg (χ x).nonneg (((hE x).mem_iff p h).1 hp).2
    · exact ((hout x p h).eq_of_nhds).ge
  have hzero : ∀ x, ∀ p ∈ L.image, ψ x p = 0 := fun x p hp => by
    by_cases h : p ∈ (E x).source
    · simp only [ψ, ((hE x).mem_image_iff h (F.image_subset hp)).1 hp, mul_zero]
    · exact (hout x p h).eq_of_nhds
  set f : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun p => ∑ x ∈ T, ψ x p
  have hf : ContDiff ℝ ∞ f := ContDiff.sum fun x _ => hψ x
  have hcov : ∀ p ∈ F.carrier, ∃ x ∈ T, p ∈ (E x).source ∧ χ x p = 1 := fun p hp => by
    obtain ⟨x, hx, hp'⟩ := mem_iUnion₂.1 (hT hp)
    exact ⟨x, hx, hχ x (Metric.closedBall_subset_closedBall (χ x).rIn_lt_rOut.le
        (Metric.ball_subset_closedBall hp')),
      (χ x).one_of_mem_closedBall (Metric.ball_subset_closedBall hp')⟩
  have hfz : ∀ p ∈ F.carrier, f p = 0 ↔ p ∈ L.image := fun p hp => by
    refine ⟨fun h => ?_, fun h => Finset.sum_eq_zero fun x _ => hzero x p h⟩
    obtain ⟨x, hx, hxs, h1⟩ := hcov p hp
    have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn y p hp).1 h x hx
    simp only [ψ, h1, one_mul] at this
    exact ((hE x).mem_image_iff hxs hp).2 this
  have hden : ∀ p, (0 : ℝ) < 1 + f p ^ 2 := fun p => by positivity
  refine ⟨fun p => f p / (1 + f p ^ 2), hf.div (contDiff_const.add (hf.pow 2))
    fun p => (hden p).ne', fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun e he p hp hpe => ?_⟩
  · rw [div_lt_one (hden p)]
    nlinarith [sq_nonneg (f p - 1 / 2)]
  · exact div_nonneg (Finset.sum_nonneg fun x _ => hnn x p hp) (hden p).le
  · rw [div_eq_zero_iff, or_iff_left (hden p).ne']
    exact hfz p hp
  have hpF := F.image_subset hp
  have ha := e.map_source hpe
  have hs : DifferentiableAt ℝ e.symm (e p) :=
    (he.smooth_symm.contDiffAt (e.open_target.mem_nhds ha)).differentiableAt (by simp)
  have hd : ∀ x, HasFDerivAt (ψ x ∘ e.symm)
      (fderiv ℝ (ψ x ∘ e.symm) (e p)) (e p) := fun x =>
    (((hψ x).differentiable (by simp) _).comp (e p) hs).hasFDerivAt
  have hfd : HasFDerivAt (f ∘ e.symm) (∑ x ∈ T, fderiv ℝ (ψ x ∘ e.symm) (e p)) (e p) := by
    rw [show f ∘ e.symm = ∑ x ∈ T, (ψ x ∘ e.symm) from funext fun u => by simp [f]]
    exact HasFDerivAt.sum fun x _ => hd x
  have hval : f (e.symm (e p)) = 0 := by rw [e.left_inv hpe]; exact (hfz p hpF).2 hp
  have hq : HasFDerivAt ((fun p => f p / (1 + f p ^ 2)) ∘ e.symm)
      (∑ x ∈ T, fderiv ℝ (ψ x ∘ e.symm) (e p)) (e p) := by
    have h1 : HasDerivAt (fun s : ℝ => s / (1 + s ^ 2)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).fun_div ((hasDerivAt_id (0 : ℝ)).fun_pow 2 |>.const_add
          1)
        (by simp))
    have h2 := (h1.comp_hasFDerivAt_of_eq (e p) hfd hval.symm)
    rw [one_smul] at h2
    exact h2
  rw [hq.fderiv, sum_apply]
  have hterm : ∀ x, p ∈ (E x).source → fderiv ℝ (ψ x ∘ e.symm) (e p) (EuclideanSpace.single 0 1)
      = χ x p * fderiv ℝ (fun u => E x (e.symm u) 0) (e p) (EuclideanSpace.single 0 1) := by
    intro x hx
    have h1 : DifferentiableAt ℝ (fun u => χ x (e.symm u)) (e p) :=
      ((χ x).contDiff.differentiable (n := ∞) (by simp) _).comp (e p) hs
    have h2 : DifferentiableAt ℝ (fun u => E x (e.symm u) 0) (e p) := by
      obtain ⟨M, hM, -, -⟩ := he.hasFDerivAt_transition (hE x) ha (by rwa [e.left_inv hpe])
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp (e p) hM).differentiableAt
    rw [show ψ x ∘ e.symm = fun u => χ x (e.symm u) * E x (e.symm u) 0 from rfl,
      (h1.hasFDerivAt.fun_mul h2.hasFDerivAt).fderiv]
    simp [e.left_inv hpe, ((hE x).mem_image_iff hx hpF).1 hp]
  refine Finset.sum_pos' (fun x _ => ?_) ?_
  · by_cases hx : p ∈ (E x).source
    · rw [hterm x hx]
      exact mul_nonneg (χ x).nonneg (he.height_deriv_pos (hE x) hp hpe hx).le
    · have : ψ x ∘ e.symm =ᶠ[𝓝 (e p)] 0 :=
        (e.continuousAt_symm ha).eventually (p := fun z => ψ x z = (0 : (EuclideanSpace ℝ (Fin 3))
            → ℝ) z)
          (by rw [e.left_inv hpe]; exact hout x p hx)
      simp [this.fderiv_eq]
  · obtain ⟨x, hx, hxs, h1⟩ := hcov p hpF
    refine ⟨x, hx, ?_⟩
    rw [hterm x hxs, h1, one_mul]
    exact he.height_deriv_pos (hE x) hp hpe hxs

end Canon.SeifertSurface
