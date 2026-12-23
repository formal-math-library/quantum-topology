/-
Critical points of Sobolev class are gauge equivalent to smooth critical points.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.FlowExists
import Canon.Lemmas.MonopoleFloer.BlownUp.OrderRadius
import Canon.Lemmas.MonopoleFloer.Limits.CoulombRest
import Canon.Lemmas.MonopoleFloer.Limits.Triples
import Canon.Lemmas.MonopoleFloer.Limits.Windows
import Canon.Lemmas.MonopoleFloer.Push.RescaledEquation
import Canon.Lemmas.MonopoleFloer.Push.TripleLimits
import Canon.Lemmas.MonopoleFloer.Sobolev.CoclosedBound
import Canon.Lemmas.MonopoleFloer.Sobolev.GaugeBounds
import Canon.Lemmas.MonopoleFloer.Sobolev.LimitLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.PropertyP.End.OrientedFrame

/-!
# Critical points of Sobolev class

A critical point in the completion of the space of smooth configurations on a closed three-manifold
in the norm of `L²_k`, for `k ≥ 2`, is gauge equivalent to a smooth one.  The point is given by a
Cauchy sequence of smooth configurations along which the gradient tends to zero.

## Main result

* `MonopoleFloer.exists_isCriticalPoint_of_cauchySeq`: **the smooth critical point**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_add_le jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

section Variation

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The variation of the pair of a point is bounded by that of the point. -/
theorem fieldNorm_toPair_variation_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : BlownUp Y}
    (hc : IsConfiguration e c) {V : Tangent Y} (hV : IsSmoothField (V.1, V.2.2)) :
    fieldNorm e 0 (V.1, V.2.1 • c.spinor + (1 + c.radius) • V.2.2) ≤
      (1 + c.radius) * fieldNorm e 0 (V.1, V.2.2) + |V.2.1| := by
  have h1 : IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.1.2⟩
  have h2 : IsSmoothField ((0, V.2.2) : Field Y) := ⟨contMDiff_const, hV.2⟩
  have h3 := fieldNorm_add_le he 0 (isSmoothField_add_smul hV h2 c.radius)
    (isSmoothField_smul h1 V.2.1)
  have h4 := fieldNorm_add_le he 0 hV (isSmoothField_smul h2 c.radius)
  rw [fieldNorm_smul he 0 h2, abs_of_nonneg hc.2.1] at h4
  rw [fieldNorm_smul he 0 h1, fieldNorm_spinor, hc.2.2, Real.sqrt_one, mul_one] at h3
  have h5 : (V.1, V.2.1 • c.spinor + (1 + c.radius) • V.2.2) =
      (V.1, V.2.2) + c.radius • ((0, V.2.2) : Field Y) + V.2.1 • ((0, c.spinor) : Field Y) := by
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd]
    module
  have h6 := mul_le_mul_of_nonneg_left (fieldNorm_snd_le (k := 0) he hV) hc.2.1
  rw [h5]
  linarith

end Variation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y]

section Oriented

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {k : ℕ} (hk : 2 ≤ k) {c : ℕ → BlownUp Y} (hc : ∀ n, IsConfiguration e.toFun (c n))
  (hcc : ∀ r > 0, ∀ᶠ p : ℕ × ℕ in atTop, IsNear e.toFun k r (c p.1) (c p.2))
include hu hu0 hk hc hcc

/-- **A Cauchy sequence in the static Coulomb gauge**: the gauge transformations and the transforms
are Cauchy sequences. -/
theorem exists_coclosed_cauchy : ∃ f : ℕ → Y → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n)) ∧
    (∀ r > 0, ∀ᶠ p : ℕ × ℕ in atTop, jetNorm e.toFun (k + 1) (f p.2 - f p.1) < r) ∧
    (∀ n, orbitAdjoint e.isFrame u 0 (((c n).gauge e.isFrame u
      fun y => Complex.exp (f n y * Complex.I)).form, 0) = 0) ∧
    ∀ r > 0, ∀ᶠ p : ℕ × ℕ in atTop, fieldNorm e.toFun k
      (((c p.2).gauge e.isFrame u fun y => Complex.exp (f p.2 y * Complex.I)).toPair -
        ((c p.1).gauge e.isFrame u fun y => Complex.exp (f p.1 y * Complex.I)).toPair) < r := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨y₀⟩ : Nonempty Y := ConnectedSpace.toNonempty
  choose f hf hf0 hfc using fun n =>
    exists_coclosed_apply_eq_zero (e := e) (b := (c n).form) hu hu0 (hc n).1.1 y₀
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_le_of_coclosed (e := e) hu hu0 j y₀
  have ho {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :=
    isSmoothField_orbitDirection (he := e.isFrame) (u := u) hf hn h0
  have hsub {f g : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) : orbitDirection e.isFrame u 0 (f - g) =
        orbitDirection e.isFrame u 0 f - orbitDirection e.isFrame u 0 g := by
    have h2 := orbitDirection_add_smul (e := e) (u := u) (x := 0) hf hg (-1)
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h2
  have hb (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      ((c n).form - (orbitDirection e.isFrame u 0 (f n)).1) := (hc n).1.1.sub (ho (hf n)).1
  -- the functions
  have h1 : ∀ r > 0, ∀ᶠ p : ℕ × ℕ in atTop,
      jetNorm e.toFun (j + 1 + 1) ((-f p.2) - (-f p.1)) < r := by
    intro r hr
    filter_upwards [hcc (r / (C + 1)) (by positivity)] with p hp
    have h2 := hC ((c p.1).form - (c p.2).form) (f p.1 - f p.2) ((hc p.1).1.1.sub (hc p.2).1.1)
      ((hf p.1).sub (hf p.2)) (by simp [hf0]) (by
        rw [hsub (hf p.1) (hf p.2), Prod.fst_sub, sub_sub_sub_comm,
          orbitAdjoint_zero_sub (hb p.1) (hb p.2), hfc, hfc, sub_zero])
    have h3 := fieldNorm_fst_le (k := j + 1) e.isFrame
      (x := ((c p.2).form - (c p.1).form, (c p.2).spinor - (c p.1).spinor))
      ⟨(hc p.2).1.1.sub (hc p.1).1.1, (hc p.2).1.2.sub (hc p.1).1.2⟩
    have h4 := fieldNorm_sub_comm e.isFrame (x := ((c p.1).form, 0)) (y := ((c p.2).form, 0))
      ⟨(hc p.1).1.1, contMDiff_const⟩ ⟨(hc p.2).1.1, contMDiff_const⟩ (j + 1)
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero] at h4
    rw [neg_sub_neg]
    rw [h4] at h2
    have h5 := mul_le_mul_of_nonneg_left (h3.trans hp.1.le) hC0
    have h6 : C * (r / (C + 1)) < r := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact (h2.trans h5).trans_lt h6
  refine ⟨fun n => -f n, fun n => (hf n).neg, h1, fun n => ?_, fun r hr => ?_⟩
  · have h2 := congrArg Prod.fst (gaugeField_exp (he := e.isFrame) (u := u) (hf n).neg
      ((c n).form, (c n).spinor) 1)
    simp only [one_mul] at h2
    have h3 : (orbitPath e.isFrame u ((c n).form, (c n).spinor) (-f n) 1).1 =
        (c n).form - (orbitDirection e.isFrame u 0 (f n)).1 := by
      refine funext fun y => funext fun i => ?_
      have h4 := frameDeriv_clm_apply e.toFun i (-ContinuousLinearMap.id ℝ ℝ)
        ((hf n).mdifferentiable (by simp) y)
      have h5 : frameDeriv e.toFun i (-f n) y = -frameDeriv e.toFun i (f n) y := h4
      simp only [orbitPath, orbitDirection, Pi.sub_apply, h5]
      ring
    exact (congrArg (fun b => orbitAdjoint e.isFrame u 0 (b, 0)) (h2.trans h3)).trans (hfc n)
  · obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 (hcc 1 one_pos)
    obtain ⟨M, hM⟩ := eventually_atTop_prod_self.1 (h1 1 one_pos)
    set R := fieldNorm e.toFun (j + 1) (c N).toPair
    have h2 (n : ℕ) (hn : N ≤ n) : fieldNorm e.toFun (j + 1) (c n).toPair ≤ 3 * R + 1 := by
      have h3 := (hN N n le_rfl hn).fieldNorm_toPair_le e.isFrame (hc N) (hc n) le_rfl
      have h4 := fieldNorm_add_le e.isFrame (j + 1) (hc N).isSmoothField_toPair
        (isSmoothField_sub (hc n).isSmoothField_toPair (hc N).isSmoothField_toPair)
      rw [add_sub_cancel] at h4
      linarith
    have h3 (n : ℕ) (hn : M ≤ n) : jetNorm e.toFun (j + 1 + 1) (-f n) ≤
        jetNorm e.toFun (j + 1 + 1) (-f M) + 1 := by
      have h4 : jetNorm e.toFun (j + 1 + 1) (-f M + (-f n - -f M)) ≤
          jetNorm e.toFun (j + 1 + 1) (-f M) + jetNorm e.toFun (j + 1 + 1) (-f n - -f M) :=
        jetNorm_add_le e.isFrame (j + 1 + 1) (hf M).neg ((hf n).neg.sub (hf M).neg)
      rw [add_sub_cancel] at h4
      linarith [hM M n le_rfl hn]
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    simp only [toPair_gauge]
    refine eventually_fieldNorm_gaugeField_exp_sub_lt (α := ℕ × ℕ) (he := e.isFrame) hu hu0 hk
      (p := fun p => (c p.1).toPair) (p' := fun p => (c p.2).toPair) (f := fun p => -f p.1)
      (f' := fun p => -f p.2) (R := max (3 * R + 1) (jetNorm e.toFun (j + 1 + 1) (-f M) + 1))
      (fun p => (hc p.1).isSmoothField_toPair) (fun p => (hc p.2).isSmoothField_toPair)
      (fun p => (hf p.1).neg) (fun p => (hf p.2).neg) ?_ (fun r hr => ?_) hr
    · filter_upwards [eventually_ge_atTop (max N M, 0)] with p hp
      exact ⟨(h2 p.1 ((le_max_left _ _).trans hp.1)).trans (le_max_left _ _),
        (h3 p.1 ((le_max_right _ _).trans hp.1)).trans (le_max_right _ _)⟩
    · filter_upwards [hcc (min 1 (r / (6 * R + 4))) (by positivity), h1 r hr,
        eventually_ge_atTop (N, 0)] with p hp hp1 hp2
      refine ⟨(hp.fieldNorm_toPair_le e.isFrame (hc p.1) (hc p.2) (h2 p.1 hp2.1)).trans_lt ?_, hp1⟩
      set ρ := min 1 (r / (6 * R + 4))
      have h4 : 0 < ρ := by positivity
      have h5 : ρ ≤ 1 := min_le_left _ _
      have h6 : ρ ≤ r / (6 * R + 4) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h6
      nlinarith

omit hc hcc in
/-- **The limit of a Cauchy sequence in the static Coulomb gauge** is a smooth critical point, if
the gradient tends to zero in square mean. -/
theorem exists_isCriticalPoint_of_coclosed {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
    {x : ℕ → BlownUp Y} (hx : ∀ n, IsConfiguration e.toFun (x n))
    (hx0 : ∀ n, orbitAdjoint e.isFrame u 0 ((x n).form, 0) = 0)
    (hxc : Tendsto (fun p : ℕ × ℕ => fieldNorm e.toFun k ((x p.2).toPair - (x p.1).toPair)) atTop
      (𝓝 0))
    (hxg : Tendsto (fun n => fieldNorm e.toFun 0 ((blownGradient e.isFrame u q (x n)).1,
      (blownGradient e.isFrame u q (x n)).2.2)) atTop (𝓝 0))
    (hxr : Tendsto (fun n => (blownGradient e.isFrame u q (x n)).2.1) atTop (𝓝 0)) :
    ∃ c₀, IsCriticalPoint e.isFrame u q c₀ ∧
      ∀ r > 0, ∀ᶠ n in atTop, IsNear e.toFun k r c₀ (x n) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨Q, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  have hq0 : q + Q.map 0 = q := by rw [map_zero, add_zero]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let X (n : ℕ) := pairSection e (hx n).isSmoothField_toPair
  have hX (n : ℕ) : extendedSection.symm ⇑(X n) = (0, (x n).toPair) := symm_pairSection _
  have hXr (n : ℕ) : (pairPoint e.toFun (extendedSection.symm ⇑(X n)).2).radius =
      (x n).radius := by rw [hX, pairPoint_toPair (hx n)]
  have hX0 (n : ℕ) : (extendedSection.symm ⇑(X n)).2.2 ≠ 0 :=
    ne_zero_of_radius_pairPoint_nonneg ((hx n).2.1.trans_eq (hXr n).symm)
  -- the limit in the scale
  have h1 : CauchySeq fun n => hT.embed (m + 2) (X n) := by
    obtain ⟨C, hC0, hC⟩ := exists_norm_embed_triple_le hj (m + 2)
    have h0 : fieldNorm e.toFun (m + 2) (0 : Field Y) = 0 := by
      have h3 := fieldNorm_smul e.isFrame (m + 2) (x := 0) ⟨contMDiff_const, contMDiff_const⟩ 0
      rwa [zero_smul, abs_zero, zero_mul] at h3
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
      (by simpa using hxc.const_mul C))
    have h3 := hC (X p.2 - X p.1)
    rw [FrameFields.coe_sub, map_sub extendedSection.symm, hX, hX, Prod.mk_sub_mk, sub_self] at h3
    have h4 : ((fun y _ => (0 : Y → ℝ) y, 0) : Field Y) = 0 := rfl
    rw [h4, h0, zero_add] at h3
    rwa [dist_comm, dist_eq_norm, ← map_sub]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h1
  have hrc : Continuous (orderRadius hT J (m + 2)) :=
    (J.continuous.comp (hT.inclusion ^ (m + 2)).continuous).norm.sub continuous_const
  have hr : 0 ≤ orderRadius hT J (m + 2) y := ge_of_tendsto' ((hrc.tendsto y).comp hy) fun n =>
    ((hx n).2.1.trans_eq (hXr n).symm).trans_eq
      (orderRadius_embed hu0 hF.exists_phase (m + 2) (X n)).symm
  have hJy : J y ≠ 0 := fun h3 => by
    rw [orderRadius, phase_inclusion_pow hF.exists_phase, h3, map_zero, norm_zero] at hr
    linarith
  -- the equation
  choose D hD using fun n => hF.exists_value 0 (X n) (hX0 n)
  simp only [hq0] at hD
  have h2 : Tendsto (fun n => ‖D n‖) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => (x n).radius) atTop (𝓝 (orderRadius hT J (m + 2) y)) :=
      ((hrc.tendsto y).comp hy).congr fun n =>
        (orderRadius_embed hu0 hF.exists_phase (m + 2) (X n)).trans (hXr n)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using ((h3.const_add 1).mul hxg).add hxr.abs)
    have h4 : IsSmoothField ((blownGradient e.isFrame u q (x n)).1,
        (blownGradient e.isFrame u q (x n)).2.2) :=
      isSmoothField_slice (isSmoothFamily_blownGradient hu hu0 hq
        (isSmoothFamily_const (hx n).1) (contDiff_const (c := (x n).radius))).1 (0 : ℝ)
    set V := blownGradient e.isFrame u q (x n)
    have h5 : coulombField e.isFrame u 1 q (extendedSection.symm ⇑(X n)) =
        (0, V.1, V.2.1 • (x n).spinor + (1 + (x n).radius) • V.2.2) := by
      rw [hX]
      refine Prod.ext (funext fun z => ?_) ?_
      · have h6 := congrFun (hx0 n) z
        simp only [coulombField, orbitAdjoint_zero] at h6 ⊢
        simpa [BlownUp.toPair] using h6
      · have h6 : orbitDirection e.isFrame u (x n).toPair (0 : Y → ℝ) = 0 := orbitDirection_zero
        simp only [coulombField, pairPoint_toPair (hx n), h6, add_zero, one_mul, sub_self, zero_mul]
        exact Prod.ext rfl (add_comm _ _)
    refine (norm_le_fieldNorm_of_le (hD n).1 ?_ fun z => ?_).trans
      (fieldNorm_toPair_variation_le e.isFrame (hx n) h4)
    · exact ⟨h4.1, ((V.2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hx n).1.2).add
        (((1 + (x n).radius) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h4.2)⟩
    · rw [h5]
      have h6 : 0 ≤ ∑ k, V.1 z k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
      simp only [Pi.zero_apply]
      linarith
  obtain ⟨w, hw, hwy⟩ := hF.exists_isSmoothLine_of_tendsto hu hu0 (m := m) (ε := 0) isOpen_univ
    (v := fun n _ => X n) (d := fun n _ => D n) (y := fun _ => y)
    (fun n => (X n).contMDiff.comp contMDiff_snd) (fun n _ => hX0 n)
    (fun n t _ z => (hasDerivAt_const t (X n z)).congr_deriv (by
      rw [hq0, ← (hD n).1, sub_self])) (fun t _ => h2.comp tendsto_fst)
    (fun t _ => hy.comp tendsto_fst) (fun _ _ => hJy) isClosed_univ subset_rfl
  have hw0 (t : ℝ) : w t = w 0 :=
    hT.embed_injective (m + 2) ((hwy t (mem_univ t)).trans (hwy 0 (mem_univ 0)).symm)
  have hwr : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(w 0)).2).radius := by
    rwa [← orderRadius_embed hu0 hF.exists_phase (m + 2), hwy 0 (mem_univ 0)]
  have h3 : coulombField e.isFrame u 1 q (extendedSection.symm ⇑(w 0)) = 0 := by
    refine (map_eq_zero_iff _ extendedSection.injective).1 (funext fun z => ?_)
    have h4 := hw.hasDerivAt 0 z (mem_univ 0)
    simp only [hw0, hq0] at h4
    exact neg_eq_zero.1 (h4.unique (hasDerivAt_const 0 _))
  obtain ⟨-, h5, -⟩ := (coulombField_eq_zero_iff hu hu0 hq hwr).1 h3
  refine ⟨_, h5, fun r hr => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_fieldNorm_triple_le hj (m + 2)
  set c₀ := pairPoint e.toFun (extendedSection.symm ⇑(w 0)).2
  set R := fieldNorm e.toFun (m + 2) c₀.toPair
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have h6 : Tendsto (fun n => C * ‖hT.embed (m + 2) (X n) - y‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hy).const_mul C
  filter_upwards [h6.eventually_lt_const (show 0 < r / (2 + R) by positivity)] with n hn
  have h7 := (hC (X n - w 0)).2
  rw [FrameFields.coe_sub, map_sub extendedSection.symm, hX, map_sub, hwy 0 (mem_univ 0)] at h7
  have h8 : c₀.toPair = (extendedSection.symm ⇑(w 0)).2 :=
    toPair_pairPoint e.isFrame (isSmoothExtended_symm (w 0).contMDiff).2
      (ne_zero_of_radius_pairPoint_nonneg hwr)
  have h9 := isNear_of_toPair (r := r / (2 + R)) (m := m + 2) e.isFrame h5.1 (hx n)
    (by rw [h8]; exact h7.trans_lt hn) le_rfl
  rwa [mul_div_cancel₀ r (by positivity)] at h9

end Oriented

/-- **Critical points of Sobolev class are gauge equivalent to smooth ones.**  Let `c n` be a Cauchy
sequence of smooth configurations in the norm of `L²_k` along which the gradient tends to zero in
square mean.  After gauge transformations `exp (i f n)`, where `f n` is a Cauchy sequence in
`L²_{k+1}`, it converges in `L²_k` to a smooth critical point. -/
theorem exists_isCriticalPoint_of_cauchySeq {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {q : Field Y → Field Y} (hq : IsTame he u q) {k : ℕ} (hk : 2 ≤ k) {c : ℕ → BlownUp Y}
    (hc : ∀ n, IsConfiguration e (c n))
    (hcc : Tendsto (fun p : ℕ × ℕ => fieldNorm e k ((c p.2).form - (c p.1).form,
      (c p.2).spinor - (c p.1).spinor)) atTop (𝓝 0)) (hcr : CauchySeq fun n => (c n).radius)
    (hg : Tendsto (fun n => fieldNorm e 0 ((blownGradient he u q (c n)).1,
      (blownGradient he u q (c n)).2.2)) atTop (𝓝 0))
    (hgr : Tendsto (fun n => (blownGradient he u q (c n)).2.1) atTop (𝓝 0)) :
    ∃ (c₀ : BlownUp Y) (f : ℕ → Y → ℝ), IsCriticalPoint he u q c₀ ∧
      (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n)) ∧
      Tendsto (fun p : ℕ × ℕ => jetNorm e (k + 1) (f p.2 - f p.1)) atTop (𝓝 0) ∧
      Tendsto (fun n => fieldNorm e k
        (((c n).gauge he u fun y => Complex.exp (f n y * Complex.I)).form - c₀.form,
          ((c n).gauge he u fun y => Complex.exp (f n y * Complex.I)).spinor - c₀.spinor)) atTop
            (𝓝 0) ∧
      Tendsto (fun n => (c n).radius) atTop (𝓝 c₀.radius) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction he u hu hu0
  have key {α : Type} {l : Filter α} {f : α → ℝ} (hf : ∀ p, 0 ≤ f p) :
      Tendsto f l (𝓝 0) ↔ ∀ r > 0, ∀ᶠ p in l, f p < r := by
    refine ⟨fun h r hr => h.eventually_lt_const hr, fun h => Metric.tendsto_nhds.2 fun r hr =>
      (h r hr).mono fun p hp => ?_⟩
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (hf p)]
  obtain ⟨f, hf, hfc, hf0, hff⟩ := exists_coclosed_cauchy (e := e) hu hu0 hk hc fun r hr => by
    have h1 := cauchySeq_iff_tendsto_dist_atTop_0.1 hcr
    filter_upwards [hcc.eventually_lt_const hr, h1.eventually_lt_const hr] with p hp hp'
    exact ⟨hp, by rwa [dist_comm] at hp'⟩
  have hfg (n : ℕ) : (fun y => Complex.exp (f n y * Complex.I)) ∈ gaugeGroup Y := by
    simpa using exp_mem_gaugeGroup (hf n) 1
  have h1 (n : ℕ) := blownGradient_gauge hu hu0 hq (hfg n) (hc n).1
  have h2 (n : ℕ) := fieldNorm_zero_turnField (he := he) hu0 (hfg n)
    ((blownGradient he u q (c n)).1, (blownGradient he u q (c n)).2.2)
  obtain ⟨c₀, h3, h4⟩ := exists_isCriticalPoint_of_coclosed (e := e) hu hu0 hk hq
    (fun n => (hc n).gauge hn (hfg n) hu0) hf0 ((key fun _ => Real.sqrt_nonneg _).2 hff)
    (hg.congr fun n => by rw [h1, ← h2]; rfl) (hgr.congr fun n => by rw [h1]; rfl)
  exact ⟨c₀, f, h3, hf, (key fun _ => jetNorm_nonneg _ _).2 hfc,
    (key fun _ => Real.sqrt_nonneg _).2 fun r hr => (h4 r hr).mono fun n hn => hn.1,
    Metric.tendsto_nhds.2 fun r hr => (h4 r hr).mono fun n hn => hn.2⟩

end MonopoleFloer
