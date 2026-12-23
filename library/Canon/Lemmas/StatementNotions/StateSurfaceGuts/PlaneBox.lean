/-
Crossing boxes of a plane diagram, seen in the plane, and their continuation to larger charts.
-/
import Canon.Knot.StateSurface
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Crossing boxes in the plane

In a crossing box of a plane diagram the curves are the two axes of the square.  A curve leaves the
box at a regular point, where it is the graph of a function in the chart of the box; a shear makes
the graph straight, and so the box is the restriction of an open embedding of the whole plane for
which the curves of the diagram are the two axes.

## Main definition

* `StatementNotions.StateSurfaceGuts.IsPlaneBox`

## Main results

* `StatementNotions.StateSurfaceGuts.eventually_param`: parameters of nearby points of a diagram.
* `StatementNotions.StateSurfaceGuts.IsPlaneBox.exists_chart`: the larger chart.
-/

open Set Metric Topology Filter Diagram Diagram.PlaneDiagram
open scoped ContDiff

namespace StatementNotions.StateSurfaceGuts

variable {n : ℕ}

/-- A periodic condition on the parameters that holds near all parameters of a point holds for all
parameters of the points nearby. -/
theorem eventually_param (D : PlaneDiagram n) {P : Fin n → ℝ → Prop}
    (hper : ∀ i (k : ℤ) t, P i (t + k * (2 * Real.pi)) → P i t) {y : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i t, D i t = y → ∀ᶠ u in 𝓝 t, P i u) :
    ∀ᶠ z in 𝓝 y, ∀ i t, D i t = z → P i t := by
  refine eventually_all.2 fun i => ?_
  have hK : IsCompact (Icc 0 (2 * Real.pi) ∩ (interior {t | P i t})ᶜ) :=
    isCompact_Icc.inter_right isOpen_interior.isClosed_compl
  filter_upwards [(hK.image (D.contDiff i).continuous).isClosed.isOpen_compl.mem_nhds (by
    rintro ⟨t, ht, hty⟩
    exact ht.2 (mem_interior_iff_mem_nhds.2 (h i t hty)))] with z hz t ht
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
  rw [zsmul_eq_mul, zero_add] at hk
  refine hper i k t (interior_subset (not_not.1 fun hn => hz ⟨_, ⟨Ico_subset_Icc_self hk, hn⟩, ?_⟩))
  rw [(D.periodic i).int_mul k t, ht]

/-- The part of a crossing box that is seen in the plane. -/
structure IsPlaneBox (D : PlaneDiagram n) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The box is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The box is one-to-one on the square. -/
  injOn : InjOn φ square
  /-- The box keeps the orientation. -/
  det_pos : ∀ p ∈ square, 0 < planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1))
  /-- The curves of the diagram are the axes of the square. -/
  mem_iff : ∀ p ∈ square, φ p ∈ (⋃ i, range (D i)) ↔ p.1 = 0 ∨ p.2 = 0
  /-- Only the centre may be a crossing. -/
  notMem : ∀ p ∈ square, p ≠ 0 → φ p ∉ D.crossings

variable {D : PlaneDiagram n} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The derivative of a box is invertible and keeps the orientation. -/
theorem IsPlaneBox.exists_equiv (hφ : IsPlaneBox D φ) {p : ℝ × ℝ} (hp : p ∈ square) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasStrictFDerivAt φ (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) p ∧
        0 < planeDet (A (1, 0)) (A (0, 1)) := by
  have hdet := hφ.det_pos p hp
  set B := fderiv ℝ φ p with hB
  have hBv : ∀ v, B v = v.1 • B (1, 0) + v.2 • B (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hinj : Function.Injective B := (injective_iff_map_eq_zero B).2 fun v hv => by
    have h1 := hBv v
    rw [hv] at h1
    have h2 := congrArg (fun w => w 0) h1
    have h3 := congrArg (fun w => w 1) h1
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2 h3
    rw [planeDet] at hdet
    refine Prod.ext ?_ ?_
    · refine (mul_eq_zero.1 (?_ : v.1 * _ = 0)).resolve_right hdet.ne'
      linear_combination B (0, 1) 0 * h3 - B (0, 1) 1 * h2
    · refine (mul_eq_zero.1 (?_ : v.2 * _ = 0)).resolve_right hdet.ne'
      linear_combination B (1, 0) 1 * h2 - B (1, 0) 0 * h3
  refine ⟨(LinearMap.linearEquivOfInjective (B : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hinj
    (by simp)).toContinuousLinearEquiv, ?_, hdet⟩
  exact (hφ.contDiff.contDiffAt.hasStrictFDerivAt (by simp))

/-- Where an axis leaves a box the picture is, in the chart, the graph of a small function that
vanishes in the box. -/
private theorem IsPlaneBox.exists_graph (hφ : IsPlaneBox D φ) :
    ∃ γ : ℝ → ℝ, Continuous γ ∧ (∀ s ≤ 1, γ s = 0) ∧ (∀ s, |γ s| ≤ 1 / 4) ∧
      ∀ᶠ p in 𝓝 ((1 : ℝ), (0 : ℝ)), φ p ∈ (⋃ i, range (D i)) ↔ p.2 = γ p.1 := by
  have he : ((1 : ℝ), (0 : ℝ)) ∈ square := by simp [square]
  obtain ⟨A, hA, hdet⟩ := hφ.exists_equiv he
  set e := hA.toOpenPartialHomeomorph φ with he'
  have hes : ((1 : ℝ), (0 : ℝ)) ∈ e.source := hA.mem_toOpenPartialHomeomorph_source
  have het : φ (1, 0) ∈ e.target := hA.image_mem_toOpenPartialHomeomorph_target
  have heφ : ∀ p, e p = φ p := fun p => rfl
  obtain ⟨i, t₀, ht₀⟩ := mem_iUnion.1 ((hφ.mem_iff _ he).2 (.inr rfl))
  set q : ℝ → ℝ × ℝ := fun t => e.symm (D i t) with hq
  have hq0 : q t₀ = (1, 0) := by
    simp only [hq, ht₀]
    exact e.left_inv hes
  have hd : HasStrictDerivAt q (A.symm (deriv (D i) t₀)) t₀ :=
    hA.to_localInverse.comp_hasStrictDerivAt_of_eq t₀
      ((D.contDiff i).contDiffAt.hasStrictDerivAt (by simp)) ht₀.symm
  -- near the exit the picture is one arc of one curve
  have hloc : ∀ N ∈ 𝓝 t₀, ∀ᶠ p in 𝓝 ((1 : ℝ), (0 : ℝ)),
      φ p ∈ (⋃ i, range (D i)) → ∃ u ∈ N, q u = p := by
    intro N hN
    have := eventually_param D (y := φ (1, 0))
      (P := fun j t => j = i ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ N) ?_ ?_
    · filter_upwards [hA.continuousAt.eventually this, e.open_source.mem_nhds hes] with p hp hps h
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
      obtain ⟨rfl, k, hk⟩ := hp j t ht
      refine ⟨_, hk, ?_⟩
      simp only [hq, (D.periodic j).int_mul k t, ht]
      exact e.left_inv hps
    · rintro j k t ⟨rfl, m, hm⟩
      refine ⟨rfl, k + m, ?_⟩
      push_cast
      rwa [add_mul, ← add_assoc]
    · intro j t ht
      obtain ⟨rfl, k, hk⟩ : SameParam j i t t₀ := by
        by_contra hne
        exact hφ.notMem _ he (by simp) ⟨j, i, t, t₀, ht, ht₀, hne⟩
      have : Tendsto (fun u : ℝ => u + ((-k : ℤ) : ℝ) * (2 * Real.pi)) (𝓝 t) (𝓝 t₀) :=
        Continuous.tendsto' (by fun_prop) _ _ (by push_cast; linarith)
      filter_upwards [this hN] with u hu using ⟨rfl, -k, hu⟩
  have hline : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 1) (𝓝 (1, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hin : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Icc (-1 : ℝ) 1 ∧ φ (s, 0) ∈ ⋃ i, range (D i) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with s hs
    have hs' : s ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hs
    exact ⟨hs', (hφ.mem_iff _ ⟨hs', by norm_num⟩).2 (.inr rfl)⟩
  set v := A.symm (deriv (D i) t₀) with hv
  have hd1 : HasStrictDerivAt (fun t => (q t).1) v.1 t₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.comp_hasStrictDerivAt t₀ hd
  have hd2 : HasStrictDerivAt (fun t => (q t).2) v.2 t₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.comp_hasStrictDerivAt t₀ hd
  have hv2 : v.2 = 0 := by
    by_contra hv2
    have hN := eventually_nhdsWithin_iff.1 (hd2.hasDerivAt.eventually_ne (c := (0 : ℝ)) hv2)
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ :=
      ((hin.and (nhdsWithin_le_nhds (hline.eventually (hloc _ hN)))).and
        self_mem_nhdsWithin).exists
    obtain ⟨u, hu, hus⟩ := h2 h1.2
    have hu0 : u = t₀ := by_contra fun h => hu h (by rw [hus])
    rw [hu0, hq0] at hus
    exact h3.ne (congrArg Prod.fst hus).symm
  have hv1 : v.1 ≠ 0 := fun hv1 => D.deriv_ne_zero i t₀ (A.symm.injective (by
    rw [map_zero]
    exact Prod.ext hv1 hv2))
  set f := (hd1.hasStrictFDerivAt_equiv hv1).toOpenPartialHomeomorph with hf
  have hfs : t₀ ∈ f.source := (hd1.hasStrictFDerivAt_equiv hv1).mem_toOpenPartialHomeomorph_source
  have hfq : ∀ t, f t = (q t).1 := fun t => rfl
  have hf1 : f t₀ = 1 := by rw [hfq, hq0]
  have hft : (1 : ℝ) ∈ f.target := hf1 ▸ f.map_source hfs
  have hf1' : f.symm 1 = t₀ := by rw [← hf1, f.left_inv hfs]
  set γ : ℝ → ℝ := fun s => (q (f.symm s)).2 with hγ
  have hγ1 : γ 1 = 0 := by rw [hγ]; simp only [hf1', hq0]
  have hDf : ∀ s ∈ f.target, ContinuousAt (D i ∘ f.symm) s := fun s hs =>
    (D.contDiff i).continuous.continuousAt.comp (f.continuousAt_symm hs)
  have hdom : ∀ᶠ s in 𝓝 (1 : ℝ), s ∈ f.target ∧ D i (f.symm s) ∈ e.target :=
    (f.open_target.eventually_mem hft).and ((hDf 1 hft).eventually_mem (e.open_target.mem_nhds (by
      rwa [Function.comp_apply, hf1', ht₀])))
  have hcont : ∀ᶠ s in 𝓝 (1 : ℝ), ContinuousAt γ s := hdom.mono fun s hs =>
    continuous_snd.continuousAt.comp
      (ContinuousAt.comp (f := D i ∘ f.symm) (e.continuousAt_symm hs.2) (hDf s hs.1))
  have hfst : Tendsto Prod.fst (𝓝 ((1 : ℝ), (0 : ℝ))) (𝓝 1) := continuous_fst.tendsto _
  have hgr : ∀ᶠ p in 𝓝 ((1 : ℝ), (0 : ℝ)), φ p ∈ (⋃ i, range (D i)) ↔ p.2 = γ p.1 := by
    filter_upwards [hloc _ (f.open_source.mem_nhds hfs), hfst.eventually hdom] with p h1 h2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := h1 h
      simp only [hγ]
      rw [← hfq, f.left_inv hu]
    · have h3 : q (f.symm p.1) = p := Prod.ext (by rw [← hfq, f.right_inv h2.1]) h.symm
      have h4 : φ (q (f.symm p.1)) = D i (f.symm p.1) := e.right_inv h2.2
      exact mem_iUnion.2 ⟨i, f.symm p.1, by rw [← h4, h3]⟩
  have hsmall : ∀ᶠ s in 𝓝 (1 : ℝ), |γ s| ≤ 1 / 4 := by
    have := hcont.self_of_nhds.abs.eventually_lt_const (u := 1 / 4) (by norm_num [hγ1])
    exact this.mono fun s hs => hs.le
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.eventually_iff.1 (hcont.and hsmall)
  have hmem : ∀ s : ℝ, max 1 (min (1 + δ) s) ∈ closedBall (1 : ℝ) δ := fun s => by
    rw [mem_closedBall, Real.dist_eq, abs_of_nonneg (by simp)]
    have : max 1 (min (1 + δ) s) ≤ 1 + δ := max_le (by linarith) (min_le_left _ _)
    linarith
  refine ⟨fun s => γ (max 1 (min (1 + δ) s)), ?_, fun s hs => ?_, fun s => (hball (hmem s)).2, ?_⟩
  · exact ContinuousOn.comp_continuous (g := γ) (s := closedBall 1 δ)
      (fun s hs => (hball hs).1.continuousWithinAt) (by fun_prop) hmem
  · simp only
    rw [max_eq_left ((min_le_right _ _).trans hs), hγ1]
  · have hin' := hline.eventually hgr
    filter_upwards [hgr, hfst.eventually hin', hfst.eventually (Ioo_mem_nhds
      (by norm_num : (-1 : ℝ) < 1) (by linarith : 1 < 1 + δ))] with p h1 h2 h3
    rw [h1, min_eq_right h3.2.le]
    rcases le_total 1 p.1 with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, hγ1]
      exact h2.1 ((hφ.mem_iff (p.1, 0) ⟨⟨h3.1.le, h⟩, by norm_num⟩).2 (.inr rfl)) ▸ Iff.rfl

/-- A quarter turn of a box is a box. -/
private theorem IsPlaneBox.turn (hφ : IsPlaneBox D φ) : IsPlaneBox D fun p => φ (-p.2, p.1) := by
  let R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hR : ∀ {p : ℝ × ℝ}, p ∈ square → R p ∈ square := fun {p} hp =>
    ⟨⟨neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩, hp.1⟩
  have hRi : ∀ {p p' : ℝ × ℝ}, R p = R p' → p = p' := fun h =>
    Prod.ext (congrArg Prod.snd h) (neg_injective (congrArg Prod.fst h))
  refine ⟨hφ.contDiff.comp R.contDiff, fun p hp p' hp' h => hRi (hφ.injOn (hR hp) (hR hp') h),
    fun p hp => ?_, fun p hp => (hφ.mem_iff _ (hR hp)).trans ?_, fun p hp h0 => ?_⟩
  · have hd : fderiv ℝ (φ ∘ R) p = (fderiv ℝ φ (R p)).comp R := by
      rw [fderiv_comp p (hφ.contDiff.differentiable (by simp)).differentiableAt
        R.differentiableAt, R.fderiv]
    have h := hφ.det_pos _ (hR hp)
    change 0 < planeDet (fderiv ℝ (φ ∘ R) p (1, 0)) (fderiv ℝ (φ ∘ R) p (0, 1))
    have h1 : R (1, 0) = (0, 1) := by simp [R]
    have h2 : R (0, 1) = -(1, 0) := by simp [R]
    rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, map_neg]
    simp only [planeDet, PiLp.neg_apply] at h ⊢
    linarith
  · rw [or_comm]
    exact or_congr_right neg_eq_zero
  · exact hφ.notMem _ (hR hp) fun h => h0 (hRi (h.trans (map_zero R).symm))

/-- Near both ends of the first axis of a box the picture is the graph of one small function. -/
private theorem IsPlaneBox.exists_graph_both (hφ : IsPlaneBox D φ) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ s ∈ Icc (-1 : ℝ) 1, h s = 0) ∧ (∀ s, |h s| ≤ 1 / 4) ∧
      ∀ e : ℝ, (e = 1 ∨ e = -1) →
        ∀ᶠ p in 𝓝 (e, (0 : ℝ)), φ p ∈ (⋃ i, range (D i)) ↔ p.2 = h p.1 := by
  obtain ⟨γ, hγ, hγ0, hγs, hγe⟩ := hφ.exists_graph
  obtain ⟨β, hβ, hβ0, hβs, hβe⟩ := hφ.turn.turn.exists_graph
  refine ⟨fun s => γ s - β (-s), by fun_prop, fun s hs => ?_, fun s => ?_, ?_⟩
  · simp only [hγ0 s hs.2, hβ0 (-s) (neg_le.1 hs.1), sub_zero]
  · rcases le_total s 1 with h | h
    · simpa only [hγ0 s h, zero_sub, abs_neg] using hβs (-s)
    · simpa only [hβ0 (-s) (by linarith), sub_zero] using hγs s
  · rintro e (rfl | rfl)
    · filter_upwards [hγe, (continuous_fst.tendsto ((1 : ℝ), (0 : ℝ))).eventually
        (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with p h1 h2
      rw [h1, hβ0 (-p.1) (neg_le.1 h2.le), sub_zero]
    · have hn : Tendsto (fun p : ℝ × ℝ => -p) (𝓝 (-1, 0)) (𝓝 (1, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [hn.eventually hβe, (continuous_fst.tendsto ((-1 : ℝ), (0 : ℝ))).eventually
        (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with p h1 h2
      rw [hγ0 p.1 h2.le, zero_sub]
      simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, neg_eq_iff_eq_neg] at h1
      exact h1

/-- The shear of the strip `|s| ≤ 1` along a function of the other coordinate. -/
private def shear (k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + max 0 (1 - |p.1|) * k p.2, p.2)

private theorem shear_injective {k : ℝ → ℝ} (hk : ∀ t, |k t| ≤ 1 / 4) :
    Function.Injective (shear k) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  obtain rfl : t = t' := congrArg Prod.snd h
  have h1 : s + max 0 (1 - |s|) * k t = s' + max 0 (1 - |s'|) * k t := congrArg Prod.fst h
  have h2 : |max 0 (1 - |s'|) - max 0 (1 - |s|)| ≤ |s - s'| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [sub_sub_sub_cancel_left]
    exact abs_abs_sub_abs_le _ _
  have h3 : |s - s'| = |max 0 (1 - |s'|) - max 0 (1 - |s|)| * |k t| := by
    rw [← abs_mul]
    congr 1
    linear_combination h1
  have h4 := hk t
  have h5 : |s - s'| = 0 := by nlinarith [abs_nonneg (s - s'), abs_nonneg (k t)]
  rw [sub_eq_zero.1 (abs_eq_zero.1 h5)]

private theorem shear_fst_eq_iff {k : ℝ → ℝ} {p : ℝ × ℝ} (hk : |k p.2| ≤ 1 / 4) (hp : |p.1| ≤ 1) :
    (shear k p).1 = k p.2 ↔ p.1 = 0 := by
  rw [shear, max_eq_right (by linarith)]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h1 : |p.1| = |p.1| * |k p.2| := by
    conv_lhs => rw [show p.1 = |p.1| * k p.2 by linear_combination h, abs_mul, abs_abs]
  have h2 := abs_nonneg p.1
  exact abs_eq_zero.1 (by nlinarith)

private theorem isClosed_iUnion_range (D : PlaneDiagram n) : IsClosed (⋃ i, range (D i)) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  rw [← (D.periodic i).image_Icc Real.two_pi_pos 0]
  exact (isCompact_Icc.image (D.contDiff i).continuous).isClosed

/-- A box is continued over a neighbourhood of the square in such a way that the picture is still
the union of the axes. -/
private theorem IsPlaneBox.exists_straight (hφ : IsPlaneBox D φ) :
    ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), Continuous F ∧ EqOn F φ square ∧
      (∃ U ∈ 𝓝ˢ square, InjOn F U) ∧
      ∀ᶠ p in 𝓝ˢ square, F p ∈ (⋃ i, range (D i)) ↔ p.1 = 0 ∨ p.2 = 0 := by
  obtain ⟨h, hc, h0, hs, he⟩ := hφ.exists_graph_both
  obtain ⟨k, kc, k0, ks, ke⟩ := hφ.turn.exists_graph_both
  let S : ℝ × ℝ → ℝ × ℝ := fun p => (shear h (shear (fun t => -k t) p).swap).swap
  have hSc : Continuous S := by
    simp only [S, shear]
    fun_prop
  have hSi : Function.Injective S := Prod.swap_injective.comp ((shear_injective hs).comp
    (Prod.swap_injective.comp (shear_injective (by simpa only [abs_neg] using ks))))
  have hS1 : ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → S p = (shear h p.swap).swap := fun p hp => by
    simp [S, shear, k0 _ hp]
  have hh : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-1 : ℝ) 1 → (shear h p.swap).swap = p := fun p hp => by
    simp [shear, h0 _ hp]
  have hS2 : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-1 : ℝ) 1 → S p = shear (fun t => -k t) p := fun p hp => by
    refine hh _ (abs_le.1 ?_)
    have h1 := abs_le.2 hp
    have h2 := ks p.2
    rw [shear, max_eq_right (by linarith)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - |p.1|)]
    nlinarith
  have hS : ∀ p ∈ square, S p = p := fun p hp => (hS1 p hp.2).trans (hh p hp.1)
  refine ⟨φ ∘ S, hφ.contDiff.continuous.comp hSc, fun p hp => congrArg φ (hS p hp), ?_, ?_⟩
  · obtain ⟨U, hU, hUi⟩ := hφ.injOn.exists_mem_nhdsSet (isCompact_Icc.prod isCompact_Icc)
      (fun p _ => hφ.contDiff.continuous.continuousAt) fun p hp => by
        obtain ⟨A, hA, -⟩ := hφ.exists_equiv hp
        exact ⟨_, (hA.toOpenPartialHomeomorph φ).open_source.mem_nhds
          hA.mem_toOpenPartialHomeomorph_source, (hA.toOpenPartialHomeomorph φ).injOn⟩
    refine ⟨S ⁻¹' U, ?_, hUi.comp hSi.injOn (mapsTo_preimage S U)⟩
    rw [mem_nhdsSet_iff_forall] at hU ⊢
    exact fun p hp => hSc.continuousAt (by rw [hS p hp]; exact hU p hp)
  refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
  have hSp : Tendsto S (𝓝 p) (𝓝 p) := by simpa only [hS p hp] using hSc.tendsto p
  have hp1 : Tendsto Prod.fst (𝓝 p) (𝓝 p.1) := continuous_fst.tendsto p
  have hp2 : Tendsto Prod.snd (𝓝 p) (𝓝 p.2) := continuous_snd.tendsto p
  by_cases hne : p.1 ≠ 0 ∧ p.2 ≠ 0
  · have h1 : φ p ∉ ⋃ i, range (D i) := fun h => ((hφ.mem_iff p hp).1 h).elim hne.1 hne.2
    filter_upwards [hp1.eventually_ne hne.1, hp2.eventually_ne hne.2, hSp.eventually
      (hφ.contDiff.continuous.continuousAt.eventually_mem
        ((isClosed_iUnion_range D).isOpen_compl.mem_nhds h1))] with q h1 h2 h3
    exact iff_of_false h3 (by tauto)
  have hend : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → s ∈ Ioo (-1 : ℝ) 1 ∨ s = 1 ∨ s = -1 :=
    fun {s} hs => by
      rcases hs.1.eq_or_lt with h | h
      · exact .inr (.inr h.symm)
      · exact hs.2.eq_or_lt.elim (fun h' => .inr (.inl h')) fun h' => .inl ⟨h, h'⟩
  rcases hend hp.1 with h1 | h1
  · have hI := hp1.eventually_mem (Ioo_mem_nhds h1.1 h1.2)
    rcases hend hp.2 with h2 | h2
    · filter_upwards [hI, hp2.eventually_mem (Ioo_mem_nhds h2.1 h2.2)] with q hq1 hq2
      have hq : q ∈ square := ⟨Ioo_subset_Icc_self hq1, Ioo_subset_Icc_self hq2⟩
      rw [Function.comp_apply, hS q hq, hφ.mem_iff q hq]
    · have hp0 : p.1 = 0 := by
        by_contra h
        exact hne ⟨h, by rcases h2 with h2 | h2 <;> norm_num [h2]⟩
      have hr : Tendsto (fun r : ℝ × ℝ => (r.2, -r.1)) (𝓝 p) (𝓝 (p.2, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by rw [hp0, neg_zero])
      filter_upwards [hSp.eventually (hr.eventually (ke p.2 h2)), hp2.eventually_ne
        (by rcases h2 with h2 | h2 <;> norm_num [h2] : p.2 ≠ 0), hI] with q hq1 hq2 hq3
      have hq3 := Ioo_subset_Icc_self hq3
      simp only [neg_neg, neg_eq_iff_eq_neg] at hq1
      rw [hS2 q hq3] at hq1
      rw [Function.comp_apply, hS2 q hq3, hq1]
      refine (shear_fst_eq_iff (k := fun t => -k t) (by simpa using ks _) (abs_le.2 hq3)).trans ?_
      simp [hq2]
  · have hp0 : p.2 = 0 := by
      by_contra h
      exact hne ⟨by rcases h1 with h1 | h1 <;> norm_num [h1], h⟩
    have hpe : p = (p.1, 0) := Prod.ext rfl hp0
    filter_upwards [hSp.eventually (by rw [hpe]; exact he p.1 h1), hp1.eventually_ne
      (by rcases h1 with h1 | h1 <;> norm_num [h1] : p.1 ≠ 0),
      hp2.eventually_mem (hp0 ▸ Icc_mem_nhds (by norm_num) (by norm_num) : Icc (-1 : ℝ) 1 ∈ 𝓝 p.2)]
      with q hq1 hq2 hq3
    rw [hS1 q hq3] at hq1
    rw [Function.comp_apply, hS1 q hq3, hq1]
    refine (shear_fst_eq_iff (p := q.swap) (hs _) (abs_le.2 hq3)).trans ?_
    simp [hq2]

/-- The line is squeezed into a neighbourhood of the segment `[-1, 1]`, which is fixed. -/
private theorem exists_squeeze {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ StrictMono ρ ∧ (∀ u ∈ Icc (-1 : ℝ) 1, ρ u = u) ∧
      ∀ u, |ρ u - max (-1) (min 1 u)| < ε := by
  have hmono : ∀ {u v : ℝ}, u ≤ v → max (-1) (min 1 u) ≤ max (-1) (min 1 v) ∧
      u - max (-1) (min 1 u) ≤ v - max (-1) (min 1 v) := fun {u v} h => by
    refine ⟨max_le_max_left _ (min_le_min_left _ h), ?_⟩
    simp only [max_def, min_def]
    split_ifs <;> linarith
  refine ⟨fun u => max (-1) (min 1 u) + ε / 2 * Real.arctan (u - max (-1) (min 1 u)),
    by fun_prop, fun u v h => ?_, fun u hu => ?_, fun u => ?_⟩
  · obtain ⟨h1, h2⟩ := hmono h.le
    rcases h1.eq_or_lt with h1 | h1
    · have h3 := Real.arctan_strictMono
        (show u - max (-1) (min 1 u) < v - max (-1) (min 1 v) by rw [h1]; linarith)
      simp only
      rw [h1] at h3 ⊢
      nlinarith
    · have h3 := Real.arctan_strictMono.monotone h2
      simp only
      nlinarith
  · simp [min_eq_right hu.2, max_eq_right hu.1]
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hε)]
    have h1 : |Real.arctan (u - max (-1) (min 1 u))| < 2 :=
      (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).trans
        (by linarith [Real.pi_lt_four])
    nlinarith

/-- A box is the restriction of an open embedding of the plane into any given neighbourhood of the
box, for which the picture is the union of the axes. -/
theorem IsPlaneBox.exists_chart (hφ : IsPlaneBox D φ) {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : W ∈ 𝓝ˢ (φ '' square)) :
    ∃ κ : ℂ → EuclideanSpace ℝ (Fin 2), IsOpenEmbedding κ ∧ (∀ p ∈ square, κ ⟨p.1, p.2⟩ = φ p) ∧
      range κ ⊆ W ∧ ∀ z, κ z ∈ (⋃ i, range (D i)) ↔ z.re = 0 ∨ z.im = 0 := by
  obtain ⟨F, hF, hFφ, ⟨U, hU, hUi⟩, hax⟩ := hφ.exists_straight
  have hFW : ∀ᶠ p in 𝓝ˢ square, F p ∈ W := eventually_nhdsSet_iff_forall.2 fun p hp =>
    hF.continuousAt.eventually_mem (by
      rw [hFφ hp]
      exact mem_nhdsSet_iff_forall.1 hW _ ⟨p, hp, rfl⟩)
  obtain ⟨ε, hε, hεU⟩ := (hasBasis_nhdsSet_thickening
    (isCompact_Icc.prod isCompact_Icc)).eventually_iff.1 ((hax.and hFW).and hU)
  obtain ⟨ρ, hρ, hρm, hρ1, hρε⟩ := exists_squeeze hε
  have hρ0 : ∀ u, ρ u = 0 ↔ u = 0 := fun u => by
    rw [← hρm.injective.eq_iff (a := u), hρ1 0 (by norm_num)]
  have hmem : ∀ z : ℂ, (ρ z.re, ρ z.im) ∈ thickening ε (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun z => by
    have h : ∀ u : ℝ, max (-1) (min 1 u) ∈ Icc (-1 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    exact mem_thickening_iff.2 ⟨(_, _), ⟨h z.re, h z.im⟩, max_lt (hρε _) (hρε _)⟩
  have hκ : Continuous fun z : ℂ => F (ρ z.re, ρ z.im) := by fun_prop
  have hi : Function.Injective fun z : ℂ => F (ρ z.re, ρ z.im) := fun z w h => by
    have h1 := hUi (hεU (hmem z)).2 (hεU (hmem w)).2 h
    exact Complex.ext (hρm.injective (congrArg Prod.fst h1)) (hρm.injective (congrArg Prod.snd h1))
  refine ⟨fun z => F (ρ z.re, ρ z.im), .of_continuous_injective_isOpenMap hκ hi fun V hV =>
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hV hκ.continuousOn hi.injOn,
    fun p hp => ?_, ?_, fun z => ?_⟩
  · simp only [hρ1 _ hp.1, hρ1 _ hp.2, hFφ hp]
  · rintro _ ⟨z, rfl⟩
    exact (hεU (hmem z)).1.2
  · exact (hεU (hmem z)).1.1.trans (or_congr (hρ0 _) (hρ0 _))

end StatementNotions.StateSurfaceGuts
