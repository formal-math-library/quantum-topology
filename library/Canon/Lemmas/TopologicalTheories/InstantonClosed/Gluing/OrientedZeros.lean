/-
A one-dimensional zero set oriented by a direction in the kernels.
-/
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Oriented one-dimensional zero sets

Let the derivative at a zero be onto with kernel spanned by a vector `v`.  Then any continuous
functional that is positive on `v` is a chart of the zero set near it, and two such functionals
order the nearby zeros alike.  So a continuous choice of a nonzero kernel vector along a zero set
gives it charts in the line whose changes preserve the order.

## Main results

* `FarTopology.InstantonClosed.eventually_lt_iff_of_pos`: two positive functionals order nearby
  zeros alike.
* `FarTopology.InstantonClosed.exists_positiveChart`: a positive functional is a chart.
* `FarTopology.InstantonClosed.exists_orientedCharts`: the oriented charts of a zero set.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- An onto operator with kernel in the line of `v`, together with a functional that is not zero
on `v`, is an isomorphism. -/
theorem exists_kernelEquiv {D : E →L[ℝ] F} {q : E →L[ℝ] ℝ} {v : E}
    (hD : Function.Surjective D) (hDv : D v = 0) (hker : ∀ u, D u = 0 → ∃ c : ℝ, u = c • v)
    (hq : q v ≠ 0) : ∃ T : E ≃L[ℝ] F × ℝ, (T : E →L[ℝ] F × ℝ) = D.prod q := by
  have hinj : ((D.prod q : E →L[ℝ] F × ℝ) : E →ₗ[ℝ] F × ℝ).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun u hu => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (show (D u, q u) = 0 from hu)
    obtain ⟨c, rfl⟩ := hker u h1
    rw [map_smul, smul_eq_mul] at h2
    rw [(mul_eq_zero.1 h2).resolve_right hq, zero_smul]
  have hsurj : ((D.prod q : E →L[ℝ] F × ℝ) : E →ₗ[ℝ] F × ℝ).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun w => ?_
    obtain ⟨u, hu⟩ := hD w.1
    refine ⟨u + ((w.2 - q u) / q v) • v, Prod.ext ?_ ?_⟩
    · simp [hu, hDv]
    · simp [div_mul_cancel₀ _ hq]
  exact ⟨ContinuousLinearEquiv.ofBijective _ hinj hsurj,
    ContinuousLinearEquiv.coe_ofBijective _ hinj hsurj⟩

/-- **Two positive functionals order nearby zeros alike.** -/
theorem eventually_lt_iff_of_pos {f : E → F} {z v : E} {D : E →L[ℝ] F} {q q' : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f D z) (hz : f z = 0) (hD : Function.Surjective D) (hDv : D v = 0)
    (hker : ∀ u, D u = 0 → ∃ c : ℝ, u = c • v) (hq : 0 < q v) (hq' : 0 < q' v) :
    ∀ᶠ y in 𝓝 z, f y = 0 → (q z < q y ↔ q' z < q' y) := by
  obtain ⟨T, hT⟩ := exists_kernelEquiv hD hDv hker hq.ne'
  have hTd : ∀ u, T u = (D u, q u) := fun u => congrArg (fun L : E →L[ℝ] F × ℝ => L u) hT
  set C := ‖(T.symm : F × ℝ →L[ℝ] E)‖
  set k := ‖q'‖ + 1
  set r := q' v / q v with hr
  have hr0 : 0 < r := div_pos hq' hq
  have hC : 0 ≤ C := norm_nonneg _
  have hk : 0 < k := by positivity
  -- the remainder of the derivative, small against the distance
  set η := min (1 / (2 * (C + 1))) (r / (4 * (C + 1) * (C + 1) * k))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [(hf.isLittleO).def hη] with y hy hfy
  rw [hfy, hz, sub_self, zero_sub, norm_neg] at hy
  set u := y - z with hu
  have hη1 : η * (2 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hη2 : η * (4 * (C + 1) * (C + 1) * k) ≤ r :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hTle : ∀ w, ‖T.symm w‖ ≤ C * ‖w‖ := (T.symm : F × ℝ →L[ℝ] E).le_opNorm
  -- the difference is bounded by its value of the first functional
  have hu1 : ‖u‖ ≤ C * (‖D u‖ + |q u|) := by
    have h := hTle (T u)
    rw [T.symm_apply_apply] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [hTd, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hu2 : ‖u‖ ≤ 2 * (C + 1) * |q u| := by
    have : C * ‖D u‖ ≤ 1 / 2 * ‖u‖ := by
      calc C * ‖D u‖ ≤ (C + 1) * (η * ‖u‖) :=
            mul_le_mul (by linarith) hy (norm_nonneg _) (by linarith)
        _ = η * (2 * (C + 1)) / 2 * ‖u‖ := by ring
        _ ≤ 1 / 2 * ‖u‖ := by gcongr
    nlinarith [hu1, abs_nonneg (q u)]
  -- the part off the kernel is of lower order
  set w := u - (q u / q v) • v with hw
  have hTw : T w = (D u, 0) := by
    rw [hTd, hw]
    simp [hDv, div_mul_cancel₀ _ hq.ne']
  have hwn : |q' w| ≤ r / 2 * |q u| := by
    have h1 : ‖w‖ ≤ C * ‖D u‖ := by
      have h := hTle (T w)
      rw [T.symm_apply_apply, hTw] at h
      simpa [Prod.norm_def] using h
    calc |q' w| ≤ ‖q'‖ * ‖w‖ := q'.le_opNorm w
      _ ≤ k * ((C + 1) * (η * (2 * (C + 1) * |q u|))) := by
          refine mul_le_mul (le_add_of_nonneg_right zero_le_one) (h1.trans ?_) (norm_nonneg _) hk.le
          exact mul_le_mul (by linarith) (hy.trans (mul_le_mul_of_nonneg_left hu2 hη.le))
            (norm_nonneg _) (by linarith)
      _ = η * (4 * (C + 1) * (C + 1) * k) / 2 * |q u| := by ring
      _ ≤ r / 2 * |q u| := by gcongr
  have hval : q' u = r * q u + q' w := by
    have : q' w = q' u - q u / q v * q' v := by
      rw [hw, map_sub q' u, map_smul, smul_eq_mul]
    rw [this, hr]
    ring
  rw [← sub_pos, ← sub_pos (b := q' z), ← map_sub, ← map_sub, ← hu, hval]
  constructor
  · intro h
    rw [abs_of_pos h] at hwn
    nlinarith [(abs_le.1 hwn).1]
  · intro h
    by_contra hle
    rw [abs_of_nonpos (not_lt.1 hle)] at hwn
    nlinarith [(abs_le.1 hwn).2, not_lt.1 hle]

/-- **A positive functional is a chart** of the zero set near a zero with onto derivative and
kernel in the line of a vector, within any open set. -/
theorem exists_positiveChart {f : E → F} {D : E →L[ℝ] F} {q : E →L[ℝ] ℝ} {v : E}
    (x : {y // f y = 0}) {U : Set {y // f y = 0}} (hU : IsOpen U) (hxU : x ∈ U)
    (hf : HasStrictFDerivAt f D x.1) (hD : Function.Surjective D) (hDv : D v = 0)
    (hker : ∀ u, D u = 0 → ∃ c : ℝ, u = c • v) (hq : q v ≠ 0) :
    ∃ φ : OpenPartialHomeomorph {y // f y = 0} ℝ,
      x ∈ φ.source ∧ φ.source ⊆ U ∧ ∀ y, φ y = q y.1 := by
  classical
  obtain ⟨T, hT⟩ := exists_kernelEquiv hD hDv hker hq
  have hg : HasStrictFDerivAt (fun y => (f y, q y)) (T : E →L[ℝ] F × ℝ) x.1 := by
    rw [hT]
    exact hf.prodMk q.hasStrictFDerivAt
  set G := hg.toOpenPartialHomeomorph (fun y => (f y, q y))
  have hG : ∀ y, G y = (f y, q y) := fun _ => rfl
  have hzero : ∀ t : ℝ, (0, t) ∈ G.target → f (G.symm (0, t)) = 0 := fun t ht => by
    simpa [hG] using congrArg Prod.fst (G.right_inv ht)
  have hcont : Continuous fun t : ℝ => ((0 : F), t) := by fun_prop
  let φ : OpenPartialHomeomorph {y // f y = 0} ℝ :=
    { toFun := fun y => q y.1
      invFun := fun t => if h : f (G.symm (0, t)) = 0 then ⟨_, h⟩ else x
      source := {y | y.1 ∈ G.source}
      target := {t | ((0 : F), t) ∈ G.target}
      map_source' := fun y hy => by
        have := G.map_source hy
        rwa [hG, y.2] at this
      map_target' := fun t ht => by
        show _ ∈ G.source
        rw [dif_pos (hzero t ht)]
        exact G.map_target ht
      left_inv' := fun y hy => by
        have h : G.symm (0, q y.1) = y.1 := by
          have := G.left_inv hy
          rwa [hG, y.2] at this
        have h0 : f (G.symm (0, q y.1)) = 0 := by rw [h]; exact y.2
        rw [dif_pos h0]
        exact Subtype.ext h
      right_inv' := fun t ht => by
        rw [dif_pos (hzero t ht)]
        simpa [hG] using congrArg Prod.snd (G.right_inv ht)
      open_source := G.open_source.preimage continuous_subtype_val
      open_target := G.open_target.preimage hcont
      continuousOn_toFun := (q.continuous.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        refine (IsInducing.subtypeVal.continuousOn_iff).2 ?_
        refine (G.continuousOn_symm.comp hcont.continuousOn fun t ht => ht).congr fun t ht => ?_
        simp only [Function.comp_apply, dif_pos (hzero t ht)] }
  exact ⟨φ.restrOpen U hU, ⟨hg.mem_toOpenPartialHomeomorph_source, hxU⟩, inter_subset_right,
    fun _ => rfl⟩

/-- **The oriented charts of a one-dimensional zero set.**  Along the zeros let the strict
derivative be onto with kernel spanned by the nonzero vector `v`, continuous in the zero.  The
zero set is then charted on the line, the changes of charts preserve the order, and the charts
increase where a functional positive on `v` does. -/
theorem exists_orientedCharts {f : E → F} (D : {y // f y = 0} → E →L[ℝ] F)
    (v : {y // f y = 0} → E) (hv : Continuous v) (hv0 : ∀ x, v x ≠ 0)
    (hf : ∀ x : {y // f y = 0}, HasStrictFDerivAt f (D x) x.1)
    (hD : ∀ x, Function.Surjective (D x)) (hDv : ∀ x, D x (v x) = 0)
    (hker : ∀ x u, D x u = 0 → ∃ c : ℝ, u = c • v x) :
    ∃ cs : ChartedSpace ℝ {y // f y = 0},
      (∀ x y z, z ∈ (cs.chartAt x).source → z ∈ (cs.chartAt y).source →
        ∀ᶠ w in 𝓝 z, (cs.chartAt x w < cs.chartAt x z ↔ cs.chartAt y w < cs.chartAt y z)) ∧
      ∀ x z, z ∈ (cs.chartAt x).source → ∀ q : E →L[ℝ] ℝ, 0 < q (v z) →
        ∀ᶠ w in 𝓝 z, (cs.chartAt x z < cs.chartAt x w ↔ q z.1 < q w.1) ∧
          (cs.chartAt x w < cs.chartAt x z ↔ q w.1 < q z.1) := by
  have hq : ∀ x, ∃ q : E →L[ℝ] ℝ, 0 < q (v x) := fun x => by
    obtain ⟨q, -, hqv⟩ := exists_dual_vector ℝ (v x) (norm_ne_zero_iff.2 (hv0 x))
    exact ⟨q, by simpa [hqv] using hv0 x⟩
  choose q hq using hq
  choose φ hxφ hsrc hφ using fun x => exists_positiveChart x
    (U := {z | 0 < q x (v z)}) (isOpen_lt continuous_const ((q x).continuous.comp hv)) (hq x)
    (hf x) (hD x) (hDv x) (hker x) (hq x).ne'
  have key : ∀ x z, z ∈ (φ x).source → ∀ p : E →L[ℝ] ℝ, 0 < p (v z) →
      ∀ᶠ w in 𝓝 z, (φ x z < φ x w ↔ p z.1 < p w.1) ∧ (φ x w < φ x z ↔ p w.1 < p z.1) := by
    intro x z hz p hp
    have h1 := eventually_lt_iff_of_pos (hf z).hasFDerivAt z.2 (hD z) (hDv z) (hker z)
      (hsrc x hz) hp
    have h2 := eventually_lt_iff_of_pos (v := -v z) (q := -q x) (q' := -p) (hf z).hasFDerivAt z.2
      (hD z) (by simp [hDv z]) (fun u hu => by
        obtain ⟨c, rfl⟩ := hker z u hu
        exact ⟨-c, by simp⟩) (by simpa using hsrc x hz) (by simpa using hp)
    filter_upwards [(continuous_subtype_val.tendsto z).eventually (h1.and h2)] with w hw
    simp only [hφ]
    exact ⟨hw.1 w.2, by simpa using hw.2 w.2⟩
  refine ⟨⟨range φ, φ, hxφ, fun x => mem_range_self x⟩, fun x y z hx hy => ?_, key⟩
  filter_upwards [key x z hx (q y) (hsrc y hy)] with w hw
  exact hw.2.trans (by rw [hφ, hφ])

end FarTopology.InstantonClosed

end
