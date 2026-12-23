/-
Linear charts that contain long trajectories out of their zero.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.LongChart

/-!
# Long linear charts

A chart at a zero in which a vector field is linear, composed with the flows of the field and of the
linear one, is again such a chart.  In this way it reaches as far as one likes along the
trajectories that start at the zero, and these are rays in it.

## Main results

* `Manifold3.exists_isLinearChart_comp_flow`: the composition with the flows.
* `Manifold3.exists_isLinearChart_ray`: the long trajectories.
-/

noncomputable section

open Set Filter Real Canon FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology

namespace Manifold3

variable {n : ℕ} {i : ℕ} {r : ℝ}

/-- On the points without falling coordinates the linear flow is a dilation. -/
theorem linFlow_eq_smul {y : EuclideanSpace ℝ (Fin n)} (h : ∀ l, morseSign i l = -1 → y l = 0)
    (t : ℝ) : linFlow i t y = exp t • y := by
  ext l
  rcases morseSign_eq_or i l with e | e
  · simp [h l e]
  · simp [e]

/-- In the past a point of a cube without falling coordinates stays in the cube. -/
theorem smul_mem_openBox {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ openBox r) {t : ℝ} (ht : t ≤ 0) :
    exp t • y ∈ openBox r := fun l => by
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_exp]
  exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 ht)).trans_lt (hy l)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {p : M}
  {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsLinearChart X p i χ)
  (hF : IsFlowOf φ X)
  (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
  (hr0 : 0 < r) (hr : coordBox r ⊆ χ.target)

include hc hF hX hr0 hr

/-- **A linear chart between the flows.**  The flow back, a linear chart and the linear flow are
together a linear chart. -/
theorem exists_isLinearChart_comp_flow (T : ℝ) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsLinearChart X p i e ∧
      (∀ x, x ∈ e.source ↔ φ (-T) x ∈ χ.source ∧ χ (φ (-T) x) ∈ openBox r) ∧
      ∀ x, e x = linFlow i T (χ (φ (-T) x)) := by
  have hl (u : ℝ) : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin n) => linFlow i u y :=
    (contDiff_linFlow (i := i)).comp (contDiff_const.prodMk contDiff_id)
  let L : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := linFlow i T
      invFun := linFlow i (-T)
      left_inv := fun u => by simp [← linFlow_add]
      right_inv := fun u => by simp [← linFlow_add]
      continuous_toFun := (hl T).continuous
      continuous_invFun := (hl (-T)).continuous }
  have hO : IsOpen (χ.source ∩ χ ⁻¹' openBox r) := χ.isOpen_inter_preimage isOpen_openBox
  let e := ((hF.timeDiffeo (-T)).toHomeomorph.transOpenPartialHomeomorph
    (χ.restrOpen _ hO)).transHomeomorph L
  have hsrc (x : M) : x ∈ e.source ↔ φ (-T) x ∈ χ.source ∧ χ (φ (-T) x) ∈ openBox r :=
    ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have happ (x : M) : e x = linFlow i T (χ (φ (-T) x)) := rfl
  have h0 : φ (-T) p = p := hc.flow_center hF hX _
  have hat : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source :=
    (hl T).contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).comp
      (hF.contMDiff_time (-T)).contMDiffOn fun x hx => ((hsrc x).1 hx).1)
  refine ⟨e, ⟨e.mem_maximalAtlas_of_contMDiffOn hat ?_, (hsrc p).2 ?_, ?_, fun x hx l => ?_⟩,
    hsrc, happ⟩
  · exact (hF.contMDiff_time (-(-T))).comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).comp (hl (-T)).contMDiff.contMDiffOn
        fun y hy => hy.1)
  · rw [h0, hc.map_center]
    exact ⟨hc.mem_source, fun l => by simpa using hr0⟩
  · rw [happ, h0, hc.map_center]
    ext l
    simp
  · obtain ⟨h1, h2⟩ := (hsrc x).1 hx
    -- along the trajectory the chart is the linear flow
    have hev : (fun t => e (φ t x)) =ᶠ[𝓝 0] fun t => linFlow i t (e x) := by
      have hct : Continuous fun t => linFlow i t (χ (φ (-T) x)) :=
        (contDiff_linFlow (i := i)).continuous.comp (continuous_id.prodMk continuous_const)
      filter_upwards [hct.continuousAt.preimage_mem_nhds
        (isOpen_openBox.mem_nhds (by simpa using h2))] with t ht
      rw [happ, happ, ← hF.map_add, add_comm, hF.map_add,
        hc.flow_eq hF hX hr h1 (openBox_subset h2) (openBox_subset ht),
        χ.right_inv (hr (openBox_subset ht)), ← linFlow_add, ← linFlow_add, add_comm]
    have h3 : MDifferentiableAt (𝓡 n) (𝓡 n) e (φ 0 x) := by
      rw [hF.map_zero]
      exact (hat.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have h4 := hasMFDerivAt_unique (h3.hasMFDerivAt.comp (0 : ℝ) (hF.isIntegralCurve x 0))
      ((hasDerivAt_linFlow (i := i) (e x) 0).congr_of_eventuallyEq hev).hasFDerivAt.hasMFDerivAt
    have h5 : differential (𝓡 n) (𝓡 n) e (φ 0 x) ((1 : ℝ) • X (φ 0 x)) =
        (1 : ℝ) • WithLp.toLp 2 fun l => morseSign i l * linFlow i 0 (e x) l :=
      DFunLike.congr_fun h4 (1 : ℝ)
    rw [hF.map_zero, one_smul, one_smul] at h5
    simp [h5]

/-- **A linear chart along trajectories.**  Let the trajectories of the points of `K` pass at the
time `s` through a cube in a linear chart, without falling coordinates.  Up to the time `T` they lie
in a linear chart, and are rays there. -/
theorem exists_isLinearChart_ray {K : Set M} {s T : ℝ} (hT : 0 ≤ T)
    (hK : ∀ x ∈ K, φ s x ∈ χ.source ∧ χ (φ s x) ∈ openBox r ∧
      ∀ l, morseSign i l = -1 → χ (φ s x) l = 0) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsLinearChart X p i e ∧ ∀ x ∈ K,
      (∀ l, morseSign i l = -1 → e x l = 0) ∧
      (∀ t ≤ T, φ t x ∈ e.source ∧ e (φ t x) = exp t • e x) ∧
      ∀ y ∈ e.source, ∀ t, e y = exp t • e x → y = φ t x := by
  obtain ⟨e, he, hs, ha⟩ := exists_isLinearChart_comp_flow hc hF hX hr0 hr (T - s)
  refine ⟨e, he, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hK x hx
  set y := χ (φ s x)
  have h3' (c : ℝ) : ∀ l, morseSign i l = -1 → (c • y) l = 0 := fun l hl => by simp [h3 l hl]
  have hflow (t : ℝ) : φ (-(T - s)) (φ t x) = φ (t - T) (φ s x) := by
    rw [← hF.map_add, ← hF.map_add]
    ring_nf
  have h4 (t : ℝ) (ht : exp (t - T) • y ∈ openBox r) :
      φ (t - T) (φ s x) = χ.symm (exp (t - T) • y) := by
    rw [← linFlow_eq_smul h3] at ht ⊢
    exact hc.flow_eq hF hX hr h1 (openBox_subset h2) (openBox_subset ht)
  have h5 (t : ℝ) (ht : t ≤ T) : φ t x ∈ e.source ∧ e (φ t x) = exp (t - s) • y := by
    have h := smul_mem_openBox h2 (sub_nonpos.2 ht)
    have h' := hr (openBox_subset h)
    rw [hs, ha, hflow, h4 t h, χ.right_inv h', linFlow_eq_smul (h3' _), smul_smul, ← exp_add]
    exact ⟨⟨χ.map_target h', h⟩, by ring_nf⟩
  have h6 : e x = exp (-s) • y := by simpa [hF.map_zero] using (h5 0 hT).2
  refine ⟨h6 ▸ h3' _, fun t ht => ⟨(h5 t ht).1, ?_⟩, fun z hz t hzt => ?_⟩
  · rw [(h5 t ht).2, h6, smul_smul, ← exp_add, sub_eq_add_neg]
  · obtain ⟨h7, h8⟩ := (hs z).1 hz
    have h9 : χ (φ (-(T - s)) z) = exp (t - T) • y := by
      have h := congrArg (linFlow i (-(T - s))) ((ha z).symm.trans hzt)
      rw [← linFlow_add, neg_add_cancel, linFlow_zero, h6, smul_smul, ← exp_add,
        linFlow_eq_smul (h3' _), smul_smul, ← exp_add] at h
      rw [h]
      ring_nf
    have h10 := h4 t (h9 ▸ h8)
    rw [← h9, χ.left_inv h7, ← hflow] at h10
    exact (hF.timeDiffeo _).injective h10.symm

end Manifold3
