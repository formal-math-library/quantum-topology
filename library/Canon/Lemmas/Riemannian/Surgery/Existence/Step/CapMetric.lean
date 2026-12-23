/-
The metric of the manifold after a surgery.
-/
import Canon.Lemmas.Riemannian.GluedMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.PostManifold
import Canon.Lemmas.Riemannian.Surgery.Metric.Gluing
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature

/-!
# The metric after a surgery

On the retained part the metric is the old one; in the coordinates of the cap at a neck of scale
`Q` it is `Q⁻¹` times the surgered metric of the rescaled neck.

* `Riemannian.Surgery.surgeredNeck`: the metric in the coordinates of a cap.
* `Riemannian.Surgery.IsCapped.exists_metric`: the metric on the whole manifold.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Function Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open MetricSurgery (surgered)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]

/-- The metric in the coordinates of the cap put on the neck `φ` of scale `Q`. -/
def surgeredNeck (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : M => TangentSpace (𝓡 3) x))
    (a b Q : ℝ) (φ : Space 3 → M) (z : Space 3) : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ :=
  Q⁻¹ • surgered a b (fun w => Q • pullback g φ w) z

variable {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {a b ε Q : ℝ} {φ : Space 3 → M}

/-- In the coordinates of a cap the new metric is a metric. -/
theorem isMetricOn_surgeredNeck (h : IsNeck g ε Q φ) (hε : ε < 2) (ha : 0 < a) (hab : a < b)
    (hεa : Real.exp (-ε⁻¹) < √a) :
    IsMetricOn (surgeredNeck g a b Q φ) (Metric.ball 0 (Real.exp ε⁻¹)) := by
  have hm := MetricSurgery.isMetricOn_surgered hab (h.isMetricOn hε) (a := a)
  have hsub : Metric.ball (0 : Space 3) (Real.exp ε⁻¹) ⊆
      {z : Space 3 | ‖z‖ ^ 2 < a} ∪ (shell 3 ε⁻¹ ∩ {0}ᶜ) := fun z hz => by
    rcases lt_or_ge (‖z‖ ^ 2) a with h1 | h1
    · exact Or.inl h1
    · have h2 : √a ≤ ‖z‖ := (Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq (norm_nonneg z)).le
      exact Or.inr ⟨⟨hεa.trans_le h2, mem_ball_zero_iff.1 hz⟩,
        fun h0 : z = 0 => by simp [h0] at h1; linarith⟩
  have hQ : 0 < Q⁻¹ := inv_pos.2 h.scale_pos
  exact ⟨Metric.isOpen_ball, (hm.contDiffOn.mono hsub).const_smul Q⁻¹,
    fun y u v => congrArg (Q⁻¹ • ·) (hm.symm y u v),
    fun y hy u hu => mul_pos hQ (hm.pos y (hsub hy) u hu)⟩

/-- Outside the unit ball the new metric is the old one. -/
theorem surgeredNeck_of_one_le (hQ : Q ≠ 0) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) {z : Space 3}
    (hz : 1 ≤ ‖z‖) : surgeredNeck g a b Q φ z = pullback g φ z := by
  rw [surgeredNeck, MetricSurgery.surgered_of_one_le ha hab hb (one_le_pow₀ hz), smul_smul,
    inv_mul_cancel₀ hQ, one_smul]

namespace IsCapped

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace (Space 3) B]
  [IsManifold (𝓡 3) ∞ B] {ι : Type*} [Finite ι] {K : Set M} {j : B → M} {ψ : ι → Space 3 → B}
  {φ : ι → Space 3 → M} {Q : ι → ℝ}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ B] [T2Space B] [Finite ι] in
/-- The coordinate of a cap inverts its parametrisation, also on tangent vectors. -/
theorem invFunOn_cap {R : ℝ} (h : IsCapped R φ K j ψ) (i : ι) {z : Space 3}
    (hz : z ∈ Metric.ball (0 : Space 3) R) :
    invFunOn (ψ i) (Metric.ball 0 R) (ψ i z) = z ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn (ψ i) (Metric.ball 0 R)) (ψ i z) ∧
      ∀ v, mfderiv (𝓡 3) (𝓡 3) (invFunOn (ψ i) (Metric.ball 0 R)) (ψ i z)
        (mfderiv (𝓡 3) (𝓡 3) (ψ i) z v) = v := by
  have hinj : InjOn (ψ i) (Metric.ball 0 R) := fun z hz w hw hzw =>
    (Prod.mk.inj (h.injOn_cap (x₁ := (i, z)) (x₂ := (i, w)) ⟨trivial, hz⟩ ⟨trivial, hw⟩ hzw)).2
  have hfd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn (ψ i) (Metric.ball 0 R)) (ψ i z) :=
    Manifold.isLocalDiffeomorphAt_invFunOn Metric.isOpen_ball hinj hz
      (h.isLocalDiffeomorphOn_cap i ⟨z, hz⟩)
  refine ⟨hinj.leftInvOn_invFunOn hz, hfd, fun v => ?_⟩
  have h1 := mfderiv_comp z (hfd.mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphOn_cap i ⟨z, hz⟩).mdifferentiableAt (by simp))
  rw [EventuallyEq.mfderiv_eq (f₁ := invFunOn (ψ i) (Metric.ball 0 R) ∘ ψ i) (f := id)
    (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu => hinj.leftInvOn_invFunOn hu),
    mfderiv_id] at h1
  exact (congrArg (fun L : Space 3 →L[ℝ] Space 3 => L v) h1).symm

omit [IsManifold (𝓡 3) ∞ B] [T2Space B] [Finite ι] in
/-- On the outer half of a cap the old metric pulled back by the identification is that of the
cap. -/
theorem inner_cap_eq_surgeredNeck {R : ℝ} (h : IsCapped R φ K j ψ) (hR : 1 < R) (i : ι)
    (hQ : Q i ≠ 0) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) {z : Space 3}
    (hz : z ∈ Metric.ball (0 : Space 3) R) (h1 : 1 < ‖z‖) (v w : Space 3) :
    g.inner (j (ψ i z)) (mfderiv (𝓡 3) (𝓡 3) j (ψ i z) (mfderiv (𝓡 3) (𝓡 3) (ψ i) z v))
        (mfderiv (𝓡 3) (𝓡 3) j (ψ i z) (mfderiv (𝓡 3) (𝓡 3) (ψ i) z w)) =
      surgeredNeck g a b (Q i) (φ i) z v w := by
  have hzR := mem_ball_zero_iff.1 hz
  have hd := mfderiv_comp z
    ((h.isLocalDiffeomorphOn ⟨ψ i z, h.apply_notMem hR h1 hzR⟩).mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphOn_cap i ⟨z, hz⟩).mdifferentiableAt (by simp))
  rw [EventuallyEq.mfderiv_eq (f₁ := j ∘ ψ i) (f := φ i) (eventually_of_mem
      ((Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)).mem_nhds
        (⟨hz, h1⟩ : z ∈ Metric.ball (0 : Space 3) R ∩ {u : Space 3 | 1 < ‖u‖}))
    fun u hu => h.apply_cap i u hu.2 (mem_ball_zero_iff.1 hu.1))] at hd
  rw [surgeredNeck_of_one_le hQ ha hab hb h1.le]
  show _ = g.inner (φ i z) (mfderiv (𝓡 3) (𝓡 3) (φ i) z v) (mfderiv (𝓡 3) (𝓡 3) (φ i) z w)
  rw [h.apply_cap i z h1 hzR, hd]
  rfl

/-- The old metric pulled back, and the forms of the caps. -/
private def gluedForm
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
    (a b : ℝ) (Q : ι → ℝ) (φ : ι → Space 3 → M) (j : B → M) (f : ι → B → Space 3) :
    Option ι → B → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ
  | none => fun x =>
      let D : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) j x
      (show Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ from g.inner (j x)).bilinearComp D D
  | some i => fun x =>
      let D : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) (f i) x
      (surgeredNeck g a b (Q i) (φ i) (f i x)).bilinearComp D D

omit [T2Space B] [Finite ι] [IsManifold (𝓡 3) ∞ B] in
private theorem gluedForm_none {f : ι → B → Space 3} {x : B} (v w : TangentSpace (𝓡 3) x) :
    gluedForm g a b Q φ j f none x v w =
      g.inner (j x) (mfderiv (𝓡 3) (𝓡 3) j x v) (mfderiv (𝓡 3) (𝓡 3) j x w) := rfl

omit [T2Space B] [Finite ι] [IsManifold (𝓡 3) ∞ B] in
private theorem gluedForm_some {f : ι → B → Space 3} {x : B} (i : ι)
    (v w : TangentSpace (𝓡 3) x) :
    gluedForm g a b Q φ j f (some i) x v w = surgeredNeck g a b (Q i) (φ i) (f i x)
      (mfderiv (𝓡 3) (𝓡 3) (f i) x v) (mfderiv (𝓡 3) (𝓡 3) (f i) x w) := rfl

omit [IsManifold (𝓡 3) ∞ B] [T2Space B] [Finite ι] in
private theorem gluedForm_cap {R : ℝ} (h : IsCapped R φ K j ψ) (i : ι) {z : Space 3}
    (hz : z ∈ Metric.ball (0 : Space 3) R) (v w : TangentSpace (𝓡 3) z) :
    gluedForm g a b Q φ j (fun i => invFunOn (ψ i) (Metric.ball 0 R)) (some i) (ψ i z)
        (mfderiv (𝓡 3) (𝓡 3) (ψ i) z v) (mfderiv (𝓡 3) (𝓡 3) (ψ i) z w) =
      surgeredNeck g a b (Q i) (φ i) z v w := by
  obtain ⟨h1, -, h2⟩ := h.invFunOn_cap i hz
  rw [gluedForm_some, h2 v, h2 w, h1]

omit [IsManifold (𝓡 3) ∞ B] [T2Space B] [Finite ι] in
/-- The two descriptions agree on the outer halves. -/
private theorem gluedForm_none_eq_some {R : ℝ} (h : IsCapped R φ K j ψ) (hR : 1 < R) (i : ι)
    (hQ : Q i ≠ 0) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) {z : Space 3}
    (hz : z ∈ Metric.ball (0 : Space 3) R) (h1 : 1 < ‖z‖) (v w : TangentSpace (𝓡 3) (ψ i z)) :
    gluedForm g a b Q φ j (fun i => invFunOn (ψ i) (Metric.ball 0 R)) none (ψ i z) v w =
      gluedForm g a b Q φ j (fun i => invFunOn (ψ i) (Metric.ball 0 R)) (some i) (ψ i z) v w := by
  obtain ⟨v, rfl⟩ := ((h.isLocalDiffeomorphOn_cap i ⟨z, hz⟩).bijective_mfderiv (by simp)).2 v
  obtain ⟨w, rfl⟩ := ((h.isLocalDiffeomorphOn_cap i ⟨z, hz⟩).bijective_mfderiv (by simp)).2 w
  rw [gluedForm_cap h i hz, gluedForm_none]
  exact h.inner_cap_eq_surgeredNeck hR i hQ ha hab hb hz h1 v w

omit [IsManifold (𝓡 3) ∞ B] [T2Space B] [Finite ι] in
private theorem gluedForm_agree {R : ℝ} (h : IsCapped R φ K j ψ) (hR : 1 < R)
    (hQ : ∀ i, Q i ≠ 0) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (o o' : Option ι) (x : B)
    (hx : x ∈ o.elim (⋃ i, ψ i '' closedBall 0 1)ᶜ fun i => ψ i '' Metric.ball 0 R)
    (hx' : x ∈ o'.elim (⋃ i, ψ i '' closedBall 0 1)ᶜ fun i => ψ i '' Metric.ball 0 R)
    (v w : TangentSpace (𝓡 3) x) :
    gluedForm g a b Q φ j (fun i => invFunOn (ψ i) (Metric.ball 0 R)) o x v w =
      gluedForm g a b Q φ j (fun i => invFunOn (ψ i) (Metric.ball 0 R)) o' x v w := by
  rcases o with _ | i <;> rcases o' with _ | k
  · rfl
  · obtain ⟨z, hz, rfl⟩ := hx'
    exact gluedForm_none_eq_some h hR k (hQ k) ha hab hb hz (not_le.1 fun hle => hx
      (mem_iUnion.2 ⟨k, z, mem_closedBall_zero_iff.2 hle, rfl⟩)) v w
  · obtain ⟨z, hz, rfl⟩ := hx
    exact (gluedForm_none_eq_some h hR i (hQ i) ha hab hb hz (not_le.1 fun hle => hx'
      (mem_iUnion.2 ⟨i, z, mem_closedBall_zero_iff.2 hle, rfl⟩)) v w).symm
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', he⟩ := hx'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (h.injOn_cap (x₁ := (k, z')) (x₂ := (i, z)) ⟨trivial, hz'⟩
      ⟨trivial, hz⟩ he)
    rfl

omit [T2Space B] [Finite ι] [IsManifold (𝓡 3) ∞ B] in
private theorem gluedForm_symm {R : ℝ}
    (hneck : ∀ i, IsNeck g ε (Q i) (φ i)) (hε : ε < 2) (ha : 0 < a) (hab : a < b)
    (hεa : Real.exp (-ε⁻¹) < √a) (o : Option ι) (x : B)
    (hx : x ∈ o.elim (⋃ i, ψ i '' closedBall 0 1)ᶜ fun i => ψ i '' Metric.ball 0 R)
    (v w : TangentSpace (𝓡 3) x) :
    gluedForm g a b Q φ j (fun i => invFunOn (ψ i) (Metric.ball 0 R)) o x v w =
      gluedForm g a b Q φ j (fun i => invFunOn (ψ i) (Metric.ball 0 R)) o x w v := by
  rcases o with _ | i
  · exact (gluedForm_none v w).trans ((g.symm _ _ _).trans (gluedForm_none w v).symm)
  · rw [gluedForm_some, gluedForm_some]
    exact (isMetricOn_surgeredNeck (hneck i) hε ha hab hεa).symm _ _ _

omit [T2Space B] [Finite ι] [IsManifold (𝓡 3) ∞ B] in
private theorem gluedForm_pos {R : ℝ} (h : IsCapped R φ K j ψ) (hR : R = Real.exp ε⁻¹)
    (hneck : ∀ i, IsNeck g ε (Q i) (φ i)) (hε : ε < 2) (ha : 0 < a) (hab : a < b)
    (hεa : Real.exp (-ε⁻¹) < √a) (o : Option ι) (x : B)
    (hx : x ∈ o.elim (⋃ i, ψ i '' closedBall 0 1)ᶜ fun i => ψ i '' Metric.ball 0 R)
    (v : TangentSpace (𝓡 3) x) (hv : v ≠ 0) :
    0 < gluedForm g a b Q φ j (fun i => invFunOn (ψ i) (Metric.ball 0 R)) o x v v := by
  rcases o with _ | i
  · rw [gluedForm_none]
    refine g.pos _ _ fun h0 => hv ?_
    exact ((h.isLocalDiffeomorphOn ⟨x, hx⟩).bijective_mfderiv (by simp)).1
      (h0.trans (map_zero _).symm)
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨h1, h2, -⟩ := h.invFunOn_cap i hz
    rw [gluedForm_some]
    refine (isMetricOn_surgeredNeck (hneck i) hε ha hab hεa).pos _ (by rw [h1, ← hR]; exact hz) _
      fun h0 => hv ?_
    exact (h2.bijective_mfderiv (by simp)).1 (h0.trans (map_zero _).symm)

private theorem gluedForm_smooth {R : ℝ} (h : IsCapped R φ K j ψ) (hR : 1 < R)
    (hRε : R = Real.exp ε⁻¹)
    (hneck : ∀ i, IsNeck g ε (Q i) (φ i)) (hε : ε < 2) (ha : 0 < a) (hab : a < b)
    (hεa : Real.exp (-ε⁻¹) < √a) (o : Option ι) (e : OpenPartialHomeomorph B (Space 3))
    (he : e ∈ atlas (Space 3) B) (y : Space 3) (hy : y ∈ e.target)
    (hyV : e.symm y ∈ o.elim (⋃ i, ψ i '' closedBall 0 1)ᶜ fun i => ψ i '' Metric.ball 0 R) :
    ContDiffAt ℝ ∞ (chartMetric
      (gluedForm g a b Q φ j (fun i => invFunOn (ψ i) (Metric.ball 0 R)) o) e) y := by
  rcases o with _ | i
  · exact contDiffAt_chartMetric_of_comap _ g.inner he hy
      (chart_mem_atlas (Space 3) (j (e.symm y))) (mem_chart_source _ _)
      (h.isClosed_caps hR).isOpen_compl hyV
      (fun x hx => (h.isLocalDiffeomorphOn ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt)
      (fun x _ v w => gluedForm_none v w)
      ((contDiffOn_chartMetric g (chart_mem_atlas _ _)).contDiffAt
        ((chartAt (Space 3) _).open_target.mem_nhds
          ((chartAt (Space 3) _).map_source (mem_chart_source _ _))))
  · obtain ⟨z, hz, hzy⟩ := hyV
    have hzf : invFunOn (ψ i) (Metric.ball 0 R) (e.symm y) ∈
        Metric.ball (0 : Space 3) (Real.exp ε⁻¹) := by
      rw [← hzy, (h.invFunOn_cap i hz).1, ← hRε]
      exact hz
    refine contDiffAt_chartMetric_of_comap _
      (fun z => surgeredNeck g a b (Q i) (φ i) z) he hy
      (show OpenPartialHomeomorph.refl (Space 3) ∈ atlas (Space 3) (Space 3) by simp)
      (mem_univ _) (V := ψ i '' Metric.ball 0 R) ?_ ⟨z, hz, hzy⟩
      (f := invFunOn (ψ i) (Metric.ball 0 R)) ?_ (fun x _ v w => gluedForm_some i v w) ?_
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [← (h.isLocalDiffeomorphOn_cap i).isLocalHomeomorphOn.map_nhds_eq hw]
      exact image_mem_map (Metric.isOpen_ball.mem_nhds hw)
    · rintro _ ⟨w, hw, rfl⟩
      exact (h.invFunOn_cap i hw).2.1.contMDiffAt.contMDiffWithinAt
    · rw [chartMetric_refl]
      exact (isMetricOn_surgeredNeck (hneck i) hε ha hab hεa).contDiffAt hzf

/-- **The metric after a surgery.** -/
theorem exists_metric (h : IsCapped (Real.exp ε⁻¹) φ K j ψ)
    (hneck : ∀ i, IsNeck g ε (Q i) (φ i)) (hε0 : 0 < ε) (hε : ε < 2) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) (hεa : Real.exp (-ε⁻¹) < √a) :
    ∃ gB : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : B => TangentSpace (𝓡 3) x),
      (∀ x ∉ ⋃ i, ψ i '' closedBall 0 1, ∀ v w, g.inner (j x) (mfderiv (𝓡 3) (𝓡 3) j x v)
        (mfderiv (𝓡 3) (𝓡 3) j x w) = gB.inner x v w) ∧
      ∀ i, ∀ z ∈ Metric.ball (0 : Space 3) (Real.exp ε⁻¹),
        pullback gB (ψ i) z = surgeredNeck g a b (Q i) (φ i) z := by
  set R := Real.exp ε⁻¹
  have hR : 1 < R := Real.one_lt_exp_iff.2 (inv_pos.2 hε0)
  have hball : ∀ i, IsOpen (ψ i '' Metric.ball 0 R) := fun i => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← (h.isLocalDiffeomorphOn_cap i).isLocalHomeomorphOn.map_nhds_eq hz]
    exact image_mem_map (Metric.isOpen_ball.mem_nhds hz)
  obtain ⟨gB, hgB⟩ := exists_metric_of_cover
    (V := fun o => o.elim (⋃ i, ψ i '' closedBall 0 1)ᶜ fun i => ψ i '' Metric.ball 0 R)
    (fun o => by
      cases o with
      | none => exact (h.isClosed_caps hR).isOpen_compl
      | some i => exact hball i)
    (fun x => by
      by_cases hx : x ∈ ⋃ i, ψ i '' closedBall 0 1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact ⟨some i, image_mono (Metric.closedBall_subset_ball hR) hi⟩
      · exact ⟨none, hx⟩)
    (gluedForm g a b Q φ j fun i => invFunOn (ψ i) (Metric.ball 0 R))
    (gluedForm_symm hneck hε ha hab hεa) (gluedForm_pos h rfl hneck hε ha hab hεa)
    (gluedForm_agree h hR (fun i => (hneck i).scale_pos.ne') ha hab hb)
    (gluedForm_smooth h hR rfl hneck hε ha hab hεa)
  refine ⟨gB, fun x hx v w => ((hgB none x hx v w).trans (gluedForm_none v w)).symm,
    fun i z hz => ?_⟩
  ext v w
  exact (hgB (some i) (ψ i z) (mem_image_of_mem _ hz) _ _).trans (gluedForm_cap h i hz v w)

end IsCapped

end Riemannian.Surgery

end
