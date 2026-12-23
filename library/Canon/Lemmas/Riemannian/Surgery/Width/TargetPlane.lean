/-
The time derivative of the ambient metrics of a Ricci flow on two tangent vectors.
-/
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Surgery.Width.FlowField
import Canon.Lemmas.Riemannian.Surgery.Width.PlaneAlgebra

/-!
# The ambient metrics of a three-dimensional Ricci flow on two tangent vectors

Along a Ricci flow `g` the rate of the ambient metrics `G` is `-2 Ric` on vectors tangent to the
embedded manifold, and the curvature of `G` on them is that of `g`.  In dimension three, with
`m = (G(X, X) + G(Y, Y)) / 2`, `Φ = (G(X, X) - G(Y, Y)) / 2 + i G(X, Y)` and
`K = G(R(X, Y) Y, X)`, half the rate on `X` and `Y` is at most `-K / m - (R₀ / 2) m + C |Φ|` when
`R₀` bounds the scalar curvature below, with `C` uniform on compact intervals of times.

## Main results

* `Riemannian.Width.ambientMetric_chart`, `Riemannian.Width.fieldRate_chart`,
  `Riemannian.Width.curvature_chart`: the three forms on tangent vectors, read in a chart.
* `Riemannian.Width.exists_ambient_plane_bounds`: the bounds.
* `Riemannian.Width.IsTube.fderiv_retraction_fixed_of_tendsto`: tangency passes to limits.
-/

open Filter Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {χ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {p : M}

omit [IsManifold (𝓡 n) ∞ M] in
/-- A point of the embedded manifold lies in the domain of the retraction. -/
theorem IsTube.map_mem (hT : IsTube (n := n) ι r χ U) (p : M) : ι p ∈ U :=
  hT.tsupport_subset (subset_tsupport _
    (show χ (ι p) ≠ 0 by rw [(hT.eventually_eq_one p).self_of_nhds]; exact one_ne_zero))

omit [IsManifold (𝓡 n) ∞ M] in
/-- The derivatives of a map into the embedded manifold are fixed by the differential of the
retraction. -/
theorem IsTube.fderiv_apply_eq_self (hT : IsTube (n := n) ι r χ U) {u : ℂ → EuclideanSpace ℝ (Fin N)}
    (hu : ∀ z, u z ∈ range ι) {z : ℂ} (hd : DifferentiableAt ℝ u z) (v : ℂ) :
    fderiv ℝ (ι ∘ r) (u z) (fderiv ℝ u z v) = fderiv ℝ u z v := by
  have hc : (ι ∘ r) ∘ u = u := funext fun w => by
    obtain ⟨q, hq⟩ := hu w
    simp [← hq, hT.left_inv]
  have hU : u z ∈ U := by
    obtain ⟨q, hq⟩ := hu z
    exact hq ▸ hT.map_mem q
  have hr : DifferentiableAt ℝ (ι ∘ r) (u z) := mdifferentiableAt_iff_differentiableAt.1
    ((hT.contMDiff_embedding.mdifferentiable (by simp) _).comp (u z)
      ((hT.contMDiffOn_retraction.contMDiffAt (hT.isOpen.mem_nhds hU)).mdifferentiableAt (by simp)))
  have h := fderiv_comp z hr hd
  rw [hc] at h
  exact (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin N) => L v) h).symm

omit [IsManifold (𝓡 n) ∞ M] in
/-- A limit of vectors that the differential of the retraction fixes is fixed. -/
theorem IsTube.fderiv_retraction_fixed_of_tendsto (hT : IsTube (n := n) ι r χ U) {α : Type*}
    {l : Filter α} [l.NeBot] {x : α → EuclideanSpace ℝ (Fin N)} {X : α → EuclideanSpace ℝ (Fin N)}
    {x₀ X₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ U) (hx : Tendsto x l (𝓝 x₀))
    (hX : Tendsto X l (𝓝 X₀)) (hfix : ∀ᶠ a in l, fderiv ℝ (ι ∘ r) (x a) (X a) = X a) :
    fderiv ℝ (ι ∘ r) x₀ X₀ = X₀ := by
  have hs : ContDiffAt ℝ ∞ (ι ∘ r) x₀ := contMDiffAt_iff_contDiffAt.1
    (hT.contMDiff_embedding.contMDiffAt.comp x₀
      (hT.contMDiffOn_retraction.contMDiffAt (hT.isOpen.mem_nhds hx₀)))
  have hc : ContinuousAt (fderiv ℝ (ι ∘ r)) x₀ :=
    (hs.fderiv_right (m := ∞) (by simp)).continuousAt
  exact tendsto_nhds_unique (((continuous_fst.clm_apply continuous_snd).tendsto _).comp
      ((hc.tendsto.comp hx).prodMk_nhds hX))
    (hX.congr' (hfix.mono fun a ha => ha.symm))

/-- In a chart the retraction inverts the differential of the parametrisation. -/
theorem IsTube.fderiv_chart_left_inverse (hT : IsTube (n := n) ι r χ U)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hp : p ∈ e.source)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (e ∘ r) (ι p) (fderiv ℝ (ι ∘ e.symm) (e p) v) = v := by
  obtain ⟨hR, hφ, -⟩ := hT.chart_read (g := g) he (hT.map_mem p)
    (by rw [hT.left_inv]; exact hp)
  rw [hT.left_inv] at hφ
  have hh : (e ∘ r) ∘ (ι ∘ e.symm) =ᶠ[𝓝 (e p)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with w hw
    simp [hT.left_inv, e.right_inv hw]
  have h := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (e p) (by simpa [e.left_inv hp] using hR.differentiableAt (by simp))
    (hφ.differentiableAt (by simp)), fderiv_id] at h
  simpa [e.left_inv hp] using congrArg
    (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) h

/-- The ambient metric on tangent vectors is the metric in a chart. -/
theorem ambientMetric_chart (hT : IsTube (n := n) ι r χ U)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hp : p ∈ e.source)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ambientMetric g ι r χ (ι p) (fderiv ℝ (ι ∘ e.symm) (e p) v)
        (fderiv ℝ (ι ∘ e.symm) (e p) w) = chartMetric g.inner e (e p) v w := by
  rw [(ambientMetric_eventually_eq (g := g) hT he hp).self_of_nhds,
    hT.fderiv_chart_left_inverse g he hp, hT.fderiv_chart_left_inverse g he hp]
  simp [hT.left_inv]

/-- The curvature of the ambient metric on tangent vectors is that of the metric in a chart. -/
theorem curvature_chart (hT : IsTube (n := n) ι r χ U)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hp : p ∈ e.source)
    (u v w x : EuclideanSpace ℝ (Fin n)) :
    ambientMetric g ι r χ (ι p)
        (curvature (ambientMetric g ι r χ) (ι p) (fderiv ℝ (ι ∘ e.symm) (e p) u)
          (fderiv ℝ (ι ∘ e.symm) (e p) v) (fderiv ℝ (ι ∘ e.symm) (e p) w))
        (fderiv ℝ (ι ∘ e.symm) (e p) x) =
      chartMetric g.inner e (e p) (curvature (chartMetric g.inner e) (e p) u v w) x := by
  have h := (map_curvature_ambientMetric (g := g) hT he (e.map_source hp)).2 u v w
  rw [e.left_inv hp] at h
  rw [← h, ambientMetric_chart hT he hp]

/-- A vector that the differential of the retraction fixes is the image of its coordinates in the
preferred chart, which are also its image under the retraction. -/
theorem IsTube.tangent_read (hT : IsTube (n := n) ι r χ U)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {p : M} {X : EuclideanSpace ℝ (Fin N)}
    (hX : fderiv ℝ (ι ∘ r) (ι p) X = X) :
    fderiv ℝ (ι ∘ (chartAt (EuclideanSpace ℝ (Fin n)) p).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) p p)
        (fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin n)) p ∘ r) (ι p) X) = X := by
  obtain ⟨-, -, h⟩ := hT.chart_read (g := g) (chart_mem_atlas _ p) (hT.map_mem p)
    (by rw [hT.left_inv]; exact mem_chart_source _ p)
  have := (h X X).2
  rw [hT.left_inv] at this
  exact this.symm.trans hX

/-- The differential of the preferred chart at its centre is the identity. -/
theorem mfderiv_chartAt_apply (x : M) (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x) x w = w := by
  have h1 := (transition_chartAt (chart_mem_atlas _ x) (mem_chart_source _ x)).2 w
  rw [Filter.EventuallyEq.fderiv_eq (f := id)] at h1
  · rw [fderiv_id] at h1
    exact h1.symm
  · exact (chartAt (EuclideanSpace ℝ (Fin n)) x).eventually_right_inverse
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))

/-- The differential of the retraction at a point of the manifold, read in the preferred chart. -/
theorem IsTube.mfderiv_retraction (hT : IsTube (n := n) ι r χ U) (p : M)
    (X : EuclideanSpace ℝ (Fin N)) :
    (mfderiv (𝓡 N) (𝓡 n) r (ι p) X : EuclideanSpace ℝ (Fin n)) =
      fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin n)) p ∘ r) (ι p) X := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp (ι p)
    ((mdifferentiable_of_mem_atlas (I := 𝓡 n) (chart_mem_atlas _ p)).mdifferentiableAt
      (by rw [hT.left_inv]; exact mem_chart_source _ p))
    ((hT.contMDiffOn_retraction.contMDiffAt
      (hT.isOpen.mem_nhds (hT.map_mem p))).mdifferentiableAt (by simp))]
  show _ = mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) p) (r (ι p))
    (mfderiv (𝓡 N) (𝓡 n) r (ι p) X)
  generalize mfderiv (𝓡 N) (𝓡 n) r (ι p) X = w
  rw [hT.left_inv]
  exact (mfderiv_chartAt_apply p w).symm

variable {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ}

/-- The rate of the ambient metrics on tangent vectors is `-2 Ric` in the preferred chart. -/
theorem fieldRate_chart (hT : IsTube (n := n) ι r χ U) (hg : IsRicciFlowOn g I) {t : ℝ}
    (ht : t ∈ I) (p : M) (v w : EuclideanSpace ℝ (Fin n)) :
    fieldRate (fun s => ambientMetric (g s) ι r χ) I t (ι p)
        (fderiv ℝ (ι ∘ (chartAt (EuclideanSpace ℝ (Fin n)) p).symm)
          (chartAt (EuclideanSpace ℝ (Fin n)) p p) v)
        (fderiv ℝ (ι ∘ (chartAt (EuclideanSpace ℝ (Fin n)) p).symm)
          (chartAt (EuclideanSpace ℝ (Fin n)) p p) w) =
      -2 * ricci (chartMetric (g t).inner (chartAt (EuclideanSpace ℝ (Fin n)) p))
        (chartAt (EuclideanSpace ℝ (Fin n)) p p) v w := by
  have key : ∀ q : M, q = p → ∀ a b : EuclideanSpace ℝ (Fin n),
      ricciTensor (g t) q a b = ricciTensor (g t) p a b := by
    rintro q rfl a b
    rfl
  rw [fieldRate_ambientMetric hT hg ht, (hT.eventually_eq_one p).self_of_nhds, one_mul]
  congr 1
  refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin n) => ricciTensor (g t) (r (ι p)) a b)
    ((hT.mfderiv_retraction p _).trans
      (hT.fderiv_chart_left_inverse (g t) (chart_mem_atlas _ p) (mem_chart_source _ p) v))
    ((hT.mfderiv_retraction p _).trans
      (hT.fderiv_chart_left_inverse (g t) (chart_mem_atlas _ p) (mem_chart_source _ p) w))).trans ?_
  exact key _ (hT.left_inv p) v w

end Riemannian.Width

namespace Riemannian.Width

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {χ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}

/-- **The bounds on two tangent vectors.**  Along a Ricci flow of a closed three-manifold half
the rate of the ambient metrics on tangent vectors `X`, `Y` is at most
`-K / m - (R₀ / 2) m + C |Φ|` where `R₀` bounds the scalar curvature below, it is at most `C m` in
absolute value, and `|K| ≤ C m²`. -/
theorem exists_ambient_plane_bounds (hT : IsTube (n := 3) ι r χ U) (hg : IsRicciFlowOn g I)
    {t₀ t₁ : ℝ} (hsub : Icc t₀ t₁ ⊆ I) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc t₀ t₁, ∀ R₀ : ℝ, (∀ p, R₀ ≤ Global.scal (g t) p) →
      ∀ x ∈ range ι, ∀ X Y, fderiv ℝ (ι ∘ r) x X = X → fderiv ℝ (ι ∘ r) x Y = Y →
        let G := ambientMetric (g t) ι r χ
        let G' := fieldRate (fun s => ambientMetric (g s) ι r χ) I t
        let m := (G x X X + G x Y Y) / 2
        let K := G x (curvature G x X Y Y) X
        (G' x X X + G' x Y Y) / 2 ≤
            -(K / m) - R₀ / 2 * m + C * ‖(⟨(G x X X - G x Y Y) / 2, G x X Y⟩ : ℂ)‖ ∧
          |(G' x X X + G' x Y Y) / 2| ≤ C * m ∧ |K| ≤ C * m ^ 2 := by
  have hI : UniqueDiffOn ℝ I := by
    obtain ⟨c, hc, d, hd, hcd⟩ := hg.nontrivial.exists_lt
    exact uniqueDiffOn_convex hg.ordConnected.convex ((nonempty_Ioo.2 hcd).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hg.ordConnected.out hc hd)) isOpen_Ioo))
  obtain ⟨C, hC0, hC⟩ := exists_family_bounds hI (contDiffOn_ambientFamily hT hg)
    (isCompact_range hT.contMDiff_embedding.continuous) hsub
    fun t x v hv => (isMetricOn_ambientMetric (g := g t) hT).pos x (mem_univ x) v hv
  refine ⟨11 / 4 * C, by positivity, fun t ht R₀ hR₀ x ⟨p, hp⟩ X Y hX hY => ?_⟩
  subst hp
  intro G G' m K
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) p with he
  set y := e p with hy
  set dφ := fderiv ℝ (ι ∘ e.symm) y with hdφ
  set V := fderiv ℝ (e ∘ r) (ι p) X
  set W := fderiv ℝ (e ∘ r) (ι p) Y
  have hV : dφ V = X := hT.tangent_read (g t) hX
  have hW : dφ W = Y := hT.tangent_read (g t) hY
  set h := chartMetric (g t).inner e with hh
  have hM : IsMetricOn h e.target := isMetricOn_chartMetric (g t) (chart_mem_atlas _ p)
  have hyt : y ∈ e.target := e.map_source (mem_chart_source _ p)
  have hG : ∀ a b, G (ι p) (dφ a) (dφ b) = h y a b := fun a b =>
    ambientMetric_chart hT (chart_mem_atlas _ p) (mem_chart_source _ p) a b
  have hG' : ∀ a b, G' (ι p) (dφ a) (dφ b) = -2 * ricci h y a b := fun a b =>
    fieldRate_chart hT hg (hsub ht) p a b
  have hΛ : ∀ a, |ricci h y a a| ≤ C / 2 * h y a a := fun a => by
    have h1 : |G' (ι p) (dφ a) (dφ a)| ≤ C * G (ι p) (dφ a) (dφ a) :=
      (hC t ht (ι p) (mem_range_self p) _).1
    rw [hG', hG, abs_mul, abs_neg, abs_two] at h1
    linarith
  have hR : R₀ ≤ Coord.scal h y := hR₀ p
  have hK : K = h y (curvature h y V W W) V := by
    rw [← curvature_chart (g := g t) hT (chart_mem_atlas _ p) (mem_chart_source _ p), ← hy,
      ← hdφ, hV, hW]
  have hm : m = (h y V V + h y W W) / 2 := by rw [← hG, ← hG, hV, hW]
  have hnn : ∀ a, 0 ≤ h y a a := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (hM.pos y hyt a ha).le
  have hm0 : 0 ≤ m := by rw [hm]; linarith [hnn V, hnn W]
  rw [show G' (ι p) X X = -2 * ricci h y V V by rw [← hG', hV],
    show G' (ι p) Y Y = -2 * ricci h y W W by rw [← hG', hW],
    show G (ι p) X X = h y V V by rw [← hG, hV], show G (ι p) Y Y = h y W W by rw [← hG, hW],
    show G (ι p) X Y = h y V W by rw [← hG, hV, hW], hK]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := ThreeDim.neg_ricci_add_ricci_le hM hyt hΛ V W
    rw [← hm] at h1
    have h2 : R₀ / 2 * m ≤ Coord.scal h y / 2 * m :=
      mul_le_mul_of_nonneg_right (by linarith) hm0
    linarith
  · have h1 := hΛ V
    have h2 := hΛ W
    rw [abs_le] at h1 h2 ⊢
    have : 0 ≤ C * m := mul_nonneg hC0 hm0
    rw [hm] at this ⊢
    constructor <;> linarith
  · refine (ThreeDim.abs_curvature_le hM hyt hΛ V W).trans_eq ?_
    rw [← hm]
    ring

end Riemannian.Width
