/-
The action of monopole Floer theory shifts the labels of the clusters by one.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ShiftMap
import Canon.Lemmas.MonopoleFloer.Lines.LabelledLimits
import Canon.Lemmas.MonopoleFloer.Lines.TrajectoryLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.PhaseComponent

/-!
# The action and the labels

The clusters of the stationary pairs of a one-form have labels `(x, n)`.  The action of near data
counts the trajectories on which a section vanishes.  If the section is near a component of the
spinor at the basepoint, then these trajectories tend to exact ones where this component vanishes.
If these lead from `(x, n + 1)` to `(x, n)`, then so does the action, up to terms of larger inner
degrees.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_isShiftMap`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set SeibergWitten
open FurtherProofs.AdmissibleFloer (mapOfMatrix_single_apply)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

section Datum

variable {D : SliceDatum} {p : D.Slice} {ψ : ℍ[ℝ]}

/-- **The entries of the action** come from trajectories of index two on which the section vanishes
at the time zero.  So if the section is near a component of the normalised spinor, then this
component is small there. -/
private theorem Change.exists_isTrajectoryOfIndex {c : D.Change} (hr : c.datum.IsRegular)
    (d : c.datum.OrientationData)
    (τ : {τ // IsGenericSection D.isLocalFrameOn D.field c.perturbation p τ}) {δ : ℝ}
    (hτ : ∀ x, IsConfiguration D.frame x →
      ‖τ.1 x - spinorInner (direction D.isLocalFrameOn D.field p) (x.spinor p) ψ‖ ≤ δ)
    {g g' : c.datum.CriticalClass}
    (h : matrixEndomorphism (fun a b : c.datum.CriticalClass => integralCut d τ a b) (.single g 1)
      g' ≠ 0) :
    ∃ z, c.datum.IsTrajectoryOfIndex g g' 2 z ∧
      ‖spinorInner (direction D.isLocalFrameOn D.field p) ((z 0).2 p) ψ‖ ≤
        √(∫ y, ‖(z 0).2 y‖ ^ 2 ∂frameVolume D.frame) * δ := by
  have := hr.finite_criticalClass
  have h1 : integralCut d τ (g : CriticalClass _) g' ≠ 0 := fun h1 =>
    h ((mapOfMatrix_single_apply _ g 1 g').trans ((one_mul _).trans h1))
  rw [integralCut, if_neg fun h => g.notMem_stableClasses h.1] at h1
  obtain ⟨-, γ, hγ, h2, h3, -⟩ := nonempty_of_signedCount_ne_zero h1
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := (isTrajectory_iff (D := c.datum)).1 hγ
  refine ⟨z, ⟨x, y, hx, hy, hz,
    ((hr.hasDimension_iff hx.isGenerator hy.isGenerator hz).1 h2).symm⟩, ?_⟩
  have h4 := hτ _ (hγ.2.1 0)
  rw [h3, zero_sub, norm_neg] at h4
  have h5 := blowDown_blowUp D.isLocalFrameOn (isSmoothField_slice hz.smooth 0)
    (right_ne_zero_of_smul (spinor_ne_zero (hγ.2.1 0)))
  rw [← congrArg (fun x => spinorInner _ (x.2 p) ψ) h5]
  exact (congrArg norm (spinorInner_smul_left _ _ _ _)).trans_le ((norm_mul _ _).trans_le
    (mul_le_mul (Complex.norm_of_nonneg (Real.sqrt_nonneg _)).le h4 (norm_nonneg _)
      (Real.sqrt_nonneg _)))

/-- If the components of the normalised spinors at the point `p` tend to zero, then that of the
limit vanishes. -/
private theorem spinorInner_eq_zero_of_le {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    {v : ℝ → MonopoleFloer.Field D.Slice} {g : ℕ → D.Slice → ℂ} (hz : ∀ n, IsSmoothFamily (z n))
    (hv : IsSmoothFamily v) (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
    (h : TendsToPath D.frame univ (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z n t)) v)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hp : ∀ n, ‖spinorInner (direction D.isLocalFrameOn D.field p) ((z n 0).2 p) ψ‖ ≤
      √(∫ y, ‖(z n 0).2 y‖ ^ 2 ∂frameVolume D.frame) * δ n) :
    spinorInner (direction D.isLocalFrameOn D.field p) ((v 0).2 p) ψ = 0 := by
  obtain ⟨P⟩ := nonempty_phaseAtlas D.isLocalFrameOn
  obtain ⟨k, hk⟩ := P.exists_weight_ne_zero p
  have h1 := (tendsto_phaseComponent_mul hz hv hg h P ψ ψ tendsto_const_nhds hk hk).norm
  have h2 := (((tendsto_integral_norm_sq_spinor hz hv hg h).sqrt.mul hδ).pow 2)
  have h3 (c : MonopoleFloer.Field D.Slice) : ‖D.phaseComponent P k ψ c p‖ =
      ‖spinorInner (direction D.isLocalFrameOn D.field p) (c.2 p) ψ‖ := by
    rw [phaseComponent, norm_mul, PhaseAtlas.factor, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [norm_mul, RCLike.norm_conj, h3, ← sq] at h1
  rw [mul_zero, zero_pow two_ne_zero] at h2
  have h4 := le_of_tendsto_of_tendsto' h1 h2 fun n => pow_le_pow_left₀ (norm_nonneg _) (hp n) 2
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h4.antisymm (sq_nonneg _)))

end Datum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {w : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η E : ℝ} {G : Type*} {act : G → ℝ}
  {lab : GradedLabel (fun m : G × ℕ => act m.1 + m.2) → Set (MonopoleFloer.Field Y)}

/-- **The action shifts the labels** by one point, up to terms of larger inner degrees, if all exact
trajectories do so whose spinor vanishes at the basepoint. -/
theorem IsClusterLabelling.eventually_isShiftMap
    (h : (P.datum s).IsClusterLabelling lab w κ b a η E) (hκ : 0 < κ) (hη : 2 * η ≤ 1)
    (hE : 5 * ((a + 4) / κ) + 2 ≤ E) {t : ℝ} (ht : t ∈ Icc 0 1) {q}
    (hq : (P.datum s).TendsToForm q (w t)) {p : Y} {ψ : ℍ[ℝ]}
    (hp : ∀ {l m v}, (P.datum s).IsLabelledFlow lab (fun _ => (w t, 0)) E l m v →
      l.degree ≤ m.degree + 2 →
      spinorInner (direction (P.datum s).isLocalFrameOn (P.datum s).field p) ((v 0).2 p) ψ = 0 →
        l.label = (m.label.1, m.label.2 + 1) ∧ l.degree = m.degree + 2) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) : ∀ᶠ n in atTop, ∀ X : (P.datum s).LabelledDatum lab a,
      X.perturbation = q n → ∀ τ : {τ // IsGenericSection (P.datum s).isLocalFrameOn
        (P.datum s).field X.perturbation p τ}, (∀ c, IsConfiguration (P.datum s).frame c →
          ‖τ.1 c - spinorInner (direction (P.datum s).isLocalFrameOn (P.datum s).field p)
            (c.spinor p) ψ‖ ≤ δ n) →
        IsShiftMap act a X.label X.degree
          (matrixEndomorphism fun a b => integralCut X.orientation τ a b) := by
  by_contra h0
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 h0).and_eventually (h.eventually_exists_labels rfl hκ hη hE ht hq))
  have key (n : ℕ) : ∃ l m z, (P.datum s).IsLabelledFlow lab (q (φ n)) E l m z ∧
      l.degree ≤ m.degree + 2 ∧
      ¬(l.label = (m.label.1, m.label.2 + 1) ∧ l.degree = m.degree + 2) ∧
      ‖spinorInner (direction (P.datum s).isLocalFrameOn (P.datum s).field p) ((z 0).2 p) ψ‖ ≤
        √(∫ y, ‖(z 0).2 y‖ ^ 2 ∂frameVolume (P.datum s).frame) * δ (φ n) := by
    obtain ⟨h2, h3⟩ := h1 n
    simp only [IsShiftMap, not_forall] at h2
    obtain ⟨X, hX, τ, hτ, g, hg, g', hgg, h4⟩ := h2
    obtain ⟨z, hz, hδz⟩ := Change.exists_isTrajectoryOfIndex X.isRegular X.orientation τ hτ hgg
    obtain ⟨l, m, hl, hml, hlg, hmg, h5⟩ := (h3 X hX).1 hz hg
    rw [← hlg, ← hmg] at h4
    refine ⟨l, m, z, hl, not_lt.1 fun h6 => h4 (.inr ?_), fun h6 => h4 (.inl ⟨h6.1, by omega⟩),
      hδz⟩
    obtain rfl | h7 := hml
    · omega
    · exact ⟨h7.1, by omega⟩
  choose l m z hz hlm hne hδz using key
  obtain ⟨ψ', hψ, g, l', m', v, hg, hv, hzv, hd⟩ :=
    h.exists_isLabelledFlow ht hq hφ.tendsto_atTop hz
  obtain ⟨d, hl, hm⟩ := hd 0
  have h2 := spinorInner_eq_zero_of_le (fun n => (hz _).isFlowOn.1) hv.isFlowOn.1 hg hzv
    (hδ.comp (hφ.comp hψ).tendsto_atTop) fun n => hδz _
  have h3 := hlm (ψ' 0)
  have h4 : l'.degree ≤ (l (ψ' 0)).degree + d := by
    obtain rfl | h4 := hl
    exacts [le_rfl, h4.2.le]
  have h5 : (m (ψ' 0)).degree + d ≤ m'.degree := by
    obtain h5 | h5 := hm
    exacts [(congrArg GradedLabel.degree h5).le, h5.2.le]
  obtain ⟨h6, h7⟩ := hp hv (by omega) h2
  obtain rfl | h8 := hl
  · obtain rfl | h9 := hm
    · exact hne _ ⟨h6, by omega⟩
    · have := h9.2
      dsimp at *
      omega
  · have := h8.2
    dsimp at *
    omega

end FurtherProofs.MonopoleKnot.SliceDatum
