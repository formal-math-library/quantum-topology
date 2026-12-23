/-
Actions on monopole Floer complexes of sections near a component of the spinor.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.Lines.ShiftActions

/-!
# Actions of sections near a component of the spinor

For data near a one-form, an action on the complex counts trajectories on which a generic section
vanishes.  The section may be chosen near a component of the spinor at a point.  If all trajectories
for the one-form on which this component vanishes lead from labels `(x, k + 1)` to `(x, k)`, then so
does the action, and its entries have all properties of the numbers for near sections.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_exists_isGenericSection`
-/

open Filter Finsupp FloerAnalysis Manifold MonopoleFloer Set SeibergWitten
open FurtherProofs.AdmissibleFloer (mapOfMatrix_single_apply)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {w : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η E : ℝ} {G : Type*} {act : G → ℝ}
  {lab : GradedLabel (fun m : G × ℕ => act m.1 + m.2) → Set (MonopoleFloer.Field Y)}

/-- **Sections near a component of the spinor** define actions that shift the labels, and their
entries have all properties `Φ` of the numbers of trajectories on which near sections vanish. -/
theorem IsClusterLabelling.eventually_exists_isGenericSection
    (h : (P.datum s).IsClusterLabelling lab w κ b a η E) (hκ : 0 < κ) (hη : 2 * η ≤ 1)
    (hE : 5 * ((a + 4) / κ) + 2 ≤ E) {t : ℝ} (ht : t ∈ Icc 0 1) {q}
    (hq : (P.datum s).TendsToForm q (w t))
    (hadm : ∀ n, IsAdmissiblePerturbation (P.datum s).isLocalFrameOn (P.datum s).field (q n))
    {p : Y} {ψ : ℍ[ℝ]} (hp : ∀ {l m v}, (P.datum s).IsLabelledFlow lab (fun _ => (w t, 0)) E l m v →
      l.degree ≤ m.degree + 2 →
      spinorInner (direction (P.datum s).isLocalFrameOn (P.datum s).field p) ((v 0).2 p) ψ = 0 →
        l.label = (m.label.1, m.label.2 + 1) ∧ l.degree = m.degree + 2) {x : G}
    {Φ : ℕ → ∀ X : (P.datum s).LabelledDatum lab a, X.toChange.datum.CriticalClass →
      X.toChange.datum.CriticalClass → ℤ → Prop}
    (hΦ : ∀ k : ℕ, act x + (k + 1) ≤ a → ∀ {δ : ℕ → ℝ}, Tendsto δ atTop (𝓝 0) → ∀ᶠ n in atTop,
      ∀ X : (P.datum s).LabelledDatum lab a, X.perturbation = q n →
      ∀ τ : {τ // IsGenericSection (P.datum s).isLocalFrameOn (P.datum s).field X.perturbation p τ},
        (∀ c, IsConfiguration (P.datum s).frame c → ‖τ.1 c - spinorInner
          (direction (P.datum s).isLocalFrameOn (P.datum s).field p) (c.spinor p) ψ‖ ≤ δ n) →
        ∀ g g', X.label g = (x, k + 1) → X.label g' = (x, k) →
          Φ k X g g' (integralCut X.orientation τ g g')) :
    ∀ᶠ n in atTop, ∃ τ : BlownUp Y → ℂ,
      IsGenericSection (P.datum s).isLocalFrameOn (P.datum s).field (q n) p τ ∧
        ∀ X : (P.datum s).LabelledDatum lab a, X.perturbation = q n → X.point = p → X.cut.1 = τ →
          IsShiftMap act a X.label X.degree X.action ∧ ∀ (k : ℕ) (g g'), act x + (k + 1) ≤ a →
            X.label g = (x, k + 1) → X.label g' = (x, k) →
              Φ k X g g' (X.action (single g 1) g') := by
  let D := P.datum s
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hqt (n : ℕ) : IsTame D.isLocalFrameOn D.field (q n) := by
    obtain ⟨_, _, _, _, R, ε, -, hqR⟩ := hq
    rw [show q n = (fun _ => (w t, 0)) + R.map (ε n) from funext (hqR n)]
    exact isTame_add hu hu0 (h.isTame t) (R.isTame _)
  choose τ hτ hτψ using fun n : ℕ => exists_isGenericSection_near hu hu0 (hqt n) (hadm n)
    (isBasepointSection_spinorInner hu0 p ψ) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [(eventually_all_finite ((finite_Iic ⌊a - act x⌋₊).subset
    fun k hk => Nat.le_floor (by linarith [show act x + (k + 1) ≤ a from hk]))).2 fun k hk =>
      hΦ k hk hδ, h.eventually_isShiftMap hκ hη hE ht hq hp hδ] with n h1 h2
  refine ⟨τ n, hτ n, fun X hX hXp hXτ => ?_⟩
  have key : ∀ (p' : Y)
      (σ : {τ // IsGenericSection D.isLocalFrameOn D.field X.perturbation p' τ}),
      p' = p → σ.1 = τ n →
      let U := matrixEndomorphism fun a b : X.toChange.datum.CriticalClass =>
        integralCut X.orientation σ a b
      IsShiftMap act a X.label X.degree U ∧ ∀ (k : ℕ) (g g'), act x + (k + 1) ≤ a →
        X.label g = (x, k + 1) → X.label g' = (x, k) → Φ k X g g' (U (single g 1) g') := by
    rintro _ σ rfl hσ
    have h3 := hτψ n
    rw [← hσ] at h3
    refine ⟨h2 X hX σ h3, fun k g g' hk hg hg' => ?_⟩
    have := X.isRegular.finite_criticalClass
    refine (congrArg (Φ k X g g') ?_).mpr (h1 k hk X hX σ h3 g g' hg hg')
    exact (mapOfMatrix_single_apply _ g 1 g').trans (one_mul _)
  exact key _ X.cut hXp hXτ

end FurtherProofs.MonopoleKnot.SliceDatum
