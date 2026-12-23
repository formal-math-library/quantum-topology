/-
Actions on monopole Floer complexes that lead along trajectories which pass a point.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.Lines.ShiftActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCounts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineLabels
import Canon.Lemmas.SeibergWitten.VortexSurface.PassageEntry

/-!
# Actions along trajectories that pass a point

For an exact one-form let all trajectories on which a component of the spinor vanishes at one point
lead from labels `(y, k + 1)` to labels `(y, k)`, and for one `x` let there be exactly one such
trajectory for each `k`, up to its clocks.  Then the action on the complexes of near regular data
leads from the generator with the label `(x, k + 1)` to that with the label `(x, k)`.

## Main result

* `SeibergWitten.HeegaardPlug.holdsForLabels_hasShifts_of_hasPassages`
-/

open Filter Finsupp FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set SeibergWitten
open FurtherProofs.AdmissibleFloer (mapOfMatrix_single_apply)
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {A : E.spinGenerators s → ℝ} {a : ℝ} {Q : DataPath Y}
  {r : ℝ}
  {lab : GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) → Set (MonopoleFloer.Field Y)}

/-- **The action leads from `(x, k + 1)` to `(x, k)`** if there are rigid trajectories that do so
and pass a point. -/
theorem hasShifts_of_hasPassages {x : E.spinGenerators s} {w : ℝ → Y → Fin 3 → ℝ} {κ : ℝ}
    {b : ℝ → ℝ} {η C : ℝ} (h : (Q.datum r).IsClusterLabelling lab w κ b a η C) (hκ : 0 < κ)
    (hη : 2 * η ≤ 1) (hC : 5 * ((a + 4) / κ) + 2 ≤ C) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hx : (Q.datum r).HasPassages lab (w t) a C x) : HasShifts Q r x (w t) lab a := by
  obtain ⟨p, ψ, ξ, hξ, hp, hS⟩ := hx
  let D := Q.datum r
  intro q hq hadm
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hqt (i : ℕ) : IsTame D.isLocalFrameOn D.field (q i) := by
    obtain ⟨_, _, _, _, R, ε, -, hqR⟩ := hq
    rw [show q i = (fun _ => (w t, 0)) + R.map (ε i) from funext (hqR i)]
    exact isTame_add hu hu0 (h.isTame t) (R.isTame _)
  choose τ hτ hτψ using fun i : ℕ => exists_isGenericSection_near hu hu0 (hqt i) (hadm i)
    (isBasepointSection_spinorInner hu0 p ψ) (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have hδ : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ᶠ i in atTop, ∀ k ∈ {k : ℕ | A x + (k + 1) ≤ a}, ∀ X : D.LabelledDatum lab a,
      X.perturbation = q i →
      ∀ τ : {τ // IsGenericSection D.isLocalFrameOn D.field X.perturbation p τ},
        (∀ c, IsConfiguration D.frame c → ‖τ.1 c -
          spinorInner (direction D.isLocalFrameOn D.field p) (c.spinor p) ψ‖ ≤ 1 / ((i : ℝ) + 1)) →
        ∀ g g', X.label g = (x, k + 1) → X.label g' = (x, k) →
          IsUnit (integralCut X.orientation τ g g') := by
    refine (eventually_all_finite ((finite_Iic ⌊a - A x⌋₊).subset fun k hk => ?_)).2 fun k hk => ?_
    · exact Nat.le_floor (by linarith [show A x + (k + 1) ≤ a from hk])
    · exact (hS k hk).some.eventually_isUnit_integralCut h ht hξ rfl hk hq hκ hη hC hδ
  filter_upwards [h1, h.eventually_isShiftMap hκ hη hC ht hq hp hδ] with i h1 h2
  refine ⟨p, τ i, hτ i, fun X hX hXp hXτ => ?_⟩
  have key : ∀ (p' : Y)
      (σ : {τ // IsGenericSection D.isLocalFrameOn D.field X.perturbation p' τ}),
      p' = p → σ.1 = τ i →
      let U := matrixEndomorphism fun a b : X.toChange.datum.CriticalClass =>
        integralCut X.orientation σ a b
      IsShiftMap A a X.label X.degree U ∧ ∀ (k : ℕ) (g g'), A x + (k + 1) ≤ a →
        X.label g = (x, k + 1) → X.label g' = (x, k) → IsUnit (U (single g 1) g') := by
    rintro _ σ rfl hσ
    have h3 := hτψ i
    rw [← hσ] at h3
    refine ⟨h2 X hX σ h3, fun k g g' hk hg hg' => ?_⟩
    have := X.isRegular.finite_criticalClass
    refine (congrArg IsUnit ?_).mpr (h1 k hk X hX σ h3 g g' hg hg')
    exact (mapOfMatrix_single_apply _ g 1 g').trans (one_mul _)
  exact key _ X.cut hXp hXτ

/-- **The action leads from `(x, k + 1)` to `(x, k)`**, for the labels of fine fields, if there are
such trajectories for all large bounds of the energy. -/
theorem holdsForLabels_hasShifts_of_hasPassages {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
    {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ} {C₀ : ℝ}
    (h : ∀ C, C₀ ≤ C → HoldsForLabels F w A P ν ε δ a x' m fun n Q r _ G _ _ lab => ∀ x,
      (Q.opposite.datum r).HasPassages (A := fun x : E.spinGenerators s => (F n).action x.1.1) lab
        (r • (G x).field) a (C * r) x) :
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r _ G _ _ lab => ∀ x,
      HasShifts (A := fun x : E.spinGenerators s => (F n).action x.1.1) Q.opposite r x
        (r • (G x).field) lab a := by
  set C := max C₀ (5 * Real.pi * (|a| + 4) + 2)
  refine (h C (le_max_left _ _)).of_isClusterLabelling (η₁ := 1 / 2) (by norm_num) C
    fun {n Q r G₀ G N d lab} hr hlab hx x => ?_
  obtain ⟨b, hb⟩ := hlab x
  have h1 : r • (G x).field = r • (G₀.field + (1 : ℝ) • ((G x).field - G₀.field)) := by
    rw [one_smul, add_sub_cancel]
  have h2 := hx x
  rw [h1] at h2 ⊢
  refine hasShifts_of_hasPassages (w := fun t => r • (G₀.field + t • ((G x).field - G₀.field))) hb
    (by positivity) (mul_one_div_cancel two_ne_zero).le ?_ ⟨zero_le_one, le_rfl⟩ h2
  rw [div_inv_eq_mul]
  have h3 : 5 * Real.pi * (|a| + 4) + 2 ≤ C := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity : 0 ≤ Real.pi * r)]

end SeibergWitten.HeegaardPlug
