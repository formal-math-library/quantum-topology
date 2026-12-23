/-
The number of counted trajectories near a rigid one, with its sign.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.GivenEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticNumber

/-!
# The signed number of trajectories near a rigid one

A rigid trajectory of an exact one-form is isolated for given means of its curvature.  For small
further perturbations there is one trajectory near it.  So the number of these trajectories is a
sign, and it is the sign of the linearised equations at the rigid one, times the signs of its ends.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_eventually_clockEntries_eq`
-/

open Filter MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.VortexSurface
open scoped Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine

open InstantonKnot

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ) {σ : D.LimitPath → ℤ} (hσ : IsPathSign ρ σ) {d₀ : D.Slice → Fin 3 → ℝ}
  (hD : D.perturbation = fun _ => (d₀, 0)) {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} {s₀ s₁ : D.Limit} {n₀ : ℤ}
  (hn : D.HasClockSign ρ b η s₀ s₁ z n₀) {w : D.Slice → Fin 3 → ℝ}
  (h : D.IsRigidLine (fun _ => w) (-(1 / 2)) b η x y z) (h₀ : D.IsLimitAt w x s₀)
  (h₁ : D.IsLimitAt w y s₁)
include hρ hσ hD hn h h₀ h₁

/-- **The number of trajectories near a rigid one**, with its sign: this is the sign of the
linearised equations at the rigid trajectory, times the signs of its ends. -/
theorem exists_eventually_clockEntries_eq {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [FiniteDimensional ℝ Φ] (Λ : (Fin m → ℝ) ≃L[ℝ] Φ) : ∃ r₀ > 0,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E} {c : ℕ → D.Change}
      {hr : ∀ n, (c n).datum.IsRegular} {d : ∀ n, (c n).datum.OrientationData}
      {a a' : ∀ n, (c n).datum.CriticalClass}, Tendsto ε atTop (𝓝 0) →
    (∀ n x, (c n).perturbation x = (w, 0) + Q.map (ε n) x) →
    (∀ r > 0, ∀ᶠ n in atTop,
      (∃ x', (a n).IsRepresentedBy x' ∧ IsNearPair D.isLocalFrameOn D.field 0 r x' x) ∧
        ∃ y', (a' n).IsRepresentedBy y' ∧ IsNearPair D.isLocalFrameOn D.field 0 r y' y) →
    ∀ {B : (ℝ × D.Slice → PairSpace) → ℝ}, (D.spinc.theory.IsCondition fun _ : Unit => B) →
    (D.IsPathCondition fun z' => B (D.pathEquiv (0, z'))) →
    (h.IsOnlyIn Q fun z' => B (D.pathEquiv (0, z'))) → B (D.pathEquiv (0, z)) < 0 →
    ∀ᶠ n in atTop,
      let N : CountedDatum := (hr n).counted (d n)
      let C (v : ℝ × D.Slice → PairSpace) : Φ := Λ fun i =>
        curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 -
          curvatureMean D.isLocalFrameOn D.field (b i) (η i) z
      ∀ {e E₀ E₁}, (c n).IsLimitSign (hr n).hasRegularLines ρ N.normalSigns.line e →
        (c n).HasEndSign (hr n).hasRegularLines σ e r₀ s₀ (a n) E₀ →
        (c n).HasEndSign (hr n).hasRegularLines σ e r₀ s₁ (a' n) E₁ →
          N.clockEntries C B (a n) (a' n) = basisSign Λ * (E₀ * E₁) * n₀ := by
  obtain ⟨r₀, hr₀, hN⟩ := h.exists_eventually_mul_eq hρ hσ hD hn h₀ h₁
  refine ⟨r₀, hr₀, fun {E} _ _ _ Q ε c hr d a a' hε hc hac B hB hB' hzB hBz => ?_⟩
  by_contra h2
  obtain ⟨φ, hφ, h3⟩ := extraction_forall_of_frequently fun k : ℕ =>
    (not_eventually.1 h2).and_eventually (h.eventually_exists_isOnlySolution Q Λ hε hc hac hB hB'
      hzB hBz (hr := hr) (d := d) (r := 1 / ((k : ℝ) + 1)) (by positivity))
  choose h3 x' y' z' hx hy hz hzr hv _ using h3
  let C (v : ℝ × D.Slice → PairSpace) (i : Fin m) : ℝ :=
    curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 -
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) z
  have hεφ := hε.comp hφ.tendsto_atTop
  have h4 (k : ℕ) := perturbation_eq_smallChange Q (hc (φ k))
  have h5 (r : ℝ) (hr : 0 < r) : ∀ᶠ k in atTop,
      IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' k) z := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hr] with k hk
    obtain ⟨γ, hγ, h5⟩ := hzr k
    exact ⟨γ, hγ, fun t q => ⟨(h5 t q).1, (h5 t q).2.1.trans hk, (h5 t q).2.2.1.trans hk,
      (h5 t q).2.2.2.trans hk⟩⟩
  have h6 := hN Q (fun k => (hr (φ k)).hasRegularLines) (fun k => (hr (φ k)).hasRegularLines)
    (x' := x') (y' := y') (z' := z') (ε := fun k => (ε (φ k), ε (φ k))) (θ := fun _ => 0)
    (F := fun k => ((c (φ k)).datum.family Unit).problem fun _ => C) (hεφ.prodMk_nhds hεφ)
    (fun _ => contMDiff_const) (fun _ _ _ => rfl) tendsToPath_zero (fun k x => hc _ x)
    (fun k x => hc _ x) (fun k => h4 k ▸ ⟨(hz k).smooth, (hz k).flow, (hz k).tendsto_atBot, _,
      const_mem_gaugeGroup norm_one, by rw [gaugeField_one]; exact (hz k).tendsto_atTop⟩)
    (fun k => (hz k).tendsto_atTop) h5 (fun _ => rfl) (fun k v _ => by
      rw [← h4 k]
      exact family_term (c (φ k)).datum () v) (fun _ _ _ => rfl)
  obtain ⟨k, hk⟩ := h6.exists
  refine h3 k fun {e E₀ E₁} he hE₀ hE₁ => ?_
  let N : CountedDatum := (hr (φ k)).counted (d (φ k))
  have hvk : (N.family Unit).IsOnlySolution (withLimits N.cylinder.toEnd
    (limits (a (φ k)) (a' (φ k)))) (fun v => Λ (C v)) B (N.pathEquiv (0, z' k)) := hv k
  obtain ⟨L, hL, hLi⟩ : ((N.family Unit).problem fun _ => C).IsRegular
      ((), N.pathEquiv (0, z' k)) :=
    (Problem.isRegular_change_iff (P := (N.family Unit).problem fun _ => C)
      (z := ((), N.pathEquiv (0, z' k))) (.refl ℝ Unit) Λ).1 hvk.isRegular
  obtain ⟨-, hLc, h7⟩ := hk L hL
  have h8 := (CountedDatum.clockEntries_eq_sgn (h.isCondition_clocks Λ) hvk).trans hvk.sgn_comp
  have h9 := N.normalSigns.areGivenBy.sgn_eq N.isRegular (hz k) hL hLi
  have h10 := he.isMultiple (.inl (y' k)) (.inl (x' k)) (bordered L) hLc (isInvertible_bordered hLi)
  have h11 := h7 he.smul he.smul ((hx k).symm ▸ hE₀) ((hy k).symm ▸ hE₁)
  rw [← hx k, ← hy k, hL.linearization_eq] at h8
  rw [← hx k, ← hy k, mul_assoc (basisSign Λ)]
  refine h8.trans (congrArg (basisSign Λ * ·) (h9.trans (h10.trans ?_)))
  rw [← h11, mul_comm (e _)]

end FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine
