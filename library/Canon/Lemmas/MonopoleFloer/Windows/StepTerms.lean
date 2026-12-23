/-
The perturbations of short steps along a path of data are near its one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearForms
import Canon.Lemmas.MonopoleFloer.Lines.StepPerturbation

/-!
# Perturbations of short steps

A short step along a path of data of monopole Floer theory joins data with perturbations near the
one-forms of the path.  Around the step the one-forms of the path act and a small one-form.  All
these perturbations are near the one-forms of the path, and long before and after the step the given
perturbations act alone.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.stepPerturbation_of_le`,
  `FurtherProofs.MonopoleKnot.DataPath.stepPerturbation_of_ge`: **long before and after the step**
  the given perturbations act.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isNearTerm`: the perturbations of a short
  step are **near the one-forms**.
-/

open MonopoleFloer Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] (P : DataPath Y V)

/-- The norms of a one-form with given components at near times. -/
private theorem exists_fieldNorm_oneForm_le [MeasurableSpace Y] [BorelSpace Y] (t : V) :
    ∃ ρ > 0, ∀ s, ‖s - t‖ ≤ ρ → ∀ b : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
      fieldNorm (P.frame s) 0 (b, 0) ≤ 2 * fieldNorm (P.frame t) 0 (b, 0) := by
  obtain ⟨ρ, hρ, h⟩ := P.exists_fieldNorm_transfer_le t
  refine ⟨ρ, hρ, fun s hs b hb => ?_⟩
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] :=
    (QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)).symm.toLinearMap ∘ₗ
      LinearMap.pi ![0, .proj 0, .proj 1, .proj 2]
  have hL (v : Fin 3 → ℝ) : ‖L v‖ ^ 2 = ∑ i, v i ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_three]
    show (0 : ℝ) ^ 2 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = _
    ring
  have h1 (s : V) :
      fieldNorm (P.frame s) 0 (b, 0) = fieldNorm (P.frame s) 0 (0, fun y => L (b y)) := by
    refine (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 ?_
    change fieldNorm (P.frame s) 0 (b, 0) ^ 2 = fieldNorm (P.frame s) 0 (0, fun y => L (b y)) ^ 2
    rw [fieldNorm_zero_sq, fieldNorm_zero_sq]
    simp [hL]
  have h2 : P.transfer s t (0, fun y => L (b y)) = (0, fun y => L (b y)) :=
    Prod.ext (funext fun y => by simp [transfer]) rfl
  have h3 := (h s hs (0, fun y => L (b y))
    ⟨contMDiff_const, L.toContinuousLinearMap.contMDiff.comp hb⟩).2
  rw [h2] at h3
  rwa [h1, h1]

section Rest

variable {P} [MeasurableSpace Y] [BorelSpace Y] {s s' : V} {r ρ : ℝ}
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {b : ℝ → Y → Fin 3 → ℝ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (hb : IsSmallForm e ρ ![-1, 0] b)
include hb

omit [CompactSpace Y] [T2Space Y] in
/-- The small form acts around the step only. -/
private theorem eq_zero_of_one_lt (hr : 1 < |r|) : b r = 0 := hb.eq_zero fun j hj => by
  fin_cases j <;> simp at hj <;> rcases lt_abs.1 hr with h | h <;> linarith

/-- **Long before a step** the first perturbation acts. -/
theorem stepPerturbation_of_le (hr : r ≤ -23) : P.stepPerturbation s s' q q' b r = q :=
  funext fun x => by
    rw [P.stepPerturbation_of_nonpos (by linarith), eq_zero_of_one_lt hb (lt_abs.2 (.inr
      (by linarith))), Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]
    exact add_zero _

/-- **Long after a step** the second perturbation acts. -/
theorem stepPerturbation_of_ge (hr : 23 ≤ r) : P.stepPerturbation s s' q q' b r = q' :=
  funext fun x => by
    rw [P.stepPerturbation_of_one_le (by linarith), eq_zero_of_one_lt hb (lt_abs.2 (.inl
      (by linarith))), Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]
    exact add_zero _

/-- Around the step only the one-forms of the path act. -/
private theorem stepPerturbation_eq_form (hr : 1 < |r|) (hr' : |r| ≤ 22) {s₀ : V}
    (hs₀ : (TimeLine.step s s').toFun r = s₀) :
    P.stepPerturbation s s' q q' b r = fun _ => (P.form s₀, 0) :=
  funext fun x => by rw [P.stepPerturbation_of_abs_le hr', eq_zero_of_one_lt hb hr, add_zero, hs₀]

/-- Before and after the step multiples of the given differences act. -/
private theorem exists_stepPerturbation_sub_eq (x : MonopoleFloer.Field Y) :
    ∃ a ∈ Icc (0 : ℝ) 1, (r < -22 → P.stepPerturbation s s' q q' b r x - (P.form s, 0) =
      a • (q x - (P.form s, 0))) ∧ (22 < r → P.stepPerturbation s s' q q' b r x - (P.form s', 0) =
        a • (q' x - (P.form s', 0))) := by
  have h0 (r : ℝ) : Real.smoothTransition r ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  rcases le_total r 0 with h | h
  · refine ⟨_, h0 (-22 - r), fun hr => ?_, fun hr => by linarith⟩
    rw [P.stepPerturbation_of_nonpos h, eq_zero_of_one_lt hb (lt_abs.2 (.inr (by linarith))),
      add_assoc, add_sub_cancel_left]
    exact add_zero _
  · refine ⟨_, h0 (r - 22), fun hr => by linarith, fun hr => ?_⟩
    rw [P.stepPerturbation_of_one_le (by linarith), eq_zero_of_one_lt hb (lt_abs.2 (.inl
      (by linarith))), add_assoc, add_sub_cancel_left]
    exact add_zero _

end Rest

variable [ConnectedSpace Y]

/-- **The perturbations of a short step** and a small form are near the one-forms. -/
theorem exists_forall_isNearTerm [MeasurableSpace Y] [BorelSpace Y] (t : V) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ {s s'}, ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.IsNearChange δ c →
      P.IsNearChange δ c' → ∀ {b}, IsSmallForm (P.frame t) δ ![-1, 0] b →
      ∀ {T : (ℝ × Y → PairSpace) → ℝ × Y → PairSpace},
        (∀ v, (P.line (.step s s')).theory.IsField v →
          T v = ((P.comp (TimeLine.step s s').contDiff).datum 0).pathEquiv
            (0, fun r => P.stepPerturbation s s' c.perturbation c'.perturbation b r
              ((P.comp (TimeLine.step s s').contDiff).slice v r))) →
        P.IsNearTerm (.step s s') c.perturbation c'.perturbation ρ 5 T := by
  have hM := BorelSpace.measurable_eq (α := Y)
  subst hM
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨δ, hδ, h0⟩ := P.exists_fieldNorm_oneForm_le t
  refine ⟨min (δ / 4) (ρ / 2), by positivity, ?_⟩
  intro s s' hs hs' c c' hc hc' b hb T hT
  have hL := (TimeLine.isSlow_step (hs.trans (min_le_left _ _)) (hs'.trans (min_le_left _ _))).1
  have h1 {τ : ℝ} (hτ : τ < -1) : (TimeLine.step s s').toFun τ = s := TimeLine.eq_left _ τ hτ
  have h2 {τ : ℝ} (hτ : 1 < τ) : (TimeLine.step s s').toFun τ = s' := TimeLine.eq_right _ τ hτ
  refine ⟨_, hT, fun τ x hx => ?_, ![-23, -1, 0, 22, 22], fun a ha => ?_, fun a ha => ?_,
    fun a a' haa ha => ?_⟩
  · obtain ⟨k, hk, h3, h4⟩ := exists_stepPerturbation_sub_eq (P := P) (s := s) (s' := s') (r := τ)
      (q := c.perturbation) (q' := c'.perturbation) hb x
    have hρ' : min (δ / 4) (ρ / 2) ≤ ρ := (min_le_right _ _).trans (half_le_self hρ.le)
    have key {u : V} {v w : MonopoleFloer.Field Y} (hv : IsSmoothField v)
        (hvn : P.IsNearForm u (min (δ / 4) (ρ / 2)) x v)
        (hw : w - (P.form u, 0) = k • (v - (P.form u, 0))) : P.IsNearForm u ρ x w := by
      have h5 := fieldNorm_smul (P.isLocalFrameOn u) 0
        (isSmoothField_sub hv (P.isSmoothField_form u)) k
      rw [abs_of_nonneg hk.1] at h5
      exact (congrArg (fieldNorm (P.frame u) 0) hw).trans_le (h5.trans_le
        ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hk.2).trans (hvn.trans
          (mul_le_mul_of_nonneg_right hρ' (by positivity)))))
    rcases lt_or_ge τ (-22) with hτ | hτ
    · rw [h1 (by linarith)]
      exact key (isSmoothField_apply c.isTame.smooth hx) (hc x hx) (h3 hτ)
    rcases lt_or_ge 22 τ with hτ' | hτ'
    · rw [h2 (by linarith)]
      exact key (isSmoothField_apply c'.isTame.smooth hx) (hc' x hx) (h4 hτ')
    have h5 : fieldNorm (P.frame t) 0 (b τ, 0) ≤ min (δ / 4) (ρ / 2) := by
      have h5 := hb.fieldNorm_timeDeriv_le 0 0 τ (by
        rw [Nat.cast_zero, add_zero]
        positivity)
      simpa only [timeDeriv, iteratedDeriv_zero] using h5
    have h6 := h0 _ (hL τ) (b τ) (hb.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    have h7 := congrArg (· - ((P.form ((TimeLine.step s s').toFun τ), 0) : MonopoleFloer.Field Y))
      (P.stepPerturbation_of_abs_le (s := s) (s' := s') (q := c.perturbation)
        (q' := c'.perturbation) (b := b) (x := x) (abs_le.2 ⟨hτ, hτ'⟩))
    simp only [Prod.mk_sub_mk, add_sub_cancel_left, sub_zero] at h7
    refine (congrArg (fieldNorm (P.frame ((TimeLine.step s s').toFun τ)) 0) h7).trans_le
      ((h6.trans ?_).trans
        (le_mul_of_one_le_right hρ.le (le_add_of_nonneg_left (Real.sqrt_nonneg _))))
    linarith [min_le_right (δ / 4) (ρ / 2)]
  · have h3 : a < -23 := ha 0
    exact ⟨c.isTame, fun τ (hτ : τ ≤ a) =>
      ⟨h1 (by linarith), stepPerturbation_of_le hb (by linarith)⟩⟩
  · have h3 : 22 + 1 < a := ha 4
    exact ⟨c'.isTame, fun τ (hτ : a ≤ τ) =>
      ⟨h2 (by linarith), stepPerturbation_of_ge hb (by linarith)⟩⟩
  · have h3 : -23 + 1 < a ∨ a' < -23 := ha 0
    have h4 : -1 + 1 < a ∨ a' < -1 := ha 1
    have h5 : 0 + 1 < a ∨ a' < 0 := ha 2
    have h6 : 22 + 1 < a ∨ a' < 22 := ha 3
    rcases h3 with h3 | h3
    · rcases h4 with h4 | h4
      · replace h5 : 0 + 1 < a := h5.resolve_right (by linarith)
        rcases h6 with h6 | h6
        · exact ⟨s', _, c'.isTame, fun τ hτ => ⟨h2 (by linarith [hτ.1]),
            stepPerturbation_of_ge hb (by linarith [hτ.1])⟩⟩
        · exact ⟨s', _, P.isTame s', fun τ hτ => ⟨h2 (by linarith [hτ.1]),
            stepPerturbation_eq_form hb (lt_abs.2 (.inl (by linarith [hτ.1])))
              (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) (h2 (by linarith [hτ.1]))⟩⟩
      · exact ⟨s, _, P.isTame s, fun τ hτ => ⟨h1 (by linarith [hτ.2]),
          stepPerturbation_eq_form hb (lt_abs.2 (.inr (by linarith [hτ.2])))
            (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) (h1 (by linarith [hτ.2]))⟩⟩
    · exact ⟨s, _, c.isTame, fun τ hτ => ⟨h1 (by linarith [hτ.2]),
        stepPerturbation_of_le hb (by linarith [hτ.2])⟩⟩

end FurtherProofs.MonopoleKnot.DataPath
