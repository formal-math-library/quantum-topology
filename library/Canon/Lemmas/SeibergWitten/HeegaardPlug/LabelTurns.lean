/-
Whole turns of static ends keep the signs on the wide strips of fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnds

/-!
# Whole turns of static ends

The functions on the wide strip of a fine field may be written in frames with a number of whole
turns in the middle of the strip. This changes the number of turns of all static ends. The strip is
so short that the signs of operators between the limits of these ends stay the same.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.comp_term`: the limits of an end with
  different numbers of turns.
* `SeibergWitten.HeegaardPlug.holdsWithScale_keepsGreenSigns`: **whole turns of both ends** keep the
  signs on the strip.
-/

open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

/-- Whole turns are added. -/
theorem FloerAnalysis.Orientation.middleTurn_mul {d : ℕ} (j k : ℤ) (s : ℝ) :
    (middleTurn j s * middleTurn k s : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = middleTurn (j + k) s := by
  refine ContinuousLinearMap.ext fun v => ?_
  change TR.endRotation (shiftEnd j 0) _ (TR.endRotation (shiftEnd k 0) _ v) = _
  rw [endRotation_comp, middleTurn]
  congr 2
  ext i
  simp only [shiftEnd, Pi.add_apply, Pi.zero_apply]
  split <;> push_cast <;> ring

namespace SeibergWitten.HeegaardPlug

/-- The coordinate of the disc on the wide strip. -/
private theorem re_discPlace_eq_div {ε μ : ℝ} (h : 1 - 2 * ε ≠ 0) (s : ℝ) :
    (discPlace ε μ s).re = (s - -(μ / (1 - 2 * ε))) / (1 + 2 * μ / (1 - 2 * ε)) := by
  rw [re_discPlace, Complex.ofReal_re, ← mul_div_mul_left (s - _) (1 + _) h]
  congr 1 <;> field_simp
  ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : ℕ → Set (E.Surface × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

section Label

variable {d : ℝ} {H : Handle w d} {μ B : ℝ} {n n₀ : ℕ}
  {N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B} {Ω : StripSigns E or P ν δ₀}
  {s : FineScale w d} {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)}

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Whole turns are added. -/
theorem AlignedField.wholeTurn_mul (j k : ℤ) :
    N.wholeTurn k * N.wholeTurn j = N.wholeTurn (j + k) :=
  funext fun _ => (middleTurn_mul k j _).trans (by rw [add_comm k j]; rfl)

omit [ConnectedSpace Y] in
/-- The reference curves have no walls on the pages. -/
theorem AlignedField.StripLabel.wall_eq_zero (hZ : N.IsStripSize s Z) (l : N.StripLabel Ω s n₀ m)
    (j : Fin (E.genus + 1 - 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    l.curve.curve.m j (x, t) = 0 ∧ l.curve.curve.c j (x, t) = 0 := by
  obtain ⟨k, hk, X, hX⟩ := l.2.2
  replace hX : N.IsEndCurve Ω s k m l.1.1 l.curve := hX.isEndCurve_endCurve
  have hK : 0 < s.bound := hZ.M_eq ▸ Z.M_pos
  let b : StripBounds := ⟨s.bound, s.bound, s.bound, Z.ℓ, s.bound, s.bound, s.bound, hK, hK, hK.le,
    Z.ℓ_pos, hK.le, hK.le⟩
  obtain ⟨Λ, -, -, hΛ, -, -⟩ := hX.exists_line (Z := { Z with toStripBounds := b })
    ⟨hZ.M_eq, hZ.K₁_eq, hZ.c_eq, hZ.ℓ_eq, hZ.r_eq, hZ.two_mul_h, hZ.α_eq, hZ.β_eq, hZ.p_eq,
      hZ.p₁_eq, hZ.q_eq, hZ.q'_eq⟩ ⟨hk, hk, hk, hk, hk, hk⟩
  obtain ⟨D, m', c', hD⟩ := Λ.hasLine.isWide.exists_isSlowWall
  have h := ((hD j).1.isThinWall t).page hx
  rwa [hΛ] at h

omit [ConnectedSpace Y] in
/-- **The limits of an end** with different numbers of turns. -/
theorem AlignedField.StripLabel.comp_term (hZ : N.IsStripSize s Z) (hε : ε n ∈ Icc (0 : ℝ) (1 / 4))
    (hμ : μ ∈ Icc (0 : ℝ) 1) (hαβ : Z.α < Z.β) {l l' : N.StripLabel Ω s n₀ m} {j : ℤ} {k c}
    (h : l.1 = (l'.1.1, j + l'.1.2)) (hk : IsFrameTurn (N.wholeTurn j) k c) :
    k ∘L l.term Z = c + l'.term Z ∘L k := by
  have h1 (i : ℤ) : IsUnitaryFrame (N.wholeTurn i) := isUnitaryFrame_wholeTurn i hε hμ
  have h2 : l.curve = l'.curve := by rw [curve, curve, h]
  rw [term, h2, congrArg Prod.snd h, ← wholeTurn_mul, ← WideCurve.turned_turned (h1 _) (h1 _)]
  exact WideCurve.comp_stripTerm_turned (X := l'.curve.curve.turned (N.wholeTurn l'.1.2)) (h1 j)
    (fun i x hx t => wall_eq_zero hZ l' i hx t) hαβ hk 0

end Label

omit [ConnectedSpace Y] in
/-- **Whole turns of both ends** keep the signs on the strip. -/
theorem holdsWithScale_keepsGreenSigns (hA : IsAligning F w A P ν ε δ δ₀)
    (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ {m Z}, N.IsStripSize s Z →
      ∀ {σ}, N.AreStripSigns Ω s n₀ m Z σ → ∀ {l₁ l₁' l l' : N.StripLabel Ω s n₀ m} {j : ℤ} {k c},
        l₁.1 = (l.1.1, j + l.1.2) → l₁'.1 = (l'.1.1, j + l'.1.2) → IsFrameTurn (N.wholeTurn j) k c →
          KeepsGreenSigns 1 Z.green k c (l₁.term Z) (l₁'.term Z) (σ l₁ l₁') (σ l l') := by
  obtain ⟨B, h⟩ := exists_holdsWithScale_isWideEnd hA Ω n₀
  have h0 : Tendsto (fun n => ε n * δ n) atTop (𝓝 0) := by
    simpa using hA.tendsto.mul hA.tendsto_right
  have h1 : HoldsWithScale F w A P ν ε δ fun {n _ _ μ _} _ _ _ =>
      ε n ∈ Icc (0 : ℝ) (1 / 4) ∧ μ ∈ Ioc (0 : ℝ) 1 := by
    refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ _ _ _ => ?_⟩
    filter_upwards [hA.tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hn
    refine .of_forall fun _ => .of_forall fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ => ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with μ hμ _ _ using ⟨⟨(hA.pos_left n).le, hn⟩, hμ⟩
  refine ((h ((h0.eventually_le_const one_half_pos).mono fun n hn K hK =>
    Ω.exists_keepsGreenSigns ⟨mul_pos (hA.pos_left n) (hA.pos_right n), hn⟩ n₀ hK one_pos
      (B n))).and h1).mono ?_
  rintro n d H μ _ s _ N ⟨h, hε, hμ⟩ m Z hZ σ hσ l₁ l₁' l l' j k c h₁ h₁' hk
  obtain ⟨L, hL, hα, hβ, h⟩ := h (m := m) hZ
  have h2 : 0 < 1 - 2 * ε n := by linarith [hε.2]
  have h3 : μ / (1 - 2 * ε n) ≤ 2 * μ := (div_le_iff₀ h2).2 (by nlinarith [hε.2, hμ.1])
  have h4 : 4 * μ ≤ L := by
    have h5 := hα.1
    rw [hZ.α_eq] at h5
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (N.rayPlace s s.strip j)]
  have h5 : 0 < μ / (1 - 2 * ε n) := div_pos hμ.1 h2
  have h6 : N.wholeTurn j = fun x => middleTurn j
      ((x - -(μ / (1 - 2 * ε n))) / (1 + 2 * μ / (1 - 2 * ε n))) :=
    funext fun x => congrArg (middleTurn j) (re_discPlace_eq_div h2.ne' x)
  have h7 : IsInnerFrame Z.α Z.β (N.wholeTurn j) :=
    (isUnitaryFrame_wholeTurn j hε (Ioc_subset_Icc_self hμ)).isInnerFrame hα.2 hβ.1
  have h8 {l l' : N.StripLabel Ω s n₀ m} (h : l.1 = (l'.1.1, j + l'.1.2)) :=
    AlignedField.StripLabel.comp_term hZ hε (Ioc_subset_Icc_self hμ) (by linarith [hα.2, hβ.1]) h hk
  have h9 {l l' : N.StripLabel Ω s n₀ m} (h : l.1 = (l'.1.1, j + l'.1.2)) :
      l.turns = (l'.turns.1, j + l'.turns.2) :=
    congrArg (fun x : StopEnd E × ℤ => (x.1.2.1, x.2)) h
  intro p q S S' hS hi hSS'
  rw [← (h7.isTurn (by linarith [hα.2, hβ.1]) hk Z.c_pos).turnedOperator_eq hSS']
  refine hL Z.r_pos le_rfl hα hβ h hσ (h9 h₁) (h9 h₁') ?_ ?_ (h6 ▸ h7) (h6 ▸ hk) (h8 h₁) (h8 h₁')
    hS hi
  · rw [abs_neg, abs_of_pos h5]
    linarith [hμ.1]
  · rw [add_sub_cancel_left, mul_div_assoc, abs_of_pos (by linarith)]
    linarith

end SeibergWitten.HeegaardPlug
