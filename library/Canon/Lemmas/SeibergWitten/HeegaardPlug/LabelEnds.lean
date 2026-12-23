/-
The limits of static ends on the wide strips of fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStars

/-!
# Signs on the wide strips of fine fields

The static ends of all discs have limits on the wide strips of a fine field. These strips are so
short that the limits are near those of the generators on `[0, 1] × ℝ`. So the signs of the
diagram give signs of the operators with these limits.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holdsWithScale_isWideEnd`: the limits of all labels are ends
  on the wide strip, which is short.
* `SeibergWitten.HeegaardPlug.holdsWithScale_exists_areStripSigns`: **signs on the strip** exist.
* `SeibergWitten.HeegaardPlug.holdsForStars_areStripSigns`: signs on the strip, for fine fields
  with still fields.
-/

open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : ℕ → Set (E.Surface × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

omit [ConnectedSpace Y] in
/-- **The limits of labels are ends on the wide strip.** It is so short that a property `Φ` of its
length holds, which may depend on the bound of the scale. -/
theorem exists_holdsWithScale_isWideEnd (hA : IsAligning F w A P ν ε δ δ₀)
    (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ) :
    ∃ B : ℕ → ℝ, ∀ {Φ : ℕ → ℝ → ℝ → Prop}, (∀ᶠ n in atTop, ∀ K > 0, ∃ L > 0, Φ n K L) →
      HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ N => ∀ {m Z}, N.IsStripSize s Z →
        ∃ L, Φ n (2 * s.bound) L ∧ Z.α ∈ Icc (-L) 0 ∧ Z.β ∈ Icc 1 (1 + L) ∧
          ∀ l : N.StripLabel Ω s n₀ m,
            Ω.IsWideEnd (ε n * δ n) n₀ (2 * s.bound) 1 Z.r L (B n) l.turns (l.term Z) := by
  choose! B hB using fun n (h : ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2)) => Ω.exists_isWideEnd h n₀
  refine ⟨B, fun {Φ} hΦ => .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd hH _ _ => ?_⟩⟩
  have h0 : Tendsto (fun n => ε n * δ n) atTop (𝓝 0) := by
    simpa using hA.tendsto.mul hA.tendsto_right
  filter_upwards [hΦ, h0.eventually_lt_const one_half_pos,
    hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    hA.tendsto_right.eventually_lt_const hA.pos] with n hΦ hℓ hε hδ
  filter_upwards [eventually_gt_atTop 0] with K hK
  obtain ⟨L₀, hL, h1⟩ := hΦ (2 * K) (by positivity)
  obtain ⟨μ₀, hμ₀, h2⟩ := hB n ⟨mul_pos (hA.pos_left n) (hA.pos_right n), hℓ.le⟩ L₀ hL
  refine .of_forall fun _ H' hH' _ => .of_forall fun _ => .of_forall fun _ => ?_
  set s : FineScale w d := ⟨H, l, a₀, a₁, b₁, hH, K⟩
  filter_upwards [AlignedField.eventually_sum_rayPlace_le (F := F n) s hd hε (hA.pos_right n)
    (fun j => (hA.isSqueeze j).mono hδ.le) hL, Ioc_mem_nhdsGT hμ₀] with μ h3 hμ N _ m Z hZ
  have h4 : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h5 := h3 N hH'.stretch_eq
  refine ⟨L₀, h1, ?_, ?_, fun l => ?_⟩
  · rw [hZ.α_eq]
    exact ⟨neg_le_neg h5, by linarith [hμ.1]⟩
  · rw [hZ.β_eq, hZ.α_eq]
    exact ⟨by linarith [hμ.1], by linarith⟩
  obtain ⟨k, hk, X, hX⟩ := l.2.2
  replace hX : N.IsEndCurve Ω s k m l.1.1 l.curve := hX.isEndCurve_endCurve
  let b : StripBounds := ⟨K, K, K, Z.ℓ, K, K, K, hK, hK, hK.le, Z.ℓ_pos, hK.le, hK.le⟩
  obtain ⟨Λ, -, -, hΛ, -, -⟩ := hX.exists_line (Z := { Z with toStripBounds := b })
    ⟨hZ.M_eq, hZ.K₁_eq, hZ.c_eq, hZ.ℓ_eq, hZ.r_eq, hZ.two_mul_h, hZ.α_eq, hZ.β_eq, hZ.p_eq,
      hZ.p₁_eq, hZ.q_eq, hZ.q'_eq⟩ ⟨hk, hk, hk, hk, hk, hk⟩
  obtain ⟨D, m', c', hD⟩ := Λ.hasLine.isWide.exists_isSlowWall
  refine h2 μ hμ (ε n) ⟨(hA.pos_left n).le, hε.le⟩ hK zero_le_one le_rfl l.2.1 (fun j => ?_)
    hX.potential_eq
  rw [← hΛ]
  exact ⟨D j, (hD j).1.isThinWall 0⟩

omit [ConnectedSpace Y] in
/-- **Signs on the strip** exist. -/
theorem holdsWithScale_exists_areStripSigns (hA : IsAligning F w A P ν ε δ δ₀)
    (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ {m Z}, N.IsStripSize s Z →
      ∃ σ, N.AreStripSigns Ω s n₀ m Z σ := by
  obtain ⟨B, h⟩ := exists_holdsWithScale_isWideEnd hA Ω n₀
  have h0 : Tendsto (fun n => ε n * δ n) atTop (𝓝 0) := by
    simpa using hA.tendsto.mul hA.tendsto_right
  refine (h (Φ := fun n K L => ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2) ∧
    L ≤ Ω.width (ε n * δ n) n₀ K 1 (B n)) ?_).mono ?_
  · exact (h0.eventually_le_const one_half_pos).mono fun n hn K _ =>
      ⟨_, Ω.width_pos .., ⟨mul_pos (hA.pos_left n) (hA.pos_right n), hn⟩, le_rfl⟩
  · intro n d H μ _ s _ N h m Z hZ
    obtain ⟨L, ⟨hℓ, hL⟩, hα, hβ, h⟩ := h (m := m) hZ
    exact Ω.exists_areWideSigns hℓ Z.c_pos Z.r_pos hL hα hβ h

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **Signs on the strip** exist, for fine fields with still fields. -/
theorem holdsForStars_areStripSigns {s : Manifold.VectorFieldClass (𝓡 3) Y} {a : ℝ}
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ} (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ) :
    HoldsForStars F w A P ν ε δ a x' m Empty.elim fun {_ _ _ _ _} σ _ N Q _ _ _ _ _ =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ Z, N.IsStripSize σ Z → ∃ σ₁, N.AreStripSigns Ω σ n₀ Q.direction Z σ₁ :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  (holdsWithScale_exists_areStripSigns hA Ω n₀).holdsForStars.mono fun h _ => h

end SeibergWitten.HeegaardPlug
