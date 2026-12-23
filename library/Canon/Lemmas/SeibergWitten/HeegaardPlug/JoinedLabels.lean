/-
The limits on a wide strip which belong to one label.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticSegments
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideStatics
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnds

/-!
# Limits on a wide strip with one label

Several limits on a wide strip belong to one generator with its turns, since the walls may stand at
other places. If the strip is short, then such limits are joined by a segment of limits of
invertible operators, and the signs do not jump along this segment.

## Main results

* `SeibergWitten.HeegaardPlug.StripSigns.IsWideEnd.lineMap`: limits between two limits.
* `SeibergWitten.HeegaardPlug.StripSigns.exists_passage_eq_one`: operators which go slowly from one
  limit to another one have the sign one.
* `SeibergWitten.HeegaardPlug.StripSigns.exists_isStaticSign`: the signs do not jump.
* `SeibergWitten.HeegaardPlug.holdsWithScale_isStaticSign`: **the signs do not jump** on the strips
  of fine fields.
-/

open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot Topology
open AffineMap (lineMap)
open scoped BoundedContinuousFunction ContDiff Manifold
open private coprod_clockOperator from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideConstants

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

namespace StripSigns

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {or : E.Orientations} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {δ ℓ : ℝ}

/-- **Limits between two limits** which belong to one label. -/
theorem IsWideEnd.lineMap {Ω : StripSigns E or P ν δ} {n : ℕ} {K κ r L A α β : ℝ}
    {l : E.Generator × ℤ} {b b' : IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ]
      IntervalFunctions (E.genus + 1 - 1) α β} (h : Ω.IsWideEnd ℓ n K κ r L A l b)
    (h' : Ω.IsWideEnd ℓ n K κ r L A l b') (hK : 0 < K) (hκ : 0 < κ) (hr : 0 < r) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : Ω.IsWideEnd ℓ n (2 * K) κ r L A l (lineMap b b' z) := by
  obtain ⟨hl, Q, hQ, hQl, hQb⟩ := h
  obtain ⟨-, Q', hQ', hQl', hQb'⟩ := h'
  obtain ⟨S, hS, hSl, hSb⟩ := hQb.exists_lineMap hQb' hQl hQl' hK hκ hr hz
  exact ⟨hl, S, hS.trans (max_le hQ hQ'), hSl, hSb⟩

/-- **Operators which go slowly** from one limit to another one with the same label are invertible
and have the sign one, if the wide strip is short. -/
theorem exists_passage_eq_one (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (n : ℕ)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ) :
    ∃ L₀ > 0, ∀ {r L α β c : ℝ} {hc : 0 < c} {𝓛 : Type} {l : 𝓛 → E.Generator × ℤ}
      {b : 𝓛 → IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ]
        IntervalFunctions (E.genus + 1 - 1) α β} {τ}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 →
      β ∈ Icc 1 (1 + L) → Ω.AreWideSigns ℓ n r hc l b τ → ∀ {s t : 𝓛}, l t = l s →
      Ω.IsWideEnd ℓ n K κ r L A (l s) (b s) → Ω.IsWideEnd ℓ n K κ r L A (l s) (b t) →
        let S := greenOperator (dilatedOperator hc (timeGreen (intervalInverse α β)))
          (passage (1 * (κ / c)) (b s) (b t))
        S.IsInvertible ∧ τ s t (withoutBorder S) = 1 := by
  choose e he using ((Ω.isGreenLine hℓ).comp
    (Subtype.val : {l : E.Generator × ℤ // |l.2| ≤ n} → E.Generator × ℤ)).isInvertible
  obtain ⟨A₀, hA₀⟩ := Finite.exists_le fun s => ‖(e s).symm.toContinuousLinearMap‖
  let A' := max (max A A₀) 0
  refine ⟨Ω.width ℓ n (2 * K) κ A', Ω.width_pos .., ?_⟩
  intro r L α β c hc 𝓛 l b τ hr hL hα hβ hτ s t hst ⟨hl, Q, hQ, hQl, hQb⟩ ⟨_, Q', hQ', hQl', hQb'⟩
  have h1 : 0 ≤ A' := le_max_right _ _
  have h2 : pageStripTerm 0 1 (stripPassage (1 * κ) Q Q') = .const ℝ (Ω.term ℓ (l s)) := by
    rw [pageStripTerm_stripPassage hQl hQl']
    ext1 t
    exact AffineMap.lineMap_same_apply ..
  have h3 : KeepsWideSigns 1 (2 * K) κ r L A' hc (fun s => Ω.term ℓ (l s)) b
    (fun s t => Ω.sign ℓ (l s) (l t)) τ := hτ.keepsWideSigns hL hα hβ
  have h4 := h3 (s := s) (t := t) (m := 0) (n := 0) (θ := 0) (N := 0)
    (Q := stripPassage (1 * κ) Q Q') (B := passage (1 * κ) (b s) (b t))
    (B' := passage (1 * (κ / c)) (b s) (b t)) ((norm_stripPassage_le _ _ _).trans ((max_le hQ
      hQ').trans ((le_max_left _ _).trans (le_max_left _ _)))) (norm_zero.trans_le h1)
    (norm_zero.trans_le h1) (by rw [h2]; exact tendsto_const_nhds)
    (by simp only [h2, hst]; exact tendsto_const_nhds) (tendsto_passage_atBot (one_mul 1) hκ)
    (tendsto_passage_atTop (one_mul 1) hκ) (isWideTerm_passage hQb hQb' hK hr (by
      rw [one_mul, abs_of_pos hκ])) fun t => by
      rw [passage_apply, passage_apply, ← mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]
  rw [h2, coprod_clockOperator] at h4
  obtain ⟨h5, h6⟩ := h4 (isInvertible_withoutBorder ⟨e ⟨l s, hl⟩, he _⟩) fun x => by
    have h5 := (e ⟨l s, hl⟩).symm.toContinuousLinearMap.le_of_opNorm_le (hA₀ _) (e ⟨l s, hl⟩ x.1)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ← ContinuousLinearEquiv.coe_coe, he] at h5
    rw [Prod.norm_def, Subsingleton.elim x.2 0, norm_zero, max_eq_left (norm_nonneg _)]
    exact h5.trans (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) (le_max_left _ _)
      (norm_nonneg _) h1)
  rw [coprod_clockOperator] at h6
  refine ⟨(ContinuousLinearMap.isInvertible_equiv_comp (e := .prodUnique ℝ (SquarePaths
    (IntervalFunctions (E.genus + 1 - 1) α β)) (Fin 0 → ℝ))).2 (isInvertible_coprod_iff.1 h5),
      h6.trans ?_⟩
  simp only [hst]
  exact (Ω.isGreenLine hℓ).apply_const (l s)

/-- **The signs do not jump** along the segment from one limit to another one with the same label,
if the wide strip is short. -/
theorem exists_isStaticSign (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (n : ℕ)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ) :
    ∃ L₀ > 0, ∀ {r L α β c : ℝ} {hc : 0 < c} {𝓛 : Type} {l : 𝓛 → E.Generator × ℤ}
      {b : 𝓛 → IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ]
        IntervalFunctions (E.genus + 1 - 1) α β} {τ}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 →
      β ∈ Icc 1 (1 + L) → Ω.AreWideSigns ℓ n r hc l b τ → ∀ {s t : 𝓛}, l t = l s →
      Ω.IsWideEnd ℓ n K κ r L A (l s) (b s) → Ω.IsWideEnd ℓ n K κ r L A (l s) (b t) →
        let R := dilatedOperator hc (timeGreen (intervalInverse α β))
        let γ (z : unitInterval) := lineMap (b s) (b t) (z : ℝ)
        (∀ z, (greenOperator R (.const ℝ (γ z))).IsInvertible) ∧ IsStaticSign 1 R γ (τ s t) := by
  obtain ⟨L₁, hL₁, h₁⟩ := Ω.exists_passage_eq_one hℓ n hK hκ A
  obtain ⟨L₂, hL₂, h₂⟩ := Ω.exists_passage_eq_one hℓ n (mul_pos two_pos hK) hκ A
  refine ⟨min (min L₁ L₂) (Ω.width ℓ n (2 * K) κ A), lt_min (lt_min hL₁ hL₂) (Ω.width_pos ..), ?_⟩
  intro r L α β c hc 𝓛 l b τ hr hL hα hβ hτ s t hst hs ht
  have hγ (z : unitInterval) := hs.lineMap ht hK hκ hr z.2
  obtain ⟨τ', hτ'⟩ := Ω.exists_areWideSigns hℓ hc (l := fun _ : unitInterval => l s)
    (b := fun z => AffineMap.lineMap (b s) (b t) (z : ℝ)) hr (hL.trans (min_le_right _ _)) hα hβ hγ
  have hi := hτ'.isGreenLine.isInvertible
  have h0 : AffineMap.lineMap (b s) (b t) ((0 : unitInterval) : ℝ) = b s :=
    AffineMap.lineMap_apply_zero _ _
  refine ⟨hi, hτ.isGreenLine.isGreen.isStaticSign_lineMap (one_mul 1) (div_pos hκ hc) hi
    (fun z => ?_) (hτ.isGreenLine.isSignedLine.orients s t)
    (h₁ hr (hL.trans ((min_le_left _ _).trans (min_le_left _ _))) hα hβ hτ hst hs ht).2⟩
  have h3 := (h₂ hr (hL.trans ((min_le_left _ _).trans (min_le_right _ _))) hα hβ hτ' (s := 0)
    (t := z) rfl (hγ 0) (hγ z)).1
  rwa [h0] at h3

end StripSigns

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : ℕ → Set (E.Surface × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **The signs on the strip do not jump** along the segment from one limit to another one with the
same generator and the same turns. -/
theorem holdsWithScale_isStaticSign (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)
    (n₀ : ℕ) : HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ {m Z}, N.IsStripSize s Z →
      ∀ {σ}, N.AreStripSigns Ω s n₀ m Z σ → ∀ {l l' : N.StripLabel Ω s n₀ m}, l'.turns = l.turns →
        let γ (z : unitInterval) := lineMap (l.term Z) (l'.term Z) (z : ℝ)
        (∀ z, (greenOperator Z.green (.const ℝ (γ z))).IsInvertible) ∧
          IsStaticSign 1 Z.green γ (σ l l') := by
  obtain ⟨B, h⟩ := exists_holdsWithScale_isWideEnd hA Ω n₀
  have h0 : Tendsto (fun n => ε n * δ n) atTop (𝓝 0) := by
    simpa using hA.tendsto.mul hA.tendsto_right
  refine (h ((h0.eventually_le_const one_half_pos).mono fun n hn K hK =>
    Ω.exists_isStaticSign ⟨mul_pos (hA.pos_left n) (hA.pos_right n), hn⟩ n₀ hK one_pos
      (B n))).mono fun s _ N h m Z hZ σ hσ l l' hl => ?_
  obtain ⟨L, h1, hα, hβ, h⟩ := h (m := m) hZ
  exact h1 Z.r_pos le_rfl hα hβ hσ hl (h l) (hl ▸ h l')

end SeibergWitten.HeegaardPlug
