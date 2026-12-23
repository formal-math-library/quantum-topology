/-
Coherent signs on a wide strip for the ends of the discs of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CommonWideSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SumTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideConstants
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripSigns

/-!
# Signs on a wide strip

The ends of the rigid discs of a diagram have static terms on the strip, and operators with these
limits have coherent signs. We take the ends with a bounded number of turns. Then operators on a
short wide strip with walls, in another unit of time, have coherent signs as well. They are those on
the strip, and whole turns in the middle keep them.

## Main definitions

* `SeibergWitten.HeegaardPlug.StripSigns.width`: how short a wide strip has to be.
* `SeibergWitten.HeegaardPlug.StripSigns.IsWideEnd`: limits on a wide strip.
* `SeibergWitten.HeegaardPlug.StripSigns.AreWideSigns`: signs on a wide strip.

## Main results

* `SeibergWitten.HeegaardPlug.StripSigns.exists_areWideSigns`: **signs on a wide strip.**
* `SeibergWitten.HeegaardPlug.StripSigns.exists_keepsGreenSigns`: **whole turns** keep them.
* `SeibergWitten.HeegaardPlug.StripSigns.exists_mem_greenHull`: an invertible operator between two
  limits with the same label.
-/

open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot Topology
open scoped BoundedContinuousFunction ContDiff Manifold
open private coprod_clockOperator from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideConstants

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.StripSigns

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {or : E.Orientations} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {δ ℓ : ℝ}

instance (n : ℕ) : Finite {l : E.Generator × ℤ // |l.2| ≤ n} := by
  have := AnalyticBridge.finite_generator E
  have h1 := (finite_univ (α := E.Generator)).prod (finite_Icc (-n : ℤ) n)
  exact (h1.subset fun l hl => ⟨mem_univ _, abs_le.1 hl⟩).to_subtype

private theorem isGreenLine_turns (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2))
    (n : ℕ) : IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1))
      (fun l : {l : E.Generator × ℤ // |l.2| ≤ n} => Ω.term ℓ l) fun l l' => Ω.sign ℓ l l' :=
  (Ω.isGreenLine hℓ).comp _

open Classical in
/-- Signs on the wide strip `[-L, 1 + L] × ℝ` can be compared with those of `Ω`, for all labels with
at most `n` turns, if `L` is not larger than `Ω.width ℓ n K κ A`. Here `K`, `κ` and `A` bound the
walls and the operators. -/
def width (Ω : StripSigns E or P ν δ) (ℓ : ℝ) (n : ℕ) : ℝ → ℝ → ℝ → ℝ :=
  if h : ℓ ∈ Ioc (0 : ℝ) (1 / 2) then
    (IsGreenLine.exists_wide_forall.{0, 0} (Ω.isGreenLine_turns h n)).choose
  else 1

/-- The width is positive. -/
theorem width_pos (Ω : StripSigns E or P ν δ) (ℓ : ℝ) (n : ℕ) (K κ A : ℝ) :
    0 < Ω.width ℓ n K κ A := by
  by_cases h : ℓ ∈ Ioc (0 : ℝ) (1 / 2)
  · rw [width, dif_pos h]
    exact (IsGreenLine.exists_wide_forall.{0, 0} (Ω.isGreenLine_turns h n)).choose_spec.1 K κ A
  · rw [width, dif_neg h]
    exact one_pos

/-- The limit `b` of operators on the wide strip `[α, β] × ℝ` belongs to the label `l`, which has at
most `n` turns. -/
def IsWideEnd (Ω : StripSigns E or P ν δ) (ℓ : ℝ) (n : ℕ) (K κ r L A : ℝ) {α β : ℝ}
    (l : E.Generator × ℤ) (b : IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ]
      IntervalFunctions (E.genus + 1 - 1) α β) : Prop :=
  |l.2| ≤ n ∧ ∃ Q, ‖Q‖ ≤ A ∧ pageStripTerm 0 1 Q = .const ℝ (Ω.term ℓ l) ∧
    IsWideTerm K κ r L α β Q (.const ℝ b)

/-- The signs `τ` of operators on the wide strip `[α, β] × ℝ`, in the unit `c` of time, with the
limits `b`, are coherent. They are those of `Ω` for the labels `l` of the limits, whatever bounds
the walls and the operators have, provided that the strip is short enough for these bounds. -/
structure AreWideSigns (Ω : StripSigns E or P ν δ) (ℓ : ℝ) (n : ℕ) (r : ℝ) {α β c : ℝ} (hc : 0 < c)
    {𝓛 : Type} (l : 𝓛 → E.Generator × ℤ)
    (b : 𝓛 → IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ] IntervalFunctions (E.genus + 1 - 1) α β)
    (τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions (E.genus + 1 - 1) α β))
      (SquarePaths (IntervalFunctions (E.genus + 1 - 1) α β))) : Prop where
  isGreenLine : IsGreenLine (one_mul (1 : ℝ))
    (dilatedOperator hc (timeGreen (intervalInverse α β))) b τ
  keepsWideSigns {K κ L A : ℝ} (hL : L ≤ Ω.width ℓ n K κ A) (hα : α ∈ Icc (-L) 0)
    (hβ : β ∈ Icc 1 (1 + L)) : KeepsWideSigns 1 K κ r L A hc (fun s => Ω.term ℓ (l s)) b
      (fun s t => Ω.sign ℓ (l s) (l t)) τ

/-- **Coherent signs on a wide strip** which are those of `Ω`. -/
theorem exists_areWideSigns (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) {n : ℕ}
    {K κ r L A α β c : ℝ} (hc : 0 < c) {𝓛 : Type} {l : 𝓛 → E.Generator × ℤ}
    {b : 𝓛 → IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ] IntervalFunctions (E.genus + 1 - 1) α β}
    (hr : 0 < r) (hL : L ≤ Ω.width ℓ n K κ A) (hα : α ∈ Icc (-L) 0) (hβ : β ∈ Icc 1 (1 + L))
    (hb : ∀ s, Ω.IsWideEnd ℓ n K κ r L A (l s) (b s)) : ∃ τ, Ω.AreWideSigns ℓ n r hc l b τ := by
  choose hl Q hQ using hb
  obtain ⟨-, h1⟩ :=
    (IsGreenLine.exists_wide_forall.{0, 0} (Ω.isGreenLine_turns hℓ n)).choose_spec
  have h2 : Ω.width ℓ n =
    (IsGreenLine.exists_wide_forall.{0, 0} (Ω.isGreenLine_turns hℓ n)).choose := dif_pos hℓ
  rw [← h2] at h1
  obtain ⟨τ, h3, h4⟩ := h1 hc (f := fun s => ⟨l s, hl s⟩) hr hL hα hβ hQ
  exact ⟨τ, h3, h4⟩

/-- **Whole turns** in the middle of a short wide strip keep its signs. -/
theorem exists_keepsGreenSigns (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (n : ℕ)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ) :
    ∃ L₀ > 0, ∀ {r L α β c : ℝ} {hc : 0 < c} {𝓛 : Type} {l : 𝓛 → E.Generator × ℤ}
      {b : 𝓛 → IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ]
        IntervalFunctions (E.genus + 1 - 1) α β} {τ}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 →
      β ∈ Icc 1 (1 + L) → (∀ s, Ω.IsWideEnd ℓ n K κ r L A (l s) (b s)) →
      Ω.AreWideSigns ℓ n r hc l b τ → ∀ {s t s' t' : 𝓛} {j : ℤ} {p w : ℝ}
        {g c' : IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ] _},
        l s = ((l s').1, j + (l s').2) → l t = ((l t').1, j + (l t').2) → |p| ≤ L₀ →
        |w - 1| ≤ L₀ → let f (x : ℝ) := middleTurn j ((x - p) / w)
        IsInnerFrame α β f → IsFrameTurn f g c' → g ∘L b s = c' + b s' ∘L g →
        g ∘L b t = c' + b t' ∘L g →
        TurnsSigns (dilatedOperator hc (timeGreen (intervalInverse α β))) g c'
          (greenHull 1 (dilatedOperator hc (timeGreen (intervalInverse α β))) (b s) (b t))
          (τ s t) (τ s' t') := by
  have hτ := Ω.isGreenLine_turns hℓ n
  let J : Finset ℤ := Finset.Icc (-(2 * n)) (2 * n)
  obtain ⟨A', h1, hA'⟩ :=
    ((eventually_turnsSigns_wide hK hκ hτ J).and (eventually_ge_atTop A)).exists
  obtain ⟨ε, h1, hε⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨L₁, h2, hL₁⟩ := (((Finset.eventually_all J).2 fun j _ =>
    eventually_norm_middleTurn_sub_le (d := E.genus + 1 - 1) j hε).and self_mem_nhdsWithin).exists
  refine ⟨min (Ω.width ℓ n (2 * K) κ A') L₁, lt_min (Ω.width_pos ..) hL₁, ?_⟩
  intro r L α β c hc 𝓛 l b τ hr hL hα hβ hb hτ' s t s' t' j p w g c' hs ht hp hw f hf hg hgs hgt
  choose hl Q hQ using hb
  have hj : j ∈ J := by
    have h3 := congrArg Prod.snd hs
    have h4 := abs_le.1 (hl s)
    have h5 := abs_le.1 (hl s')
    simp only at h3
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have h3 := h1 (f := fun s => ⟨l s, hl s⟩) hr hα.2 hβ.1
    (fun s => ⟨(hQ s).1.trans hA', (hQ s).2.1, (hQ s).2.2⟩) hτ'.isGreenLine
    (hτ'.keepsWideSigns (hL.trans (min_le_left _ _)) hα hβ) hj hf
    (h2 j hj p w (hp.trans (min_le_right _ _)) (hw.trans (min_le_right _ _))) hg hgs hgt (by
      have h4 := Ω.framesTurnSigns hℓ (l s').1 (l t').1 (l s').2 (l t').2 j
      rw [← hs, ← ht] at h4
      exact h4)
  exact h3

/-- **Two limits with the same label** are those of an invertible operator, if the wide strip is
short. -/
theorem exists_mem_greenHull (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (n : ℕ)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ) :
    ∃ L₀ > 0, ∀ {r L α β c : ℝ} (hc : 0 < c) {l : E.Generator × ℤ}
      {b b' : IntervalFunctions (E.genus + 1 - 1) α β →L[ℝ]
        IntervalFunctions (E.genus + 1 - 1) α β}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 →
      β ∈ Icc 1 (1 + L) → Ω.IsWideEnd ℓ n K κ r L A l b → Ω.IsWideEnd ℓ n K κ r L A l b' →
      ∃ S ∈ greenHull 1 (dilatedOperator hc (timeGreen (intervalInverse α β))) b b',
        S.IsInvertible := by
  choose e he using (Ω.isGreenLine_turns hℓ n).isInvertible
  obtain ⟨A₀, hA₀⟩ := Finite.exists_le fun s => ‖(e s).symm.toContinuousLinearMap‖
  let A' := max (max A A₀) 0
  refine ⟨min (Ω.width ℓ n K κ A) (Ω.width ℓ n (2 * K) κ A'),
    lt_min (Ω.width_pos ..) (Ω.width_pos ..), ?_⟩
  intro r L α β c hc l b b' hr hL hα hβ hb hb'
  obtain ⟨τ, hτ⟩ := Ω.exists_areWideSigns hℓ hc (l := fun _ : Bool => l)
    (b := fun i => cond i b b') hr (hL.trans (min_le_left _ _)) hα hβ (Bool.forall_bool.2 ⟨hb', hb⟩)
  obtain ⟨hl, Q, hQ, hQl, hQb⟩ := hb
  obtain ⟨-, Q', hQ', hQl', hQb'⟩ := hb'
  have h1 : 0 ≤ A' := le_max_right _ _
  have h2 : KeepsWideSigns 1 (2 * K) κ r L A' hc _ _ _ τ :=
    hτ.keepsWideSigns (hL.trans (min_le_right _ _)) hα hβ
  have h3 := h2 (s := true) (t := false) (m := 0) (n := 0) (θ := 0) (N := 0)
    (Q := stripPassage (1 * κ) Q Q') (B := passage (1 * κ) b b')
    (B' := passage (1 * (κ / c)) b b') ((norm_stripPassage_le _ _ _).trans ((max_le hQ hQ').trans
      ((le_max_left _ _).trans (le_max_left _ _)))) (norm_zero.trans_le h1) (norm_zero.trans_le h1)
  rw [pageStripTerm_stripPassage hQl hQl'] at h3
  have h4 := h3 (tendsto_passage_atBot (one_mul 1) hκ) (tendsto_passage_atTop (one_mul 1) hκ)
    (tendsto_passage_atBot (one_mul 1) hκ) (tendsto_passage_atTop (one_mul 1) hκ)
    (isWideTerm_passage hQb hQb' hK hr (by rw [one_mul, abs_of_pos hκ])) (fun t => by
      rw [passage_apply, passage_apply, ← mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc])
  have h5 : passage (1 * κ) (Ω.term ℓ l) (Ω.term ℓ l) = .const ℝ (Ω.term ℓ l) := by
    ext1 t
    exact AffineMap.lineMap_same_apply ..
  rw [h5, coprod_clockOperator] at h4
  obtain ⟨h6, -⟩ := h4 (isInvertible_withoutBorder ⟨e ⟨l, hl⟩, he _⟩) fun x => by
    have h6 := (e ⟨l, hl⟩).symm.toContinuousLinearMap.le_of_opNorm_le (hA₀ _) (e ⟨l, hl⟩ x.1)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ← ContinuousLinearEquiv.coe_coe, he] at h6
    rw [Prod.norm_def, Subsingleton.elim x.2 0, norm_zero, max_eq_left (norm_nonneg _)]
    exact h6.trans (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) (le_max_left _ _)
      (norm_nonneg _) h1)
  exact ⟨_, greenOperator_passage_mem (one_mul 1) (div_pos hκ hc) _ b b',
    (ContinuousLinearMap.isInvertible_equiv_comp (e := .prodUnique ℝ (SquarePaths
      (IntervalFunctions (E.genus + 1 - 1) α β)) (Fin 0 → ℝ))).2 (isInvertible_coprod_iff.1 h6)⟩

end SeibergWitten.HeegaardPlug.StripSigns
