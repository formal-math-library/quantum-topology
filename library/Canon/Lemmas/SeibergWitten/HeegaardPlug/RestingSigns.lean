/-
The signs of curves at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.RestSigns

/-!
# The signs of curves at rest

A surface near the constant disc of a generator has the potential of this disc over its wide strip,
and only the walls behind the edges may move. In a fine field the wide strip is short. So the
equation on it is invertible, and it has the sign one.

## Main result

* `SeibergWitten.HeegaardPlug.holdsWithScale_sign_eq_one`
-/

open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold
open private re_discPlace_eq from Canon.Lemmas.SeibergWitten.HeegaardPlug.RestPotential

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : ℕ → Set (E.Surface × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Curves at rest have the sign one** on the wide strips of a fine field. Over the strip they
have the potential of the generator `x`. The bounds `b n s` of the strips do not depend on the bound
of the scale `s`. -/
theorem holdsWithScale_sign_eq_one (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)
    (n₀ : ℕ) (b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hb : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), b n { s with bound := K } = b n s) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ μ _} s _ N =>
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize s Z → Z.toStripBounds = b n s →
      ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {X : WideCurve Y (E.genus + 1 - 1)} {A' : ℝ}
        {p q q' : Fin (E.genus + 1 - 1) → Bool → ℝ},
        X.IsWide he u Z.K Z.κ A' Z.r Z.ℓ Z.α Z.β Z.h p q q' → ∀ {x : E.Generator},
        (∀ q ∈ strip, X.S q = Ω.restPotential (ε n * δ n) (ε n) μ x q.1) →
        ∀ {𝓛 : Type} {l : 𝓛 → E.Generator × ℤ}
          {β : 𝓛 → IntervalFunctions (E.genus + 1 - 1) Z.α Z.β →L[ℝ]
            IntervalFunctions (E.genus + 1 - 1) Z.α Z.β}
          {τ}, Ω.AreWideSigns (ε n * δ n) n₀ Z.r Z.c_pos l β τ →
        ∀ {s t : 𝓛}, l s = (x, 0) → l t = (x, 0) → Tendsto (X.stripTerm Z) atBot (𝓝 (β s)) →
          Tendsto (X.stripTerm Z) atTop (𝓝 (β t)) →
          let S := greenOperator Z.green (X.stripTerm Z)
          S.IsInvertible ∧ τ s t (withoutBorder S) = 1 := by
  have h0 : Tendsto (fun n => ε n * δ n) atTop (𝓝 0) := by
    simpa using hA.tendsto.mul hA.tendsto_right
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd hH _ _ => ?_⟩
  filter_upwards [h0.eventually_lt_const one_half_pos,
    hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    hA.tendsto_right.eventually_lt_const hA.pos] with n hℓ hε hδ
  replace hℓ : ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨mul_pos (hA.pos_left n) (hA.pos_right n), hℓ.le⟩
  have := AnalyticBridge.finite_generator E
  choose Q hQ hQS using fun x : E.Generator =>
    (Ω.isCornerFrame hℓ).exists_potential ⟨x.2.2, x.2.1⟩ (Ω.isSliceTerm hℓ (x, 0))
  choose A₀ hA₀ using fun x => exists_forall_sign_eq_one (Ω.isGreenLine hℓ) (hQ x)
  obtain ⟨A₁, hA₁⟩ := Finite.exists_le A₀
  set b₀ := b n ⟨H, l, a₀, a₁, b₁, hH, 0⟩
  set L₀ := Ω.width (ε n * δ n) n₀ b₀.K b₀.κ A₁ with hL₀
  have hL : 0 < L₀ := Ω.width_pos ..
  choose μ₀ hμ₀ hS using fun x => hQS x L₀ hL
  refine .of_forall fun K => .of_forall fun _ H' hH' _ => .of_forall fun _ => .of_forall fun _ => ?_
  set s : FineScale w d := ⟨H, l, a₀, a₁, b₁, hH, K⟩ with hs
  filter_upwards [AlignedField.eventually_sum_rayPlace_le (F := F n) s hd hε (hA.pos_right n)
    (fun j => (hA.isSqueeze j).mono hδ.le) hL, eventually_all.2 fun x => Ioc_mem_nhdsGT (hμ₀ x),
    self_mem_nhdsWithin] with μ h3 hμ hμ0 N _
  intro Z hZ hZb e he u X A' p q q' hX x hXS 𝓛 l' β τ hτ s' t' hs' ht' h₀ h₁
  have h4 : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h5 := h3 N hH'.stretch_eq
  have hμ1 : 0 < μ := hμ0
  obtain ⟨S, hS1, hS2⟩ := hS x μ (hμ x) (1 - 2 * ε n) ⟨by linarith, by linarith [hA.pos_left n]⟩
  have hb' : Z.toStripBounds = b₀ := hZb.trans (hb n s 0).symm
  refine hA₀ x hX (K := b₀.K) (L := L₀) (A := A₁) (l := l') (by rw [← hb']) (hA₁ x) (S := S)
    (fun q hq => ?_) hS1 (hτ.keepsWideSigns ?_ ?_ ?_) hs' ht' h₀ h₁
  · rw [hXS q hq, hS2 q hq, StripSigns.restPotential, re_discPlace_eq hμ1 hε.le]
  · rw [hL₀, ← hb']
  · rw [hZ.α_eq]
    exact ⟨neg_le_neg h5, by linarith⟩
  · rw [hZ.β_eq, hZ.α_eq]
    exact ⟨by linarith, by linarith⟩

end SeibergWitten.HeegaardPlug
