/-
Wide strips over fine fields on which lines can be exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCutoffs
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCutoff

/-!
# Wide strips for the exchange of lines

Over each fine field there is a wide strip with large bounds, on which two lines can exchange the
fields in the handles. What holds for all wide strips holds for it, with the chosen cut-off
functions.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_isStripSize`: **the strip.**
-/

open Filter SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Over each fine field there is a wide strip for the exchange of lines** whose bounds are at
least `k n s`. This number does not depend on the bound of the scale `s`. If `Q` holds for all wide
strips, it holds for this one. -/
theorem IsAligning.holds_exists_isStripSize (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w)
    {Q : StripSize g → (Fin g → ℝ → ℝ) → (ℂ → ℝ) → Set ℂ → Prop} (hQ : ∀ B, HoldsForStrips B Q)
    (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ)
    (hk : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ N => ∃ Z : StripSize g, N.IsStripSize s Z ∧
      N.IsExchangeScale s Z ∧ Z.toStripBounds.IsAtLeast (k n s) ∧ Q Z Z.cutoff 1 ∅ := by
  obtain ⟨E, hE, h1⟩ := hA.exists_holds_isExchangeScale hw
  let B (n : ℕ) {d : ℝ} (s : FineScale w d) : StripBounds :=
    { K := k n s + 1
      κ := k n s + 1
      A := k n s
      ℓ := ε n * δ n / 40
      inner := k n s
      ends := k n s
      exchange := k n s + E
      K_pos := by positivity
      κ_pos := by positivity
      A_nonneg := by positivity
      ℓ_pos := by have := hA.pos_left n; have := hA.pos_right n; positivity
      inner_nonneg := by positivity
      ends_nonneg := by positivity }
  have h2 := holdsWithScale_of_holdsForStrips hA hQ B fun n d s K => by simp only [B, hk]
  have h3 : HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ N =>
      ∃ Z : StripSize g, Z.toStripBounds = B n s ∧ N.IsStripSize s Z := by
    refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
    filter_upwards [hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hε
    filter_upwards [eventually_gt_atTop 0] with K hK
    refine .of_forall fun α H' _ _ => .of_forall fun _ => .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ N _
    exact N.exists_isStripSize _ hl hK hw (by linarith) hε hμ _ rfl
  refine ((h1.and h2).and ((holdsWithScale_exists_isEdgeCutoff hA hw).and h3)).mono ?_
  intro n d H μ B' s η N ⟨⟨h1, h2⟩, h3, Z, hZB, hZ⟩
  obtain ⟨δ₁, -, h4⟩ := h2 Z hZB hZ ∅ finite_empty (fun _ h => h.elim) _
    (StripSize.isEdgeCutoff_cutoff (h3 hZ))
  obtain ⟨t, -, h5⟩ := h4 1
    ⟨contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun h => h.elim, fun _ => rfl⟩
  refine ⟨Z, hZ, h1 Z hZ ?_, ?_, h5 ∅ (empty_subset _)⟩ <;> rw [hZB]
  · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · exact ⟨by simp [B], by simp [B], le_rfl, le_rfl, le_rfl, le_add_of_nonneg_right hE.le⟩

end SeibergWitten.HeegaardPlug
