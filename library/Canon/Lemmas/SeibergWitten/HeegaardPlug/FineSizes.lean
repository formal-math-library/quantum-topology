/-
The sizes of the aligned fields with long handles, high barriers and thin strips.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InnerPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallHandles

/-!
# The sizes of fine fields

Fine fields differ from the field of the plug on a small set behind the pages, which does not meet
the short orbit. Their handles are near the zeros.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_sizes`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The sizes of fine fields**: they move in thin strips, and their handles are near the zeros.
The set where they differ from the field of the plug does not meet the pages. -/
theorem IsAligning.holds_sizes (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {e : ℝ}
    (he : 0 < e) : HoldsForFineFields F w A P ν ε δ fun {n d H μ B} _ N =>
      0 ≤ d ∧ H.radius (d + 1) + 1 ≤ B ∧ μ ∈ Ioo 0 (ε n) ∧ ε n < e ∧
      (∀ j, ∀ y ∈ (N.handle j).target, 1 / 2 < ‖(F n).winding y‖) ∧
      (∀ q ∈ (F n).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) → (F n).page q ∉ A n ∧
        (F n).toExactField.IsProductAt (F n).height (F n).page q) ∧
      (∀ y ∈ A n, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
        (F n).winding y = exp (2 * π / T * (t * I))) ∧ Disjoint (A n) ((F n).inner (ε n)) := by
  have h00 (j) : (0 : ℂ × ℝ) ∈ (Sum.elim (F 0).lower (F 0).upper j).source := by
    obtain j | j := j
    · simp [((F 0).isFlatZero_lower j).source_eq]
    · simp [((F 0).isFlatZero_upper j).source_eq]
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
  filter_upwards [hA.eventually_isProductAt, hA.tendsto.eventually_lt_const he,
    hA.eventually_time (1 / 8) (by norm_num), hA.eventually_disjoint_inner hF hD hshort
      (hA.eventually_isProductAt.mono fun n h q hq hq2 => (h q hq hq2).1)] with n hFA hεn hAt hAi
  rw [← hF.page_eq n, ← hF.height_eq n] at hFA
  rw [← hF.winding_eq n] at hAt
  have hO (k : Fin g) := AlignedField.eventually_winding (F := F n) hD one_pos k
  refine .of_forall fun α H' _ _ => ?_
  filter_upwards [eventually_ge_atTop (H'.radius (d + 1) + 1)] with B hB
  refine .of_forall fun η => ?_
  filter_upwards [Ioo_mem_nhdsGT (hA.pos_left n), AlignedField.eventually_target_subset (F := F n)
    (A := A n) (H := H') (P := P) (ν := ν) (ε := ε n) (δ := δ n) (B := B) (F 0).scale_pos
    (f := Sum.elim (F 0).lower (F 0).upper) h00 fun k => ⟨hO k _ (.inl rfl), hO k _ (.inr rfl)⟩]
    with μ hμ hflat N hN
  exact ⟨hd, hB, hμ, hεn, fun j y hy => (hflat N hN j hy).1, hFA, hAt, hAi⟩

end SeibergWitten.HeegaardPlug
