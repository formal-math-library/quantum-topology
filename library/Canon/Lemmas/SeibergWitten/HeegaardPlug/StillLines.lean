/-
The lines of still fields stay on the pages, off the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFieldsExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField

/-!
# The lines of still fields

A still field leads the lines of a generator of a Heegaard diagram to the handles of a plug. For all
fine fields these lines are on the pages as long as they are off the handles.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_page_eq`
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)}
  {T L w δ₀ : ℝ} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The lines of still fields** are on the pages off the handles, for all fine fields. The handles
are long, and they are far from the short orbit. -/
theorem IsAligning.holds_exists_page_eq (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) :
    HoldsForFineFields F w A P ν ε δ fun {n d H μ B} η N =>
      0 ≤ d ∧ 0 < μ ∧ H.radius (d + 1) + 1 ≤ B ∧ ε n ∈ Ioo 0 (1 / 4) ∧
      (∀ q ∈ (F n).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) → (F n).page q ∉ A n ∧
        (F n).toExactField.IsProductAt (F n).height (F n).page q) ∧
      (∀ j, ∀ y ∈ (N.handle j).target, 1 / 2 < ‖(F n).winding y‖) ∧
      ∀ G, N.IsStill η x' G → ∀ γ, G.IsTrajectory γ → ∀ p ∈ points x,
        (F n).page (p, 3 / 2) ∈ range γ → G.field ((F n).page (p, 3 / 2)) ≠ 0 → γ 0 ∉ A n →
          ∃ p ∈ points x, ∃ t ∈ Icc (1 + ε n) (2 - ε n), (F n).page (p, t) = γ 0 := by
  obtain ⟨d₀, h⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD hx hw hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hx' one_pos one_pos
  refine .of_isFlat ⟨0, max d₀ 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
  obtain ⟨hd, hd0⟩ := max_le_iff.1 hd
  obtain ⟨K, h⟩ := h d hd H
  filter_upwards [hA.eventually_le, hA.eventually_isProductAt,
    hA.tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with n hn hFA hεn
  rw [← hF.page_eq n, ← hF.height_eq n] at hFA
  have hε : ε n ∈ Ioo 0 (1 / 4) := ⟨hA.pos_left n, hεn⟩
  refine .of_forall fun α H' hH' _ => ?_
  filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1)] with B hB
  obtain ⟨η₁, hη₁, h⟩ := h H' hH'.stretch_eq hH'.radius_eq (thin n) (F n) (A n) (ε n) (δ n) B
    ⟨hA.pos_right n, hn⟩ hB
  have h00 (j) : (0 : ℂ × ℝ) ∈ (Sum.elim (F 0).lower (F 0).upper j).source := by
    obtain j | j := j
    · simp [((F 0).isFlatZero_lower j).source_eq]
    · simp [((F 0).isFlatZero_upper j).source_eq]
  have hO (k : Fin g) := AlignedField.eventually_winding (F := F n) hD (half_pos hε.1) k
  filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
  filter_upwards [h η hη, self_mem_nhdsWithin, AlignedField.eventually_target_subset (F := F n)
    (A := A n) (H := H') (P := P) (ν := ν) (ε := ε n) (δ := δ n) (B := B) (F 0).scale_pos
    (f := Sum.elim (F 0).lower (F 0).upper) h00 fun k => ⟨hO k _ (.inl rfl), hO k _ (.inr rfl)⟩]
    with μ h hμ hflat N hN
  have hB' : H'.radius (d + 1) + 1 ≤ B := by rwa [hH'.radius_eq]
  refine ⟨hd0, hμ, hB', hε, hFA, fun j y hy => (hflat N hN j hy).1,
    fun G hG γ hγ p hp hpγ hp0 h0 => ?_⟩
  obtain ⟨ξ, V, h1, -, h2⟩ := (h N).2 G hG
  exact h1.exists_page_eq_of_isTrajectory hD hFA hμ hε hd0 hB' hx one_pos
    (fun j s t _ => (h2 j s t).2.trans (h2 j 0 t).2.symm)
    (h1.isMovingCurve_const hD (hA.isClosed n) hFA hx one_pos hμ ⟨hε.1, by linarith [hε.2]⟩ hd0 hB')
    hγ hp hp0 hpγ h0

end SeibergWitten.HeegaardPlug
