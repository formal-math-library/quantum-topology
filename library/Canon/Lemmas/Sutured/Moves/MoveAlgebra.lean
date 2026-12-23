/-
Isotopies and handleslides of balanced diagrams compose and can be undone.
-/
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Sutured.DiagramMove
import Mathlib.Topology.Order.ProjIcc

/-!
# Composition and inversion of moves

Isotopies of circles compose after the second one is reparametrised to start where the first
ends, and a pair of pants slides in both directions.

## Main results

* `Sutured.BalancedDiagram.IsIsotopy.refl`, `.symm`, `.trans`.
* `Sutured.BalancedDiagram.IsHandleslide.symm`.
-/

open scoped Manifold ContDiff Topology
open Set Topology
open Manifold3 (IsCircleIsotopy IsCircleHandleslide)

noncomputable section

namespace Sutured

section Circles

variable {X : Type*} [TopologicalSpace X] {S b : Set X} {n m : ℕ}

/-- An isotopy run backwards. -/
theorem circleIsotopy_symm {c c' : Fin n → Circle → X} (h : IsCircleIsotopy S b c c') :
    IsCircleIsotopy S b c' c := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨fun i => F i ∘ Prod.map unitInterval.symm id, fun i => (hF i).comp (by fun_prop),
    fun i => by simpa [Function.comp_def] using h1 i,
    fun i => by simpa [Function.comp_def] using h0 i, fun t => ht (unitInterval.symm t)⟩

/-- An isotopy of circles depends on the images of the circles only. -/
theorem circleIsotopy_congr {c c' d d' : Fin n → Circle → X} (h : IsCircleIsotopy S b c c')
    (hc : ∀ i, range (d i) = range (c i)) (hc' : ∀ i, range (d' i) = range (c' i)) :
    IsCircleIsotopy S b d d' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨F, hF, fun i => (h0 i).trans (hc i).symm, fun i => (h1 i).trans (hc' i).symm, ht⟩

/-- An isotopy of a family gives one of the renumbered family. -/
theorem circleIsotopy_reindex (e : Fin m ≃ Fin n) {c c' : Fin n → Circle → X}
    (h : IsCircleIsotopy S b c c') :
    IsCircleIsotopy S b (fun i => c (e i)) fun i => c' (e i) := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨fun i => F (e i), fun i => hF _, fun i => h0 _, fun i => h1 _,
    fun t => ⟨fun i => (ht t).1 _, fun i j hij => (ht t).2 (e.injective.ne hij)⟩⟩

/-- Isotopies of circles compose. -/
theorem circleIsotopy_trans {c c' c'' : Fin n → Circle → X}
    (h : IsCircleIsotopy S b c c') (h' : IsCircleIsotopy S b c' c'') :
    IsCircleIsotopy S b c c'' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  obtain ⟨G, hG, g0, g1, gt'⟩ := h'
  choose ρ hρ using fun i => Manifold3.exists_circle_reparametrisation ((ht 1).1 i).1
    ((gt' 0).1 i).1 ((h1 i).trans (g0 i).symm)
  set first : unitInterval → unitInterval := fun t =>
    projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ))
  set second : unitInterval → unitInterval := fun t =>
    projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)
  have hfirst : Continuous first := continuous_projIcc.comp (by fun_prop)
  have hsecond : Continuous second := continuous_projIcc.comp (by fun_prop)
  set K : Fin n → unitInterval × Circle → X := fun i p =>
    if (p.1 : ℝ) ≤ 1 / 2 then F i (first p.1, p.2) else G i (second p.1, ρ i p.2) with hK
  have hlo : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ i,
      (range fun u => K i (t, u)) = range fun u => F i (first t, u) := fun t h i => by
    simp only [hK, if_pos h]
  have hhi : ∀ t : unitInterval, ¬(t : ℝ) ≤ 1 / 2 → ∀ i,
      (range fun u => K i (t, u)) = range fun u => G i (second t, u) := fun t h i => by
    simp only [hK, if_neg h]
    exact (ρ i).surjective.range_comp fun u => G i (second t, u)
  refine ⟨K, fun i => ?_, fun i => ?_, fun i => ?_, fun t => ?_⟩
  · refine Continuous.if_le ((hF i).comp ((hfirst.comp continuous_fst).prodMk continuous_snd))
      ((hG i).comp ((hsecond.comp continuous_fst).prodMk ((ρ i).continuous.comp continuous_snd)))
      (by fun_prop) continuous_const fun p hp => ?_
    have hf : first p.1 = 1 := projIcc_of_right_le _ (by rw [hp]; norm_num)
    have hs : second p.1 = 0 := projIcc_of_le_left _ (by rw [hp]; norm_num)
    simp only [hf, hs]
    exact (hρ i p.2).symm
  · rw [hlo 0 (by norm_num) i, show first 0 = 0 from projIcc_of_le_left _ (by simp)]
    exact h0 i
  · rw [hhi 1 (by norm_num) i,
      show second 1 = 1 from projIcc_of_right_le _ (by norm_num)]
    exact g1 i
  · by_cases h : (t : ℝ) ≤ 1 / 2
    · refine ⟨fun i => ⟨?_, (hlo t h i).trans_subset ((ht _).1 i).2⟩, fun i j hij => ?_⟩
      · simp only [hK, if_pos h]
        exact ((ht (first t)).1 i).1
      · show Disjoint (range fun u => K i (t, u)) (range fun u => K j (t, u))
        rw [hlo t h, hlo t h]
        exact (ht _).2 hij
    · refine ⟨fun i => ⟨?_, (hhi t h i).trans_subset ((gt' _).1 i).2⟩, fun i j hij => ?_⟩
      · simp only [hK, if_neg h]
        exact ((gt' (second t)).1 i).1.comp (ρ i).isEmbedding
      · show Disjoint (range fun u => K i (t, u)) (range fun u => K j (t, u))
        rw [hhi t h, hhi t h]
        exact (gt' _).2 hij

/-- A handleslide depends on the images of the circles only and can be undone. -/
theorem circleHandleslide_symm {c c' : Fin n → Circle → X}
    (h : IsCircleHandleslide S b c c') : IsCircleHandleslide S b c' c := by
  obtain ⟨i, j, hij, h1, P, hP, hr, hd, he⟩ := h
  refine ⟨i, j, hij, fun l hl => (h1 l hl).symm, P, hP, hr,
    fun l hli hlj => (h1 l hlj).symm ▸ hd l hli hlj, ?_⟩
  rw [he, h1 i hij]
  exact congrArg (insert _) (pair_comm _ _)

/-- A handleslide of a family gives one of the renumbered family. -/
theorem circleHandleslide_reindex (e : Fin m ≃ Fin n) {c c' : Fin n → Circle → X}
    (h : IsCircleHandleslide S b c c') :
    IsCircleHandleslide S b (fun i => c (e i)) fun i => c' (e i) := by
  obtain ⟨i, j, hij, h1, P, hP, hr, hd, he⟩ := h
  refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, fun l hl => h1 _ ?_, P, hP, hr,
    fun l hli hlj => hd _ ?_ ?_, by simpa using he⟩ <;>
  · rw [Ne, ← e.eq_symm_apply]
    assumption

end Circles

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' D'' : BalancedDiagram γ}

/-- Every diagram is isotopic to itself, by the constant isotopy. -/
protected theorem IsIsotopy.refl (D : BalancedDiagram γ) : IsIsotopy D D := by
  have key : ∀ c : Fin D.size → Circle → D.Surface,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) →
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      IsCircleIsotopy (range D.inclusion) ∅ (fun i => D.inclusion ∘ c i)
        fun i => D.inclusion ∘ c i := fun c hc hd =>
    ⟨fun i p => D.inclusion (c i p.2),
      fun i => D.isEmbedding.continuous.comp ((hc i).contMDiff.continuous.comp continuous_snd),
      fun _ => rfl, fun _ => rfl, fun _ => ⟨fun i => ⟨D.isEmbedding.comp (hc i).isEmbedding,
        by rw [sdiff_empty]; exact range_comp_subset_range (c i) D.inclusion⟩, fun i j hij => by
        show Disjoint (range (D.inclusion ∘ c i)) (range (D.inclusion ∘ c j))
        rw [range_comp, range_comp]
        exact disjoint_image_of_injective D.isEmbedding.injective (hd hij)⟩⟩
  exact ⟨rfl, rfl, key _ D.lower_isSmoothEmbedding D.lower_pairwise_disjoint,
    key _ D.upper_isSmoothEmbedding D.upper_pairwise_disjoint⟩

/-- An isotopy of diagrams can be run backwards. -/
theorem IsIsotopy.symm (h : IsIsotopy D D') : IsIsotopy D' D := by
  obtain ⟨hn, hr, hl, hu⟩ := h
  refine ⟨hn.symm, hr.symm, ?_, ?_⟩ <;> rw [hr]
  · simpa using circleIsotopy_reindex (finCongr hn) (circleIsotopy_symm hl)
  · simpa using circleIsotopy_reindex (finCongr hn) (circleIsotopy_symm hu)

/-- Two isotopies of diagrams in a row are an isotopy. -/
theorem IsIsotopy.trans (h : IsIsotopy D D') (h' : IsIsotopy D' D'') : IsIsotopy D D'' := by
  obtain ⟨hn, hr, hl, hu⟩ := h
  obtain ⟨hn', hr', hl', hu'⟩ := h'
  rw [hr] at hl' hu'
  exact ⟨hn'.trans hn, hr'.trans hr,
    circleIsotopy_trans hl (circleIsotopy_reindex (finCongr hn.symm) hl'),
    circleIsotopy_trans hu (circleIsotopy_reindex (finCongr hn.symm) hu')⟩

/-- A handleslide of diagrams can be undone. -/
theorem IsHandleslide.symm (h : IsHandleslide D D') : IsHandleslide D' D := by
  obtain ⟨hn, hr, ⟨hs, he⟩ | ⟨hs, he⟩⟩ := h <;> refine ⟨hn.symm, hr.symm, ?_⟩ <;> rw [hr]
  · exact Or.inl ⟨by simpa using circleHandleslide_reindex (finCongr hn) (circleHandleslide_symm hs),
      fun i => by simpa using (he (Fin.cast hn i)).symm⟩
  · exact Or.inr ⟨by simpa using circleHandleslide_reindex (finCongr hn) (circleHandleslide_symm hs),
      fun i => by simpa using (he (Fin.cast hn i)).symm⟩

end BalancedDiagram

end Sutured
