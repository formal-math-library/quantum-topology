/-
The levels of a part in which every piece turns once at most.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Junction

/-!
# The levels of a thin part

A passage across a strip from a gap to a gap is a piece of the part of the strip with the winding
of its level, so where every piece of a part of multiplicity two turns once at most the levels
across its strips are the two unit ones.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.hasWinding_of_hasLevel`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.level_of_thin`
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} (hT : F.IsTautCircle γ)
include hT

/-- **A level is the winding of a piece**, up to the direction. -/
theorem hasWinding_of_hasLevel {i : Fin 3} (hi : i ≠ 0) {W : M → Circle}
    {G : M → Circle × Circle} {R : M → ℝ} (hM : F.IsPartMap i W G R) {k : ℤ}
    (hk : stripPart k = i) {d : ℤ} (hd : HasLevel (F.crossingEnds γ k) d) :
    ∃ a b, F.IsPiece (fun t => (γ t : M)) i a b ∧ b ≤ a + 1 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      HasWinding W (fun t => (γ t : M)) a b (ε * (α i + β i * d)) := by
  have hγ := hT.isCrossingCircle
  obtain ⟨p, ⟨u, w, c, hc, hends⟩, hg1, hg2, hl⟩ := hd
  obtain ⟨hu, hw⟩ : c u ∉ spots ∧ c w ∉ spots := by
    rcases hends with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exacts [⟨notMem_spots_of_isGap hg1, notMem_spots_of_isGap hg2⟩,
      ⟨notMem_spots_of_isGap hg2, notMem_spots_of_isGap hg1⟩]
  have hD' : ∀ τ, τ = u ∨ τ = w → (γ τ : M) ∈ D' := fun τ hτ => by
    have hτs : c τ ∈ stripSides k := by
      rcases hτ with rfl | rfl
      exacts [hc.left_mem, hc.right_mem]
    have hne : c τ ∉ spots := by rcases hτ with rfl | rfl <;> assumption
    rw [hc.eq_chart_end hτ hne, F.chart_mem_dividing _ hne]
    rcases hτs with g | g
    exacts [⟨k, g⟩, ⟨k + 1, by rw [g]; push_cast; ring⟩]
  have hoff : ∀ t ∈ Ioo u w, (γ t : M) ∉ D' := fun t ht h => by
    rw [← hc.lift t ht, F.chart_mem_dividing _ (hc.notMem_spots ht)] at h
    obtain ⟨m, hm⟩ := h
    obtain ⟨h1, h2⟩ := hc.re_mem t ht
    rw [hm] at h1 h2
    have e1 : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
    have e2 : m < k + 1 := by exact_mod_cast (show (m : ℝ) < k + 1 by linarith)
    omega
  have hlen : w ≤ u + 1 := not_lt.1 fun h =>
    hoff (u + 1) ⟨lt_add_one u, h⟩ (by rw [hγ.periodic u]; exact hD' u (.inl rfl))
  have hpiece : F.IsPiece (fun t => (γ t : M)) i u w :=
    ⟨hc.lt, (continuous_subtype_val.comp γ.continuous).continuousOn, fun t ht => ⟨by
      rcases ht.1.eq_or_lt with rfl | h0
      · exact F.mem_part_of_mem hi (F.level_subset (γ _).2).2 (hD' _ (.inl rfl))
      rcases ht.2.eq_or_lt with rfl | h1
      · exact F.mem_part_of_mem hi (F.level_subset (γ _).2).2 (hD' _ (.inr rfl))
      · exact hk ▸ hc.mem_part ⟨h0, h1⟩, (γ t).2⟩, hD' u (.inl rfl), hD' w (.inr rfl), hoff⟩
  obtain ⟨θ₁, hθ₁, he₁⟩ := exists_real_lift hpiece.lt.le
    (f := fun t => (G (γ t)).1) (hM.continuousOn.comp hpiece.continuousOn hpiece.mapsTo).fst
  obtain ⟨θ₂, hθ₂, he₂⟩ := exists_real_lift hpiece.lt.le
    (f := fun t => (G (γ t)).2) (hM.continuousOn.comp hpiece.continuousOn hpiece.mapsTo).snd
  set θ : ℝ → ℂ := fun t => θ₁ t + θ₂ t * Complex.I
  have hθ : ContinuousOn θ (Icc u w) := by fun_prop
  have hθG : ∀ t ∈ Icc u w, G (γ t) = (Circle.exp (2 * π * (θ t).re),
      Circle.exp (2 * π * (θ t).im)) := fun t ht =>
    Prod.ext (by simpa [θ] using he₁ t ht) (by simpa [θ] using he₂ t ht)
  obtain ⟨hre, him⟩ := hT.lift_step hM hpiece hθ hθG hc hk le_rfl le_rfl
  rw [endHeight_of_notMem _ hw, endHeight_of_notMem _ hu] at him
  have hl' : (⌊p.2⌋ : ℝ) = ⌊p.1⌋ + d := by exact_mod_cast hl
  refine ⟨u, w, hpiece, hlen, ?_⟩
  rcases hends with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at hre him
  · refine ⟨1, .inl rfl, hasWinding_of_torusLift hM.continuousOn_defect hM.defect_eq_zero
      hM.turn_eq hpiece hθ hθG ?_⟩
    simp only at hre him
    push_cast
    linear_combination -(α i : ℝ) * hre - (β i : ℝ) * him - (β i : ℝ) * hl'
  · refine ⟨-1, .inr rfl, hasWinding_of_torusLift hM.continuousOn_defect hM.defect_eq_zero
      hM.turn_eq hpiece hθ hθG ?_⟩
    simp only at hre him
    push_cast
    linear_combination -(α i : ℝ) * hre - (β i : ℝ) * him + (β i : ℝ) * hl'

/-- **The levels of a thin part of multiplicity two** are the two units. -/
theorem level_of_thin {i : Fin 3} (hi : i ≠ 0) {W : M → Circle} {G : M → Circle × Circle}
    {R : M → ℝ} (hM : F.IsPartMap i W G R) (hβ : β i = 2) {e : ℤ} (he1 : α i + 2 * e = -1)
    (hthin : ∀ a b n, F.IsPiece (fun t => (γ t : M)) i a b → b ≤ a + 1 →
      HasWinding W (fun t => (γ t : M)) a b n → |n| ≤ 1) {k : ℤ} (hk : stripPart k = i) {d : ℤ}
    (hd : HasLevel (F.crossingEnds γ k) d) : d = e ∨ d = e + 1 := by
  obtain ⟨a, b, hp, hlen, ε, hε, hw⟩ := hT.hasWinding_of_hasLevel hi hM hk hd
  have := hthin a b _ hp hlen hw
  rw [abs_le, hβ] at this
  rcases hε with rfl | rfl <;> omega

end Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle
