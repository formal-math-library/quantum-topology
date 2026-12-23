/-
The handles that two copies turn, and the pairs along these copies.
-/
import Canon.Lemmas.MonopoleFloer.Copies.PhasedFamilies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwapMatrix

/-!
# Two copies which turn two handles

Along two ways of copies two handles are turned. If these handles are exchanged, then the copies
move the points of the handles in the same way, and with them the pairs.

## Main definition

* `SeibergWitten.HeegaardPlug.copyTurn`: the isotopy from the first copy.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_motion`: **the copies** move the handles that are
  exchanged in the same way.
-/

open Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- **The isotopy from the copy** by `Φ 1` to that by `Φ (1 - ψ v)`. -/
def copyTurn (Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (ψ : ℝ → ℝ) (v : ℝ) : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y :=
  (Φ 1).symm.trans (Φ (1 - ψ v))

/-- The turn about the third axis. -/
private def axisTurn (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos α * p 0 - Real.sin α * p 1, Real.sin α * p 0 + Real.cos α * p 1, p 2]

private theorem axisTurn_zero (p : EuclideanSpace ℝ (Fin 3)) : axisTurn 0 p = p := by
  ext k
  fin_cases k <;> simp [axisTurn]

private theorem axisTurn_neg (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTurn α (axisTurn (-α) p) = p := by
  ext k
  fin_cases k
  · simp [axisTurn]
    linear_combination p 0 * Real.cos_sq_add_sin_sq α
  · simp [axisTurn]
    linear_combination p 1 * Real.cos_sq_add_sin_sq α
  · simp [axisTurn]

private theorem norm_axisTurn (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ‖axisTurn α p‖ = ‖p‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [axisTurn, Matrix.cons_val]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq α

private theorem swap_eq {ι : Type*} [DecidableEq ι] {i h k l : ι} (hkl : swapMatrix i h k l ≠ 0) :
    Equiv.swap i h k = l ∧ (k = i ↔ l = h) := by
  unfold swapMatrix at hkl
  split_ifs at hkl <;> aesop (add simp Equiv.swap_apply_def)

variable [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → Y} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable {N : AlignedField F A H P ν ε δ μ B} (hB : H.radius 0 ≤ B)
include hB

/-- The turn of one handle. -/
private theorem copyTurn_handle {j : Fin g ⊕ Fin g} {Φ Θ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (h : N.IsFullTurn j Φ Θ) (ψ : ℝ → ℝ) (v : ℝ) (k : Fin g ⊕ Fin g)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
    copyTurn Φ ψ v (N.handle k p) = N.handle k
      (axisTurn (if k = j then 2 * π * Real.smoothTransition (ψ v) else 0) p) := by
  have h1 (s : ℝ) : Φ s (N.handle k p) = N.handle k
      (axisTurn (if k = j then 2 * π * Real.smoothTransition (1 - s) else 0) p) := by
    split_ifs with hk
    · subst hk
      exact h.turn_handle s p hp
    · refine ((h.eq_self _ fun h1 => disjoint_left.1 (N.disjoint hk) (.inl ((N.handle k).map_source
        ((N.isScaled k).source_eq ▸ ball_subset_ball hB hp))) (.inl h1)).1 s).trans ?_
      rw [axisTurn_zero]
  have h2 : (Φ 1).symm (N.handle k p) = N.handle k p := by
    have h2 := h1 1
    rw [sub_self, Real.smoothTransition.zero, mul_zero, ite_self, axisTurn_zero] at h2
    exact (Φ 1).injective (((Φ 1).apply_symm_apply _).trans h2.symm)
  refine (congrArg (Φ (1 - ψ v)) h2).trans ((h1 _).trans ?_)
  rw [sub_sub_cancel]

/-- **The copies** move the handles that are exchanged in the same way, and with them the pairs. -/
theorem exists_motion {j : Fin 2 → Fin g ⊕ Fin g} {Φ Θ : Fin 2 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (h : ∀ i, N.IsFullTurn (j i) (Φ i) (Θ i)) {m : Y → Fin 3 → ℝ}
    (hm : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0])
    {e : Fin 2 → ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e 1 0) univ)
    (hE : ∀ v k, IsFrameIdentification (e 0 v) (e 1 v)
      (N.exchange k (Equiv.swap (j 0) (j 1) k) (H.radius 0)))
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {ξ : Fin 2 → ℝ → Y → ℝ}
    (hξ : ∀ i v k, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (H.radius 0),
      ξ i v (N.handle k p) = if k = j i then φ v p else 0) {ψ : ℝ → ℝ}
    {I : Fin 2 → ℝ → PairIso Y Y} (hI : ∀ i, IsPhasedFamily m (e i) (copyTurn (Φ i) ψ) (ξ i) (I i))
    (v : ℝ) (l : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
    ∃ q, ‖q‖ = ‖p‖ ∧ (I 1 v).map (N.handle l p) = N.handle l q ∧
      ∀ k, swapMatrix (j 0) (j 1) k l ≠ 0 → (I 0 v).map (N.handle k p) = N.handle k q ∧
        (I 0 v).value (N.handle k p) = (I 1 v).value (N.handle l p) := by
  let α (v : ℝ) := if l = j 1 then 2 * π * Real.smoothTransition (ψ v) else 0
  have h1 (v : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
      copyTurn (Φ 1) ψ v (N.handle l p) = N.handle l (axisTurn (α v) p) :=
    copyTurn_handle hB (h 1) ψ v l hp
  have h2 {α : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
      axisTurn α p ∈ ball 0 (H.radius 0) := by
    rwa [mem_ball_zero_iff, norm_axisTurn, ← mem_ball_zero_iff]
  have h3 {i : Fin 2} {k : Fin g ⊕ Fin g}
      (hk : copyTurn (Φ i) ψ v (N.handle k (axisTurn (-α v) p)) = N.handle k p) :
      (I i v).map (N.handle k p) = N.handle k (axisTurn (-α v) p) :=
    (DFunLike.congr_fun ((hI i).map_eq v) _).trans
      ((congrArg (copyTurn (Φ i) ψ v).symm hk.symm).trans ((copyTurn (Φ i) ψ v).symm_apply_apply _))
  have h4 : copyTurn (Φ 1) ψ v (N.handle l (axisTurn (-α v) p)) = N.handle l p := by
    rw [h1 v (h2 hp), axisTurn_neg]
  refine ⟨axisTurn (-α v) p, norm_axisTurn _ _, h3 h4, fun k hk => ?_⟩
  obtain ⟨rfl, hkl⟩ := swap_eq hk
  have h5 (v : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
      copyTurn (Φ 0) ψ v (N.handle k p) = N.handle k (axisTurn (α v) p) := by
    refine (copyTurn_handle hB (h 0) ψ v k hp).trans ?_
    simp only [hkl, α]
  have h6 : copyTurn (Φ 0) ψ v (N.handle k (axisTurn (-α v) p)) = N.handle k p := by
    rw [h5 v (h2 hp), axisTurn_neg]
  refine ⟨h3 h6, ?_⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = N.exchange k (Equiv.swap (j 0) (j 1) k) (H.radius 0) := ⟨_, rfl⟩
  have hs {y : Y} (hy : y ∈ E.source) : ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (H.radius 0),
      N.handle k p = y ∧ E y = N.handle (Equiv.swap (j 0) (j 1) k) p := by
    subst hE'
    obtain ⟨p, hp, hr, rfl⟩ := N.mem_source_exchange.1 hy
    exact ⟨p, hr, rfl, N.exchange_handle _ hp⟩
  have hs' {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
      N.handle k p ∈ E.source ∧ E (N.handle k p) = N.handle (Equiv.swap (j 0) (j 1) k) p := by
    subst hE'
    exact ⟨N.mem_source_exchange.2 ⟨p, ball_subset_ball hB hp, hp, rfl⟩,
      N.exchange_handle _ (ball_subset_ball hB hp)⟩
  have ht (k) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
      N.handle k p ∈ (N.handle k).target :=
    (N.handle k).map_source ((N.isScaled k).source_eq ▸ ball_subset_ball hB hp)
  have h7 := (hI 0).value_eq (hI 1) he (fun v => hE' ▸ hE v k) (fun v y hy => ?_) (fun y hy => ?_)
    (fun v y hy => ?_) v (hs' (h2 (α := -α v) hp)).1
  · rw [(hs' (h2 hp)).2, h4, h6] at h7
    exact h7.symm
  · obtain ⟨p, hp, rfl, h8⟩ := hs hy
    rw [h8, h1 v hp, h5 v hp]
    exact ⟨(hs' (h2 hp)).1, (hs' (h2 hp)).2.symm⟩
  · obtain ⟨p, hp, rfl, h8⟩ := hs hy
    rw [h8, hm _ _ (ht _ hp), hm _ _ (ht _ hp)]
  · obtain ⟨p, hp, rfl, h8⟩ := hs hy
    rw [h8, hξ _ _ _ _ hp, hξ _ _ _ _ hp]
    simp only [hkl]

end AlignedField

end SeibergWitten.HeegaardPlug
