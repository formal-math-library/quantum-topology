/-
The zeros of a barrier behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FasterBarrier

/-!
# The zeros of a barrier

A barrier vanishes behind the pages only on the lines of the curves and on the planes of the
handles. Elsewhere it grows along the field.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier.exists_of_apply_eq_zero`: its zeros.
* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier.dotProduct_pos_of_ne`: its growth.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {ρ r r₀ r' s B' k : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {t : Fin g ⊕ Fin g → ℂ × ℝ → ℝ}
  {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}
  {u : Fin g ⊕ Fin g → ℂ × ℝ → ℝ} {F₀ : ExactField o} {K C : ℝ} {f : M → ℝ}

namespace HasFlatBarrier

variable (h : N.HasFlatBarrier F₀ ρ r r₀ s B' k K C φ t e m G u)

include h in
/-- The lines behind the pages do not meet the cores of the handles until they come to the necks. -/
theorem line_notMem_closedBall (hw : 0 < w) (hρ : 0 < ρ) {x R : ℝ} (hx : 0 ≤ x)
    (hR : R < H.radius x) (hB : H.radius x ≤ B) {i j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (hpx : p.2 ≤ N.delay j - μ * x) :
    N.line j p ∉ N.handle i '' closedBall 0 R := by
  rintro ⟨y, hy, hyp⟩
  have hyB : y ∈ ball 0 B := closedBall_subset_ball (hR.trans_le hB) hy
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (N.disjoint hij) (Or.inl ((N.handle i).map_source
      ((N.isScaled i).source_eq ▸ hyB))) (Or.inr ⟨p, hp, hyp.symm⟩)
  obtain ⟨l, E, hl, hlμ, hE, hE'⟩ := h.isFlat.exists_linear i
  obtain ⟨-, R', hR', h1, h2⟩ := h.hasFlatLines.exists_flatPoint h.isFlatZero hρ hw
    (h.sq_add_sq_le.trans_lt h.sq_lt_one) i hp
  have h3 := h2 l hl hlμ x hx hB hpx
  have h4 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h5 : E y ∈ (φ i).source := by
    rw [(h.isFlatZero i).source_eq]
    change ‖(E y).1‖ ^ 2 + (E y).2 ^ 2 < 1
    have h5 := pow_lt_one₀ (by positivity) (hE' y hyB).1 two_ne_zero
    rw [mul_pow, h4] at h5
    rw [(hE y).1, (hE y).2.1]
    linarith
  have h6 : E y = flatPoint (zeroSign i) ρ w R' p.1 := by
    rw [← h1, ← hyp, (hE' y hyB).2, (φ i).left_inv h5]
  have h7 : l ^ 2 * (y 0 ^ 2 + y 1 ^ 2) = R' ^ 2 := by
    rw [← (hE y).1, h6, norm_flatPoint_fst ρ hR'.le]
  have h8 : ‖y‖ < H.radius x := (mem_closedBall_zero_iff.1 hy).trans_lt hR
  have h9 : (l * ‖y‖) ^ 2 < R' ^ 2 :=
    pow_lt_pow_left₀ ((mul_lt_mul_of_pos_left h8 hl).trans_le h3) (by positivity) two_ne_zero
  rw [mul_pow, h4, ← h7] at h9
  nlinarith [mul_nonneg (sq_nonneg l) (sq_nonneg (y 2))]

variable (hw : 0 < w) (hμ : 0 < μ) (hδ : 0 < δ) (hρ : 0 < ρ)
  (hfφ : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → f (φ j q) = -zeroSign j * u j q)

include h hfφ in
/-- **The zeros of a barrier** lie on the lines of the curves, or on the planes of the handles. -/
theorem exists_of_apply_eq_zero [T2Space M] (hw : 0 < w) (hμ : 0 < μ) (hρ : 0 < ρ) {x b : ℝ}
    (hx : 0 < x) (hxb : H.radius x < b) (hb : b ≤ B) {j : Fin g ⊕ Fin g} (hxD : μ * x < N.delay j)
    {η : ℝ} (hη : η ∈ Ioc 0 δ) {q : ℂ × ℝ} (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2)
    (hq0 : f (φ j q) = 0) (hqt : -η < t j q) :
    (∃ p ∈ lineDomain η μ (-η) (N.delay j - μ * x), p.1.im = 0 ∧ N.line j p = φ j q) ∨
      ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) b, p 2 = 0 ∧ N.handle j p = φ j q := by
  refine h.exists_of_eq_zero hw hμ hρ hx hxb hb hxD hη hq ?_ hqt
  by_contra h1
  have h2 := h.isFlatBarrier.pos j q hq h1
  rw [hfφ j q hq] at hq0
  have hσ : -(zeroSign j : ℝ) ≠ 0 := by cases j <;> simp [zeroSign]
  exact h2.ne' ((mul_eq_zero.1 hq0).resolve_left hσ)

include h hw hμ hδ hρ hfφ in
/-- **A barrier grows** behind the pages where it is not zero. -/
theorem dotProduct_pos_of_ne [T2Space M] (hd : 0 ≤ d) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hk : 0 < k) (hG : ContDiff ℝ ∞ G)
    (hG0 : ∀ p, p 2 ≠ 0 → fderiv ℝ G p (H.vector (H.field p) p) < 0) (hG1 : ∀ p, p 2 = 0 → G p = 0)
    (hB : B' ≤ B) (hHB : H.radius 1 < B') {j : Fin g ⊕ Fin g} {q : ℂ × ℝ}
    (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 < r₀ ^ 2) (hqt : -(δ / 2) < t j q) (hq0 : f (φ j q) ≠ 0) :
    0 < N.gradient f (φ j q) ⬝ᵥ N.field (φ j q) := by
  have hHC : H.core < B' := (H.le_radius 1 zero_le_one).trans_lt hHB
  by_cases h1 : ∃ i, φ j q ∈ N.handle i '' closedBall 0 H.core
  · obtain ⟨i, p, hp, h1⟩ := h1
    have hpB : p ∈ ball 0 B' := closedBall_subset_ball hHC hp
    have h2 : p 2 ≠ 0 := fun h2 => hq0 (by rw [← h1, h.apply_handle hfφ hpB, hG1 p h2]; ring)
    rw [← h1, (N.gradient_handle hμ hf hG (ball_subset_ball hB hpB) (eventually_of_mem
      (isOpen_ball.mem_nhds hpB) fun q hq => h.apply_handle hfφ hq)).1]
    exact mul_pos (div_pos hk hμ) (neg_pos.2 (hG0 p h2))
  · push Not at h1
    refine h.dotProduct_pos hρ hf hfφ (hHC.trans_le hB) hq (fun h2 => hq0 ?_) h1
    obtain ⟨p, hp, h3, h4⟩ | ⟨p, hp, h3, h4⟩ := h.exists_of_eq_zero hw hμ hρ one_half_pos
      ((H.strictMono_radius (by norm_num)).trans hHB) hB
      (by nlinarith [N.lt_delay j]) (η := δ / 2) ⟨by linarith, by linarith⟩ hq.le h2 hqt
    · have hμ2 : μ * (1 / 2) = μ / 2 := mul_one_div μ 2
      rw [← h4, h.apply_line hw hμ hδ hρ hfφ (hμ2 ▸ hp :), h3]
      ring
    · rw [← h4, h.apply_handle hfφ hp, hG1 p h3]
      ring

end HasFlatBarrier

end SeibergWitten.HeegaardPlug.AlignedField
