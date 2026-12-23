/-
Heegaard diagrams and their codes when the lower circles are run backwards.
-/
import Canon.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# Running the lower circles of a Heegaard diagram backwards

A Heegaard diagram whose lower circles are run backwards is again a Heegaard diagram: the images
of the circles do not change, and a disc bounded by a circle is reparametrised by complex
conjugation. At a crossing the sign changes. In a code the crossings of a lower circle are then
met in the opposite order, at the angles `2π - s` instead of `s`.

## Main results

* `Manifold3.IsHeegaardDiagram.reverse_lower`: the diagram with the lower circles reversed.
* `Manifold3.IsHeegaardCrossing.reverse_lower`: reversing the lower curve changes the sign of a
  crossing.
* `Manifold3.IsHeegaardCode.reverse_lower`: a code of the diagram with the lower circles
  reversed, with the lists of the lower circles reversed and all signs changed.
-/

open scoped Manifold ContDiff Real
open Set Topology

namespace Manifold3

/-- The complex conjugate of a point of the closed unit disc lies in the closed unit disc. -/
theorem conj_mem_closedBall (z : Metric.closedBall (0 : ℂ) 1) :
    (starRingEnd ℂ) (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_conj]
  exact mem_closedBall_zero_iff.1 z.2

/-- Complex conjugation, as a homeomorphism of the closed unit disc. -/
noncomputable def conjClosedBall : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun z := ⟨(starRingEnd ℂ) (z : ℂ), conj_mem_closedBall z⟩
  invFun z := ⟨(starRingEnd ℂ) (z : ℂ), conj_mem_closedBall z⟩
  left_inv z := by ext1; simp
  right_inv z := by ext1; simp
  continuous_toFun :=
    (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk conj_mem_closedBall
  continuous_invFun :=
    (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk conj_mem_closedBall

/-- The conjugation of the closed unit disc, on the underlying complex numbers. -/
theorem coe_conjClosedBall (z : Metric.closedBall (0 : ℂ) 1) :
    (conjClosedBall z : ℂ) = (starRingEnd ℂ) (z : ℂ) :=
  rfl

section Diagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A Heegaard diagram stays a Heegaard diagram when every lower circle is run backwards. -/
theorem IsHeegaardDiagram.reverse_lower {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ α β) :
    IsHeegaardDiagram g H₁ H₂ (fun i u => α i u⁻¹) β := by
  have hr : ∀ i, range (fun u : Circle => α i u⁻¹) = range (α i) := fun i =>
    (Equiv.inv Circle).surjective.range_comp (α i)
  refine ⟨h.isHeegaardSplitting,
    fun i => (h.lower_isEmbedding i).comp (Homeomorph.inv Circle).isEmbedding,
    h.upper_isEmbedding, fun i => by rw [hr]; exact h.lower_subset i, h.upper_subset,
    fun i i' hii => by simpa only [Function.onFun, hr] using h.lower_disjoint hii,
    h.upper_disjoint, fun i => ?_, h.upper_bounds, by simpa only [hr] using h.lower_connected,
    h.upper_connected⟩
  obtain ⟨F, hF, hsub, hH₂, hbd⟩ := h.lower_bounds i
  refine ⟨F ∘ conjClosedBall, hF.comp conjClosedBall.isEmbedding, ?_, fun z => ?_, fun z u hz => ?_⟩
  · rw [conjClosedBall.surjective.range_comp]
    exact hsub
  · rw [Function.comp_apply, hH₂]
    rw [coe_conjClosedBall, Complex.norm_conj]
  · rw [Function.comp_apply]
    exact hbd _ u⁻¹ (by rw [Circle.coe_inv_eq_conj, ← hz, coe_conjClosedBall])

end Diagram

section Code

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Reversing the direction of the lower curve changes the sign of a crossing. -/
theorem IsHeegaardCrossing.reverse_lower {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
    {a b : Circle → M} {s t : Circle} {ε : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    IsHeegaardCrossing o H₁ H₂ (fun u => a u⁻¹) b s⁻¹ t (-ε) :=
  h.symm.reverse_upper.symm

/-- The angle `2π - s` is the inverse of the angle `s` on the circle. -/
theorem circle_exp_two_pi_sub (s : ℝ) : Circle.exp (2 * π - s) = (Circle.exp s)⁻¹ := by
  rw [Circle.exp_sub, Circle.exp_two_pi, one_div]

/-- A code of a Heegaard diagram gives a code of the diagram whose lower circles are run
backwards: the lists of the lower circles are reversed and all signs change. -/
theorem IsHeegaardCode.reverse_lower [T2Space M] {o : Manifold.Orientation I M} {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X}
    {ε : X → ℤˣ} (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    IsHeegaardCode o H₁ H₂ (fun i u => α i u⁻¹) β (fun i => (lower i).reverse) upper
      (fun x => -ε x) := by
  obtain ⟨hd, i, j, s, t, hst, hcr, hinj, hsurj, hlow, hup⟩ := h
  have hexp : ∀ x, (Circle.exp (2 * π - s x))⁻¹ = Circle.exp (s x) := fun x => by
    rw [circle_exp_two_pi_sub, inv_inv]
  refine ⟨hd.reverse_lower, i, j, fun x => 2 * π - s x, t, fun x => ⟨⟨?_, ?_⟩, (hst x).2⟩,
    fun x => ?_, fun x y hxy => hinj x y ?_, fun i₀ j₀ u v huv => ?_, fun i₀ => ⟨?_, ?_⟩, hup⟩
  · linarith [(hst x).1.2]
  · linarith [(hst x).1.1]
  · rw [circle_exp_two_pi_sub]
    exact (hcr x).reverse_lower
  · simpa only [hexp] using hxy
  · obtain ⟨x, hx⟩ := hsurj i₀ j₀ u⁻¹ v huv
    exact ⟨x, by simpa only [hexp] using hx⟩
  · rw [List.pairwise_reverse]
    exact (hlow i₀).1.imp fun hab => by linarith
  · intro x
    rw [List.mem_reverse]
    exact (hlow i₀).2 x

end Code

end Manifold3
