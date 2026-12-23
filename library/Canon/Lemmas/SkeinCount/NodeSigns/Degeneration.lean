/-
Lemmas only: the weights of the curves on the two sides of a degeneration.
-/
import Canon.Geometry.SkeinCount.Crossing

/-!
# The weights at a degeneration

At a standard degeneration the curves near the smooth curve and the smoothings of the nodal one have
the same weight up to a sign.  It is the sign of the derivative of the change of time on the side
after the crossing, and the opposite one before it
(`SkeinsOnBranes.IsStandardDegeneration.exists_weight_eq`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- Near its zero a change of time has the sign of its derivative after this time, and the opposite
one before it. -/
theorem IsTimeChange.eventually_mul_pos {g : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ}
    (h : IsTimeChange g T t₀) : ∀ᶠ t in 𝓝[≠] t₀, 0 < g t * (deriv g t₀ * (t - t₀)) := by
  obtain ⟨-, -, -, -, h0, h1⟩ := h
  have h2 := (hasDerivAt_iff_tendsto_slope.1
    (differentiableAt_of_deriv_ne_zero h1).hasDerivAt).mul_const (deriv g t₀)
  filter_upwards [h2.eventually_const_lt (mul_self_pos.2 h1), self_mem_nhdsWithin] with t ht hne
  have h3 : t - t₀ ≠ 0 := sub_ne_zero.2 hne
  have h4 : g t = slope g t₀ t * (t - t₀) := by
    rw [slope_def_field, h0, sub_zero, div_mul_cancel₀ _ h3]
  rw [h4, mul_mul_mul_comm]
  exact mul_pos ht (mul_self_pos.2 h3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M}
  {P Ω R : Type*} [TopologicalSpace Ω] [Ring R] {time : P → ℝ} {curve : Ω → NodalMap E X}
  {moduli : P → Set Ω} {w : P → Ω → R} {γ : ℝ → P} {t₀ : ℝ} {c : Ω}

/-- **The weights at a standard degeneration.**  The curves near `c` are one at each time, in
coordinates the branches `f` at the parameter `g t`.  Near the nodal curve `c₁` there are smoothings
on one side of the crossing.  Their weights are those of the curves near `c`, times the sign of
`g' (t₀) (t - t₀)`. -/
theorem IsStandardDegeneration.exists_weight_eq {node : Sym2 (curve c).carrier} {ι κ : Type}
    {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ} {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ}
    (hd : IsStandardDegeneration B.toBraneFamily time curve moduli w γ t₀ c node D f D' h) :
    ∃ (a : ℝ → Ω) (O : Set Ω) (T : Set ℝ) (g : ℝ → ℝ) (U : ℝ → Set X) (Φ : ℝ → X → Fin 3 → ℂ),
      a t₀ = c ∧ IsOpen O ∧ IsTimeChange g T t₀ ∧ IsMovingChart B.toBraneFamily time γ T U Φ ∧
      (∀ p ∈ node, (curve c).toFun p ∈ U t₀) ∧
      (∀ t ∈ T, O ∩ moduli (γ t) = {a t} ∧ (curve (a t)).IsModelPiece (U t) (Φ t) D (f (g t))) ∧
      ∃ c₁, (curve c₁).IsomorphicWithNodes (curve c) {node} ∧ ∃ N ∈ 𝓝 c, ∃ N₁ ∈ 𝓝 c₁,
        ∀ᶠ t in 𝓝[≠] t₀, ∀ a ∈ N ∩ moduli (γ t), ∀ b ∈ N₁ ∩ moduli (γ t), ∀ ε : ℤˣ,
          0 < (ε : ℝ) * (deriv g t₀ * (t - t₀)) → w (γ t) b = ε • w (γ t) a := by
  obtain ⟨a, b, O, r, T, W, ε₀, g, U, Φ, ha₀, hb₀, -, -, hO, -, hg, hΦ, hnode, hall⟩ := hd
  obtain ⟨hTo, hTt, -, hmono, hg₀, hg'⟩ := id hg
  refine ⟨a, O false, T, g, U, Φ, ha₀, hO false, hg, hΦ, hnode,
    fun t ht => ⟨(hall t ht).1, (hall t ht).2.2.1⟩, b t₀, hb₀, O false,
    (hO false).mem_nhds ((hall t₀ hTt).1.symm.subset ha₀.symm).1, O true,
    (hO true).mem_nhds ((hall t₀ hTt).2.1.symm.subset ⟨rfl, by simp [hg₀]⟩).1, ?_⟩
  filter_upwards [hg.eventually_mul_pos, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hTo.mem_nhds hTt)] with t ht hne hT x hx y hy ε hε
  obtain rfl : x = a t := (hall t hT).1.subset hx
  obtain ⟨rfl, h1⟩ := (hall t hT).2.1.subset hy
  have h2 : 0 < ε₀ • g t := h1.lt_of_ne fun h0 => by
    have h3 := (smul_eq_zero_iff_eq ε₀).1 h0.symm
    simp [h3] at ht
  rw [((hall t hT).2.2.2.2 h2).1, (hall t hT).2.2.2.1 hne]
  suffices h3 : ε₀ = ε by rw [h3]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε₀ with rfl | rfl
  · rfl
  · exact absurd (mul_neg_of_neg_of_pos (by simpa using h2) (by simpa using hε)) ht.not_gt
  · exact absurd (mul_neg_of_pos_of_neg (by simpa using h2) (by simpa using hε)) ht.not_gt
  · rfl

end SkeinsOnBranes
