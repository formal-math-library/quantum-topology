/-
Fields that differ by a rotation outside balls about the saddles.
-/
import Canon.Lemmas.Sutured.CountedSpinc.GeneratorField
import Canon.Lemmas.Sutured.CountedSpinc.HomotopyOffBalls

/-!
# Rotated fields are homologous

In the flow coordinates a field may be rotated by a pair of a complex and a real number without
common zero, trivial outside a compact set.  An imaginary number in the second place moves the
pair to the trivial one through pairs other than zero.  So, if outside balls about the saddles one
field is another one so rotated, the two are homologous.

## Main result

* `Sutured.CountedSpinc.areHomologousFields_of_turn`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Topology Metric

noncomputable section

namespace Sutured.CountedSpinc

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {Φ : Fin D.size ⊕ Fin D.size → PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞}
  {r : Fin D.size ⊕ Fin D.size → ℝ} {Θ : ℝ → M → M} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {s : ℝ}

/-- The given field at a point depends only on the pairs at that point. -/
theorem patch_congr (h : IsDiagramFlow D v Θ s) {ξ : D.Surface → ℂ} {O : Set (ℝ × D.Surface)}
    {g g' : ℝ × D.Surface → ℝ × ℂ} {q : M}
    (hg : ∀ x ∈ O, flowMap D Θ x = q → g x = g' x) :
    patch D Θ ξ O g q = patch D Θ ξ O g' q := by
  by_cases hqO : q ∈ flowMap D Θ '' O
  · obtain ⟨x, hx, rfl⟩ := hqO
    exact (patch_flowMap h hx).trans ((congrArg (readout D Θ ξ x) (hg x hx rfl)).trans
      (patch_flowMap h hx).symm)
  · rw [patch_of_notMem hqO, patch_of_notMem hqO]

/-- The field of the diagram has no zero outside the interiors of the balls about the saddles. -/
theorem IsSaddleBalls.field_ne_zero (hS : IsSaddleBalls D Φ r) {q : M}
    (hq : q ∉ ⋃ i, interior (saddleBall D Φ r i)) : D.field q ≠ 0 := fun h0 => by
  have hcore : ∀ i, saddle D i ∈ ⋃ j, interior (saddleBall D Φ r j) := fun i =>
    mem_iUnion.2 ⟨i, hS.saddleCore_subset_interior i
      ⟨Φ i (saddle D i), mem_ball_self (by linarith [hS.pos i]), (Φ i).left_inv' (hS.mem_source i)⟩⟩
  rcases (D.isGradientLike.2.2.2.1 q).1 h0 with ⟨k, rfl⟩ | ⟨j, rfl⟩
  exacts [hq (hcore (Sum.inl k)), hq (hcore (Sum.inr j))]

/-- **Rotated fields are homologous.**  If outside the balls about the saddles `u` is given by `g`
and `u'` by `g'`, and there `g'` is `g` rotated by a pair without zero that is trivial outside a
compact set of the coordinates, then `u'` and `u` are homologous. -/
theorem areHomologousFields_of_turn (h : IsDiagramFlow D v Θ s) {W : Set D.Surface}
    {ξ : D.Surface → ℂ}
    (hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W)
    (hξ0 : ∀ p ∈ W, ξ p ≠ 0) (hW : IsOpen W) (hS : IsSaddleBalls D Φ r)
    {α : ℝ × D.Surface → ℂ} {β : ℝ × D.Surface → ℝ} {g g' : ℝ × D.Surface → ℝ × ℂ}
    {R : Set (ℝ × D.Surface)}
    (hR : R = coordDomain D Θ W s ∩ flowMap D Θ ⁻¹' (⋃ i, interior (saddleBall D Φ r i))ᶜ)
    (hα : ContinuousOn α R) (hβ : ContinuousOn β R) (hgc : ContinuousOn g R)
    {C : Set (ℝ × D.Surface)} (hC : IsCompact C) (hCO : C ⊆ coordDomain D Θ W s)
    (hC1 : ∀ y ∈ R, y ∉ C → α y = 1 ∧ β y = 0 ∧ g y = (1, 0))
    (hαβ : ∀ y ∈ R, α y ≠ 0 ∨ β y ≠ 0) (hg0 : ∀ y ∈ R, g y ≠ 0)
    (hturn : ∀ y ∈ R, turn (α y, (β y : ℂ)) (g y) = g' y)
    {u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hu : γ.IsBoundaryCompatible u)
    (hu' : γ.IsBoundaryCompatible u')
    (hug : ∀ q ∉ ⋃ i, interior (saddleBall D Φ r i),
      u q = patch D Θ ξ (coordDomain D Θ W s) g q)
    (hug' : ∀ q ∉ ⋃ i, interior (saddleBall D Φ r i),
      u' q = patch D Θ ξ (coordDomain D Θ W s) g' q) :
    γ.AreHomologousFields u' u := by
  have := D.t2Space_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  set O := coordDomain D Θ W s with hOdef
  have hOo : IsOpen O := (hW.preimage continuous_snd).inter
    ((D.isGradientLike.2.1.continuous.comp h.continuous_flowMap).abs.isOpen_preimage _ isOpen_Iio)
  obtain ⟨L, hL, hCL, hLO⟩ := exists_compact_between hC hOo hCO
  obtain ⟨ρ, hρ1, hρ0, -, -⟩ := exists_continuous_one_zero_of_isCompact hC
    (isOpen_interior (s := L)).isClosed_compl (disjoint_compl_right_iff_subset.2 hCL)
  set P : ℝ → ℝ × D.Surface → ℂ × ℂ := fun σ y =>
    ((1 - σ : ℝ) * α y + σ, (((1 - σ) * β y : ℝ) : ℂ) + ((ρ y * (σ * (1 - σ)) : ℝ) : ℂ) * Complex.I)
    with hP
  have hP0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ R, P σ y ≠ 0 := fun σ _ y hy h0 => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    have h2r : (1 - σ) * β y = 0 := by simpa using congrArg Complex.re h2
    have h2i : ρ y * (σ * (1 - σ)) = 0 := by simpa using congrArg Complex.im h2
    rcases eq_or_ne σ 1 with rfl | hσ1
    · simp at h1
    have hσ : (1 : ℝ) - σ ≠ 0 := sub_ne_zero.2 hσ1.symm
    have hβ0 : β y = 0 := (mul_eq_zero.1 h2r).resolve_left hσ
    have hα0 : α y ≠ 0 := (hαβ y hy).resolve_right (not_not.2 hβ0)
    rcases mul_eq_zero.1 h2i with hρ | hσσ
    · have hyC : y ∉ C := fun hyC => by
        have := hρ1 hyC
        rw [hρ, Pi.one_apply] at this
        exact zero_ne_one this
      rw [(hC1 y hy hyC).1] at h1
      simp at h1
    · rw [(mul_eq_zero.1 hσσ).resolve_right hσ] at h1
      exact hα0 (by simpa using h1)
  refine SuturedManifold.areHomologousFields_of_homotopy_off_balls hu' hu
    (fun i => BalancedDiagram.isInteriorBall_of_flat (Φ i) (hS.pos i) (hS.subset_target i))
    hS.disjoint
    (H := fun σ => patch D Θ ξ O fun y => turn (P σ y) (g y)) ?_ (fun σ hσ q hq => ⟨?_, ?_⟩)
    fun q hq => ⟨?_, ?_⟩
  · refine continuousOn_patch (G := fun σ y => turn (P σ y) (g y)) h hξ hOo (fun y hy => hy.1)
      (fun y hy => hy.2.le) hL hLO ?_ fun σ hσ y hy hyA hyL => ?_
    · have hsnd : ∀ {X : Type} [TopologicalSpace X] {f : ℝ × D.Surface → X}, ContinuousOn f R →
          ContinuousOn (fun p : ℝ × (ℝ × D.Surface) => f p.2)
            (Icc 0 1 ×ˢ (O ∩ flowMap D Θ ⁻¹' (⋃ i, interior (saddleBall D Φ r i))ᶜ)) :=
        fun hf => hf.comp continuous_snd.continuousOn fun p hp => hR ▸ hp.2
      refine continuousOn_turn ?_ (fun p hp => hP0 p.1 hp.1 p.2 (hR ▸ hp.2)) (hsnd hgc)
      refine ContinuousOn.prodMk ?_ ?_
      · exact (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn).mul
          (hsnd hα)).add (Complex.continuous_ofReal.comp continuous_fst).continuousOn
      · refine (Complex.continuous_ofReal.comp_continuousOn
          (((continuous_const.sub continuous_fst).continuousOn).mul (hsnd hβ))).add ?_
        exact Continuous.continuousOn (by fun_prop)
    · have hyC : y ∉ C := fun hc => hyL (interior_subset (hCL hc))
      have hρy : ρ y = 0 := hρ0 fun hi => hyL (interior_subset hi)
      obtain ⟨ha, hb, hg1⟩ := hC1 y (hR ▸ ⟨hy, hyA⟩) hyC
      have hPy : P σ y = (1, 0) := by simp [hP, ha, hb, hρy]
      simp only [hPy, turn_one, hg1]
  · exact patch_ne_zero h hξ0 (fun y hy => hy.1) (fun y hy e => by
      have hyR : y ∈ R := hR ▸ ⟨hy, by rw [mem_preimage, e]; exact hq⟩
      rw [Ne, turn_eq_zero_iff (hP0 σ hσ y hyR)]
      exact hg0 y hyR) fun _ => hS.field_ne_zero hq
  · exact isBoundaryVector_patch h q
  · rw [hug' q hq]
    refine patch_congr h fun y hy e => ?_
    have hyR : y ∈ R := hR ▸ ⟨hy, by rw [mem_preimage, e]; exact hq⟩
    have hPy : P 0 y = (α y, (β y : ℂ)) := by simp [hP]
    rw [hPy, hturn y hyR]
  · rw [hug q hq]
    refine patch_congr h fun y _ _ => ?_
    have hPy : P 1 y = (1, 0) := by simp [hP]
    rw [hPy, turn_one]

end Sutured.CountedSpinc
