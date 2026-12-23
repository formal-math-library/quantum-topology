/-
Positive parametrizations of regular level surfaces in a horizontal plane.
-/
import Canon.Lemmas.Knot.Cobordism.SaddleSurface

/-!
# Positive parametrizations of regular level surfaces

Let a set `S` of `ℝ³ × ℝ` be, in an open set `U`, the surface `x₂ = 0`, `H (x₀, x₁, t) = 0` of a
smooth function `H` with gradient `g`.  Near a point where `g ≠ 0` it is the graph of one coordinate
over the two others, and a pair of forms that is positive on the tangent pairs `(u, w)` with
`u × w` a positive multiple of `g` makes that graph a positive parametrization.

## Main results

* `TopologicalFour.BallSurfaces.exists_isPositiveChart_levelSurface`.
-/

open scoped ContDiff Topology
open Knot (saddlePlaneIncl saddlePlaneCoord IsPositiveChart wedge)

noncomputable section

namespace TopologicalFour.BallSurfaces

/-- A triple of partial derivatives is the gradient in the sense of the cross product: `u × w` is
the multiple `s` of the gradient of `H` at `Q`. -/
def IsOrientedBy (H : ℝ × ℝ × ℝ → ℝ) (Q : ℝ × ℝ × ℝ) (u w : ℝ × ℝ × ℝ) (s : ℝ) : Prop :=
  u.2.1 * w.2.2 - u.2.2 * w.2.1 = s * fderiv ℝ H Q (1, 0, 0) ∧
    u.2.2 * w.1 - u.1 * w.2.2 = s * fderiv ℝ H Q (0, 1, 0) ∧
    u.1 * w.2.1 - u.2.1 * w.1 = s * fderiv ℝ H Q (0, 0, 1)

theorem IsOrientedBy.swap {H : ℝ × ℝ × ℝ → ℝ} {Q u w : ℝ × ℝ × ℝ} {s : ℝ}
    (h : IsOrientedBy H Q u w s) : IsOrientedBy H Q w u (-s) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A linear form of three variables is determined by its values on the axes. -/
theorem map_eq_add_add (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ × ℝ) :
    D v = v.1 * D (1, 0, 0) + v.2.1 * D (0, 1, 0) + v.2.2 * D (0, 0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

variable {H : ℝ × ℝ × ℝ → ℝ} {S U : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}

/-- The graph of the coordinate that `σ` puts first, over the two others. -/
theorem exists_isPositiveChart_of_arrangement (hH : ContDiff ℝ ∞ H) (hU : IsOpen U)
    (hS : ∀ x ∈ U, x ∈ S ↔ x.1 2 = 0 ∧ H (saddlePlaneCoord x) = 0)
    (σ τ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (hτσ : ∀ P, τ (σ P) = P) (hστ : ∀ P, σ (τ P) = P)
    (hσ : ∀ Q b d, fderiv ℝ H Q (σ (b, 1, 0)) = 0 → fderiv ℝ H Q (σ (d, 0, 1)) = 0 →
      fderiv ℝ H Q (σ (1, 0, 0)) ≠ 0 →
      IsOrientedBy H Q (σ (b, 1, 0)) (σ (d, 0, 1)) (fderiv ℝ H Q (σ (1, 0, 0)))⁻¹)
    (hpos : ∀ Q, saddlePlaneIncl Q ∈ U → H Q = 0 → ∀ u w s, 0 < s → IsOrientedBy H Q u w s →
      0 < wedge (c (saddlePlaneIncl Q)) (saddlePlaneIncl u) (saddlePlaneIncl w))
    {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ S) (hxU : x ∈ U)
    (hd : fderiv ℝ H (saddlePlaneCoord x) (σ (1, 0, 0)) ≠ 0) :
    ∃ V φ, IsPositiveChart S c V φ ∧ x ∈ φ '' V := by
  obtain ⟨hx2, hxH⟩ := (hS x hxU).1 hx
  set G : ℝ × ℝ × ℝ → ℝ := fun P => H (σ P) with hGdef
  have hG : ContDiff ℝ ∞ G := hH.comp σ.contDiff
  have hfd : ∀ P v, fderiv ℝ G P v = fderiv ℝ H (σ P) (σ v) := by
    intro P v
    have h2 : HasFDerivAt G ((fderiv ℝ H (σ P)).comp σ) P :=
      HasFDerivAt.comp (f := fun P => σ P) P
        (hH.differentiable (by simp)).differentiableAt.hasFDerivAt σ.hasFDerivAt
    rw [h2.fderiv]
    rfl
  set P₀ : ℝ × ℝ × ℝ := τ (saddlePlaneCoord x) with hP₀def
  have hσP₀ : σ P₀ = saddlePlaneCoord x := hστ _
  set a : ℝ := fderiv ℝ H (saddlePlaneCoord x) (σ (1, 0, 0)) with hadef
  have hcont : Continuous fun P => fderiv ℝ H (σ P) (σ (1, 0, 0)) :=
    ((hH.continuous_fderiv (by simp)).comp σ.continuous).clm_apply continuous_const
  -- the coordinates of the points of `U` at which the derivative keeps its sign
  have hWo : IsOpen {P | saddlePlaneIncl (σ P) ∈ U ∧
      0 < a * fderiv ℝ H (σ P) (σ (1, 0, 0))} :=
    (hU.preimage (saddlePlaneIncl.continuous.comp σ.continuous)).inter
      (isOpen_lt continuous_const (continuous_const.mul hcont))
  have hP₀W : P₀ ∈ {P | saddlePlaneIncl (σ P) ∈ U ∧
      0 < a * fderiv ℝ H (σ P) (σ (1, 0, 0))} := by
    refine ⟨?_, ?_⟩
    · rw [hσP₀, Knot.saddlePlaneIncl_saddlePlaneCoord hx2]
      exact hxU
    · rw [hσP₀]
      exact mul_self_pos.2 hd
  obtain ⟨W, V, ψ, hW, hWsub, hV, hP₀V, hψ₀, hψ, hg, hz⟩ :=
    Knot.exists_graph_of_fderiv_ne_zero hG (show H (σ P₀) = 0 by rw [hσP₀]; exact hxH)
      (show fderiv ℝ G P₀ (1, 0, 0) ≠ 0 by rw [hfd, hσP₀]; exact hd) hWo hP₀W
  let S₀ : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {y | y.1 2 = 0 ∧ H (saddlePlaneCoord y) = 0}
  obtain ⟨hc1, hc2, hc3, hc4⟩ := Knot.graph_chart (saddlePlaneIncl.comp σ)
    (τ.comp saddlePlaneCoord)
    (fun P => by
      show τ (saddlePlaneCoord (saddlePlaneIncl (σ P))) = P
      rw [Knot.saddlePlaneCoord_saddlePlaneIncl, hτσ])
    (S := S₀) (H := G)
    (fun y => by
      show _ ↔ saddlePlaneIncl (σ (τ (saddlePlaneCoord y))) = y ∧
        H (σ (τ (saddlePlaneCoord y))) = 0
      rw [hστ, Knot.saddlePlaneIncl_saddlePlaneCoord_iff]
      rfl)
    hW hV hψ hg hz
  set φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun bc => (saddlePlaneIncl.comp σ) (ψ bc, bc)
    with hφdef
  have hmem : ∀ bc ∈ V, φ bc ∈ U := fun bc hbc => (hWsub (hg bc hbc).1).1
  have himg : ∀ V' ⊆ V, IsOpen V' →
      ∃ U' : Set (EuclideanSpace ℝ (Fin 3) × ℝ), IsOpen U' ∧ φ '' V' = S ∩ U' := by
    intro V' hV' hV'o
    obtain ⟨U', hU', hU'eq⟩ := hc3 V' hV' hV'o
    refine ⟨U' ∩ U, hU'.inter hU, ?_⟩
    ext y
    constructor
    · intro hy
      have hyU : y ∈ U := by
        obtain ⟨bc, hbc, rfl⟩ := hy
        exact hmem bc (hV' hbc)
      rw [hU'eq] at hy
      exact ⟨(hS y hyU).2 hy.1, hy.2, hyU⟩
    · rintro ⟨hyS, hyU', hyU⟩
      rw [hU'eq]
      exact ⟨(hS y hyU).1 hyS, hyU'⟩
  have htan : ∀ bc ∈ V, ∃ s : ℝ, 0 < a * s ∧
      IsOrientedBy H (σ (ψ bc, bc)) (σ (fderiv ℝ ψ bc (1, 0), 1, 0))
        (σ (fderiv ℝ ψ bc (0, 1), 0, 1)) s := by
    intro bc hbc
    have t1 := Knot.fderiv_graph_eq_zero hG hV hψ (fun bc hbc => (hg bc hbc).2) hbc (1, 0)
    have t2 := Knot.fderiv_graph_eq_zero hG hV hψ (fun bc hbc => (hg bc hbc).2) hbc (0, 1)
    rw [hfd] at t1 t2
    have hs : 0 < a * fderiv ℝ H (σ (ψ bc, bc)) (σ (1, 0, 0)) := (hWsub (hg bc hbc).1).2
    have hne := right_ne_zero_of_mul hs.ne'
    refine ⟨_, ?_, hσ _ _ _ t1 t2 hne⟩
    have : a * (fderiv ℝ H (σ (ψ bc, bc)) (σ (1, 0, 0)))⁻¹ =
        a * fderiv ℝ H (σ (ψ bc, bc)) (σ (1, 0, 0)) /
          fderiv ℝ H (σ (ψ bc, bc)) (σ (1, 0, 0)) ^ 2 := by
      field_simp
    rw [this]
    exact div_pos hs (by positivity)
  have hwedge : ∀ bc ∈ V, ∀ (u w : ℝ × ℝ × ℝ) (s : ℝ), 0 < s →
      IsOrientedBy H (σ (ψ bc, bc)) u w s →
      0 < wedge (c (φ bc)) (saddlePlaneIncl u) (saddlePlaneIncl w) := fun bc hbc =>
    hpos (σ (ψ bc, bc)) (hmem bc hbc) (hg bc hbc).2
  have hxφ : φ P₀.2 = x := by
    show saddlePlaneIncl (σ (ψ P₀.2, P₀.2)) = x
    rw [hψ₀]
    show saddlePlaneIncl (σ P₀) = x
    rw [hσP₀, Knot.saddlePlaneIncl_saddlePlaneCoord hx2]
  rcases lt_or_gt_of_ne hd with hneg | hpos'
  · refine ⟨_, _, Knot.isPositiveChart_comp_swap hV hc1 hc2 himg fun bc hbc => ?_,
      P₀.2.swap, hP₀V, hxφ⟩
    obtain ⟨s, hs, hor⟩ := htan bc hbc
    rw [hc4 bc hbc, hc4 bc hbc]
    exact hwedge bc hbc _ _ (-s) (by nlinarith) hor.swap
  · refine ⟨V, φ, ⟨hV, hc1, hc2, himg, fun bc hbc => ?_⟩, P₀.2, hP₀V, hxφ⟩
    obtain ⟨s, hs, hor⟩ := htan bc hbc
    rw [hc4 bc hbc, hc4 bc hbc]
    exact hwedge bc hbc _ _ s (by nlinarith) hor

/-- **Positive parametrizations of a regular level surface.** -/
theorem exists_isPositiveChart_levelSurface (hH : ContDiff ℝ ∞ H) (hU : IsOpen U)
    (hS : ∀ x ∈ U, x ∈ S ↔ x.1 2 = 0 ∧ H (saddlePlaneCoord x) = 0)
    (hpos : ∀ Q, saddlePlaneIncl Q ∈ U → H Q = 0 → ∀ u w s, 0 < s → IsOrientedBy H Q u w s →
      0 < wedge (c (saddlePlaneIncl Q)) (saddlePlaneIncl u) (saddlePlaneIncl w))
    {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ S) (hxU : x ∈ U)
    (hd : fderiv ℝ H (saddlePlaneCoord x) ≠ 0) :
    ∃ V φ, IsPositiveChart S c V φ ∧ x ∈ φ '' V := by
  have hcases : fderiv ℝ H (saddlePlaneCoord x) (1, 0, 0) ≠ 0 ∨
      fderiv ℝ H (saddlePlaneCoord x) (0, 1, 0) ≠ 0 ∨
      fderiv ℝ H (saddlePlaneCoord x) (0, 0, 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hd (ContinuousLinearMap.ext fun v => by
      rw [map_eq_add_add, hcon.1, hcon.2.1, hcon.2.2]
      simp)
  rcases hcases with h | h | h
  · refine exists_isPositiveChart_of_arrangement hH hU hS (ContinuousLinearMap.id ℝ _)
      (ContinuousLinearMap.id ℝ _) (fun _ => rfl) (fun _ => rfl) ?_ hpos hx hxU h
    intro Q b d t1 t2 hne
    simp only [ContinuousLinearMap.id_apply] at t1 t2 hne ⊢
    rw [map_eq_add_add] at t1 t2
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith
  · refine exists_isPositiveChart_of_arrangement hH hU hS Knot.permCAB Knot.permBCA
      (fun _ => rfl) (fun _ => rfl) ?_ hpos hx hxU h
    intro Q b d t1 t2 hne
    simp only [Knot.permCAB, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply]
      at t1 t2 hne ⊢
    rw [map_eq_add_add] at t1 t2
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith
  · refine exists_isPositiveChart_of_arrangement hH hU hS Knot.permBCA Knot.permCAB
      (fun _ => rfl) (fun _ => rfl) ?_ hpos hx hxU h
    intro Q b d t1 t2 hne
    simp only [Knot.permBCA, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply]
      at t1 t2 hne ⊢
    rw [map_eq_add_add] at t1 t2
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith

end TopologicalFour.BallSurfaces

end
