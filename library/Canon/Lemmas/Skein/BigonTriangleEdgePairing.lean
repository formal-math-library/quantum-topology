/-
The two arcs of the ideal triangle which leave its left edge do not commute in the skein module
of tangles.
-/
import Canon.Lemmas.Skein.EdgePairing
import Canon.Lemmas.Skein.BigonTriangleExchange

/-!
# Two arcs of the ideal triangle which do not commute

The ideal triangle `Skein.BigonTriangle.surface` is the strip `[0, 1] × ℝ` without the point
`(1, 1/2)` of its right edge; its boundary has three components, the left edge and the two parts
of the right edge.  The arcs `Skein.BigonTriangle.arcTangle 0` and `Skein.BigonTriangle.arcTangle 1`
both leave the left edge; the first ends on the lower and the second on the upper right edge.

## Main statement

* `Skein.BigonTriangle.mk_stack_arcTangle_ne`: over a nontrivial ring where `3 = 0`, at `A = -1`,
  the two stacks of the two arcs have different classes in the skein module of tangles, whatever
  the labels of the ends.  The pairing form `Skein.TangleSkein.edgePairingFunctional` of the three
  boundary edges tells them apart.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.BigonTriangle

/-- **The two stacks of the two arcs of the ideal triangle have different classes** in the skein
module of tangles with ends over the boundary, over a nontrivial ring where `3 = 0`, at `A = -1`:
the arc joined to the lower right edge has the higher end over the left edge in the first stack
and the lower one in the second. -/
theorem mk_stack_arcTangle_ne {L : Type*} (τ₀ τ₁ : Bool → L) {R : Type*} [CommRing R]
    [Nontrivial R] {A : Rˣ} (hA : (A : R) = -1) (h3 : (3 : R) = 0) :
    TangleSkein.mk orientation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L R A
        ((arcTangle 0 τ₀).stack (arcTangle 1 τ₁)) ≠
      TangleSkein.mk orientation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L R A
        ((arcTangle 1 τ₁).stack (arcTangle 0 τ₀)) := by
  set B := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface with hB
  have hpar : ∀ k : Fin 2, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) B
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => ribbonBand (fun t => t)
        (fun _ => (![0, 1] : Fin 2 → ℝ) k) (fun _ => 0)) := fun k =>
    (isRibbonFamily_arc k).isTangleParam _
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfst : ∀ (k : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (((ribbonBand (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) k)
        (fun _ => 0) (t, 0)).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = t := fun k t ht =>
    (isRibbonFamily_arc k).curve_fst 0 ht
  have hsnd : ∀ (k : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((ribbonBand (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) k)
        (fun _ => 0) (t, 0)).1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) k :=
    fun k t ht => (isRibbonFamily_arc k).curve_snd 0 ht
  have hmemB : ∀ (k : Fin 2) (t : ℝ), t ∈ ({0, 1} : Set ℝ) →
      (ribbonBand (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) k)
        (fun _ => 0) (t, 0)).1 ∈ B := fun k t ht =>
    ((hpar k).2.1 0 t ht 0 ⟨by norm_num, by norm_num⟩).1
  -- the three boundary edges
  have hcomp : ∀ x₀ : surface, ∀ x ∈ connectedComponentIn B x₀,
      connectedComponentIn B x = connectedComponentIn B x₀ := fun x₀ x hx =>
    (connectedComponentIn_eq hx).symm
  have hdisj : ∀ x y : surface, x ∈ B → y ∈ B →
      ¬(((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ∧
        (((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
          (1 / 2 < (x : Icc (0 : ℝ) 1 × ℝ).2 ↔ 1 / 2 < (y : Icc (0 : ℝ) 1 × ℝ).2))) →
      Disjoint (connectedComponentIn B x) (connectedComponentIn B y) := by
    intro x y hx hy hne
    refine Set.disjoint_left.2 fun z hz hz' => hne ?_
    exact ends_of_connectedComponentIn_eq hx hy ((hcomp x z hz).symm.trans (hcomp y z hz'))
  refine TangleSkein.mk_stack_ne_mk_stack_of_arcs orientation
    (C₁ := connectedComponentIn B (ribbonBand (fun t => t)
      (fun _ => (![0, 1] : Fin 2 → ℝ) 0) (fun _ => 0) (1, 0)).1)
    (C₂ := connectedComponentIn B (ribbonBand (fun t => t)
      (fun _ => (![0, 1] : Fin 2 → ℝ) 1) (fun _ => 0) (1, 0)).1)
    (C₃ := connectedComponentIn B (ribbonBand (fun t => t)
      (fun _ => (![0, 1] : Fin 2 → ℝ) 0) (fun _ => 0) (0, 0)).1)
    (hpar 0) rfl (hpar 1) rfl (mem_connectedComponentIn (hmemB 0 0 (Or.inl rfl)))
    (mem_connectedComponentIn (hmemB 0 1 (Or.inr rfl))) ?_
    (mem_connectedComponentIn (hmemB 1 1 (Or.inr rfl))) (hcomp _) (hcomp _) (hcomp _)
    (hdisj _ _ (hmemB 0 1 (Or.inr rfl)) (hmemB 1 1 (Or.inr rfl)) ?_)
    (hdisj _ _ (hmemB 0 1 (Or.inr rfl)) (hmemB 0 0 (Or.inl rfl)) ?_)
    (hdisj _ _ (hmemB 1 1 (Or.inr rfl)) (hmemB 0 0 (Or.inl rfl)) ?_) hA h3
  · rw [← (connectedComponentIn_eq_iff (hmemB 1 0 (Or.inl rfl)) (hmemB 0 0 (Or.inl rfl))).2
      ⟨by rw [hfst 1 0 h0, hfst 0 0 h0], fun h' => by
        rw [hfst 1 0 h0] at h'
        exact absurd h' zero_ne_one⟩]
    exact mem_connectedComponentIn (hmemB 1 0 (Or.inl rfl))
  · rintro ⟨-, h'⟩
    have := h' (hfst 0 1 h1)
    rw [hsnd 0 1 h1, hsnd 1 1 h1] at this
    norm_num at this
  · rintro ⟨h', -⟩
    rw [hfst 0 1 h1, hfst 0 0 h0] at h'
    exact one_ne_zero h'
  · rintro ⟨h', -⟩
    rw [hfst 1 1 h1, hfst 0 0 h0] at h'
    exact one_ne_zero h'

end Skein.BigonTriangle
