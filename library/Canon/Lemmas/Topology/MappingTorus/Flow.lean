/-
The translation flow of a mapping torus.
-/
import Canon.Lemmas.Topology.MappingTorus.Presentation

/-!
# The translation flow of a mapping torus

Let `q : X × ℝ → M` present `M` as the mapping torus of a homeomorphism `φ` of `X`.  The
translations `(x, s) ↦ (x, s + t)` of `X × ℝ` commute with the shifts, so they descend to `M`:
this is the translation flow of the mapping torus, a continuous action of `ℝ`.  Its time one map
is induced by `(x, s) ↦ (φ⁻¹ x, s)`; in particular it fixes the class of `(x, s)` for every fixed
point `x` of `φ`.

## Main definitions

* `MappingTorusB.IsPresentation.flow h t`: the time `t` map of the translation flow.

## Main results

* `MappingTorusB.IsPresentation.continuous_flow`: the flow is continuous in both variables.
* `MappingTorusB.IsPresentation.flow_zero`, `MappingTorusB.IsPresentation.flow_add`: it is an
  action of `ℝ`.
* `MappingTorusB.IsPresentation.flow_one_apply`: the time one map.
-/

open Set Topology

namespace MappingTorusB

namespace IsPresentation

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

/-- The translation flow of a mapping torus: the time `t` map sends the class of `(x, s)` to the
class of `(x, s + t)`. -/
noncomputable def flow (h : IsPresentation φ q) (t : ℝ) : M → M :=
  h.desc fun a => q (a.1, a.2 + t)

/-- The time `t` map of the translation flow sends the class of `(x, s)` to the class of
`(x, s + t)`. -/
theorem flow_apply (h : IsPresentation φ q) (t : ℝ) (a : X × ℝ) :
    h.flow t (q a) = q (a.1, a.2 + t) := by
  refine h.desc_apply (fun n a => ?_) a
  have h1 := h.apply_shift n (a.1, a.2 + t)
  rw [shift_apply] at h1
  rw [shift_apply_fst, shift_apply_snd, add_right_comm]
  exact h1

/-- The translation flow is continuous in the time and the point together. -/
theorem continuous_flow (h : IsPresentation φ q) :
    Continuous fun p : ℝ × M => h.flow p.1 p.2 := by
  have hQ : IsQuotientMap (Prod.map (id : ℝ → ℝ) q) :=
    (IsOpenMap.id.prodMap h.isOpenMap).isQuotientMap (continuous_id.prodMap h.continuous)
      (Function.surjective_id.prodMap h.surjective)
  rw [hQ.continuous_iff]
  have he : (fun p : ℝ × M => h.flow p.1 p.2) ∘ Prod.map (id : ℝ → ℝ) q =
      fun p : ℝ × (X × ℝ) => q (p.2.1, p.2.2 + p.1) :=
    funext fun p => h.flow_apply p.1 p.2
  rw [he]
  exact h.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).add continuous_fst))

/-- The time zero map of the translation flow is the identity. -/
theorem flow_zero (h : IsPresentation φ q) (y : M) : h.flow 0 y = y := by
  obtain ⟨a, rfl⟩ := h.surjective y
  rw [flow_apply, add_zero]

/-- The translation flow is an action of the real line. -/
theorem flow_add (h : IsPresentation φ q) (s t : ℝ) (y : M) :
    h.flow (s + t) y = h.flow s (h.flow t y) := by
  obtain ⟨a, rfl⟩ := h.surjective y
  rw [flow_apply, flow_apply, flow_apply, add_comm s t, add_assoc]

/-- The time one map of the translation flow sends the class of `(φ x, s)` to the class of
`(x, s)`. -/
theorem flow_one_apply (h : IsPresentation φ q) (x : X) (s : ℝ) :
    h.flow 1 (q (φ x, s)) = q (x, s) := by
  rw [flow_apply]
  exact h.apply_apply_add_one x s

end IsPresentation

end MappingTorusB
