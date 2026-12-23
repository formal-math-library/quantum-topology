/-
Spanning by grown A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.Closure
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Spanning by grown webs

An evaluation of webs that depends only on the isotopy class, replaces loops by scalars and
bigons and squares by webs with fewer vertices takes its values in the span of the values of the
grown webs.

## Main results

* `Skein.A2Layers.mem_span_grown`: the span of grown webs.
-/

noncomputable section

namespace Skein.A2Layers

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Erasing loops changes a value by a scalar. -/
theorem Erase.mem_span {ev : List Layer → M} {w : List Bool}
    (iso : ∀ l l', exec [] l = some w → Iso [] l l' → ev l = ev l')
    (loop : ∀ (p q : List Layer) (u v : List Bool) (x : Bool), exec [] p = some (u ++ v) →
      exec (u ++ v) q = some w →
      ev (p ++ shift u.length (loopWeb x) ++ q) ∈ Submodule.span R {ev (p ++ q)})
    {l l' : List Layer} (h : Erase [] l l') (hl : exec [] l = some w) :
    ev l ∈ Submodule.span R {ev l'} := by
  induction h with
  | iso h => exact Submodule.mem_span_singleton.2 ⟨1, by rw [one_smul, iso _ _ hl h]⟩
  | @trans a b c h₁ _ ih₁ ih₂ =>
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (ih₁ hl)
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (ih₂ (h₁.exec_eq.symm.trans hl))
    exact Submodule.mem_span_singleton.2 ⟨r * s, by rw [mul_smul, hs, hr]⟩
  | @erase u v p x q hp =>
    refine loop p q u v x hp ?_
    have h := (Erase.erase p x q hp).exec_eq.symm.trans hl
    rwa [exec_append, hp, Option.bind_some] at h

/-- The values of all webs lie in the span of the values of grown webs with at most as many
vertices. -/
theorem mem_span_grown (ev : List Layer → M) {w : List Bool}
    (iso : ∀ l l', exec [] l = some w → Iso [] l l' → ev l = ev l')
    (loop : ∀ (p q : List Layer) (u v : List Bool) (x : Bool), exec [] p = some (u ++ v) →
      exec (u ++ v) q = some w →
      ev (p ++ shift u.length (loopWeb x) ++ q) ∈ Submodule.span R {ev (p ++ q)})
    (bad : ∀ (p q : List Layer) (u v d : List Bool) (B : List Layer), Bad d B →
      exec [] p = some (u ++ d ++ v) → exec (u ++ d ++ v) q = some w →
      ev (p ++ shift u.length B ++ q) ∈ Submodule.span R (ev ''
        {l | exec [] l = some w ∧ vertices l < vertices (p ++ shift u.length B ++ q)}))
    (l : List Layer) (hl : exec [] l = some w) :
    ev l ∈ Submodule.span R (ev ''
      {g | (∃ π, Grow π g) ∧ exec [] g = some w ∧ vertices g ≤ vertices l}) := by
  induction hV : vertices l using Nat.strong_induction_on generalizing l with
  | _ V ih =>
    obtain ⟨l', hi, hc⟩ := good_of_exec hl
    have hl' : exec [] l' = some w := hi.exec_eq.symm.trans hl
    have hV' : vertices l' = V := hi.vertices_eq.symm.trans hV
    refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_) (hi.mem_span iso loop hl)
    rw [SetLike.mem_coe]
    rcases hc with ⟨u, v, d, B, p, q, hB, hp, h⟩ | ⟨π, hπ⟩
    · have hl'' : exec [] (p ++ shift u.length B ++ q) = some w := h.exec_eq.symm.trans hl'
      have hV'' : vertices (p ++ shift u.length B ++ q) = V := h.vertices_eq.symm.trans hV'
      have hq : exec (u ++ d ++ v) q = some w := by
        rw [exec_append, exec_append, hp, Option.bind_some, exec_shift hB.exec_eq u v,
          Option.bind_some] at hl''
        exact hl''
      rw [iso _ _ hl' h]
      refine Submodule.span_le.2 ?_ (bad p q u v d B hB hp hq)
      rintro _ ⟨l₁, ⟨h₁, h₂⟩, rfl⟩
      rw [hV''] at h₂
      refine Submodule.span_mono ?_ (ih _ h₂ l₁ h₁ rfl)
      exact Set.image_mono fun g ⟨a, b, c⟩ => ⟨a, b, c.trans h₂.le⟩
    · exact Submodule.subset_span ⟨l', ⟨⟨π, hπ⟩, hl', hV'.le⟩, rfl⟩

end Skein.A2Layers
