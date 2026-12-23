/-
Parts of surfaces given by flags in the proofs on towers of coverings.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ComponentDefect
import Canon.Lemmas.Links3.Proofs.Surface.FlagSurface
import Canon.Published3.Surface.FlagSurfacePart

/-!
# Parts of surfaces given by flags

The proofs about towers of coverings cut a surface given by flags into parts: the flags with a
property that the three involutions keep, or the flags over some of the components.  These parts are
the official ones, and the defect of some components is minus the Euler characteristic of the part
that they form.

## Main results

* `Published3.Links.FlagSurface.surface_restrict`: the parts.
* `Published3.Links.FlagSurface.defectOn_eq`: the defect of some components.
-/

namespace Published3.Links.FlagSurface

open LowDimensionalTopology.Tower

variable {Φ : Type} {B : Bundle.FlagSurface Φ} {p : Φ → Prop}

/-- The flags over some components have a property that the involutions keep. -/
theorem isInvariant_componentOf (K : Set B.Component) :
    B.IsInvariant fun φ => B.componentOf φ ∈ K := fun φ => by
  have h : ∀ ψ, (ψ = B.sv φ ∨ ψ = B.se φ ∨ ψ = B.sf φ) →
      (B.componentOf ψ ∈ K ↔ B.componentOf φ ∈ K) := fun ψ e => by
    rw [show B.componentOf φ = B.componentOf ψ from Quotient.sound (.rel φ ψ e)]
  exact ⟨h _ (.inl rfl), h _ (.inr (.inl rfl)), h _ (.inr (.inr rfl))⟩

/-- The official switches keep the flags with a property that the involutions keep. -/
theorem switch_mem_iff (h : B.IsInvariant p) (k : Fin 3) (φ : Φ) :
    (surface B).switch k φ ∈ {φ | p φ} ↔ φ ∈ {φ | p φ} := by
  fin_cases k
  exacts [(h φ).1, (h φ).2.1, (h φ).2.2]

/-- **Parts of a surface.**  The surface of the flags with a property that the involutions keep is
the official part of the surface with these flags. -/
theorem surface_restrict (h : B.IsInvariant p) :
    surface (B.restrict h) = (surface B).restrict {φ | p φ} (switch_mem_iff h) := by
  have hext {S T : Published3.FlagSurface {φ // p φ}} (e : S.switch = T.switch) : S = T := by
    cases S; cases T; congr
  refine hext (funext fun k => Equiv.ext fun φ => ?_)
  fin_cases k <;> rfl

/-- **The defect of some components** is minus the Euler characteristic of the official part of the
surface that they form. -/
theorem defectOn_eq [Finite Φ] (K : Set B.Component) :
    B.defectOn K = -((surface B).restrict {φ | B.componentOf φ ∈ K}
      (switch_mem_iff (isInvariant_componentOf K))).eulerChar := by
  have h : B.componentOf '' {φ | B.componentOf φ ∈ K} = K :=
    Set.image_preimage_eq K Quotient.mk_surjective
  rw [← surface_restrict (isInvariant_componentOf K), ← eulerDefect_eq,
    Bundle.FlagSurface.eulerDefect_restrict, h]

end Published3.Links.FlagSurface
