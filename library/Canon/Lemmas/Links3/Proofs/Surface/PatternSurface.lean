import Canon.Lemmas.Links3.Proofs.NormalSurfaces.PatternSurface
import Canon.Lemmas.Links3.Surface.FlagSurfaceBoundary
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut

/-!
# Patterns whose surface is a disc

The surface of a pattern on a patterned cell complex is a disc in the sense of the proofs exactly
when the official surface with its flags is an official disc.

## Main statement

* `Published3.Links.PatternSurface.isDisc_iff`: the two notions of a disc agree.
-/

namespace Published3.Links.PatternSurface

open NormalSurfaces.Knottedness PatternedComplex

variable {C : PatternedComplex} (P : C.Pattern)

/-- The points on the boundary are those on the lakes. -/
theorem mem_boundary_iff (p : Point P.count) : p ∈ (surface P).boundary ↔ C.kind p.1 = .lake := by
  show P.gluePoint p = p ↔ _
  refine ⟨fun h => ?_, fun h => P.gluePoint_eq_self (by simp [h])⟩
  have hglued : C.kind p.1 ≠ .glued := fun hk =>
    (C.glue_ne_iff p.1).2 hk ((P.fst_gluePoint p).symm.trans (congrArg Sigma.fst h))
  have hcap : C.kind p.1 ≠ .cap := fun hk =>
    Nat.not_lt_zero _ (p.2.2.trans_eq (P.count_eq_zero_of_cap p.1 hk))
  cases h' : C.kind p.1 <;> simp_all

/-- **Discs.** The surface of a pattern is a disc in the sense of the proofs exactly when it is an
official disc. -/
theorem isDisc_iff : P.IsDisc ↔ (surface P).IsDisc := by
  have hconn : ∀ x, (surface P).component x = Set.univ ↔ P.IsConnected := fun x => by
    have hstep : (fun a b => ∃ j, b = (surface P).switch j a) =
        fun a b => b = P.arc a ∨ b = P.flipPoint a ∨ b = P.gluePoint a := by
      ext a b
      exact Fin.exists_fin_succ.trans (or_congr Iff.rfl (Fin.exists_fin_two))
    rw [Set.eq_univ_iff_forall]
    simp only [FlagSurface.mem_component_iff, hstep]
    exact ⟨fun h p q => .trans _ _ _ (.symm _ _ (h p)) (h q), fun h => h x⟩
  rw [Pattern.IsDisc, FlagSurface.IsDisc, eulerChar_surface]
  constructor
  · rintro ⟨hc, he, p, hp⟩
    exact ⟨⟨p, (mem_boundary_iff P p).2 hp, (hconn p).2 hc⟩, he⟩
  · rintro ⟨⟨p, hp, hc⟩, he⟩
    exact ⟨(hconn p).1 hc, he, p, (mem_boundary_iff P p).1 hp⟩

end Published3.Links.PatternSurface
