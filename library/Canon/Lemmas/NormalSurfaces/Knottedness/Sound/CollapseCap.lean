/-
Caps with plates in place of caps in them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseCapCount

/-!
# Caps over plates

A complex with caps in it is a cap exactly when it is one with plates in their place, its chain
lying outside them.

## Main results

* `PatternedComplex.CollapseSetting.isCap_old_iff`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D)
  {out : List (Fin C.size)} {lakes : Fin 3}

/-- **Plates may stand for caps inside a cap.** -/
theorem isCap_old_iff (hcap : ∀ k, (S.part k).IsCap (S.out k) (S.lakes k))
    (hout : ∀ o ∈ out, o ∈ D.kept) (hreg : C.HasRegularVertices)
    (hreg' : (C.plated D).HasRegularVertices) :
    (C.plated D).IsCap (out.map S.old) lakes ↔ C.IsCap out lakes := by
  constructor
  · intro h
    have hch := (S.isOuterChain_old_iff hout).1 h.chain
    have hml := S.forall_kind_mate_iff.1 h.mate_lake
    have hfaces := (S.faces_old_iff hcap hout hch.kind hml).1 h.faces
    have hpot := S.hasFacePotentials_of_old hout hch hml h.hasFacePotentials
    exact ⟨hch, hml, (S.ends_old_iff hcap hout hch.kind hml).1 h.ends, hfaces,
      (S.apart_old_iff hcap hout hch.kind hml).1 h.apart,
      (S.slitEuler_old hcap hout hch hml hfaces hpot).symm.trans h.euler,
      (S.degree_old_iff hreg hreg').1 h.degree,
      (S.ncard_branches_old hreg hreg').symm.trans h.branches⟩
  · intro h
    have hch := h.chain
    have hml := h.mate_lake
    exact ⟨(S.isOuterChain_old_iff hout).2 hch, S.forall_kind_mate_iff.2 hml,
      (S.ends_old_iff hcap hout hch.kind hml).2 h.ends,
      (S.faces_old_iff hcap hout hch.kind hml).2 h.faces,
      (S.apart_old_iff hcap hout hch.kind hml).2 h.apart,
      (S.slitEuler_old hcap hout hch hml h.faces h.hasFacePotentials).trans h.euler,
      (S.degree_old_iff hreg hreg').2 h.degree,
      (S.ncard_branches_old hreg hreg').trans h.branches⟩

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
