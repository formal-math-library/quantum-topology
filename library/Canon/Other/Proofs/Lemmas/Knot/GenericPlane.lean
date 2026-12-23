import Canon.Other.Proofs.Lemmas.Knot.PlaneProjection
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner

/-!
# The plane diagram of a link in general position

The vertical projection of a link in general position, with the higher branch over at each double
point, is a plane diagram of which the link is a lift.
-/

noncomputable section

namespace Canon.Link

open scoped ContDiff

variable {L : Link}

/-- The plane diagram of a link in general position: its shadow, with the higher branch over. -/
def IsGeneric.planeDiagram (hL : L.IsGeneric) : PlaneDiagram where
  numComponents := L.numComponents
  curve := L.shadow
  IsOver i t := ∃ q : Fin L.numComponents × ℝ, L.shadow i t = L.shadow q.1 q.2 ∧
    ¬ SameParam (i, t) q ∧ L.curve q.1 q.2 2 < L.curve i t 2
  smooth i := (contDiff_euclidean.1 (L.smooth i) 0).prodMk (contDiff_euclidean.1 (L.smooth i) 1)
  periodic i t := by simp [shadow, L.periodic i t]
  deriv_ne_zero := hL.immersed
  no_triple p q r h₁ h₂ := hL.sameParam_or h₁ h₂
  transverse p q h hpq := hL.planeCross_ne_zero hpq h
  over_iff p q h hpq := by
    refine ⟨fun ⟨r, hr, hpr, hlt⟩ ⟨r', hr', hqr', hlt'⟩ => ?_, fun hq => ?_⟩
    · have hqr : SameParam q r :=
        ((hL.sameParam_or h hr).resolve_left hpq).resolve_left hpr
      have hpr' : SameParam p r' :=
        ((hL.sameParam_or h.symm hr').resolve_left fun e => hpq e.symm).resolve_left hqr'
      rw [L.curve_eq_of_sameParam hqr] at hlt
      rw [L.curve_eq_of_sameParam hpr'] at hlt'
      exact lt_asymm hlt hlt'
    · exact ⟨q, h, hpq, ((height_ne h hpq).lt_or_gt).resolve_left fun hlt =>
        hq ⟨p, h.symm, fun e => hpq e.symm, hlt⟩⟩
  over_double p := fun ⟨q, h, hpq, _⟩ => ⟨q, h, hpq⟩

/-- In the plane diagram of a link the higher branch passes over. -/
lemma IsGeneric.planeDiagram_isOver_iff (hL : L.IsGeneric) {p q : Fin L.numComponents × ℝ}
    (h : L.shadow p.1 p.2 = L.shadow q.1 q.2) (hne : ¬ SameParam p q) :
    hL.planeDiagram.IsOver p.1 p.2 ↔ L.curve q.1 q.2 2 < L.curve p.1 p.2 2 := by
  refine ⟨fun ⟨r, hr, hpr, hlt⟩ => ?_, fun hlt => ⟨q, h, hne, hlt⟩⟩
  rwa [L.curve_eq_of_sameParam (((hL.sameParam_or h hr).resolve_left hne).resolve_left hpr)] at hlt

/-- The link is a lift of its plane diagram. -/
theorem IsGeneric.isProjectionOf_planeDiagram (hL : L.IsGeneric) :
    hL.planeDiagram.IsProjectionOf L :=
  ⟨Equiv.refl _, fun _ => .id, fun _ _ => rfl, fun _ _ h hne => hL.planeDiagram_isOver_iff h hne⟩

/-- Every link in general position has a plane diagram. -/
theorem IsGeneric.exists_planeDiagram (hL : L.IsGeneric) :
    ∃ D : PlaneDiagram, D.IsProjectionOf L :=
  ⟨hL.planeDiagram, hL.isProjectionOf_planeDiagram⟩

end Canon.Link
