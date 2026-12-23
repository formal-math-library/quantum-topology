/-
Moving cylinders that do not move.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Basic

/-!
# Constant lines

A constant function of the time gives a cylinder with a constant metric.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.isCylinder_ends`
-/

open MonopoleFloer Set
open scoped ContDiff Manifold

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **Constant lines** are cylinders. -/
theorem isCylinder_ends {s : V} {L : TimeLine s s} (hL : ∀ τ, L.toFun τ = s) {q}
    {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q} (hr d) :
    (P.ends (hq := hq) (hq' := hq) L hr d hr d).IsCylinder
      fun _ => OpenPartialHomeomorph.refl (ℝ × Y) := by
  have h0 : OpenPartialHomeomorph.ofSet (univ : Set (ℝ × Y)) isOpen_univ = .refl _ :=
    OpenPartialHomeomorph.ofSet_univ_eq_refl
  obtain ⟨h1, h2⟩ := (P.comp L.contDiff).isIdentification_lineSpinors (Q := P) rfl isOpen_univ
    fun p _ => congrArg P.frame (hL p.1)
  refine ⟨fun _ => rfl, fun _ => h0 ▸ h1, fun _ => h0 ▸ h2, Subsingleton.pairwise,
    iUnion_const _, L.bound, fun _ p => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · refine Prod.ext ?_ rfl
    change p.1 + -1 * L.bound = p.1 - L.bound
    ring
  · refine Prod.ext ?_ rfl
    change p.1 + 1 * L.bound = p.1 + L.bound
    ring

end FurtherProofs.MonopoleKnot.DataPath
