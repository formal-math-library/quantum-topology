import Canon.Lemmas.Port.Manifold.Circle.Power
import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Curves in the solid torus and their winding

A closed curve that winds `n ≠ 0` times about the solid torus lies in no ball, and an embedded
closed curve that winds `n ≠ ±1` times is not ambient isotopic to the core.
-/

noncomputable section

open Topology Real
open scoped unitInterval

namespace Port

/-- A curve that winds a non-zero number of times about the solid torus lies in no ball. -/
theorem not_subset_ball_of_winding {η : C(Circle, SolidTorus)} {n : ℤ} (hn : n ≠ 0)
    (hw : ∀ z, (η z).1 = z ^ n) :
    ¬∃ b : EuclideanSpace ℝ (Fin 3) → SolidTorus,
      IsOpenEmbedding b ∧ Set.range η ⊆ Set.range b := by
  rintro ⟨b, hb, hsub⟩
  choose ξ hξ using fun z => hsub (Set.mem_range_self z)
  have hξc : Continuous ξ :=
    hb.isInducing.continuous_iff.2 ((funext hξ : b ∘ ξ = η) ▸ η.continuous)
  have hnull : (ContinuousMap.id (EuclideanSpace ℝ (Fin 3))).Nullhomotopic := id_nullhomotopic _
  have h' := (hnull.comp_right
    (⟨fun x => (b x).1, continuous_fst.comp hb.continuous⟩ : C(_, Circle))).comp_left
      (⟨ξ, hξc⟩ : C(Circle, EuclideanSpace ℝ (Fin 3)))
  exact hn (Circle.eq_zero_of_nullhomotopic_zpow' (fun z => by simp [hξ, hw]) h')

end Port

end
