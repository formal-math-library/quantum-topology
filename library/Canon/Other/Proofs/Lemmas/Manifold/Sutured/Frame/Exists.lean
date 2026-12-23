import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.ComponentSteps
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Outside
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldCrossings
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldLoop
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SuturePosition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ChainsSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Frames exist

A scaffold of a taut piece of the three-sphere with connected edge and a suture, put in position
for the sutures, is a frame in a small neighbourhood of its cores, where chains of stages are
finite.

## Main results

* `Canon.Sutured.Scaffold.exists_frame`
* `Canon.Sutured.exists_frame`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A scaffold in position for the sutures is a frame with given labels, of which its cores are
shrunk copies. -/
theorem Scaffold.exists_frame {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}
    (S : Scaffold P.height) {O : Set N} (label : Fin S.card → N → ℝ)
    (hlabel : ∀ i, Chartwise.IsStage O (label i))
    (hshrunk : ∀ i, ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Chartwise.IsStage O (S.core i ∘ G) ∧
      IsShrunkCore (S.core i ∘ G) (label i) ∧ {x | 0 < S.core i (G x)} ⊆ {x | 0 < label i x})
    (hmouth : ∀ i x, P.height x = 0 → 0 ≤ S.core i x → P.sign x ≠ 0)
    (htr : ∀ x ∈ S.sheet, P.height x = 0 → P.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (S.disc y).im)) x))
    (hinc : ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) P.side →
      InjOn f (sphere 0 1) → MapsTo f (sphere 0 1) (P.edge \ P.sutures) →
      ∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.edge \ P.sutures) ∧
        D '' sphere 0 1 = f '' sphere 0 1) :
    ∃ F : Frame O P, Finset.univ.val.map F.label = Finset.univ.val.map label :=
  ⟨{ card := S.card
     core := S.core
     label := label
     disc := S.disc
     isStage_label := hlabel
     isShrunk := hshrunk
     disjoint := S.disjoint
     core_transverse := S.core_transverse
     mouth := S.mouth
     mouth_off_sutures := hmouth
     discsRetreat := S.discsRetreat
     exists_loop := S.exists_loop P.continuous_height
     contMDiff := S.contMDiff
     norm_eq_one := S.norm_eq_one
     regular := S.regular
     transverse_edge := S.transverse_edge
     transverse_sutures := htr
     transverse_core := S.transverse_core
     transverse_mouth := S.transverse_mouth
     isDisc := S.isDisc
     simplyConnected := fun x h1 h2 h3 => S.simplyConnected x ⟨h1, h2, h3⟩
     isPreconnected_collar := S.isPreconnected_collar
     isPreconnected_bottom := S.isPreconnected_bottom
     two_le_crossings := fun _ hx hfree => S.two_le_ncard_sutures htr hinc hx hfree }, rfl⟩

/-- Frames exist, with an open set of cores in which chains of stages are finite. -/
theorem exists_frame {P₀ : Piece SphereThree} (h₀ : P₀.IsTaut)
    (hE : IsConnected P₀.edge) (hs : P₀.sutures.Nonempty) :
    ∃ O : Set SphereThree, (∀ (s : ℕ → SphereThree → ℝ) (g : ℕ → SphereThree → Circle),
      ¬ ∀ n, Chartwise.IsStageChain O s g n) ∧ Nonempty (Frame O P₀) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hh := P₀.isCompactSide
  have hinc := fun f (hf : ContinuousOn f (closedBall (0 : ℂ) 1))
      (hm : MapsTo f (closedBall 0 1) P₀.side) hi hb =>
    h₀.exists_disc_edge isOrientableManifold_sphere hs hf hm hi hb
  obtain ⟨p, hp⟩ := hs
  have hne : ∃ b, P₀.height b < 0 := by
    by_contra! hall
    exact hh.ne_univ_of_zero hp.1 (eq_univ_of_forall hall)
  have hout : IsPreconnected {x | P₀.height x < 0} :=
    hh.isPreconnected_neg_of_nonpos <| isPreconnected_of_isClosed_of_union_eq_univ
      (isClosed_le P₀.continuous_height continuous_const) P₀.isCompact_side.isClosed
      (eq_univ_of_forall fun y => le_total (P₀.height y) 0)
      ((show P₀.edge = {y | P₀.height y ≤ 0} ∩ P₀.side from Set.ext fun y =>
        ⟨fun h => ⟨h.le, h.ge⟩, fun h => h.1.antisymm h.2⟩) ▸ hE.2)
  obtain ⟨S⟩ :=
    nonempty_scaffold (ManifoldOrientation.sphere 3) hh h₀.spheresBoundBalls hout hne
  obtain ⟨S', -, -, -, hmouth, htr⟩ := S.exists_suturePosition
  obtain ⟨O, hO, hpO, hB, hstage⟩ := Chartwise.exists_open_stages S'.isStage S'.disjoint (p := p)
    fun i => lt_of_not_ge fun h => hmouth i p hp.1 h hp.2
  obtain ⟨F, -⟩ := S'.exists_frame S'.core hstage
    (fun i => ⟨Diffeomorph.refl (𝓡 3) SphereThree ∞, hstage i, .refl _, subset_rfl⟩) hmouth htr hinc
  exact ⟨O, Chartwise.not_forall_isStageChain_of_notMem hO hpO hB, ⟨F⟩⟩

end Canon.Sutured

end
