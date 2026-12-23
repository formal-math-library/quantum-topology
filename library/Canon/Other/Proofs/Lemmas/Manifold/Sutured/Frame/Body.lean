import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic

/-!
# Bodies of cores

A body of a core is the core pushed off its mouth into the open piece, up to a diffeomorphism. A
sheet lowers a body when some class of the body dies on each part of it off the sheet; it sections
a core when it meets it only in cross-sections of its finger below a small height.

## Main definitions

* `Canon.Sutured.Piece.IsBody`, `Canon.Sutured.IsLowered`, `Canon.Sutured.IsUpperLevel`
* `Canon.Sutured.Frame.IsSectioned`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {k : N → ℝ}

/-- A body in the piece: a connected side in the open piece in which spheres bound balls, with
connected edge that bounds what discs of the piece bound. The edge may be a sphere. -/
structure Piece.IsBody (P : Piece N) (k : N → ℝ) : Prop where
  isCompactSide : Chartwise.IsCompactSide k
  subset : {x | 0 ≤ k x} ⊆ {x | 0 < P.height x}
  isConnected : IsConnected {x | 0 ≤ k x}
  isConnected_edge : IsConnected {x | k x = 0}
  spheresBoundBalls : Chartwise.SpheresBoundBalls {x | 0 < k x}
  hasInjectiveEdge : Chartwise.HasInjectiveEdge k
  exists_disc : ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) →
    MapsTo f (closedBall 0 1) P.side → MapsTo f (sphere 0 1) {x | k x = 0} →
    ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧
      MapsTo f' (closedBall 0 1) {x | k x = 0} ∧ (sphere 0 1).EqOn f' f

/-- A body without a sphere as edge is a stage in itself. -/
theorem Piece.IsBody.isStage (hk : P.IsBody k)
    (hns : IsEmpty ({x | k x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Chartwise.IsStage {x | 0 ≤ k x} k where
  isCompactSide := hk.isCompactSide
  isConnected := hk.isConnected
  subset := subset_rfl
  spheresBoundBalls := hk.spheresBoundBalls
  discsRetreat f hf hfO _ := ⟨f, hf, hfO, fun _ _ => rfl⟩
  hasInjectiveEdge := hk.hasInjectiveEdge
  nonempty_edge := hk.isConnected_edge.nonempty
  not_sphere x hx := by
    rwa [show connectedComponentIn {y | k y = 0} x = {y | k y = 0} from
      (connectedComponentIn_subset _ _).antisymm
        (hk.isConnected_edge.isPreconnected.subset_connectedComponentIn hx subset_rfl)]

/-- Some class of the body dies on `X`. -/
def IsLowered (k : N → ℝ) (X : Set N) : Prop :=
  ∃ g : N → Circle, ContinuousOn g {x | 0 ≤ k x} ∧ HasLiftOn g X ∧ ¬ HasLiftOn g {x | k x = 0}

/-- The level `θ = c` in the body beats the part of the edge where `s * θ ≤ s * c` in Euler
characteristic. -/
def IsUpperLevel (k θ : N → ℝ) (s c : ℝ) : Prop :=
  eulerCharacteristic ↥({x | k x = 0} ∩ {x | s * θ x ≤ s * c}) <
    eulerCharacteristic ↥({x | 0 ≤ k x} ∩ {x | θ x = c})

/-- The sheet meets a core only in cross-sections of its finger: level sets of the height below
`η`, across each of which the map climbs one way or the other. Below `η` the finger is a product. -/
def Frame.IsSectioned (F : Frame O P) (φ : N → ℂ) (i : Fin F.card) : Prop :=
  ∃ η : ℝ, 0 < η ∧
    (∀ x, P.height x ∈ Icc 0 η → F.core i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x)) ∧
    (∀ x, P.height x ∈ Icc 0 η → 0 ≤ F.core i x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0) ∧
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 η ∧
      (∀ x, 0 ≤ P.height x → 0 ≤ F.core i x → (φ x = 1 ↔ P.height x ∈ T)) ∧
      ∀ x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x = 1 → ∃ a : ℝ, a ≠ 0 ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x = a • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x

end Canon.Sutured

end
