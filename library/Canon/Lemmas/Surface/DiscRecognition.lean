/-
The closed disc among the compact surfaces.
-/
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Manifold.OrientationCover.SimplyConnected
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FaceGroup
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PuncturedSurface
import Canon.Lemmas.Slope.SurfaceModels
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.SimplyConnected
import Canon.Lemmas.Surface.BoundaryEulerBound
import Canon.Lemmas.TopManifold.Double

/-!
# The closed disc among the compact surfaces

A connected compact surface with boundary is a retract of its double less a point, so its
fundamental group is free.  If the Euler characteristic is one, the group has no homomorphism to the
integers but the trivial one, so it is trivial.  Hence the closed disc is the connected compact
surface with boundary of Euler characteristic one.  No orientation is assumed.

## Main results

* `Surface.isFreeGroup_of_nonempty_boundary`: the group is free.
* `Surface.simplyConnectedSpace_of_eulerCharacteristic_eq_one`,
  `Surface.isConnected_boundary_of_eulerCharacteristic_eq_one`
* `Surface.nonempty_homeomorph_closedBall_iff`: the closed disc.
-/

open Set Topology AlgebraicTopology Multiplicative
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The fundamental group of a connected compact surface with boundary is free. -/
theorem isFreeGroup_of_nonempty_boundary (hb : ((𝓡∂ 2).boundary S).Nonempty) (x : S) :
    IsFreeGroup (FundamentalGroup S x) := by
  have hS (x : S) : ∃ Φ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), x ∈ Φ.source :=
    ⟨_, mem_chart_source _ x⟩
  obtain ⟨b, hb⟩ := TopManifold.boundary_eq_modelBoundary (n := 2) (X := S) ▸ hb
  have : Nonempty S := ⟨b⟩
  obtain ⟨y, hy⟩ := (TopManifold.dense_compl_boundary_of_forall_exists_chart hS).nonempty
  -- the double
  obtain ⟨h1, h2, hc, hj⟩ := GluedCopies.isGlued_quotient
    (TopManifold.isClosed_boundary_of_forall_exists_chart hS)
  have hN := TopManifold.exists_chart_of_glued hS h1 h2 hc hj
  let N := Quotient (GluedCopies.setoid (TopManifold.boundary 2 S))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) N :=
    { atlas := range fun p => (hN p).choose
      chartAt p := (hN p).choose
      mem_chart_source p := (hN p).choose_spec
      chart_mem_atlas := mem_range_self }
  have : T2Space N := GluedCopies.t2Space h1 h2 hc fun x y h => ((hj x y).1 h).1
  have : ConnectedSpace N := connectedSpace_iff_univ.2 (hc ▸ (isConnected_range h1.continuous).union
    ⟨_, mem_range_self b, b, ((hj b b).2 ⟨rfl, hb⟩).symm⟩ (isConnected_range h2.continuous))
  -- the surface is a retract of the double less a point
  let P : Finset N := {Quotient.mk _ (.inr y)}
  let f : C(S, ↥((P : Set N)ᶜ)) := ⟨fun x => ⟨Quotient.mk _ (.inl x), fun h => by
    obtain ⟨rfl, h'⟩ := (hj x y).1 (by simpa [P] using h)
    exact hy h'⟩, h1.continuous.subtype_mk _⟩
  let g : C(↥((P : Set N)ᶜ), S) :=
    ⟨fun p => Quotient.lift (Sum.elim id id) (fun _ _ h => Or.elim h (congrArg _) And.left) p.1,
      ((continuous_id.sumElim continuous_id).quotient_lift _).comp continuous_subtype_val⟩
  exact FundamentalGroup.isFreeGroup_of_homotopic_id (f := f) (g := g) (.refl _)
    (Manifold3.SeifertIsotopy.isFreeGroup_compl_finset P (by simp [P])) x

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A connected compact surface with boundary of Euler characteristic one is simply connected. -/
theorem simplyConnectedSpace_of_eulerCharacteristic_eq_one (hb : ((𝓡∂ 2).boundary S).Nonempty)
    (h : eulerCharacteristic S = 1) : SimplyConnectedSpace S := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S
  have h1 : (bettiNumber 1 S).toNat = 0 := by
    rw [eulerCharacteristic_eq_one_sub_of_boundary S
      (TopManifold.boundary_eq_modelBoundary (n := 2) (X := S) ▸ hb)] at h
    omega
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨‹_›, fun x γ => ?_⟩
  have := isFreeGroup_of_nonempty_boundary hb x
  exact Quotient.exact (IsFreeGroup.map_eq_one_of_hom_eq_one
    (FundamentalGroup.hom_eq_one_of_bettiNumber_eq_zero hN h1 x) (MonoidHom.id _)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- A connected compact surface with boundary of Euler characteristic one has one boundary
circle. -/
theorem isConnected_boundary_of_eulerCharacteristic_eq_one (hb : ((𝓡∂ 2).boundary S).Nonempty)
    (h : eulerCharacteristic S = 1) : IsConnected ((𝓡∂ 2).boundary S) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have := simplyConnectedSpace_of_eulerCharacteristic_eq_one hb h
  obtain ⟨o⟩ := Manifold.nonempty_orientation_of_simplyConnectedSpace (I := 𝓡∂ 2) (S := S)
  have hc := (Nat.card_eq_one_iff_unique.1
    (StatementNotions.OpenModuli.card_boundary_of_simplyConnectedSpace o hb).1).1
  exact isConnected_iff_connectedSpace.2 (connectedSpace_iff_connectedComponent.2
    ⟨⟨_, hb.choose_spec⟩, eq_univ_of_forall fun y =>
      ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)⟩)

/-- **The closed disc** is the connected compact surface with boundary of Euler characteristic
one. -/
theorem nonempty_homeomorph_closedBall_iff : Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) ↔
    ((𝓡∂ 2).boundary S).Nonempty ∧ eulerCharacteristic S = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  constructor
  · rintro ⟨e⟩
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
    have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
    obtain ⟨o⟩ := Manifold.nonempty_orientation_of_simplyConnectedSpace (I := 𝓡∂ 2) (S := S)
    have h1 : eulerCharacteristic S = 1 :=
      (eulerCharacteristic_eq_of_homeomorph e).trans eulerCharacteristic_closedBall_complex
    obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
    have hc : 0 < Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) := by
      have := hg.eulerCharacteristic_eq_of_compact.2
      omega
    obtain ⟨⟨x⟩⟩ := (Nat.card_pos_iff.1 hc).1
    exact ⟨⟨_, x.2⟩, h1⟩
  · rintro ⟨hb, h⟩
    have := simplyConnectedSpace_of_eulerCharacteristic_eq_one hb h
    obtain ⟨o⟩ := Manifold.nonempty_orientation_of_simplyConnectedSpace (I := 𝓡∂ 2) (S := S)
    obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
    rw [(StatementNotions.OpenModuli.card_boundary_of_simplyConnectedSpace o hb).1] at hg
    obtain rfl : g = 0 := by
      have := hg.eulerCharacteristic_eq_of_compact.2
      omega
    exact hg.nonempty_homeomorph_complexClosedBall

end Surface
