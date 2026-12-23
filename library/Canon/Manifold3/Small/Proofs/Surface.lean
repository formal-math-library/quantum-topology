import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Bridge.Proofs.Manifold3.BoundsBall
import Canon.Manifold3.Small
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.PositiveDimensionSurface
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Character varieties of small 3-manifolds

The surface of an action on a tree can be reduced further than by compressions and deletions: a
disc in the boundary that meets it exactly in its rim lets one cap it off there, which lowers the
measure.  A reduced surface without such discs has no disc component that is isotopic into the
boundary, as the rim of such a component would bound a disc in the boundary.  So each of its
components obstructs smallness in the sense of `Manifold3.IsSmall`, and no irreducibility is
needed.

## Main results

* `Canon.exists_reduced_surface_without_boundaryDisc`: the further reduced surface.
* `Manifold3.subvarietyDim_lt_one_of_isSmall`: the character variety of a small compact orientable
  3-manifold has no component of positive dimension.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- An action on a tree without fixed vertex gives a surface that is not empty, is π₁-injective,
has no disc in the boundary meeting it exactly in the rim, and has no sphere component bounding a
ball and no component parallel into the boundary. -/
theorem exists_reduced_surface_without_boundaryDisc {x₀ : M} {V : Type*}
    [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T)
    (hfix : ∀ v : V, ∃ g : FundamentalGroup M x₀, g • v ≠ v) :
    ∃ S : Set M, IsSmoothTwoSidedSurface S ∧ S.Nonempty ∧ IsPi1Injective S ∧
      (∀ g, ¬ IsBoundaryDisc S g) ∧
      ∀ x ∈ S,
        (Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ¬ BoundsBall (connectedComponentIn S x)) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S x) := by
  obtain ⟨S, hS, hne, -, ⟨hinj, hdisc⟩, hred⟩ := exists_reduced_surface_of_action_of_step hT hadj
    hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim }
    (Or.inl rfl) hfix (P := fun S : Set M => IsPi1Injective S ∧ ∀ g, ¬ IsBoundaryDisc S g)
    fun S h hP => by
      by_cases hc : IsCompressibleSurface S
      · exact h.exists_lt_of_isCompressible hc
      by_cases hinj : IsPi1Injective S
      · obtain ⟨g, hg⟩ := not_forall_not.1 fun h' => hP ⟨hinj, h'⟩
        obtain ⟨hcl, U, f, hU, hf, hSf, hreg⟩ := id h.smooth
        obtain ⟨c, ρ, τ, -, hc', -⟩ :=
          IsSmoothTwoSidedSurface.exists_boundaryCollar hcl hU hf hSf hreg
        obtain ⟨S', hS', hb, hlt⟩ := h.exists_lt_of_boundaryDisc hg hc'
        exact ⟨S', hS', fun h0 => by rw [hb, h0, empty_sdiff], hlt⟩
      · obtain ⟨S', hS', hb, hlt⟩ := h.exists_lt_of_not_isPi1Injective hinj
        exact ⟨S', hS', hb.trans, hlt⟩
  exact ⟨S, hS.smooth, hne, hinj, hdisc, hred⟩

namespace IsSmoothTwoSidedSurface

variable {S : Set M}

/-- When no disc in the boundary meets a smooth two-sided surface exactly in its rim, no component
of the surface is a disc isotopic into the boundary. -/
theorem not_isIsotopicIntoBoundary_of_forall_not_isBoundaryDisc (hS : IsSmoothTwoSidedSurface S)
    (hdisc : ∀ g, ¬ IsBoundaryDisc S g) (x : M)
    (φ : connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) :
    ¬ Manifold3.IsIsotopicIntoBoundary (connectedComponentIn S x) := by
  intro hiso
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hB : TopManifold.boundary 3 M = manifoldBoundary 3 M :=
    TopManifold.boundary_eq_other_of_chartedSpace
  let G : C(closedBall (0 : ℂ) 1, connectedComponentIn S x) := ⟨φ.symm, φ.symm.continuous⟩
  have hrim : ∀ u : Circle, G (Circle.toClosedBall u) ∈
      TopManifold.boundary 2 (connectedComponentIn S x) := fun u => by
    rw [← TopManifold.image_boundary φ.symm, TopManifold.boundary_complexClosedBall]
    exact ⟨_, Circle.norm_coe u, rfl⟩
  have hmem : ∀ u : Circle, (G (Circle.toClosedBall u) : M) ∈ manifoldBoundary 3 M := fun u =>
    ((hS.component x).mem_boundary_iff _).1 (TopManifold.boundary_subset_other (hrim u))
  let γ : C(Circle, manifoldBoundary 3 M) := ⟨fun u => ⟨_, hmem u⟩,
    (continuous_subtype_val.comp (G.continuous.comp Circle.toClosedBall.continuous)).subtype_mk _⟩
  have hγ : Function.Injective γ := fun u v huv =>
    Subtype.ext (congrArg (fun p : closedBall (0 : ℂ) 1 => (p : ℂ))
      (φ.symm.injective (a₁ := Circle.toClosedBall u) (a₂ := Circle.toClosedBall v)
        (Subtype.ext (congrArg (fun p : manifoldBoundary 3 M => (p : M)) huv))))
  obtain ⟨f, hf, hfB, hfγ⟩ := Chartwise.exists_disc_of_nullhomotopic γ
    (hiso.nullhomotopic hB G hrim γ fun _ => rfl)
  let F : ℂ → manifoldBoundary 3 M := fun z =>
    ⟨f (Chartwise.discRetraction z), hfB (Chartwise.discRetraction_mem z)⟩
  have hF : Continuous F :=
    (hf.comp_continuous Chartwise.continuous_discRetraction
      Chartwise.discRetraction_mem).subtype_mk _
  have hFγ : ∀ u : Circle, F u = γ u := fun u => Subtype.ext <| by
    show f (Chartwise.discRetraction u) = _
    rw [Chartwise.discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le), hfγ]
  have hFim : F '' sphere 0 1 = range γ := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hFγ ⟨z, hz⟩).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, hFγ u⟩
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    .ofOther isTopologicalManifoldWithBoundary_of_chartedSpace
  have hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M) :=
    hB ▸ (hM.isTopologicalManifold_boundary).toOther
  have hbd : BoundsDiscIn univ (F '' sphere 0 1) :=
    boundsDiscIn_univ_of_injOn_sphere hsur hF.continuousOn fun z hz w hw h =>
      congrArg Subtype.val (hγ (((hFγ ⟨z, hz⟩).symm.trans h).trans (hFγ ⟨w, hw⟩)))
  have hγS : ∀ u, (γ u : M) ∈ S := fun u =>
    connectedComponentIn_subset S x (G (Circle.toClosedBall u)).2
  rw [hFim, hS.range_eq_connectedComponentIn γ hγ hγS] at hbd
  obtain ⟨g, hg⟩ := hS.exists_isBoundaryDisc hsur (hγS 1) hbd
  exact hdisc g hg

/-- A component of a π₁-injective smooth two-sided surface without boundary discs that is neither a
sphere bounding a ball nor parallel into the boundary obstructs smallness. -/
theorem isObstruction_component (hS : IsSmoothTwoSidedSurface S)
    (hor : IsOrientableManifold 3 M) (hinj : IsPi1Injective S)
    (hdisc : ∀ g, ¬ IsBoundaryDisc S g) {x : M} (hx : x ∈ S)
    (hsph : Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ¬ BoundsBall (connectedComponentIn S x))
    (hpar : ¬ IsBoundaryParallel (connectedComponentIn S x)) :
    Manifold3.IsSmall.IsObstruction (connectedComponentIn S x) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hC := hS.component x
  have hconn : IsConnected (connectedComponentIn S x) :=
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  have hCC : ∀ y ∈ connectedComponentIn S x,
      connectedComponentIn (connectedComponentIn S x) y = connectedComponentIn S x :=
    fun y hy => connectedComponentIn_eq_self isPreconnected_connectedComponentIn hy
  refine ⟨hC.isProperlyEmbeddedSurface.isProperSubmanifold, hC.1.isCompact, hconn,
    hC.isTwoSided.toManifold3, ?_, fun h => hpar (h.toOther_component hS)⟩
  by_cases hs : Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · exact Or.inr ⟨hs, fun hb => hsph hs hb.toOther⟩
  · exact Or.inl (IsIncompressible.toManifold3
      { properlyEmbedded := hC.isProperlyEmbeddedSurface
        isPi1Injective := hinj.connectedComponentIn x
        not_sphere := fun y hy => by rw [hCC y hy]; exact not_nonempty_iff.1 hs
        not_projectivePlane := fun y hy => by
          rw [hCC y hy]
          exact hC.isTwoSided.isEmpty_homeomorph_projectivePlane
            hC.isProperlyEmbeddedSurface.isSurface hor
        not_boundaryParallel_disc := fun y hy _ => by rw [hCC y hy]; exact hpar }
      (.ofOther isTopologicalManifoldWithBoundary_of_chartedSpace) hC.isTwoSided hconn
      fun ⟨φ⟩ => hS.not_isIsotopicIntoBoundary_of_forall_not_isBoundaryDisc hdisc x φ)

end IsSmoothTwoSidedSurface

end Canon

namespace Manifold3

open Canon.CharacterVariety

/-- The character variety of a small compact orientable 3-manifold has no component of positive
dimension. -/
theorem subvarietyDim_lt_one_of_isSmall {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (hM : IsSmall M) (x₀ : M)
    (P : Ideal (coordinateRing (FundamentalGroup M x₀)))
    (hP : P ∈ componentIdeals (FundamentalGroup M x₀)) :
    ¬ 1 ≤ subvarietyDim (FundamentalGroup M x₀) P := by
  intro hd
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3) x₀
  obtain ⟨Q, hQ, y, hy, hn⟩ := exists_idealPoint_isNontrivialAction ⟨P, hP, hd⟩
  have := hy.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible y
  let ρ := tautologicalRepresentation Q
  let act : MulAction (FundamentalGroup M x₀) (Canon.BassSerreTree.Vertex y) :=
    MulAction.compHom _ ρ
  obtain ⟨S, hS, ⟨z, hz⟩, hinj, hdisc, hred⟩ := Canon.exists_reduced_surface_without_boundaryDisc
    (Canon.BassSerreTree.graph_isTree hπ)
    (fun g _ _ h => Canon.BassSerreTree.adj_smul (ρ g) h)
    (fun g x y h hxy _ => Canon.BassSerreTree.not_adj_smul hπ (ρ g) x
      ((show ρ g • x = y from hxy).symm ▸ h))
    hn
  exact hM ⟨_, hS.isObstruction_component hor hinj hdisc hz (hred z hz).1 (hred z hz).2⟩

end Manifold3
