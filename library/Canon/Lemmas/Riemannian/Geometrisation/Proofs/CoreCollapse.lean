/-
An essential core with an amenable cover of its exterior.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Atoroidal
import Canon.Bridge.Proofs.Manifold3.GraphFilling.ExteriorCollars
import Canon.Bridge.Proofs.Manifold3.GraphFilling.GraphPieces
import Canon.Bridge.Proofs.Manifold3.NotCyclic
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.NoTrivialThinCover
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.RelativeCollapse
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Manifold3.Models.SeifertSolidTorus

/-!
# The collapse relative to an essential core

A closed orientable irreducible 3-manifold with infinite group that has a tube with essential core
whose exterior has a cover by sets with amenable images, no four meeting and no three on the
boundary, is Seifert fibred or has a collared torus injective on fundamental groups, given the
hyperbolisation of Haken manifolds bounded by tori.  So this does not happen if neither is
the case.

Route: the exterior is then a graph manifold.  Carried into the manifold with a solid torus in
the tube, its pieces cut the manifold along tori into Seifert fibred pieces.

## Main results

* `Geometrisation.nonempty_seifertFibration_or_exists_torus_of_core`
* `Geometrisation.false_of_amenable_cover_of_core`
-/

noncomputable section

open Set Function Topology TopManifold
open scoped Manifold ContDiff
open Canon (IsTube knotExterior)
open Manifold3 (IsIrreducible HasAmenableTraces)
open Manifold3.CoreExterior (coreLoop)

namespace Geometrisation

/-- The images of two paths with the same ends under a null-homotopic inclusion are homotopic. -/
private theorem homotopic_refl_of_nullhomotopic {X : Type*} [TopologicalSpace X] {U : Set X}
    (h : (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).Nullhomotopic) (u : X) (γ : Path u u)
    (hγ : range γ ⊆ U) : γ.Homotopic (Path.refl u) := by
  have hu : u ∈ U := hγ ⟨0, γ.source⟩
  let γ' : Path (⟨u, hu⟩ : U) ⟨u, hu⟩ :=
    { toFun := fun t => ⟨γ t, hγ (mem_range_self t)⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap γ'
  exact Path.Homotopic.Quotient.exact (p := γ) (q := Path.refl u)
    (((FundamentalGroup.representsLoop_fromPath γ' ℓ hℓ).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).eq_one_iff_nullhomotopic.2
        (h.comp_left ℓ))

/-- **An essential core with an amenable cover of its exterior** makes a closed orientable
irreducible manifold with infinite group Seifert fibred or gives it an incompressible collared
torus, given hyperbolisation. -/
theorem nonempty_seifertFibration_or_exists_torus_of_core {X : Type} [TopologicalSpace X]
    [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsManifold (𝓡 3) ∞ X] [CompactSpace X] [ConnectedSpace X]
    (hor : Manifold.IsOrientableB (𝓡 3) X) (hirr : IsIrreducible X) (x : X)
    [Infinite (FundamentalGroup X x)]
    {τ : Canon.SolidTorus → X} (hτ : IsTube τ) (hess : ¬ (coreLoop hτ).Nullhomotopic)
    {κ : Type*} [LinearOrder κ] [Fintype κ] (V : κ → Set X) (hV : ∀ a, IsOpen (V a))
    (hcover : knotExterior τ ⊆ ⋃ a, V a) (hmean : HasAmenableTraces (knotExterior τ) V)
    (h₄ : ∀ a b c d, b < a → c < b → d < c → ∀ y : knotExterior τ,
      ¬ ((y : X) ∈ V a ∧ (y : X) ∈ V b ∧ (y : X) ∈ V c ∧ (y : X) ∈ V d))
    (h₃ : ∀ a b c, b < a → c < b → ∀ y ∈ TopManifold.boundary 3 ↥(knotExterior τ),
      ¬ ((y : X) ∈ V a ∧ (y : X) ∈ V b ∧ (y : X) ∈ V c))
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) :
    Nonempty (Manifold3.SeifertFibration X) ∨ ∃ c : Canon.Torus × ℝ → X, ∃ hc : IsOpenEmbedding c,
      Injective (FundamentalGroup.map
        (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, X)) (1, 1)) := by
  have : IsManifold (𝓡 3) 1 X := .of_le (n := ∞) (by simp)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have htf : ∀ (y : X) (g : FundamentalGroup X y), IsOfFinOrder g → g = 1 := fun y g hg => by
    have : Infinite (FundamentalGroup X y) := Infinite.of_injective _
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x y)).injective
    exact eq_one_of_isOfFinOrder hor hirr hg
  have hcyc := Manifold3.not_isCyclic_fundamentalGroup hor hirr x
  obtain ⟨N, _, _, _, _, _, _, _, 𝒯, Z, ⟨η⟩, -, h𝒯, hZ, hpieces⟩ :=
    Manifold3.exists_graph_knotExterior_of_amenable_cover
      (Bridge.isOrientableManifold_of_isOrientableB hor) hirr hτ hess x hcyc V hV hcover hmean h₄
      h₃ hhyp
  obtain ⟨hfin, hdisj, htor, -⟩ := h𝒯
  obtain ⟨ι, _, e, he, hdis, hcut⟩ :=
    Manifold3.GraphFilling.exists_collars_of_exterior hτ η hfin hdisj
      (fun T hT => by
        obtain ⟨⟨f, hf, rfl⟩, -⟩ := htor T hT
        exact ⟨hf.isEmbedding.toHomeomorph⟩) hZ
  refine Manifold3.GraphFilling.nonempty_seifertFibration_or_exists_injective_torus hor hirr x htf
    (fun n U hU hUc h4 hnull => false_of_thin_cover_null hor hirr x U hU hUc h4
      fun a u γ => homotopic_refl_of_nullhomotopic (hnull a) u γ) he hdis fun y hy C hC => ?_
  subst hC
  rcases hcut y hy with ⟨z, hz, ⟨g⟩⟩ | hg
  · exact (hpieces z hz).map fun S => S.map g
  · exact hg.elim fun g =>
      Manifold3.nonempty_seifertFibration_solidTorus.map fun S => S.map g

/-- **No essential core with an amenable cover of its exterior** in a closed orientable
irreducible manifold with infinite group that is not Seifert fibred and has no incompressible
collared torus, given hyperbolisation. -/
theorem false_of_amenable_cover_of_core {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsManifold (𝓡 3) ∞ X] [CompactSpace X] [ConnectedSpace X]
    (hor : Manifold.IsOrientableB (𝓡 3) X) (hirr : IsIrreducible X) (x : X)
    [Infinite (FundamentalGroup X x)]
    (hsf : IsEmpty (Manifold3.SeifertFibration X))
    (hnt : ∀ (c : Canon.Torus × ℝ → X) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, X)) (1, 1)))
    {τ : Canon.SolidTorus → X} (hτ : IsTube τ) (hess : ¬ (coreLoop hτ).Nullhomotopic)
    {κ : Type*} [LinearOrder κ] [Fintype κ] (V : κ → Set X) (hV : ∀ a, IsOpen (V a))
    (hcover : knotExterior τ ⊆ ⋃ a, V a) (hmean : HasAmenableTraces (knotExterior τ) V)
    (h₄ : ∀ a b c d, b < a → c < b → d < c → ∀ y : knotExterior τ,
      ¬ ((y : X) ∈ V a ∧ (y : X) ∈ V b ∧ (y : X) ∈ V c ∧ (y : X) ∈ V d))
    (h₃ : ∀ a b c, b < a → c < b → ∀ y ∈ TopManifold.boundary 3 ↥(knotExterior τ),
      ¬ ((y : X) ∈ V a ∧ (y : X) ∈ V b ∧ (y : X) ∈ V c))
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) : False := by
  rcases nonempty_seifertFibration_or_exists_torus_of_core hor hirr x hτ hess V hV hcover hmean
    h₄ h₃ hhyp with hS | ⟨c, hc, hinj⟩
  · exact hsf.false hS.some
  · exact hnt c hc hinj

end Geometrisation

end
