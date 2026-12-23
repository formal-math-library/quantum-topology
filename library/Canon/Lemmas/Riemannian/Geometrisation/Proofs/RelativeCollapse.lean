/-
A cover with amenable images relative to an essential core.
-/
import Canon.Bridge.Proofs.Manifold3.CoreExterior.Haken
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.AmenableCoverManifold
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CoreExteriorPieces
import Canon.Lemmas.Manifold.Orientation.InteriorClass
import Canon.Manifold3.GromovNorm.Proofs.Additivity.JSJ
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.Families

/-!
# Covers relative to an essential core

Let `X` be a closed orientable irreducible 3-manifold with non-cyclic fundamental group and `τ`
a tube with essential core.  Suppose that open sets of `X` cover the exterior `Y` of the tube,
that no four of them meet in `Y` and no three on its boundary, and that their parts in `Y` have
images with invariant means in the fundamental groups of `Y`.  Then the smoothed exterior is a
Haken manifold of simplicial volume zero; so, by torus decomposition, additivity and, given it,
hyperbolisation, it is a graph manifold.  In the collapse this is the case of a member with
non-trivial image.

## Main results

* `Manifold3.exists_graph_knotExterior_of_amenable_cover`: the graph structure of the exterior.
-/

open Set Topology TopologicalSpace TopManifold SingularSubdivision
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The open subsets of a subspace `Y` cut out by open sets of the ambient space have images with
invariant means in the fundamental groups of `Y`. -/
def HasAmenableTraces {X ι : Type*} [TopologicalSpace X] (Y : Set X) (V : ι → Set X) : Prop :=
  ∀ a (u : ↥((Subtype.val : Y → X) ⁻¹' V a)), HasInvariantMean
    ↥(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥((Subtype.val : Y → X) ⁻¹' V a), Y)) u).range

open Canon (IsTube knotExterior) in
open CoreExterior in
/-- **The exterior of an essential core is a graph manifold** if open sets with amenable images,
no four meeting and no three on the boundary, cover it, given hyperbolisation: the pieces are
Seifert fibred. -/
theorem exists_graph_knotExterior_of_amenable_cover {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [CompactSpace X]
    [ConnectedSpace X] {τ : Canon.SolidTorus → X}
    (hor : Canon.IsOrientableManifold 3 X) (hirr : IsIrreducible X) (hτ : IsTube τ)
    (hess : ¬ (coreLoop hτ).Nullhomotopic) (x : X) (hcyc : ¬ IsCyclic (FundamentalGroup X x))
    {ι : Type*} [LinearOrder ι] [Fintype ι] (V : ι → Set X) (hV : ∀ a, IsOpen (V a))
    (hcover : knotExterior τ ⊆ ⋃ a, V a)
    (hmean : HasAmenableTraces (knotExterior τ) V)
    (h₄ : ∀ a b c d, b < a → c < b → d < c → ∀ y : knotExterior τ,
      ¬ ((y : X) ∈ V a ∧ (y : X) ∈ V b ∧ (y : X) ∈ V c ∧ (y : X) ∈ V d))
    (h₃ : ∀ a b c, b < a → c < b → ∀ y ∈ TopManifold.boundary 3 ↥(knotExterior τ),
      ¬ ((y : X) ∈ V a ∧ (y : X) ∈ V b ∧ (y : X) ∈ V c))
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → IsOrientableManifold P →
      IsAtoroidal P → Nonempty (SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : IsManifold (𝓡∂ 3) ∞ N) (𝒯 : Set (Set N)) (Z : Set N),
      Nonempty (knotExterior τ ≃ₜ N) ∧ Manifold.IsOrientableB (𝓡∂ 3) N ∧
        IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧ IsCutAlong (⋃₀ 𝒯) Z ∧
        ∀ y ∈ Z, Nonempty (SeifertFibration ↥(connectedComponentIn Z y)) := by
  obtain ⟨N, _, _, _, _, _, _, _, horN, hHaken, ⟨φ⟩, hinj, ⟨η⟩⟩ :=
    exists_haken_model hor hirr hτ hess x hcyc
  have hirrN : IsIrreducible N := hHaken.2.2.1
  have htor : HasToroidalBoundary N :=
    ⟨1, ⟨φ.trans (Homeomorph.uniqueProd (Fin 1) (Circle × Circle)).symm⟩⟩
  have : Infinite (FundamentalGroup N (φ.symm (1, 1) : N)) :=
    Additivity.infinite_fundamentalGroup_of_torus hinj φ _
  obtain ⟨μ⟩ := nonempty_rOrientation_compl_boundary (N := N) horN
  -- the cover, carried to the model
  let W : ι → Set N := fun a => η.symm ⁻¹' ((Subtype.val : knotExterior τ → X) ⁻¹' V a)
  have hmem : ∀ {a} {z : N}, z ∈ W a ↔ ((η.symm z : knotExterior τ) : X) ∈ V a := Iff.rfl
  have hW : ∀ a, IsOpen (W a) := fun a =>
    ((hV a).preimage continuous_subtype_val).preimage η.symm.continuous
  have hcW : ⋃ a, W a = univ := eq_univ_of_forall fun z =>
    let ⟨a, ha⟩ := mem_iUnion.1 (hcover (η.symm z).2)
    mem_iUnion.2 ⟨a, ha⟩
  have hmW : ∀ a (u : ↥(W a)), HasInvariantMean
      ↥(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(W a), N)) u).range := by
    intro a u
    let ψ := FundamentalGroup.map (η.symm : C(N, knotExterior τ)) (u : N)
    have hψ : Function.Injective ψ :=
      FundamentalGroup.map_injective_of_leftInverse (η.symm : C(N, knotExterior τ))
        (η : C(knotExterior τ, N)) η.apply_symm_apply _
    let f : C(↥(W a), ↥((Subtype.val : knotExterior τ → X) ⁻¹' V a)) :=
      ⟨fun z => ⟨η.symm z, z.2⟩, by fun_prop⟩
    have hcomp : ∀ g, ψ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(W a), N)) u g) =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥((Subtype.val : knotExterior τ → X) ⁻¹' V a), knotExterior τ)) (f u)
          (FundamentalGroup.map f u g) := fun g => by
      induction g using Path.Homotopic.Quotient.ind with
      | mk γ => rfl
    refine (hmean a (f u)).of_injective ((ψ.comp (Subgroup.subtype _)).codRestrict _ ?_) ?_
    · rintro ⟨_, g, rfl⟩
      exact ⟨_, (hcomp g).symm⟩
    · intro g g' h
      exact Subtype.ext (hψ (congrArg Subtype.val h))
  have hμ : simplicialVolume μ = 0 :=
    simplicialVolume_eq_zero_of_amenable_cover_of_irreducible horN hirrN htor
      (φ.symm (1, 1) : N) W hW hcW hmW
      (fun a b c d hab hbc hcd => eq_empty_of_forall_notMem fun z hz =>
        h₄ a b c d hab hbc hcd (η.symm z) ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩)
      (fun a b c hab hbc => eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨⟨⟨ha, hb⟩, hc⟩, hz⟩ := hz
        rw [← TopManifold.image_boundary η] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        rw [hmem, η.symm_apply_apply] at ha hb hc
        exact h₃ a b c hab hbc y hy ⟨ha, hb, hc⟩)
      μ
  obtain ⟨𝒯, h𝒯⟩ := GromovThurston.exists_isTorusDecomposition_of_boundary_nonempty
    horN hirrN htor ⟨_, (φ.symm (1, 1)).2⟩
  obtain ⟨-, -, -, Z, hZ, -⟩ := id h𝒯
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 𝒯, Z, ⟨η⟩, horN, h𝒯, hZ, fun y hy =>
      nonempty_seifertFibration_of_simplicialVolume_eq_zero horN hirrN ⟨φ⟩ hinj h𝒯 hZ μ hμ
        (fun ν => ((Additivity.smallBoundaryVolume_eq_tsum_of_isTorusDecomposition horN hirrN htor
          h𝒯 hZ μ ν).symm.trans (Additivity.smallBoundaryVolume_eq_ofReal_of_infinite horN hirrN
            htor _ ‹_› μ)).le) hhyp hy⟩

end Manifold3
