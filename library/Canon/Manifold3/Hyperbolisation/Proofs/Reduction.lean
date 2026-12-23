/-
Reduction of the hyperbolisation theorem to non-exceptional manifolds in the lowest universe.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional
import Canon.Manifold3.Hyperbolisation.Statements
import Mathlib.Topology.Instances.Shrink

/-!
# Reduction of the hyperbolisation theorem

A compact manifold is small, so the hyperbolisation theorem only has to be proved for manifolds in
the lowest universe; there the manifolds with a boundary group of finite index are the two
exceptional ones.  What is left is to find a hyperbolic structure on the others.

## Main results

* `Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_of_forall`:
  the theorem follows once every non-exceptional manifold in the lowest universe has a complete
  hyperbolic structure of finite volume on its interior.
-/

open Function TopManifold
open scoped Manifold ContDiff Topology

open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

noncomputable section

namespace Manifold3

universe u v

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- A homeomorphism induces a bijection of fundamental groups. -/
theorem bijective_fundamentalGroupMap_homeomorph (h : M ≃ₜ N) (x : M) :
    Bijective (FundamentalGroup.map (h : C(M, N)) x) :=
  (FundamentalGroup.mulEquivOfHomotopyEquiv h.toHomotopyEquiv x).bijective

/-- The inclusions of a set and of its image commute with a homeomorphism on fundamental
groups. -/
theorem fundamentalGroupMap_subtype_homeomorph (h : M ≃ₜ N) {A : Set M} {B : Set N}
    (hAB : h '' A = B) (a : A) (l : FundamentalGroup A a) :
    FundamentalGroup.map (h : C(M, N)) a
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) a l) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, N)) _
        (FundamentalGroup.map ((h.image A).trans (Homeomorph.setCongr hAB) : C(A, B)) a l) := by
  subst hAB
  induction l using Quotient.inductionOn with
  | _ l => rfl

/-- A homeomorphism carries peripheral subgroups to peripheral subgroups. -/
theorem map_peripheralSubgroupB_homeomorph (h : M ≃ₜ N) {A : Set M} {B : Set N}
    (hAB : h '' A = B) {x : M} (a : A) (γ : Path (a : M) x) :
    (FundamentalGroup.peripheralSubgroupB A a γ).map (FundamentalGroup.map (h : C(M, N)) x) =
      FundamentalGroup.peripheralSubgroupB B ((h.image A).trans (Homeomorph.setCongr hAB) a)
        (γ.map h.continuous) := by
  set e := (h.image A).trans (Homeomorph.setCongr hAB)
  have key : ∀ l : FundamentalGroup A a,
      FundamentalGroup.map (h : C(M, N)) x (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a l)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map h.continuous)
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, N)) (e a)
          (FundamentalGroup.map (e : C(A, B)) a l)) := fun l =>
    (FundamentalGroup.map_fundamentalGroupMulEquivOfPath (h : C(M, N)) γ _).trans
      (congrArg _ (fundamentalGroupMap_subtype_homeomorph h hAB a l))
  ext g
  constructor
  · rintro ⟨_, ⟨_, ⟨l, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (key l).symm⟩
  · rintro ⟨_, ⟨l', rfl⟩, rfl⟩
    obtain ⟨l, rfl⟩ := (bijective_fundamentalGroupMap_homeomorph e a).surjective l'
    exact ⟨_, ⟨_, ⟨l, rfl⟩, rfl⟩, key l⟩

/-- An interval bundle stays one after a homeomorphism of the total space. -/
theorem IsIBundle.comp_homeomorph {F : Type*} [TopologicalSpace F] {p : N → F} (hp : IsIBundle p)
    (h : M ≃ₜ N) : IsIBundle (p ∘ h) := by
  intro b
  obtain ⟨T, hT⟩ := hp b
  exact ⟨T.compHomeomorph h, hT⟩

/-- A homeomorphism carries irreducibility along. -/
private theorem isIrreducible_of_homeomorph (hirr : IsIrreducible M) (h : M ≃ₜ N) :
    IsIrreducible N := fun c hc => by
  obtain ⟨f, hf, ho, hS⟩ := hirr (h.symm ∘ c) (h.symm.isOpenEmbedding.comp hc)
  refine ⟨h ∘ f, h.isEmbedding.comp hf, ?_, ?_⟩
  · rw [Set.image_comp]
    exact h.isOpenMap _ ho
  · rw [Set.image_comp, hS]
    ext y
    simp

/-- **Reduction.**  The hyperbolisation theorem follows once every non-exceptional manifold in
the lowest universe carries a complete hyperbolic structure of finite volume on its interior. -/
theorem homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_of_forall
    (hmain : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 N)ᶜ)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (htori : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) :
    Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
      (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
        Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ := by
  have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
  let h : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let _ : ChartedSpace (EuclideanHalfSpace 3) (Shrink.{0} M) :=
    h.isLocalHomeomorph.chartedSpace h.surjective
  have : IsManifold (𝓡∂ 3) ∞ (Shrink.{0} M) :=
    Manifold.isManifold_chartedSpace h.isLocalHomeomorph h.surjective
      (Manifold.hasContMDiffTransitions_of_injective h.injective)
  have : T2Space (Shrink.{0} M) := h.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := h.symm.isEmbedding.secondCountableTopology
  have : CompactSpace (Shrink.{0} M) := h.compactSpace
  have : ConnectedSpace (Shrink.{0} M) := h.surjective.connectedSpace h.continuous
  have hB : h '' TopManifold.boundary 3 M = TopManifold.boundary 3 (Shrink.{0} M) :=
    TopManifold.image_boundary h
  have hor' : Manifold.IsOrientableB (𝓡∂ 3) (Shrink.{0} M) := by
    obtain ⟨o⟩ := hor
    obtain ⟨o', -⟩ := (Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
      (n := ∞) (by simp) o (Manifold.isLocalDiffeomorph_chartedSpace h.isLocalHomeomorph
        h.surjective (Manifold.hasContMDiffTransitions_of_injective h.injective)) h.surjective
      fun y z hyz => ⟨id, h.injective hyz, Filter.Eventually.of_forall fun _ => rfl,
        mdifferentiableAt_id, o.preservesAt_id y⟩).exists
    exact ⟨o'⟩
  let hbd : TopManifold.boundary 3 M ≃ₜ TopManifold.boundary 3 (Shrink.{0} M) :=
    (h.image _).trans (Homeomorph.setCongr hB)
  have htori' : HasToroidalBoundary (Shrink.{0} M) := by
    obtain ⟨k, ⟨e⟩⟩ := htori
    exact ⟨k, ⟨hbd.symm.trans e⟩⟩
  have hne' : (TopManifold.boundary 3 (Shrink.{0} M)).Nonempty := hB ▸ hne.image _
  have hinj' : IsPi1Injective (TopManifold.boundary 3 (Shrink.{0} M)) := by
    intro y
    obtain ⟨a, rfl⟩ := hbd.surjective y
    intro l₁ l₂ hl
    obtain ⟨m₁, rfl⟩ := (bijective_fundamentalGroupMap_homeomorph hbd a).surjective l₁
    obtain ⟨m₂, rfl⟩ := (bijective_fundamentalGroupMap_homeomorph hbd a).surjective l₂
    refine congrArg _ (hinj a ((bijective_fundamentalGroupMap_homeomorph h a).injective ?_))
    exact (fundamentalGroupMap_subtype_homeomorph h hB a m₁).trans
      (hl.trans (fundamentalGroupMap_subtype_homeomorph h hB a m₂).symm)
  have hperiph' : ∀ H : Subgroup (FundamentalGroup (Shrink.{0} M) (h x)),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 (Shrink.{0} M) (h x), ∃ K ∈ C, H ≤ K := by
    intro H ⟨f⟩
    let φ := MulEquiv.ofBijective _ (bijective_fundamentalGroupMap_homeomorph h x)
    obtain ⟨C, ⟨a, γ, rfl⟩, K, ⟨g, rfl⟩, hK⟩ := hperiph (H.comap φ.toMonoidHom)
      ⟨(((H.comap φ.toMonoidHom).equivMapOfInjective _ φ.injective).trans
        (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective φ.surjective H))).trans
        f⟩
    refine ⟨_, ⟨hbd a, γ.map h.continuous, rfl⟩, _, ⟨φ g, rfl⟩, ?_⟩
    refine le_of_le_of_eq ?_
      (congrArg (Subgroup.map _) (map_peripheralSubgroupB_homeomorph h hB a γ))
    rw [← Subgroup.map_comap_eq_self_of_surjective φ.surjective H]
    refine (Subgroup.map_mono hK).trans_eq ?_
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext z
    exact (map_mul φ _ _).trans (congrArg₂ _ (map_mul φ _ _) (map_inv φ g))
  by_cases hv : IsVirtuallyBoundary (Shrink.{0} M)
  · rcases product_or_kleinBundle_of_isVirtuallyBoundary hor' (isIrreducible_of_homeomorph hirr h) htori' hne'
      hinj' (h x) hperiph' hv with ⟨⟨e⟩⟩ | ⟨F, _, p, hF, hp⟩
    · exact Or.inl ⟨h.trans e⟩
    · exact Or.inr (Or.inl ⟨F, inferInstance, p ∘ h, hF, hp.comp_homeomorph h⟩)
  · obtain ⟨S, h1, h2, h3, h4⟩ := hmain (Shrink.{0} M) hor' (isIrreducible_of_homeomorph hirr h) htori' hne'
      hinj' (h x) hperiph' hv
    refine Or.inr (Or.inr ⟨⟨S.Γ, S.free, S.properlyDiscontinuous, ?_⟩, h1, h2, h3, h4⟩)
    refine ((h.image _).trans (Homeomorph.setCongr ?_)).trans S.homeomorph
    rw [Set.image_compl_eq h.bijective, hB]

end Manifold3

end
