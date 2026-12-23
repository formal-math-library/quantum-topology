import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic

/-!
# A complexity of compact surfaces

For a connected compact surface the complexity is the base two logarithm of the number of
homomorphisms of its fundamental group to `ℤ/2` plus the number of its boundary components, so
`β₁ + b`. The weight of a compact surface is the sum of the squares of the complexities of its
components: it is what decreases when a surface is compressed.

## Main definitions

* `Canon.homTwoCard`, `Canon.surfaceComplexity`, `Canon.surfaceWeight`.

## Main results

* `Canon.homTwoCard_le_of_surjective`: a map onto on fundamental groups does not raise the count.
* `Canon.surfaceWeight_of_connectedSpace`: the weight of a connected surface.
-/

noncomputable section

open Set Function Topology
open scoped Manifold

namespace Canon

/-- The number of homomorphisms from the fundamental group to `ℤ/2`, the largest over the base
points; for a path connected space it is the same at every base point. -/
def homTwoCard (X : Type*) [TopologicalSpace X] : ℕ :=
  ⨆ x : X, Nat.card (FundamentalGroup X x →* Multiplicative (ZMod 2))

/-- The complexity of a connected surface: the logarithm to base two of `homTwoCard` plus the
number of boundary components. -/
def surfaceComplexity (X : Type*) [TopologicalSpace X] : ℕ :=
  Nat.log 2 (homTwoCard X) + Nat.card (ConnectedComponents (manifoldBoundary 2 X))

/-- The weight of a surface: the sum over its components of the squares of their complexities. -/
def surfaceWeight (X : Type*) [TopologicalSpace X] : ℕ :=
  ∑ᶠ c : ConnectedComponents X, surfaceComplexity (ConnectedComponents.mk ⁻¹' {c}) ^ 2

/-- A chosen half-space atlas of a topological manifold. -/
@[implicit_reducible] def IsTopologicalManifoldWithBoundary.atlas {n : ℕ} [NeZero n]
    {X : Type*} [TopologicalSpace X] (h : IsTopologicalManifoldWithBoundary n X) :
    ChartedSpace (EuclideanHalfSpace n) X where
  atlas := range fun x => (h.exists_chart x).choose
  chartAt x := (h.exists_chart x).choose
  mem_chart_source x := (h.exists_chart x).choose_spec
  chart_mem_atlas x := mem_range_self x

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A topological surface is locally path connected. -/
theorem IsTopologicalManifoldWithBoundary.locallyPathConnectedSpace {n : ℕ} [NeZero n]
    (h : IsTopologicalManifoldWithBoundary n X) : LocallyPathConnectedSpace X :=
  letI := h.atlas
  locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ n)

/-- Every point of a topological manifold has arbitrarily small simply connected neighbourhoods. -/
theorem IsTopologicalManifoldWithBoundary.exists_isSimplyConnected_nhds {n : ℕ} [NeZero n]
    (h : IsTopologicalManifoldWithBoundary n X) (x : X) (O : Set X) (hO : O ∈ 𝓝 x) :
    ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U :=
  letI := h.atlas
  exists_isOpen_isSimplyConnected_subset (𝓡∂ n) x O hO

/-- For a path connected space the count is that at any base point. -/
theorem homTwoCard_eq [PathConnectedSpace X] (x : X) :
    homTwoCard X = Nat.card (FundamentalGroup X x →* Multiplicative (ZMod 2)) := by
  have e : ∀ y : X, Nat.card (FundamentalGroup X y →* Multiplicative (ZMod 2)) =
      Nat.card (FundamentalGroup X x →* Multiplicative (ZMod 2)) := fun y =>
    Nat.card_congr ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath y x)).monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2)))
  have : Nonempty X := ⟨x⟩
  simp only [homTwoCard, e, ciSup_const]

/-- A finitely generated group has finitely many homomorphisms to a finite group. -/
theorem finite_monoidHom_of_fg {G H : Type*} [Group G] [Group H] [Finite H] (hG : Group.FG G) :
    Finite (G →* H) := by
  obtain ⟨S, hS⟩ := Group.fg_def.1 hG
  refine Finite.of_injective (fun φ : G →* H => fun s : S => φ s) fun φ ψ h => ?_
  exact MonoidHom.eq_of_eqOn_dense hS fun s hs => congrFun h ⟨s, hs⟩

/-- The homomorphisms to `ℤ/2` of the group of a compact connected manifold are finitely many. -/
theorem IsTopologicalManifoldWithBoundary.finite_hom {n : ℕ} [NeZero n] [CompactSpace X]
    [PathConnectedSpace X] (h : IsTopologicalManifoldWithBoundary n X) (x : X) :
    Finite (FundamentalGroup X x →* Multiplicative (ZMod 2)) :=
  letI := h.atlas
  have := h.t2Space
  finite_monoidHom_of_fg (fundamentalGroup_fg (𝓡∂ n))

/-- The count is positive, the trivial homomorphism being one. -/
theorem one_le_homTwoCard [CompactSpace X] [PathConnectedSpace X]
    (h : IsTopologicalManifoldWithBoundary 2 X) : 1 ≤ homTwoCard X := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  have := h.finite_hom x
  rw [homTwoCard_eq x]
  exact Nat.card_pos

/-- A map that is onto on fundamental groups at one point does not raise the count. -/
theorem homTwoCard_le_of_surjective [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y))
    (x : X) (hfin : Finite (FundamentalGroup X x →* Multiplicative (ZMod 2)))
    (hf : Surjective (FundamentalGroup.map f x)) : homTwoCard Y ≤ homTwoCard X := by
  rw [homTwoCard_eq x, homTwoCard_eq (f x)]
  refine Nat.card_le_card_of_injective (fun φ => φ.comp (FundamentalGroup.map f x)) fun φ ψ h => ?_
  exact (MonoidHom.cancel_right hf).1 h

/-- A homeomorphism induces a bijection of fundamental groups. -/
theorem bijective_fundamentalGroup_map_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Bijective (FundamentalGroup.map (e : C(X, Y)) x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).fullyFaithfulFunctor
    |>.map_bijective _ _

/-- Homeomorphic spaces have the same count. -/
theorem homTwoCard_congr (e : X ≃ₜ Y) : homTwoCard X = homTwoCard Y :=
  Equiv.iSup_congr e.toEquiv fun x => (Nat.card_congr
    ((MulEquiv.ofBijective _
        (bijective_fundamentalGroup_map_homeomorph e x)).monoidHomCongrLeftEquiv
      (N := Multiplicative (ZMod 2)))).symm

/-- The number of components is invariant under homeomorphisms. -/
theorem natCard_connectedComponents_congr (e : X ≃ₜ Y) :
    Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) :=
  Nat.card_congr
    { toFun := e.continuous.connectedComponentsMap
      invFun := e.symm.continuous.connectedComponentsMap
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp [Continuous.connectedComponentsMap, Continuous.connectedComponentsLift_apply_coe]
      right_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp [Continuous.connectedComponentsMap, Continuous.connectedComponentsLift_apply_coe] }

/-- Homeomorphic surfaces have the same complexity. -/
theorem surfaceComplexity_congr (e : X ≃ₜ Y) : surfaceComplexity X = surfaceComplexity Y := by
  rw [surfaceComplexity, surfaceComplexity, homTwoCard_congr e,
    natCard_connectedComponents_congr ((e.image (manifoldBoundary 2 X)).trans
      (Homeomorph.setCongr (image_manifoldBoundary e)))]

/-- The weight of a connected surface is the square of its complexity. -/
theorem surfaceWeight_of_connectedSpace [ConnectedSpace X] :
    surfaceWeight X = surfaceComplexity X ^ 2 := by
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  have : Subsingleton (ConnectedComponents X) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [ConnectedComponents.coe_eq_coe']
    simp
  rw [surfaceWeight, finsum_eq_single _ (x : ConnectedComponents X)
    (fun c hc => absurd (Subsingleton.elim _ _) hc)]
  congr 1
  exact surfaceComplexity_congr ((Homeomorph.setCongr (Set.eq_univ_of_forall fun y =>
    (Subsingleton.elim _ _ : ConnectedComponents.mk y = (x : ConnectedComponents X)))).trans
      (Homeomorph.Set.univ X))

end Canon
