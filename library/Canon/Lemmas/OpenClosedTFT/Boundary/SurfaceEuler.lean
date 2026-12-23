/-
The Euler characteristic of an open and closed connected part of a compact oriented surface.
-/
import Canon.Lemmas.Bordism.CompactSurface
import Canon.Lemmas.Bordism.EulerGenus
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.OpenClosedTFT.Boundary.ClopenPart
import Canon.AlgebraicTopology.EulerCharacteristic

/-!
# The Euler characteristic of a component of a compact oriented surface

Every component of a compact oriented smooth surface with boundary has Euler characteristic
`2 - 2 g - b` for a natural number `g`, where `b` is the number of components of the boundary
which lie in it.

## Main results

* `OpenClosedTFT.exists_genus_of_connected`: for a connected surface.
* `OpenClosedTFT.exists_genus_component`: for a component.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A connected compact oriented surface with `b` boundary circles has Euler characteristic
`2 - 2 g - b` for some `g`. -/
theorem exists_genus_of_connected [ConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S) :
    ∃ g : ℕ, AlgebraicTopology.eulerCharacteristic S =
      2 - 2 * (g : ℤ) - Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) := by
  obtain ⟨N, c, hc, hci, hco, hb⟩ := BordismB.exists_collar_of_compact o
  obtain ⟨W, ⟨e⟩⟩ := BordismB.exists_homeomorph_of_collar o N c hc hci hco hb
  have : ConnectedSpace W.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  obtain ⟨h, -⟩ := BordismB.eulerCharacteristic_eq_and_eq_zero_of_connectedSpace W
    (γ := BordismB.genus W (ConnectedComponents.mk x)) fun k => by
      rw [Subsingleton.elim k (ConnectedComponents.mk x)]
  set z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩ with hz
  have hmem : ∀ q, c (z, q) ∈ (𝓡∂ 2).boundary S := fun q => hb ▸ ⟨(z, q), rfl, rfl⟩
  have hκc : Continuous fun q : N.carrier => (⟨c (z, q), hmem q⟩ : (𝓡∂ 2).boundary S) :=
    (hc.contMDiff.continuous.comp (Continuous.prodMk_right z)).subtype_mk _
  let κ : N.carrier ≃ₜ (𝓡∂ 2).boundary S := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨fun q q' e' => (Prod.ext_iff.1
      (hci (congrArg Subtype.val e'))).2, fun ⟨y, hy⟩ => by
        rw [hb] at hy
        obtain ⟨⟨p, q⟩, hp, e'⟩ := hy
        refine ⟨q, Subtype.ext ?_⟩
        have : p = z := by
          apply Subtype.ext
          ext k
          fin_cases k
          exact hp
        subst this
        exact e'⟩) hκc
  refine ⟨BordismB.genus W (ConnectedComponents.mk x), ?_⟩
  rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e, h,
    ← Nat.card_congr κ.connectedComponentsEquiv, Nat.card_eq_fintype_card]

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The boundary components that lie in a component are the boundary components of that
component, as an open surface. -/
theorem card_boundaryComponents_eq [LocallyConnectedSpace S] (p : ConnectedComponents S)
    (U : TopologicalSpace.Opens S) (hU : (U : Set S) = ConnectedComponents.mk ⁻¹' {p}) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary U)) =
      Nat.card {k : ConnectedComponents ((𝓡∂ 2).boundary S) //
        (continuous_subtype_val : Continuous (Subtype.val : (𝓡∂ 2).boundary S → S)
          ).connectedComponentsMap k = p} := by
  set B := (𝓡∂ 2).boundary S
  let V : Set B := Subtype.val ⁻¹' (U : Set S)
  have hV : IsClopen V := by
    refine IsClopen.preimage ?_ continuous_subtype_val
    rw [hU]
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
    rw [connectedComponents_preimage_singleton]
    exact isClopen_connectedComponent
  have hiff : ∀ y : U, y ∈ (𝓡∂ 2).boundary U ↔ (y : S) ∈ B := fun y =>
    (show IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : U → S) y from
      Manifold.isLocalDiffeomorph_subtype_val U y).isBoundaryPoint_iff (by simp)
  let ψ : (𝓡∂ 2).boundary U ≃ₜ V :=
    { toFun := fun y => ⟨⟨y.1.1, (hiff y.1).1 y.2⟩, y.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.2⟩, (hiff _).2 y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _ }
  rw [Nat.card_congr ψ.connectedComponentsEquiv]
  refine Nat.card_congr (Equiv.ofBijective
    (fun k => ⟨(continuous_subtype_val : Continuous (Subtype.val : V → B)).connectedComponentsMap k,
      ?_⟩) ⟨fun k k' h => ?_, fun ⟨k, hk⟩ => ?_⟩)
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe k
    have h : (y.1 : S) ∈ (U : Set S) := y.2
    rw [hU] at h
    exact h
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe k
    obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe k'
    exact (mk_eq_mk_iff_of_isClopen hV).2 (Subtype.ext_iff.1 h)
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe k
    refine ⟨ConnectedComponents.mk ⟨y, ?_⟩, rfl⟩
    show (y : S) ∈ (U : Set S)
    rw [hU]
    exact hk

/-- **The Euler characteristic of a component.**  A component of a compact oriented surface has
Euler characteristic `2 - 2 g - b` for some `g`, where `b` is the number of the boundary circles
in it. -/
theorem exists_genus_component (o : Manifold.Orientation (𝓡∂ 2) S) (p : ConnectedComponents S) :
    ∃ g : ℕ, AlgebraicTopology.eulerCharacteristic
        (ConnectedComponents.mk ⁻¹' {p} : Set S) =
      2 - 2 * (g : ℤ) - Nat.card {k : ConnectedComponents ((𝓡∂ 2).boundary S) //
        (continuous_subtype_val : Continuous (Subtype.val : (𝓡∂ 2).boundary S → S)
          ).connectedComponentsMap k = p} := by
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe p
  subst hx
  have e := connectedComponents_preimage_singleton (x := x)
  have ho : IsOpen (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set S) := by
    rw [e]
    exact isOpen_connectedComponent
  set U : TopologicalSpace.Opens S := ⟨_, ho⟩ with hU
  have : CompactSpace U := isCompact_iff_compactSpace.1
    (show IsCompact (U : Set S) by
      show IsCompact (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set S)
      rw [e]; exact isClosed_connectedComponent.isCompact)
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1
    (show IsConnected (U : Set S) by
      show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set S)
      rw [e]; exact isConnected_connectedComponent)
  obtain ⟨g, hg⟩ := exists_genus_of_connected (o.restrictOpens U)
  exact ⟨g, hg.trans (by rw [card_boundaryComponents_eq _ U rfl])⟩

end OpenClosedTFT
