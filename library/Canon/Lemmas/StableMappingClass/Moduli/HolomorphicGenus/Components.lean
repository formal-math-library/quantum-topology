/-
The rank of the classes of maps to the circle of a compact Riemann surface, componentwise.
-/
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Topology.BruschlinskyTorsion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Classes of maps to the circle, componentwise

A compact Riemann surface has finitely many components, each open and closed, so its classes of
maps to the circle are the families of classes of the components.

## Main results

* `StableMappingClass.Moduli.finite_connectedComponents`
* `StableMappingClass.Moduli.exists_types_of_components`: the components have types
  `(g K, 0, 0)` and the rank is `2 ∑ g K`.
-/

open Bruschlinsky Set Module Topology

noncomputable section

namespace StableMappingClass.Moduli

section General

variable (X : Type*) [TopologicalSpace X]

/-- The classes of maps to the circle have no torsion. -/
theorem isTorsionFree_H1 : Module.IsTorsionFree ℤ (H1 X) := by
  refine Module.isTorsionFree_int_iff_isAddTorsionFree.2 (⟨fun n hn a b hab => ?_⟩)
  obtain ⟨u, rfl⟩ := cls_surjective a
  obtain ⟨v, rfl⟩ := cls_surjective b
  have h : cls ((u / v) ^ n) = 0 := by
    have : cls ((u / v) ^ n) = n • cls (u / v) := rfl
    rw [this, cls_div, nsmul_sub]
    exact sub_eq_zero.2 hab
  rw [← sub_eq_zero, ← cls_div, cls_eq_zero_iff]
  exact isNull_of_pow hn (cls_eq_zero_iff.1 h)

/-- The part of a space over a component. -/
abbrev componentPart (K : ConnectedComponents X) : Set X :=
  ConnectedComponents.mk ⁻¹' {K}

/-- The inclusion of the part over a component. -/
def componentIncl (K : ConnectedComponents X) : C(componentPart X K, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable [DiscreteTopology (ConnectedComponents X)]

/-- Functions continuous on each part glue. -/
theorem continuous_glue {Y : Type*} [TopologicalSpace Y]
    (f : ∀ K, C(componentPart X K, Y)) :
    Continuous fun x => f (ConnectedComponents.mk x) ⟨x, rfl⟩ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hU : componentPart X (ConnectedComponents.mk x) ∈ 𝓝 x :=
    ((isOpen_discrete _).preimage ConnectedComponents.continuous_coe).mem_nhds rfl
  refine ContinuousOn.continuousAt ?_ hU
  rw [continuousOn_iff_continuous_domRestrict]
  refine (f (ConnectedComponents.mk x)).continuous.congr ?_
  rintro ⟨y, hy⟩
  have key : ∀ (K K' : ConnectedComponents X) (_ : K = K') (h : y ∈ componentPart X K)
      (h' : y ∈ componentPart X K'), f K ⟨y, h⟩ = f K' ⟨y, h'⟩ := by
    rintro K _ rfl _ _
    rfl
  exact key _ _ (Eq.symm hy) hy rfl

/-- The classes of the whole space are the families of classes of the parts over components. -/
def componentsEquiv : H1 X ≃ₗ[ℤ] ∀ K : ConnectedComponents X, H1 (componentPart X K) :=
  LinearEquiv.ofBijective (LinearMap.pi fun K => pullback (componentIncl X K)) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      obtain ⟨u, rfl⟩ := cls_surjective a
      choose F hF using fun K => cls_eq_zero_iff.1 (by simpa using congrFun ha K)
      refine cls_eq_zero_iff.2 ⟨⟨_, continuous_glue X F⟩, fun x => ?_⟩
      exact hF _ ⟨x, rfl⟩
    · intro c
      choose u hu using fun K => cls_surjective (c K)
      refine ⟨cls ⟨_, continuous_glue X u⟩, funext fun K => ?_⟩
      rw [LinearMap.pi_apply, pullback_cls, ← hu K]
      congr 1
      ext ⟨y, hy⟩
      obtain rfl : ConnectedComponents.mk y = K := hy
      rfl

end General

universe u

variable (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

variable [CompactSpace X]

omit [RiemannSurface X] in
/-- A compact Riemann surface has finitely many components. -/
theorem finite_connectedComponents : Finite (ConnectedComponents X) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  infer_instance

/-- **Types and rank.**  Each component has a type `(g K, 0, 0)`, and the classes of maps to the
circle are finitely generated of rank twice the sum of the `g K`. -/
theorem exists_types_of_components : ∃ g : ConnectedComponents X → ℕ,
    (∀ K, Surface.IsOfType {x // ConnectedComponents.mk x = K} (g K) 0 0) ∧
      Module.Finite ℤ (H1 X) ∧ finrank ℤ (H1 X) = 2 * ∑ᶠ K, g K := by
  classical
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have := finite_connectedComponents X
  have := Fintype.ofFinite (ConnectedComponents X)
  have hone : ∀ K : ConnectedComponents X, ∃ g : ℕ,
      Surface.IsOfType (componentPart X K) g 0 0 ∧ Module.Finite ℤ (H1 (componentPart X K)) ∧
        finrank ℤ (H1 (componentPart X K)) = 2 * g := fun K => by
    let U : TopologicalSpace.Opens X :=
      ⟨componentPart X K, (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
    have hclosed : IsClosed (componentPart X K) :=
      (isClosed_discrete _).preimage ConnectedComponents.continuous_coe
    have : CompactSpace U := isCompact_iff_compactSpace.1 hclosed.isCompact
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    have : ConnectedSpace U := by
      refine isConnected_iff_connectedSpace.1 ?_
      show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    exact exists_isOfType_and_finrank_H1 U
  choose g hg hfin hrank using hone
  refine ⟨g, hg, Module.Finite.equiv (componentsEquiv X).symm, ?_⟩
  have hfree : ∀ K, Module.Free ℤ (H1 (componentPart X K)) := fun K => by
    have := isTorsionFree_H1 (componentPart X K)
    exact Module.free_of_finite_type_torsion_free'
  rw [(componentsEquiv X).finrank_eq, Module.finrank_pi_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ => hrank K

end StableMappingClass.Moduli
