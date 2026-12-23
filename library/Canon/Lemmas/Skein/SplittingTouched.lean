/-
The splitting homomorphism is injective if it is so, with coefficients, for surfaces all of
whose components meet the glued edges.
-/
import Canon.Lemmas.Skein.SplittingSummand
import Canon.Lemmas.Surface.EdgeGluingComponents
import Canon.Lemmas.Surface.EdgeGluingRestrict
import Canon.Lemmas.Surface.PuncturedBorderedClopen

/-!
# Reduction of the splitting homomorphism to the touched components

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of the punctured bordered surface `S₀`.
The components of `S₀` that meet `a ∪ b`, one or two of them, form a part `X` of `S₀` that is
both open and closed; the rest `Y` of `S₀` is not changed by the gluing.  The part `X` is a
punctured bordered surface, `pr` restricts to an edge gluing of `X`, and the splitting
homomorphism of `pr` is the splitting homomorphism of this restriction tensored with the
identity of the stated skein module of `Y` (`Skein.IsSplittingHom.injective_of_isSummand`).

So the injectivity of all splitting homomorphisms follows from the injectivity, with
coefficients in an arbitrary module, of the splitting homomorphisms of the surfaces all of whose
components meet the two glued edges.

## Main statements

* `LinearMap.injective_of_rTensor_injective`: a linear map is injective if its tensor product
  with a module isomorphic to the ring is.
* `Skein.IsSplittingHom.injective_of_forall_touched`: the reduction.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function TopologicalSpace

universe u v

/-- A linear map `T` is injective as soon as `T ⊗ L` is injective for a module `L` that is
isomorphic to the ring of scalars. -/
theorem LinearMap.injective_of_rTensor_injective {R M N L : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    (e : L ≃ₗ[R] R) {T : M →ₗ[R] N} (h : Injective (T.rTensor L)) : Injective T := by
  intro m m' hmm
  have h1 : T.rTensor L (m ⊗ₜ[R] e.symm 1) = T.rTensor L (m' ⊗ₜ[R] e.symm 1) := by
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hmm]
  have h3 := congrArg (fun z => TensorProduct.rid R M (LinearMap.lTensor M e.toLinearMap z))
    (h h1)
  simpa using h3

namespace Skein

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type v} [CommRing R] {r : Rˣ} {a b : Set S₀}
  {pr : S₀ → S}

/-- **Untouched components cost coefficients only.**  Suppose that the splitting homomorphism
of every edge gluing of a punctured bordered surface all of whose components meet the two glued
edges is injective after the tensor product with an arbitrary module.  Then the splitting
homomorphism of every edge gluing of a punctured bordered surface is injective: the surface is
the disjoint union of the components that meet the glued edges and of the rest, which the
gluing does not change, and the splitting homomorphism is that of the first part tensored with
the identity of the stated skein module of the rest. -/
theorem IsSplittingHom.injective_of_forall_touched
    (H : ∀ (X₀ X : Type u) [TopologicalSpace X₀] [ChartedSpace (EuclideanHalfSpace 2) X₀]
      [IsManifold (𝓡∂ 2) ∞ X₀] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
      [IsManifold (𝓡∂ 2) ∞ X] (oX₀ : Manifold.Orientation (𝓡∂ 2) X₀)
      (oX : Manifold.Orientation (𝓡∂ 2) X) (a' b' : Set X₀) (pr' : X₀ → X)
      (θ' : StatedSkein oX R r →ₐ[R] StatedSkein oX₀ R r),
      Surface.IsPuncturedBordered oX₀ → IsSplittingHom a' b' pr' θ' →
      (∀ x : X₀, (connectedComponent x ∩ (a' ∪ b')).Nonempty) →
      ∀ (L : Type (max u v)) [AddCommGroup L] [Module R L],
        Function.Injective (θ'.toLinearMap.rTensor L))
    (hS₀ : Surface.IsPuncturedBordered o₀)
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r} (hθ : IsSplittingHom a b pr θ) :
    Function.Injective θ := by
  have hg := hθ.1
  have : LocallyConnectedSpace S₀ := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S₀
  have hXcl : IsClopen {x : S₀ | (connectedComponent x ∩ (a ∪ b)).Nonempty} :=
    isClopen_setOf_connectedComponent_inter_nonempty (a ∪ b)
  have hab : a ∪ b ⊆ {x : S₀ | (connectedComponent x ∩ (a ∪ b)).Nonempty} :=
    fun x hx => ⟨x, mem_connectedComponent, hx⟩
  by_cases hfull : {x : S₀ | (connectedComponent x ∩ (a ∪ b)).Nonempty} = univ
  · -- every component meets the glued edges
    have hcomp : ∀ x : S₀, (connectedComponent x ∩ (a ∪ b)).Nonempty := fun x =>
      (hfull ▸ mem_univ x : x ∈ {x : S₀ | (connectedComponent x ∩ (a ∪ b)).Nonempty})
    have h1 : Injective θ.toLinearMap :=
      LinearMap.injective_of_rTensor_injective ULift.moduleEquiv
        (H S₀ S o₀ o a b pr θ hS₀ hθ hcomp (ULift.{u} R))
    exact h1
  -- the touched part, its image and the rest
  let X : Opens S₀ := ⟨_, hXcl.isOpen⟩
  let Y : Opens S₀ := ⟨_, hXcl.compl.isOpen⟩
  have hX'cl := hg.isClopen_image_of_subset hXcl hab
  let X' : Opens S := ⟨_, hX'cl.isOpen⟩
  have hYne : (Y : Set S₀).Nonempty := nonempty_compl.2 hfull
  obtain ⟨xa, hxab, hxa⟩ := hg.1
  have hxaa : xa ∈ a := hxa ▸ mem_connectedComponentIn hxab
  have hXne : (X : Set S₀).Nonempty := ⟨xa, hab (Or.inl hxaa)⟩
  have hYd : Disjoint (Y : Set S₀) (a ∪ b) :=
    Set.disjoint_left.2 fun y hy hyab => hy (hab hyab)
  let prX : X → X' := fun x => ⟨pr x, mem_image_of_mem pr x.2⟩
  have hpb : Surface.IsPuncturedBordered (o₀.restrictOpens X) :=
    hS₀.restrictOpens_of_isClosed X hXcl.isClosed ⟨xa, hab (Or.inl hxaa), hxab⟩
  have hglue : Surface.IsEdgeGluing (o₀.restrictOpens X) (o.restrictOpens X')
      ((Subtype.val : X → S₀) ⁻¹' a) ((Subtype.val : X → S₀) ⁻¹' b) prX :=
    hg.restrictOpens (fun _ => rfl) (hg.preimage_image_of_subset hab) hab hpb
  obtain ⟨θX, hθX, -⟩ := hglue.existsUnique_isSplittingHom (R := R) (r := r)
  -- every component of the touched part meets the glued edges
  have hcompX : ∀ x : X, (connectedComponent x ∩
      ((Subtype.val : X → S₀) ⁻¹' a ∪ (Subtype.val : X → S₀) ⁻¹' b)).Nonempty := by
    intro x
    obtain ⟨y, hy, hyab⟩ := x.2
    have hsub : connectedComponent (x : S₀) ⊆ (X : Set S₀) :=
      isPreconnected_connectedComponent.subset_isClopen hXcl ⟨x, mem_connectedComponent, x.2⟩
    have hrange : connectedComponent (x : S₀) ⊆ range (Subtype.val : X → S₀) :=
      fun z hz => ⟨⟨z, hsub hz⟩, rfl⟩
    have hpre : IsPreconnected ((Subtype.val : X → S₀) ⁻¹' connectedComponent (x : S₀)) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.1
        ((image_preimage_eq_of_subset hrange).symm ▸ isPreconnected_connectedComponent)
    exact ⟨⟨y, hsub hy⟩, hpre.subset_connectedComponent mem_connectedComponent hy, hyab⟩
  -- the four summands
  obtain ⟨rX, hX⟩ := exists_isSummand_subtypeVal o₀ X hXcl.isClosed hXne
  obtain ⟨rY, hY⟩ := exists_isSummand_subtypeVal o₀ Y hXcl.compl.isClosed hYne
  obtain ⟨rX', hX'⟩ := exists_isSummand_subtypeVal o X' hX'cl.isClosed (hXne.image pr)
  obtain ⟨rY', hY'⟩ := hg.exists_isSummand_of_disjoint Y hXcl.compl.isClosed hYd hYne
  have hc : IsCompl (range (Subtype.val : X → S₀)) (range (Subtype.val : Y → S₀)) := by
    rw [Subtype.range_coe, Subtype.range_coe]
    exact isCompl_compl
  have hc' : IsCompl (range (Subtype.val : X' → S)) (range fun y : Y => pr y) := by
    have hr : (range fun y : Y => pr y) = pr '' (Y : Set S₀) := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, y.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
    rw [Subtype.range_coe, hr]
    exact hg.isCompl_image isCompl_compl hab
  exact IsSplittingHom.injective_of_isSummand hX hY hc hX' hY' hc' (fun _ => rfl)
    (fun _ => rfl) hθ hθX
    (H X X' (o₀.restrictOpens X) (o.restrictOpens X') _ _ prX θX hpb hθX hcompX
      (StatedSkein (o₀.restrictOpens Y) R r))

end Skein
