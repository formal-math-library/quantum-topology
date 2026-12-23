/-
Cochains pushed forward along an embedding.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Cocycle

/-!
# Pushing cochains forward along an embedding

A cochain of a subspace, extended by zero to the simplices that leave it, pulls back to itself;
with a collapse of the subspace, a twisted cocycle that vanishes on the common part extends to a
cocycle that vanishes on the other piece.

## Main results

* `FarTopology.Rho.mem_vanishingCochains_image_iff`: vanishing on an image, by pulling back.
* `FarTopology.Rho.exists_cocycle_extension`: the extension of a relative cocycle.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rho

variable {V X Y : Type} [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y]
  {Γ : Type} [Group Γ] {e : C(V, X)} {n : ℕ}

/-- Pulling back along a composite. -/
theorem pullCochain_pullCochain {A : Type} (g : C(V, X)) (f : C(Y, V))
    (φ : singularCochain X A n) : pullCochain f (pullCochain g φ) = pullCochain (g.comp f) φ := rfl

/-- The pull back, as a map of right modules. -/
def pullLinear (g : C(V, X)) (n : ℕ) :
    singularCochain X (MonoidAlgebra ℂ Γ) n →ₗ[(MonoidAlgebra ℂ Γ)ᵐᵒᵖ]
      singularCochain V (MonoidAlgebra ℂ Γ) n where
  toFun := pullCochain g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Group Γ] in
/-- A cochain vanishes on the image of a set exactly when its pull back vanishes on the set. -/
theorem mem_vanishingCochains_image_iff (he : IsEmbedding e) {S : Set V}
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) n} :
    φ ∈ vanishingCochains (e '' S) n ↔ pullCochain e φ ∈ vanishingCochains S n := by
  refine ⟨fun h => pullCochain_mem_vanishingCochains e (mapsTo_image e S) h,
    fun h => mem_relativeCochains_iff_forall.2 fun σ hσ => ?_⟩
  have hr : ∀ t, toMap σ t ∈ range e := fun t => image_subset_range _ _ (hσ t)
  have hσ' : (TopCat.toSSet.map (TopCat.ofHom e)).app (op ⦋n⦌)
      (ofMap (liftThrough he (toMap σ) hr)) = σ := ext_toMap fun t => by
    show e (toMap (ofMap (liftThrough he (toMap σ) hr)) t) = _
    rw [toMap_ofMap]
    exact apply_liftThrough he _ hr t
  rw [← hσ']
  refine mem_relativeCochains_iff_forall.1 h _ fun t => ?_
  rw [toMap_ofMap]
  obtain ⟨v, hv, hve⟩ := hσ t
  rwa [← he.injective (hve.trans (apply_liftThrough he _ hr t).symm)]

/-- A cochain vanishes on the range exactly when its pull back is zero. -/
theorem mem_vanishingCochains_range_iff (he : IsEmbedding e)
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) n} :
    φ ∈ vanishingCochains (range e) n ↔ pullCochain e φ = 0 := by
  rw [← image_univ, mem_vanishingCochains_image_iff he]
  exact ⟨fun h => funext fun σ => mem_relativeCochains_iff_forall.1 h σ fun _ => trivial,
    fun h => mem_relativeCochains_iff_forall.2 fun σ _ => congrFun h σ⟩

/-- A cochain of the subspace, zero on the simplices that leave it. -/
def extendCochain (e : C(V, X)) (φ : singularCochain V (MonoidAlgebra ℂ Γ) n) :
    singularCochain X (MonoidAlgebra ℂ Γ) n :=
  Function.extend ((TopCat.toSSet.map (TopCat.ofHom e)).app (op ⦋n⦌)) φ fun _ => 0

/-- The extension pulls back to the cochain. -/
@[simp]
theorem pullCochain_extendCochain (he : IsEmbedding e)
    (φ : singularCochain V (MonoidAlgebra ℂ Γ) n) : pullCochain e (extendCochain e φ) = φ := by
  refine funext fun τ => Injective.extend_apply (fun σ σ' h => ext_toMap fun t => ?_) _ _ τ
  exact he.injective (congrArg (fun ρ => toMap ρ t) h)

/-- **Extension of relative cocycles** over the other piece of a collapse. -/
theorem exists_cocycle_extension {a : singularCochain X Γ 1} (ha : IsGroupCocycle a)
    (he : IsEmbedding e) {A B : Set X} (c : Collapse A B) (hA : range e = A) {S : Set V}
    (hS : e ⁻¹' B ⊆ S) {x : singularCochain V (MonoidAlgebra ℂ Γ) n}
    (hx : x ∈ vanishingCochains S n) (hδ : equivariantCoboundary (pullCochain e a) x = 0) :
    ∃ ψ : singularCochain X (MonoidAlgebra ℂ Γ) n, equivariantCoboundary a ψ = 0 ∧
      pullCochain e ψ = x ∧ ψ ∈ vanishingCochains B n := by
  subst hA
  obtain ⟨ψ, hψ, hψA, hψB⟩ := c.exists_extension ha (extendCochain e x)
    ((mem_vanishingCochains_range_iff he).2 <| by
      rw [← equivariantCoboundary_pullCochain, pullCochain_extendCochain he, hδ])
    (by
      rw [← image_preimage_eq_range_inter, mem_vanishingCochains_image_iff he,
        pullCochain_extendCochain he x]
      exact relativeCochains_le_of_subset hS n hx)
  refine ⟨ψ, hψ, ?_, hψB⟩
  have h : pullCochain e ψ - pullCochain e (extendCochain e x) = 0 :=
    (mem_vanishingCochains_range_iff he).1 hψA
  rwa [pullCochain_extendCochain he, sub_eq_zero] at h

end FarTopology.Rho

end
