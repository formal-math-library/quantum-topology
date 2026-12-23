/-
The State Sum Property read through the splitting of Chekhov–Fock algebras along all the edges.
-/
import Canon.Lemmas.QuantumTrace.FaceSplit

/-!
# The State Sum Property through the splitting along the edges

Let a triangulated surface be glued from two triangulated surfaces, or from one, along boundary
edges.  Suppose that the elements of the Chekhov–Fock algebras under consideration are read
through the splitting maps `Skein.ChekhovFock.faceSplit`: each is the element whose splitting is
the image, under one linear map `φ` on every face, of a tensor over the faces given by a cut map
`ρ` of a module (in the application, the stated skein module of the surface, cut into those of
the faces).  If the cut map of the glued surface is the tensor product of the cut maps of the
pieces after a cut map `θ` along the glued edge, and `θ` of an element is a finite sum of
elements of the pieces, then the map of Chekhov–Fock algebras induced by the gluing sends the
element of the glued surface to the sum of the elements of the pieces.  This is the algebra of
the State Sum Property of the quantum trace.

## Main results

* `Surface.IdealTriangulation.Gluing.chekhovFockHom_eq_finsum`: the state sum for a gluing of
  two surfaces.
* `Surface.IdealTriangulation.SelfGluing.balancedHom_eq_finsum`: the state sum for a
  self-gluing.
-/

open scoped TensorProduct

namespace Surface.IdealTriangulation

open Skein

universe u v t

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type t}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E} {R : Type*} [CommRing R] {E' : Type*}

/-- A linear map commutes with a sum over a finite set. -/
private theorem map_finsum_mem_linear {A B ι : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] (g : A →ₗ[R] B) (f : ι → A) {s : Set ι} (hs : s.Finite) :
    g (∑ᶠ i ∈ s, f i) = ∑ᶠ i ∈ s, g (f i) :=
  g.toAddMonoidHom.map_finsum_mem f hs

/-- **The state sum for a gluing of two surfaces, through the splitting along the edges.**
Let `(S, T)` be glued from `(S₁, T₁)` and `(S₂, T₂)`.  Let `ρ`, `ρ₁`, `ρ₂` be linear maps from
modules `M`, `M₁`, `M₂` to the tensor powers of a module `N` over the faces of the three
triangulations, `θ : M → M₁ ⊗ M₂` a linear map and `φ` a linear map from `N` to the
Chekhov–Fock algebra of one triangle.  Let `x : M` be such that sorting the faces of `ρ x` by
piece gives `(ρ₁ ⊗ ρ₂) (θ x)`, and such that `θ x` is the sum of the `m₁ a ⊗ m₂ b` over a finite
set of pairs `(a, b)`.  If the splitting of `y` is `φ` on every face of `ρ x`, and those of the
`y₁ a` and `y₂ b` are `φ` on every face of `ρ₁ (m₁ a)` and `ρ₂ (m₂ b)`, then the map of
Chekhov–Fock algebras of the gluing sends `y` to the sum of the `y₁ a ⊗ y₂ b` over the same
pairs. -/
theorem Gluing.chekhovFockHom_eq_finsum (G : Gluing T₁ T₂ T) (w : Rˣ)
    {side' : Unit → Fin 3 → E'} (hs : Function.Injective (side' ()))
    {M M₁ M₂ N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N] [Module R N]
    (φ : N →ₗ[R] ChekhovFock R w side') (ρ : M →ₗ[R] ⨂[R] _ : F, N)
    (ρ₁ : M₁ →ₗ[R] ⨂[R] _ : F₁, N) (ρ₂ : M₂ →ₗ[R] ⨂[R] _ : F₂, N) (θ : M →ₗ[R] M₁ ⊗[R] M₂)
    {α β : Type*} {P : α × β → Prop} (hP : {q | P q}.Finite) (m₁ : α → M₁) (m₂ : β → M₂)
    {x : M} (hρ : G.faceTensorEquiv R N (ρ x) = TensorProduct.map ρ₁ ρ₂ (θ x))
    (hx : θ x = ∑ᶠ (q : α × β) (_ : P q), m₁ q.1 ⊗ₜ[R] m₂ q.2)
    {y : ChekhovFock R w T.side} {y₁ : α → ChekhovFock R w T₁.side}
    {y₂ : β → ChekhovFock R w T₂.side}
    (hy : ChekhovFock.faceSplit w T.side hs y = PiTensorProduct.map (fun _ => φ) (ρ x))
    (hy₁ : ∀ a, ChekhovFock.faceSplit w T₁.side hs (y₁ a) =
      PiTensorProduct.map (fun _ => φ) (ρ₁ (m₁ a)))
    (hy₂ : ∀ b, ChekhovFock.faceSplit w T₂.side hs (y₂ b) =
      PiTensorProduct.map (fun _ => φ) (ρ₂ (m₂ b))) :
    G.chekhovFockHom w y = ∑ᶠ (q : α × β) (_ : P q), y₁ q.1 ⊗ₜ[R] y₂ q.2 := by
  refine Gluing.map_faceSplit_injective (T₁ := T₁) (T₂ := T₂) w hs ?_
  rw [G.map_faceSplit_chekhovFockHom w hs, hy, G.faceTensorEquiv_map, hρ, hx]
  change _ = TensorProduct.map (ChekhovFock.faceSplit w T₁.side hs).toLinearMap
    (ChekhovFock.faceSplit w T₂.side hs).toLinearMap (∑ᶠ q ∈ {q | P q}, y₁ q.1 ⊗ₜ[R] y₂ q.2)
  change TensorProduct.map (PiTensorProduct.map fun _ => φ) (PiTensorProduct.map fun _ => φ)
    (TensorProduct.map ρ₁ ρ₂ (∑ᶠ q ∈ {q | P q}, m₁ q.1 ⊗ₜ[R] m₂ q.2)) = _
  rw [map_finsum_mem_linear _ _ hP, map_finsum_mem_linear _ _ hP, map_finsum_mem_linear _ _ hP]
  refine finsum_mem_congr rfl fun q _ => ?_
  simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, hy₁, hy₂]

/-- **The state sum for a self-gluing, through the splitting along the edges.**  Let `(S, T)`
be `(S₁, T₁)` with two boundary edges glued.  Let `ρ`, `ρ₁` be linear maps from modules `M`,
`M₁` to the tensor powers of a module `N` over the faces of the two triangulations,
`θ : M → M₁` a linear map and `φ` a linear map from `N` to the Chekhov–Fock algebra of one
triangle.  Let `x : M` be such that renaming the faces of `ρ x` gives `ρ₁ (θ x)`, and such that
`θ x` is the sum of the `m₁ a` over a finite set of indices `a`.  If the splitting of the
balanced element `y` is `φ` on every face of `ρ x`, and those of the balanced elements `y₁ a`
are `φ` on every face of `ρ₁ (m₁ a)`, then the map of balanced Chekhov–Fock algebras of the
self-gluing sends `y` to the sum of the `y₁ a` over the same indices. -/
theorem SelfGluing.balancedHom_eq_finsum (G : SelfGluing T₁ T) (w : Rˣ)
    {side' : Unit → Fin 3 → E'} (hs : Function.Injective (side' ()))
    {M M₁ N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid N] [Module R N]
    (φ : N →ₗ[R] ChekhovFock R w side') (ρ : M →ₗ[R] ⨂[R] _ : F, N)
    (ρ₁ : M₁ →ₗ[R] ⨂[R] _ : F₁, N) (θ : M →ₗ[R] M₁)
    {α : Type*} {P : α → Prop} (hP : {a | P a}.Finite) (m₁ : α → M₁)
    {x : M} (hρ : G.faceTensorEquiv R N (ρ x) = ρ₁ (θ x))
    (hx : θ x = ∑ᶠ (a : α) (_ : P a), m₁ a)
    {y : ChekhovFock.balanced (R := R) w T.side}
    {y₁ : α → ChekhovFock.balanced (R := R) w T₁.side}
    (hy : ChekhovFock.faceSplit w T.side hs (y : ChekhovFock R w T.side) =
      PiTensorProduct.map (fun _ => φ) (ρ x))
    (hy₁ : ∀ a, ChekhovFock.faceSplit w T₁.side hs (y₁ a : ChekhovFock R w T₁.side) =
      PiTensorProduct.map (fun _ => φ) (ρ₁ (m₁ a))) :
    G.balancedHom w y = ∑ᶠ (a : α) (_ : P a), y₁ a := by
  have hinj : Function.Injective fun z : ChekhovFock.balanced (R := R) w T₁.side =>
      ChekhovFock.faceSplit w T₁.side hs (z : ChekhovFock R w T₁.side) :=
    (ChekhovFock.faceSplit_injective w T₁.side hs T₁.side_surjective).comp
      Subtype.val_injective
  refine hinj ?_
  change ChekhovFock.faceSplit w T₁.side hs (G.balancedHom w y : ChekhovFock R w T₁.side) =
    ((ChekhovFock.faceSplit w T₁.side hs).toLinearMap.comp
      (ChekhovFock.balanced (R := R) w T₁.side).val.toLinearMap) (∑ᶠ a ∈ {a | P a}, y₁ a)
  rw [G.faceSplit_balancedHom w hs, hy, G.faceTensorEquiv_map, hρ, hx]
  change PiTensorProduct.map (fun _ => φ) (ρ₁ (∑ᶠ a ∈ {a | P a}, m₁ a)) = _
  rw [map_finsum_mem_linear _ _ hP, map_finsum_mem_linear _ _ hP, map_finsum_mem_linear _ _ hP]
  refine finsum_mem_congr rfl fun a _ => ?_
  exact (hy₁ a).symm

end Surface.IdealTriangulation
