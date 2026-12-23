/-
A linear equivalence of categories of representations that carries the regular representation
to the regular representation identifies the underlying spaces and the algebras.
-/
import Canon.Lemmas.QuasiHopf.Regular
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Comparing the underlying spaces along an equivalence

Let `Q`, `Q'` be quasi-bialgebras on finite-dimensional algebras `H`, `H'`, and let
`F : Rep Q ⥤ Rep Q'` be a functor.

* `Hopf.QuasiBialgebra.Rep.FiberComparison F`: an isomorphism of algebras `e : H ≃ H'` with
  linear isomorphisms `θ X : X ≃ F X` of the underlying spaces, natural in `X`, such that
  `θ X (h • x) = e h • θ X x`.
* `Hopf.QuasiBialgebra.Rep.fiberComparison F γ`: such a comparison, for a `k`-linear, full and
  faithful functor `F` and an isomorphism `γ` from the image of the regular representation of
  `H` to the regular representation of `H'`. The space of a representation `X` is the space
  of morphisms from the regular representation to `X`, which `F` and `γ` carry to the space
  of morphisms from the regular representation of `H'` to `F X`.
-/

open TensorProduct

namespace Hopf

namespace QuasiBialgebra

namespace Rep

universe u v

open CategoryTheory

variable {k : Type u} {H H' : Type v} [Field k] [Ring H] [Algebra k H] [Ring H'] [Algebra k H']
  {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'}

/-- A comparison of the underlying spaces along a functor `F` between categories of
representations: an isomorphism of algebras `e` and linear isomorphisms `θ X` from the space
of `X` to the space of `F X`, natural in `X`, that carry the action of `h` to the action of
`e h`. -/
structure FiberComparison (F : Rep Q ⥤ Rep Q') where
  /-- The isomorphism of the algebras. -/
  e : H ≃ₐ[k] H'
  /-- The isomorphisms of the underlying spaces. -/
  θ : ∀ X : Rep Q, X.V ≃ₗ[k] (F.obj X).V
  /-- The isomorphisms of the underlying spaces are natural. -/
  natural : ∀ {X Y : Rep Q} (f : X ⟶ Y) (x : X.V), (F.map f).1 (θ X x) = θ Y (f.1 x)
  /-- The isomorphisms of the underlying spaces carry the action of `h` to that of `e h`. -/
  equivariant : ∀ (X : Rep Q) (h : H) (x : X.V), θ X (X.ρ h x) = (F.obj X).ρ (e h) (θ X x)

section Construction

variable [Module.Finite k H] [Module.Finite k H'] (F : Rep Q ⥤ Rep Q') [F.Additive]
  [F.Linear k] (γ : F.obj (regular Q) ≅ regular Q')

/-- The comparison map of the underlying spaces: a vector `x` of `X` is a morphism from the
regular representation to `X`; its image under `F` is evaluated at the vector of
`F (regular)` that `γ` sends to the unit. -/
noncomputable def fiberMap (X : Rep Q) : X.V →ₗ[k] (F.obj X).V where
  toFun x := (F.map (ofVec x)).1 (γ.inv.1 (cyc Q'))
  map_add' x y := by rw [ofVec_add, F.map_add, add_val, LinearMap.add_apply]
  map_smul' c x := by
    rw [ofVec_smul, F.map_smul, smul_val, LinearMap.smul_apply]
    rfl

/-- The value of the comparison map. -/
theorem fiberMap_apply (X : Rep Q) (x : X.V) :
    fiberMap F γ X x = (F.map (ofVec x)).1 (γ.inv.1 (cyc Q')) := rfl

/-- The comparison map in terms of morphisms from the regular representation. -/
theorem fiberMap_eq (X : Rep Q) (x : X.V) :
    fiberMap F γ X x = homRegularEquiv (F.obj X) (γ.inv ≫ F.map (ofVec x)) := rfl

/-- The comparison maps are natural. -/
theorem fiberMap_natural {X Y : Rep Q} (f : X ⟶ Y) (x : X.V) :
    (F.map f).1 (fiberMap F γ X x) = fiberMap F γ Y (f.1 x) := by
  rw [fiberMap_apply, fiberMap_apply, ← ofVec_comp, F.map_comp]
  rfl

/-- The comparison map is bijective when `F` is full and faithful. -/
theorem fiberMap_bijective [F.Full] [F.Faithful] (X : Rep Q) :
    Function.Bijective (fiberMap F γ X) := by
  constructor
  · intro x y h
    rw [fiberMap_eq, fiberMap_eq] at h
    have h1 := (homRegularEquiv (F.obj X)).injective h
    have h2 := F.map_injective ((cancel_epi γ.inv).1 h1)
    exact (homRegularEquiv X).symm.injective h2
  · intro y
    refine ⟨(F.preimage (γ.hom ≫ (homRegularEquiv (F.obj X)).symm y)).1 (cyc Q), ?_⟩
    rw [fiberMap_eq, ofVec_val_cyc_eq, F.map_preimage, Iso.inv_hom_id_assoc,
      LinearEquiv.apply_symm_apply]

/-- The comparison of the algebras, as a linear map: `h` goes to the element whose right
multiplication on the regular representation of `H'` corresponds to the image under `F` of
right multiplication by `h`. -/
noncomputable def algMap : H →ₗ[k] H' :=
  (regularEquiv Q').symm.toLinearMap ∘ₗ γ.hom.1 ∘ₗ fiberMap F γ (regular Q) ∘ₗ
    (regularEquiv Q).toLinearMap

/-- The defining property of the comparison of the algebras. -/
theorem regularEquiv_algMap (h : H) :
    regularEquiv Q' (algMap F γ h) = γ.hom.1 (fiberMap F γ (regular Q) (regularEquiv Q h)) :=
  (regularEquiv Q').apply_symm_apply _

omit [F.Additive] [F.Linear k] in
/-- The isomorphism `γ` followed by its inverse is the identity on vectors. -/
theorem inv_val_hom_val (y : (F.obj (regular Q)).V) : γ.inv.1 (γ.hom.1 y) = y :=
  congrArg (fun f : F.obj (regular Q) ⟶ F.obj (regular Q) => f.1 y) γ.hom_inv_id

omit [F.Additive] [F.Linear k] in
/-- The inverse of `γ` followed by `γ` is the identity on vectors. -/
theorem hom_val_inv_val (y : (regular Q').V) : γ.hom.1 (γ.inv.1 y) = y :=
  congrArg (fun f : regular Q' ⟶ regular Q' => f.1 y) γ.inv_hom_id

/-- The comparison maps carry the action of `h` to the action of its image. -/
theorem fiberMap_ρ (X : Rep Q) (h : H) (x : X.V) :
    fiberMap F γ X (X.ρ h x) = (F.obj X).ρ (algMap F γ h) (fiberMap F γ X x) := by
  have h1 : fiberMap F γ X (X.ρ h x) =
      (F.map (ofVec x)).1 (fiberMap F γ (regular Q) (regularEquiv Q h)) := by
    rw [fiberMap_apply, ofVec_ρ, F.map_comp]
    rfl
  have h2 : (F.obj (regular Q)).ρ (algMap F γ h) (γ.inv.1 (cyc Q')) =
      fiberMap F γ (regular Q) (regularEquiv Q h) := by
    rw [← hom_comm, regular_ρ_cyc, regularEquiv_algMap, inv_val_hom_val]
  rw [h1, fiberMap_apply F γ X x, ← hom_comm, h2]

/-- The comparison of the algebras preserves the unit. -/
theorem algMap_one : algMap F γ 1 = 1 := by
  apply (regularEquiv Q').injective
  rw [regularEquiv_algMap, fiberMap_apply]
  change γ.hom.1 ((F.map (ofVec (cyc Q))).1 (γ.inv.1 (cyc Q'))) = cyc Q'
  rw [ofVec_cyc, F.map_id, id_val, LinearMap.id_apply, hom_val_inv_val]

/-- The comparison of the algebras preserves products. -/
theorem algMap_mul (g h : H) : algMap F γ (g * h) = algMap F γ g * algMap F γ h := by
  apply (regularEquiv Q').injective
  rw [regularEquiv_algMap, ← regular_ρ_apply, fiberMap_ρ, hom_comm, ← regularEquiv_algMap,
    regular_ρ_apply]

/-- The comparison of the algebras is bijective when `F` is full and faithful. -/
theorem algMap_bijective [F.Full] [F.Faithful] : Function.Bijective (algMap F γ) := by
  have hγ : Function.Bijective γ.hom.1 :=
    Function.bijective_iff_has_inverse.2
      ⟨γ.inv.1, inv_val_hom_val F γ, hom_val_inv_val F γ⟩
  exact (regularEquiv Q').symm.bijective.comp
    (hγ.comp ((fiberMap_bijective F γ (regular Q)).comp (regularEquiv Q).bijective))

/-- The comparison of the underlying spaces and of the algebras along a `k`-linear, full and
faithful functor that carries the regular representation to the regular representation. -/
noncomputable def fiberComparison [F.Full] [F.Faithful] : FiberComparison F where
  e := AlgEquiv.ofLinearEquiv (LinearEquiv.ofBijective (algMap F γ) (algMap_bijective F γ))
    (algMap_one F γ) (algMap_mul F γ)
  θ X := LinearEquiv.ofBijective (fiberMap F γ X) (fiberMap_bijective F γ X)
  natural f x := fiberMap_natural F γ f x
  equivariant X h x := fiberMap_ρ F γ X h x

end Construction

end Rep

end QuasiBialgebra

end Hopf
