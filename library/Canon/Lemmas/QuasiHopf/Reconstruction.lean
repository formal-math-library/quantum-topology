/-
A monoidal functor between categories of representations of quasi-bialgebras that is compared
with the identity on the underlying spaces gives a twist.
-/
import Canon.Lemmas.QuasiHopf.FiberComparison
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Reconstruction of a twist from a tensor equivalence

Let `Q`, `Q'` be quasi-bialgebras on finite-dimensional algebras `H`, `H'`, and let
`F : Rep Q ⥤ Rep Q'` be a monoidal functor with a comparison `(e, θ)` of the underlying
spaces (`Hopf.QuasiBialgebra.Rep.FiberComparison`). The tensorator of `F`, read through `θ`,
is a natural family of automorphisms of the spaces `X ⊗ Y`, hence the action of an
invertible element `J` of `H ⊗ H`. Then

* `Δ' (e h) = (e ⊗ e) (J⁻¹ * Δ h * J)`, because the tensorator commutes with the actions;
* `ε' (e h) = ε h` and `J` is a twist, by the unit axioms of `F`, once `θ` is rescaled so
  that it agrees with the unit morphism of `F` on the unit object;
* `(e ⊗ e ⊗ e) (Φ^J) = Φ'`, by the associativity axiom of `F`.

So `Q'` is isomorphic to the twist of `Q` by `J`:
`Hopf.QuasiBialgebra.Rep.FiberComparison.isTwistEquivalent`, and for a `k`-linear monoidal
equivalence that carries the regular representation to the regular representation
`Hopf.QuasiBialgebra.Rep.isTwistEquivalent_of_iso_regular`.
-/

open TensorProduct

namespace Hopf

namespace QuasiBialgebra

/-- Every twist `J` of a quasi-bialgebra has a twisted quasi-bialgebra: the same algebra and
counit, the comultiplication `x ↦ J⁻¹ * Δ x * J` and the twisted associator. -/
theorem exists_isTwistBy {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
    (Q : QuasiBialgebra k H) (J : (H ⊗[k] H)ˣ) (hJ : Q.IsTwist J) :
    ∃ QJ : QuasiBialgebra k H, Q.IsTwistBy J QJ :=
  ⟨{  comul := conjHom Q.comul J
      counit := Q.counit
      associator := Q.twistAssociator J
      comul_associator := twist_comul_associator Q.comul Q.associator J Q.comul_associator rfl
      pentagon := congrArg Units.val
        (twist_pentagon Q.comul Q.associator J Q.comul_associator Q.pentagon
          (Φ' := Q.twistAssociator J) rfl)
      counit_comul := twist_counit_comul Q.comul J Q.counit Q.counit_comul hJ.1
      comul_counit := twist_comul_counit Q.comul J Q.counit Q.comul_counit hJ.2
      counit_associator := twist_counit_associator Q.comul Q.associator J Q.counit
        Q.counit_comul Q.comul_counit Q.counit_associator hJ.1 hJ.2
        (Φ' := Q.twistAssociator J) rfl },
    hJ, rfl, fun _ => rfl, rfl⟩

namespace Rep

universe u v

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} {H H' : Type v} [Field k] [Ring H] [Algebra k H] [Ring H'] [Algebra k H']
  {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'} {F : Rep Q ⥤ Rep Q'}

namespace FiberComparison

variable (c : FiberComparison F)

/-- The comparison of the underlying spaces is a homomorphism of representations of `H`,
when `H` acts on the space of `F X` through `e`. -/
theorem isRepHom_θ (X : Rep Q) :
    IsRepHom X.ρ ((F.obj X).ρ.comp c.e.toAlgHom) (c.θ X).toLinearMap :=
  fun h => LinearMap.ext fun x => c.equivariant X h x

/-- The comparison of the underlying spaces carries the action of an element of `H ⊗ H` on
`X ⊗ Y` to the action of its image under `e ⊗ e`. -/
theorem congr_θ_extTensorRep (X Y : Rep Q) (s : H ⊗[k] H) (t : X.V ⊗[k] Y.V) :
    TensorProduct.congr (c.θ X) (c.θ Y) (extTensorRep X.ρ Y.ρ s t) =
      extTensorRep (F.obj X).ρ (F.obj Y).ρ
        (Algebra.TensorProduct.map c.e.toAlgHom c.e.toAlgHom s)
        (TensorProduct.congr (c.θ X) (c.θ Y) t) := by
  rw [← extTensorRep_comp]
  exact LinearMap.congr_fun (IsRepHom.extTensor (c.isRepHom_θ X) (c.isRepHom_θ Y) s) t

/-- The comparison of the underlying spaces carries the action of an element of
`H ⊗ H ⊗ H` on `(X ⊗ Y) ⊗ Z` to the action of its image under `e ⊗ e ⊗ e`. -/
theorem congr_θ_act₃ (X Y Z : Rep Q) (s : (H ⊗[k] H) ⊗[k] H)
    (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    TensorProduct.congr (TensorProduct.congr (c.θ X) (c.θ Y)) (c.θ Z)
        (act₃ X.ρ Y.ρ Z.ρ s t) =
      act₃ (F.obj X).ρ (F.obj Y).ρ (F.obj Z).ρ
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map c.e.toAlgHom c.e.toAlgHom)
          c.e.toAlgHom s)
        (TensorProduct.congr (TensorProduct.congr (c.θ X) (c.θ Y)) (c.θ Z) t) := by
  rw [← extTensorRep_comp]
  refine LinearMap.congr_fun (IsRepHom.extTensor (f := (TensorProduct.congr (c.θ X)
    (c.θ Y)).toLinearMap) (fun s' => LinearMap.ext fun t' => ?_) (c.isRepHom_θ Z) s) t
  exact c.congr_θ_extTensorRep X Y s' t'

/-- The comparison of the underlying spaces at a tensor product, on the tensor product of
the spaces. -/
noncomputable def θ₂ (X Y : Rep Q) : X.V ⊗[k] Y.V ≃ₗ[k] (F.obj (X ⊗ Y)).V := c.θ (X ⊗ Y)

/-- The comparison at a tensor product is natural. -/
theorem θ₂_natural {X Y X' Y' : Rep Q} (f : X ⟶ X') (g : Y ⟶ Y') (t : X.V ⊗[k] Y.V) :
    (F.map (f ⊗ₘ g)).1 (c.θ₂ X Y t) = c.θ₂ X' Y' (TensorProduct.map f.1 g.1 t) :=
  c.natural (f ⊗ₘ g) t

/-- The comparison at a tensor product carries the action of `h`, through `Δ h`, to the
action of `e h`. -/
theorem θ₂_equivariant (X Y : Rep Q) (h : H) (t : X.V ⊗[k] Y.V) :
    c.θ₂ X Y (extTensorRep X.ρ Y.ρ (Q.comul h) t) = (F.obj (X ⊗ Y)).ρ (c.e h) (c.θ₂ X Y t) :=
  c.equivariant (X ⊗ Y) h t

end FiberComparison

section Tensorator

variable (F) [F.Monoidal]

/-- The linear map under the tensorator of a monoidal functor, on the tensor product of the
spaces. -/
noncomputable def μV (X Y : Rep Q) : (F.obj X).V ⊗[k] (F.obj Y).V →ₗ[k] (F.obj (X ⊗ Y)).V :=
  (μ F X Y).1

/-- The linear map under the inverse of the tensorator of a monoidal functor. -/
noncomputable def δV (X Y : Rep Q) : (F.obj (X ⊗ Y)).V →ₗ[k] (F.obj X).V ⊗[k] (F.obj Y).V :=
  (δ F X Y).1

/-- The tensorator followed by its inverse is the identity on vectors. -/
theorem δV_μV (X Y : Rep Q) (z : (F.obj X).V ⊗[k] (F.obj Y).V) : δV F X Y (μV F X Y z) = z :=
  congrArg (fun f : F.obj X ⊗ F.obj Y ⟶ F.obj X ⊗ F.obj Y => f.1 z)
    (Functor.Monoidal.μ_δ F X Y)

/-- The inverse of the tensorator followed by the tensorator is the identity on vectors. -/
theorem μV_δV (X Y : Rep Q) (z : (F.obj (X ⊗ Y)).V) : μV F X Y (δV F X Y z) = z :=
  congrArg (fun f : F.obj (X ⊗ Y) ⟶ F.obj (X ⊗ Y) => f.1 z) (Functor.Monoidal.δ_μ F X Y)

/-- The tensorator is natural, on vectors. -/
theorem μV_natural {X Y X' Y' : Rep Q} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : (F.obj X).V ⊗[k] (F.obj Y).V) :
    μV F X' Y' (TensorProduct.map (F.map f).1 (F.map g).1 z) =
      (F.map (f ⊗ₘ g)).1 (μV F X Y z) :=
  congrArg (fun φ : F.obj X ⊗ F.obj Y ⟶ F.obj (X' ⊗ Y') => φ.1 z) (μ_natural F f g)

/-- The tensorator commutes with the actions, on vectors. -/
theorem μV_ρ (X Y : Rep Q) (a : H') (z : (F.obj X).V ⊗[k] (F.obj Y).V) :
    μV F X Y (extTensorRep (F.obj X).ρ (F.obj Y).ρ (Q'.comul a) z) =
      (F.obj (X ⊗ Y)).ρ a (μV F X Y z) :=
  hom_comm (μ F X Y) a z

/-- The linear map under the unit morphism of a monoidal functor, on scalars. -/
noncomputable def εV : k →ₗ[k] (F.obj (𝟙_ (Rep Q))).V := (ε F).1

/-- The unit morphism commutes with the actions, on scalars. -/
theorem εV_ρ (a : H') (r : k) :
    εV F (Q'.counit a * r) = (F.obj (𝟙_ (Rep Q))).ρ a (εV F r) :=
  hom_comm (ε F) a r

/-- The left unit axiom of a monoidal functor, on vectors. -/
theorem smul_eq_map_leftUnitor (X : Rep Q) (r : k) (y : (F.obj X).V) :
    r • y = (F.map (λ_ X).hom).1 (μV F (𝟙_ (Rep Q)) X (εV F r ⊗ₜ[k] y)) :=
  congrArg (fun φ : 𝟙_ (Rep Q') ⊗ F.obj X ⟶ F.obj X => φ.1 (r ⊗ₜ[k] y)) (left_unitality F X)

/-- The right unit axiom of a monoidal functor, on vectors. -/
theorem smul_eq_map_rightUnitor (X : Rep Q) (r : k) (y : (F.obj X).V) :
    r • y = (F.map (ρ_ X).hom).1 (μV F X (𝟙_ (Rep Q)) (y ⊗ₜ[k] εV F r)) :=
  congrArg (fun φ : F.obj X ⊗ 𝟙_ (Rep Q') ⟶ F.obj X => φ.1 (y ⊗ₜ[k] r)) (right_unitality F X)

/-- The associativity axiom of a monoidal functor, on vectors. -/
theorem μV_associativity (X Y Z : Rep Q)
    (z : ((F.obj X).V ⊗[k] (F.obj Y).V) ⊗[k] (F.obj Z).V) :
    (F.map (α_ X Y Z).hom).1
        (μV F (X ⊗ Y) Z (TensorProduct.map (μV F X Y) LinearMap.id z)) =
      μV F X (Y ⊗ Z) (TensorProduct.map LinearMap.id (μV F Y Z)
        (Q'.assocMap (F.obj X).ρ (F.obj Y).ρ (F.obj Z).ρ z)) :=
  congrArg (fun φ : (F.obj X ⊗ F.obj Y) ⊗ F.obj Z ⟶ F.obj (X ⊗ (Y ⊗ Z)) => φ.1 z)
    (associativity F X Y Z)

end Tensorator

namespace FiberComparison

variable (c : FiberComparison F) [F.Monoidal]

/-- The tensorator of `F` read through the comparison of the underlying spaces: an
endomorphism of the space `X ⊗ Y`. -/
noncomputable def twistMap (X Y : Rep Q) : X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V :=
  (c.θ₂ X Y).symm.toLinearMap ∘ₗ μV F X Y ∘ₗ (TensorProduct.congr (c.θ X) (c.θ Y)).toLinearMap

/-- The inverse of the tensorator of `F` read through the comparison of the underlying
spaces. -/
noncomputable def twistInv (X Y : Rep Q) : X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V :=
  (TensorProduct.congr (c.θ X) (c.θ Y)).symm.toLinearMap ∘ₗ δV F X Y ∘ₗ
    (c.θ₂ X Y).toLinearMap

/-- The tensorator of `F` on compared vectors. -/
theorem μV_congr_θ (X Y : Rep Q) (t : X.V ⊗[k] Y.V) :
    μV F X Y (TensorProduct.congr (c.θ X) (c.θ Y) t) = c.θ₂ X Y (c.twistMap X Y t) :=
  ((c.θ₂ X Y).apply_symm_apply _).symm

/-- `twistInv` is a left inverse of `twistMap`. -/
theorem twistInv_twistMap (X Y : Rep Q) (t : X.V ⊗[k] Y.V) :
    c.twistInv X Y (c.twistMap X Y t) = t := by
  simp only [twistInv, twistMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, δV_μV, LinearEquiv.symm_apply_apply]

/-- `twistInv` is a right inverse of `twistMap`. -/
theorem twistMap_twistInv (X Y : Rep Q) (t : X.V ⊗[k] Y.V) :
    c.twistMap X Y (c.twistInv X Y t) = t := by
  simp only [twistInv, twistMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, μV_δV, LinearEquiv.symm_apply_apply]

/-- The tensorator read through the comparison is natural in the two representations. -/
theorem twistMap_natural {X Y X' Y' : Rep Q} (f : X ⟶ X') (g : Y ⟶ Y') :
    TensorProduct.map f.1 g.1 ∘ₗ c.twistMap X Y =
      c.twistMap X' Y' ∘ₗ TensorProduct.map f.1 g.1 := by
  refine LinearMap.ext fun t => ?_
  have h1 : TensorProduct.map (F.map f).1 (F.map g).1
      (TensorProduct.congr (c.θ X) (c.θ Y) t) =
      TensorProduct.congr (c.θ X') (c.θ Y') (TensorProduct.map f.1 g.1 t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [c.natural]
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [twistMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.eq_symm_apply, ← θ₂_natural, LinearEquiv.apply_symm_apply, ← h1, μV_natural]

/-- The inverse of the tensorator read through the comparison is natural in the two
representations. -/
theorem twistInv_natural {X Y X' Y' : Rep Q} (f : X ⟶ X') (g : Y ⟶ Y') :
    TensorProduct.map f.1 g.1 ∘ₗ c.twistInv X Y =
      c.twistInv X' Y' ∘ₗ TensorProduct.map f.1 g.1 := by
  refine LinearMap.ext fun t => ?_
  have h := LinearMap.congr_fun (c.twistMap_natural f g) (c.twistInv X Y t)
  simp only [LinearMap.comp_apply] at h ⊢
  rw [twistMap_twistInv] at h
  rw [h, twistInv_twistMap]

section Twist

variable [Module.Finite k H]

/-- The tensorator read through the comparison is the action of one element of `H ⊗ H`. -/
theorem exists_twistElt :
    ∃ J : H ⊗[k] H, ∀ X Y : Rep Q, c.twistMap X Y = extTensorRep X.ρ Y.ρ J :=
  exists_extTensorRep_eq_of_natural Q c.twistMap fun f g => c.twistMap_natural f g

/-- The inverse of the tensorator read through the comparison is the action of one element
of `H ⊗ H`. -/
theorem exists_twistInvElt :
    ∃ K : H ⊗[k] H, ∀ X Y : Rep Q, c.twistInv X Y = extTensorRep X.ρ Y.ρ K :=
  exists_extTensorRep_eq_of_natural Q c.twistInv fun f g => c.twistInv_natural f g

/-- The element of `H ⊗ H` whose action is the tensorator read through the comparison. -/
noncomputable def twistElt : H ⊗[k] H := Classical.choose c.exists_twistElt

/-- The element of `H ⊗ H` whose action is the inverse of the tensorator read through the
comparison. -/
noncomputable def twistInvElt : H ⊗[k] H := Classical.choose c.exists_twistInvElt

/-- The tensorator read through the comparison is the action of `twistElt`. -/
theorem twistMap_eq (X Y : Rep Q) : c.twistMap X Y = extTensorRep X.ρ Y.ρ c.twistElt :=
  Classical.choose_spec c.exists_twistElt X Y

/-- The inverse of the tensorator read through the comparison is the action of
`twistInvElt`. -/
theorem twistInv_eq (X Y : Rep Q) : c.twistInv X Y = extTensorRep X.ρ Y.ρ c.twistInvElt :=
  Classical.choose_spec c.exists_twistInvElt X Y

/-- `twistInvElt` is a right inverse of `twistElt`. -/
theorem twistElt_mul_twistInvElt : c.twistElt * c.twistInvElt = 1 := by
  apply extTensorRep_regular_injective Q
  rw [map_mul, Module.End.mul_apply, ← twistMap_eq, ← twistInv_eq, twistMap_twistInv, map_one,
    Module.End.one_apply]

/-- `twistInvElt` is a left inverse of `twistElt`. -/
theorem twistInvElt_mul_twistElt : c.twistInvElt * c.twistElt = 1 := by
  apply extTensorRep_regular_injective Q
  rw [map_mul, Module.End.mul_apply, ← twistMap_eq, ← twistInv_eq, twistInv_twistMap, map_one,
    Module.End.one_apply]

/-- The invertible element of `H ⊗ H` whose action is the tensorator read through the
comparison. -/
noncomputable def twistUnit : (H ⊗[k] H)ˣ :=
  ⟨c.twistElt, c.twistInvElt, c.twistElt_mul_twistInvElt, c.twistInvElt_mul_twistElt⟩

/-- The tensorator commutes with the actions: `J * (e⁻¹ ⊗ e⁻¹) (Δ' (e h)) = Δ h * J`. -/
theorem twistElt_mul_comul (h : H) :
    c.twistElt * Algebra.TensorProduct.map c.e.symm.toAlgHom c.e.symm.toAlgHom
        (Q'.comul (c.e h)) = Q.comul h * c.twistElt := by
  apply extTensorRep_regular_injective Q
  have h1 : Algebra.TensorProduct.map c.e.toAlgHom c.e.toAlgHom
      (Algebra.TensorProduct.map c.e.symm.toAlgHom c.e.symm.toAlgHom (Q'.comul (c.e h))) =
      Q'.comul (c.e h) := by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    simp
  rw [map_mul, Module.End.mul_apply, ← twistMap_eq, map_mul, Module.End.mul_apply,
    ← twistMap_eq]
  simp only [twistMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [congr_θ_extTensorRep, h1, μV_ρ, LinearEquiv.symm_apply_eq, θ₂_equivariant,
    LinearEquiv.apply_symm_apply]

/-- The comparison of the underlying spaces at the unit object, on scalars. -/
noncomputable def θ₁ : k ≃ₗ[k] (F.obj (𝟙_ (Rep Q))).V := c.θ (𝟙_ (Rep Q))

omit [F.Monoidal] [Module.Finite k H] in
/-- The comparison at the unit object is not zero at `1`. -/
theorem θ₁_one_ne_zero : c.θ₁ 1 ≠ 0 := fun h =>
  one_ne_zero (c.θ₁.injective (h.trans (map_zero c.θ₁).symm))

omit [Module.Finite k H] in
/-- If the comparison agrees at the unit object with the unit morphism of `F`, the
isomorphism of the algebras preserves the counit: `ε' (e h) = ε h`. -/
theorem counit_e (hunit : c.θ₁ 1 = εV F 1) (h : H) : Q'.counit (c.e h) = Q.counit h := by
  have h1 : c.θ₁ (Q.counit h * 1) = (F.obj (𝟙_ (Rep Q))).ρ (c.e h) (c.θ₁ 1) :=
    c.equivariant (𝟙_ (Rep Q)) h (1 : k)
  rw [hunit, ← εV_ρ, ← smul_eq_mul, map_smul, ← smul_eq_mul, map_smul, ← hunit] at h1
  exact (smul_left_injective k c.θ₁_one_ne_zero h1).symm

/-- If the comparison agrees at the unit object with the unit morphism of `F`, then
`(ε ⊗ id) J = 1`, by the left unit axiom of `F`. -/
theorem counit_left_twistElt (hunit : c.θ₁ 1 = εV F 1) :
    Algebra.TensorProduct.lid k H
      (Algebra.TensorProduct.map Q.counit (AlgHom.id k H) c.twistElt) = 1 := by
  apply regular_ρ_injective Q
  apply (c.θ (regular Q)).injective
  have h1 := LinearMap.congr_fun
    (Q.lid_comp_extTensorRep_trivialRep (regular Q).ρ c.twistElt) ((1 : k) ⊗ₜ[k] cyc Q)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul]
    at h1
  have h2 : c.twistMap (𝟙_ (Rep Q)) (regular Q) ((1 : k) ⊗ₜ[k] cyc Q) =
      extTensorRep Q.trivialRep (regular Q).ρ c.twistElt ((1 : k) ⊗ₜ[k] cyc Q) :=
    LinearMap.congr_fun (c.twistMap_eq (𝟙_ (Rep Q)) (regular Q)) _
  have h3 : (F.map (λ_ (regular Q)).hom).1 (c.θ₂ (𝟙_ (Rep Q)) (regular Q)
      (c.twistMap (𝟙_ (Rep Q)) (regular Q) ((1 : k) ⊗ₜ[k] cyc Q))) =
      c.θ (regular Q) (TensorProduct.lid k (regular Q).V
        (c.twistMap (𝟙_ (Rep Q)) (regular Q) ((1 : k) ⊗ₜ[k] cyc Q))) :=
    c.natural (λ_ (regular Q)).hom _
  have h4 : μV F (𝟙_ (Rep Q)) (regular Q) (c.θ₁ 1 ⊗ₜ[k] c.θ (regular Q) (cyc Q)) =
      c.θ₂ (𝟙_ (Rep Q)) (regular Q)
        (c.twistMap (𝟙_ (Rep Q)) (regular Q) ((1 : k) ⊗ₜ[k] cyc Q)) :=
    c.μV_congr_θ (𝟙_ (Rep Q)) (regular Q) ((1 : k) ⊗ₜ[k] cyc Q)
  have h5 := smul_eq_map_leftUnitor F (regular Q) 1 (c.θ (regular Q) (cyc Q))
  rw [one_smul, ← hunit, h4, h3, h2, h1] at h5
  rw [← h5, map_one, Module.End.one_apply]

/-- If the comparison agrees at the unit object with the unit morphism of `F`, then
`(id ⊗ ε) J = 1`, by the right unit axiom of `F`. -/
theorem counit_right_twistElt (hunit : c.θ₁ 1 = εV F 1) :
    Algebra.TensorProduct.rid k k H
      (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit c.twistElt) = 1 := by
  apply regular_ρ_injective Q
  apply (c.θ (regular Q)).injective
  have h1 := LinearMap.congr_fun
    (Q.rid_comp_extTensorRep_trivialRep (regular Q).ρ c.twistElt) (cyc Q ⊗ₜ[k] (1 : k))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul]
    at h1
  have h2 : c.twistMap (regular Q) (𝟙_ (Rep Q)) (cyc Q ⊗ₜ[k] (1 : k)) =
      extTensorRep (regular Q).ρ Q.trivialRep c.twistElt (cyc Q ⊗ₜ[k] (1 : k)) :=
    LinearMap.congr_fun (c.twistMap_eq (regular Q) (𝟙_ (Rep Q))) _
  have h3 : (F.map (ρ_ (regular Q)).hom).1 (c.θ₂ (regular Q) (𝟙_ (Rep Q))
      (c.twistMap (regular Q) (𝟙_ (Rep Q)) (cyc Q ⊗ₜ[k] (1 : k)))) =
      c.θ (regular Q) (TensorProduct.rid k (regular Q).V
        (c.twistMap (regular Q) (𝟙_ (Rep Q)) (cyc Q ⊗ₜ[k] (1 : k)))) :=
    c.natural (ρ_ (regular Q)).hom _
  have h4 : μV F (regular Q) (𝟙_ (Rep Q)) (c.θ (regular Q) (cyc Q) ⊗ₜ[k] c.θ₁ 1) =
      c.θ₂ (regular Q) (𝟙_ (Rep Q))
        (c.twistMap (regular Q) (𝟙_ (Rep Q)) (cyc Q ⊗ₜ[k] (1 : k))) :=
    c.μV_congr_θ (regular Q) (𝟙_ (Rep Q)) (cyc Q ⊗ₜ[k] (1 : k))
  have h5 := smul_eq_map_rightUnitor F (regular Q) 1 (c.θ (regular Q) (cyc Q))
  rw [one_smul, ← hunit, h4, h3, h2, h1] at h5
  rw [← h5, map_one, Module.End.one_apply]

/-- The comparison of the underlying spaces at `(X ⊗ Y) ⊗ Z`, on the tensor product of the
spaces. -/
noncomputable def θ₃ₗ (X Y Z : Rep Q) :
    (X.V ⊗[k] Y.V) ⊗[k] Z.V ≃ₗ[k] (F.obj ((X ⊗ Y) ⊗ Z)).V := c.θ ((X ⊗ Y) ⊗ Z)

/-- The comparison of the underlying spaces at `X ⊗ (Y ⊗ Z)`, on the tensor product of the
spaces. -/
noncomputable def θ₃ᵣ (X Y Z : Rep Q) :
    X.V ⊗[k] (Y.V ⊗[k] Z.V) ≃ₗ[k] (F.obj (X ⊗ (Y ⊗ Z))).V := c.θ (X ⊗ (Y ⊗ Z))

omit [F.Monoidal] [Module.Finite k H] in
/-- The comparison is natural with respect to the associativity constraint. -/
theorem θ₃_natural (X Y Z : Rep Q) (w : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    (F.map (α_ X Y Z).hom).1 (c.θ₃ₗ X Y Z w) = c.θ₃ᵣ X Y Z (Q.assocMap X.ρ Y.ρ Z.ρ w) :=
  c.natural (α_ X Y Z).hom w

/-- The tensorator at `(X ⊗ Y, Z)` on compared vectors is the action of `(Δ ⊗ id) J`. -/
theorem μV_θ₂_left (X Y Z : Rep Q) (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    μV F (X ⊗ Y) Z (TensorProduct.congr (c.θ₂ X Y) (c.θ Z) t) =
      c.θ₃ₗ X Y Z (act₃ X.ρ Y.ρ Z.ρ
        (Algebra.TensorProduct.map Q.comul (AlgHom.id k H) c.twistElt) t) :=
  (c.μV_congr_θ (X ⊗ Y) Z t).trans (congrArg (c.θ₃ₗ X Y Z) (LinearMap.congr_fun
    ((c.twistMap_eq (X ⊗ Y) Z).trans (Q.extTensorRep_tensorRep_left X.ρ Y.ρ Z.ρ c.twistElt)) t))

/-- The tensorator at `(X, Y ⊗ Z)` on compared vectors is the action of `J` on the space of
`X` and the space of `Y ⊗ Z`. -/
theorem μV_θ₂_right (X Y Z : Rep Q) (t : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    μV F X (Y ⊗ Z) (TensorProduct.congr (c.θ X) (c.θ₂ Y Z) t) =
      c.θ₃ᵣ X Y Z (extTensorRep X.ρ (Q.tensorRep Y.ρ Z.ρ) c.twistElt t) :=
  (c.μV_congr_θ X (Y ⊗ Z) t).trans (congrArg (c.θ₃ᵣ X Y Z) (LinearMap.congr_fun
    (c.twistMap_eq X (Y ⊗ Z)) t))

/-- The associator of `Q'` carried to `H ⊗ H ⊗ H` by the inverse of `e`. -/
noncomputable def assocElt : (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map (Algebra.TensorProduct.map c.e.symm.toAlgHom c.e.symm.toAlgHom)
    c.e.symm.toAlgHom Q'.associator.val

omit [F.Monoidal] [Module.Finite k H] in
/-- The image under `e ⊗ e ⊗ e` of `assocElt` is the associator of `Q'`. -/
theorem map_e_assocElt :
    Algebra.TensorProduct.map (Algebra.TensorProduct.map c.e.toAlgHom c.e.toAlgHom)
      c.e.toAlgHom c.assocElt = Q'.associator.val := by
  rw [assocElt, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp]
  simp

/-- The associativity axiom of `F`, read through the comparison, as an identity of actions
on `(X ⊗ Y) ⊗ Z`. -/
theorem act₃_associator_mul_twistElt (X Y Z : Rep Q) (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    act₃ X.ρ Y.ρ Z.ρ (Q.associator.val *
        Algebra.TensorProduct.map Q.comul (AlgHom.id k H) c.twistElt *
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) c.twistElt) t =
      act₃ X.ρ Y.ρ Z.ρ (comulLast H Q.comul c.twistElt *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) c.twistElt * c.assocElt) t := by
  -- the left side of the associativity axiom
  have hA1 : ∀ w : (X.V ⊗[k] Y.V) ⊗[k] Z.V,
      TensorProduct.map (μV F X Y) LinearMap.id
        (TensorProduct.congr (TensorProduct.congr (c.θ X) (c.θ Y)) (c.θ Z) w) =
      TensorProduct.congr (c.θ₂ X Y) (c.θ Z)
        (act₃ X.ρ Y.ρ Z.ρ ((Algebra.TensorProduct.includeLeft :
          H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) c.twistElt) w) := by
    intro w
    rw [← map_extTensorRep_id, ← c.twistMap_eq]
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => simp [c.μV_congr_θ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hA : (F.map (α_ X Y Z).hom).1 (μV F (X ⊗ Y) Z (TensorProduct.map (μV F X Y)
        LinearMap.id (TensorProduct.congr (TensorProduct.congr (c.θ X) (c.θ Y)) (c.θ Z) t))) =
      c.θ₃ᵣ X Y Z ((TensorProduct.assoc k X.V Y.V Z.V)
        (act₃ X.ρ Y.ρ Z.ρ (Q.associator.val *
          Algebra.TensorProduct.map Q.comul (AlgHom.id k H) c.twistElt *
          (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
            c.twistElt) t)) := by
    rw [hA1, μV_θ₂_left, θ₃_natural, map_mul, map_mul]
    rfl
  -- the right side of the associativity axiom
  have hB1 : Q'.assocMap (F.obj X).ρ (F.obj Y).ρ (F.obj Z).ρ
        (TensorProduct.congr (TensorProduct.congr (c.θ X) (c.θ Y)) (c.θ Z) t) =
      TensorProduct.congr (c.θ X) (TensorProduct.congr (c.θ Y) (c.θ Z))
        ((TensorProduct.assoc k X.V Y.V Z.V) (act₃ X.ρ Y.ρ Z.ρ c.assocElt t)) := by
    have h := c.congr_θ_act₃ X Y Z c.assocElt t
    rw [c.map_e_assocElt] at h
    rw [assocMap, LinearMap.comp_apply, ← h]
    generalize act₃ X.ρ Y.ρ Z.ρ c.assocElt t = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x z =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hB2 : ∀ w : X.V ⊗[k] (Y.V ⊗[k] Z.V),
      TensorProduct.map LinearMap.id (μV F Y Z)
        (TensorProduct.congr (c.θ X) (TensorProduct.congr (c.θ Y) (c.θ Z)) w) =
      TensorProduct.congr (c.θ X) (c.θ₂ Y Z)
        (TensorProduct.map LinearMap.id (extTensorRep Y.ρ Z.ρ c.twistElt) w) := by
    intro w
    rw [← c.twistMap_eq]
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => simp [c.μV_congr_θ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hB : μV F X (Y ⊗ Z) (TensorProduct.map LinearMap.id (μV F Y Z)
        (Q'.assocMap (F.obj X).ρ (F.obj Y).ρ (F.obj Z).ρ
          (TensorProduct.congr (TensorProduct.congr (c.θ X) (c.θ Y)) (c.θ Z) t))) =
      c.θ₃ᵣ X Y Z ((TensorProduct.assoc k X.V Y.V Z.V)
        (act₃ X.ρ Y.ρ Z.ρ (comulLast H Q.comul c.twistElt *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
            (AlgHom.id k H) c.twistElt * c.assocElt) t)) := by
    rw [hB1, hB2, μV_θ₂_right, map_mul, map_mul]
    have h1 := LinearMap.congr_fun
      (map_id_extTensorRep_comp_assoc X.ρ Y.ρ Z.ρ c.twistElt) (act₃ X.ρ Y.ρ Z.ρ c.assocElt t)
    have h2 := LinearMap.congr_fun
      (Q.assoc_comp_extTensorRep_comulLast X.ρ Y.ρ Z.ρ c.twistElt)
      (act₃ X.ρ Y.ρ Z.ρ (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) c.twistElt)
        (act₃ X.ρ Y.ρ Z.ρ c.assocElt t))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
    rw [h1, ← h2]
    rfl
  have key := (hA.symm.trans (μV_associativity F X Y Z _)).trans hB
  exact (TensorProduct.assoc k X.V Y.V Z.V).injective ((c.θ₃ᵣ X Y Z).injective key)

/-- The associativity axiom of `F`, read through the comparison:
`Φ * (Δ ⊗ id) J * (J ⊗ 1) = (id ⊗ Δ) J * (1 ⊗ J) * (e⁻¹ ⊗ e⁻¹ ⊗ e⁻¹) Φ'`. -/
theorem associator_mul_twistElt :
    Q.associator.val * Algebra.TensorProduct.map Q.comul (AlgHom.id k H) c.twistElt *
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) c.twistElt =
      comulLast H Q.comul c.twistElt *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) c.twistElt * c.assocElt :=
  act₃_regular_injective Q (c.act₃_associator_mul_twistElt (regular Q) (regular Q) (regular Q) _)

/-- The twisted associator for the invertible element `J` is the associator of `Q'` carried
to `H ⊗ H ⊗ H` by the inverse of `e`. -/
theorem twistAssociator_twistUnit : (Q.twistAssociator c.twistUnit).val = c.assocElt := by
  have h := c.associator_mul_twistElt
  have h1 : (Units.map (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
      (AlgHom.id k H)).toMonoidHom c.twistUnit).val =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H) c.twistElt := rfl
  have h2 : (Units.map (comulLast H Q.comul).toMonoidHom c.twistUnit).val =
      comulLast H Q.comul c.twistElt := rfl
  have h3 : (Units.map (Algebra.TensorProduct.map Q.comul
      (AlgHom.id k H)).toMonoidHom c.twistUnit).val =
      Algebra.TensorProduct.map Q.comul (AlgHom.id k H) c.twistElt := rfl
  have h4 : (Units.map (Algebra.TensorProduct.includeLeft :
      H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom c.twistUnit).val =
      (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) c.twistElt := rfl
  rw [← h1, ← h2, ← h3, ← h4] at h
  rw [twistAssociator, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc,
    mul_assoc, mul_assoc, ← mul_assoc Q.associator.val, h, mul_assoc (Units.val _) (Units.val _)
    c.assocElt, Units.inv_mul_cancel_left, Units.inv_mul_cancel_left]

/-- If the comparison agrees at the unit object with the unit morphism of `F`, the
quasi-bialgebra `Q'` is isomorphic to the twist of `Q` by the invertible element `J`. -/
theorem isTwistEquivalent_of_unit (hunit : c.θ₁ 1 = εV F 1) : Q.IsTwistEquivalent Q' := by
  have hJ : Q.IsTwist c.twistUnit := ⟨c.counit_left_twistElt hunit, c.counit_right_twistElt hunit⟩
  obtain ⟨QJ, hQJ⟩ := Q.exists_isTwistBy c.twistUnit hJ
  refine ⟨c.twistUnit, QJ, c.e, hQJ, fun x => ?_, fun x => ?_, ?_⟩
  · have h1 : Algebra.TensorProduct.map c.e.toAlgHom c.e.toAlgHom
        (Algebra.TensorProduct.map c.e.symm.toAlgHom c.e.symm.toAlgHom (Q'.comul (c.e x))) =
        Q'.comul (c.e x) := by
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
      simp
    have h2 : Algebra.TensorProduct.map c.e.symm.toAlgHom c.e.symm.toAlgHom
        (Q'.comul (c.e x)) = c.twistUnit⁻¹.val * Q.comul x * c.twistUnit.val := by
      have h : c.twistUnit.val * Algebra.TensorProduct.map c.e.symm.toAlgHom
          c.e.symm.toAlgHom (Q'.comul (c.e x)) = Q.comul x * c.twistUnit.val :=
        c.twistElt_mul_comul x
      rw [mul_assoc, ← h, Units.inv_mul_cancel_left]
    rw [hQJ.2.2.1, ← h2]
    exact h1.symm
  · rw [hQJ.2.1]
    exact c.counit_e hunit x
  · rw [hQJ.2.2.2, twistAssociator_twistUnit]
    exact c.map_e_assocElt

end Twist

omit [F.Monoidal] in
/-- A comparison of the underlying spaces rescaled by a non-zero scalar. -/
noncomputable def smul (a : k) (ha : a ≠ 0) : FiberComparison F where
  e := c.e
  θ X := (c.θ X).trans (LinearEquiv.smulOfNeZero k (F.obj X).V a ha)
  natural f x := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, map_smul, c.natural]
  equivariant X h x := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, map_smul,
      c.equivariant]

include c in
/-- A comparison of the underlying spaces can be rescaled so that it agrees at the unit
object with the unit morphism of the monoidal functor. -/
theorem exists_unit : ∃ c' : FiberComparison F, c'.θ₁ 1 = εV F 1 := by
  obtain ⟨a, h1⟩ : ∃ a : k, εV F a = c.θ₁ 1 :=
    ⟨(η F).1 (c.θ₁ 1), congrArg (fun φ : F.obj (𝟙_ (Rep Q)) ⟶ F.obj (𝟙_ (Rep Q)) =>
      φ.1 (c.θ₁ 1)) (Functor.Monoidal.η_ε F)⟩
  have ha : a ≠ 0 := fun h0 => c.θ₁_one_ne_zero (by rw [← h1, h0, map_zero])
  refine ⟨c.smul a⁻¹ (inv_ne_zero ha), ?_⟩
  have h2 : εV F a = a • εV F 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  change a⁻¹ • c.θ₁ 1 = εV F 1
  rw [← h1, h2, smul_smul, inv_mul_cancel₀ ha, one_smul]

include c in
/-- A monoidal functor between the categories of representations of two quasi-bialgebras,
with a comparison of the underlying spaces, makes the second quasi-bialgebra isomorphic to a
twist of the first. -/
theorem isTwistEquivalent [Module.Finite k H] : Q.IsTwistEquivalent Q' := by
  obtain ⟨c', h⟩ := c.exists_unit
  exact c'.isTwistEquivalent_of_unit h

end FiberComparison

/-- A `k`-linear monoidal functor between the categories of representations of two
finite-dimensional quasi-bialgebras that is full and faithful and carries the regular
representation to the regular representation makes the quasi-bialgebras twist equivalent. -/
theorem isTwistEquivalent_of_iso_regular [Module.Finite k H] [Module.Finite k H']
    (F : Rep Q ⥤ Rep Q') [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (γ : F.obj (regular Q) ≅ regular Q') : Q.IsTwistEquivalent Q' :=
  (fiberComparison F γ).isTwistEquivalent

end Rep

end QuasiBialgebra

end Hopf
