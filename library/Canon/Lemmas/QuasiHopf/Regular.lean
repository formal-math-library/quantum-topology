/-
The regular representation of a finite-dimensional quasi-bialgebra: a cyclic and faithful
object of the category of representations.
-/
import Canon.Lemmas.QuasiHopf.Monoidal
import Canon.Lemmas.Hopf.FDRepSemisimple

/-!
# The regular representation of a quasi-bialgebra

For a quasi-bialgebra `Q` on a finite-dimensional algebra `H`:

* `Hopf.QuasiBialgebra.Rep.regular Q`: the algebra acting on itself by left multiplication, as
  an object of the category of representations, with its vector `Rep.cyc Q`, the unit of `H`;
* `Hopf.QuasiBialgebra.Rep.ofVec Q x`: the morphism from the regular representation to `M`
  that sends the unit to the vector `x` of `M`;
* `Hopf.QuasiBialgebra.Rep.extTensorRep_regular_injective`,
  `Hopf.QuasiBialgebra.Rep.act₃_regular_injective`: an element of `H ⊗ H` or of `H ⊗ H ⊗ H`
  is determined by its action on the tensor powers of the regular representation;
* `Hopf.QuasiBialgebra.Rep.exists_extTensorRep_eq_of_natural`: a family of endomorphisms of
  the spaces `X ⊗ Y` that is natural in the two representations is the action of one
  element of `H ⊗ H`.
-/

open TensorProduct

namespace Hopf

namespace QuasiBialgebra

namespace Rep

universe u v

open CategoryTheory

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] [Module.Finite k H]
  (Q : QuasiBialgebra k H)

/-- The regular representation of a finite-dimensional quasi-bialgebra, as an object of its
category of representations. -/
noncomputable def regular : Rep Q := FDRep.regular k H

/-- The coordinates that identify the algebra with the space of its regular
representation. -/
noncomputable def regularEquiv : H ≃ₗ[k] (regular Q).V := FDRep.regularEquiv k H

/-- The vector of the regular representation that is the unit of the algebra. -/
noncomputable def cyc : (regular Q).V := regularEquiv Q 1

/-- In the regular representation `a` acts as left multiplication by `a`. -/
theorem regular_ρ_apply (a b : H) :
    (regular Q).ρ a (regularEquiv Q b) = regularEquiv Q (a * b) :=
  FDRep.regular_ρ_apply a b

/-- The action of `a` on the unit vector of the regular representation is `a`. -/
theorem regular_ρ_cyc (a : H) : (regular Q).ρ a (cyc Q) = regularEquiv Q a := by
  rw [cyc, regular_ρ_apply, mul_one]

variable {Q}

/-- A morphism from the regular representation to `M` is determined by the image of the unit
of the algebra, which can be any vector of `M`. -/
noncomputable def homRegularEquiv (M : Rep Q) : (regular Q ⟶ M) ≃ₗ[k] M.V :=
  FDRep.homRegularEquiv (A := H) (show FDRep k H from M)

/-- The morphism from the regular representation to `M` that sends the unit to `x`: it sends
`a` to `a • x`. -/
noncomputable def ofVec {M : Rep Q} (x : M.V) : regular Q ⟶ M :=
  (homRegularEquiv M).symm x

/-- The morphism attached to a vector sends the unit to the vector. -/
@[simp]
theorem ofVec_val_cyc {M : Rep Q} (x : M.V) : (ofVec x).1 (cyc Q) = x :=
  (homRegularEquiv M).apply_symm_apply x

/-- The morphism attached to a vector sends `a` to the action of `a` on the vector. -/
theorem ofVec_val_regularEquiv {M : Rep Q} (x : M.V) (a : H) :
    (ofVec x).1 (regularEquiv Q a) = M.ρ a x := by
  rw [← regular_ρ_cyc, hom_comm, ofVec_val_cyc]

/-- A morphism from the regular representation is determined by the image of the unit. -/
theorem hom_ext_cyc {M : Rep Q} {f g : regular Q ⟶ M} (h : f.1 (cyc Q) = g.1 (cyc Q)) :
    f = g :=
  (homRegularEquiv M).injective h

/-- A morphism from the regular representation is the morphism attached to the image of the
unit. -/
theorem ofVec_val_cyc_eq {M : Rep Q} (f : regular Q ⟶ M) : ofVec (f.1 (cyc Q)) = f :=
  hom_ext_cyc (ofVec_val_cyc _)

/-- Composing the morphism attached to `x` with `f` gives the morphism attached to `f x`. -/
theorem ofVec_comp {M N : Rep Q} (x : M.V) (f : M ⟶ N) : ofVec x ≫ f = ofVec (f.1 x) :=
  hom_ext_cyc (by rw [comp_val, LinearMap.comp_apply, ofVec_val_cyc, ofVec_val_cyc])

/-- The morphism attached to the unit vector of the regular representation is the
identity. -/
theorem ofVec_cyc : ofVec (cyc Q) = 𝟙 (regular Q) :=
  hom_ext_cyc (by rw [ofVec_val_cyc, id_val, LinearMap.id_apply])

/-- The morphism attached to `h • x` is right multiplication by `h` followed by the morphism
attached to `x`. -/
theorem ofVec_ρ {M : Rep Q} (h : H) (x : M.V) :
    ofVec (M.ρ h x) = ofVec (regularEquiv Q h) ≫ ofVec x :=
  hom_ext_cyc (by
    rw [comp_val, LinearMap.comp_apply, ofVec_val_cyc, ofVec_val_cyc, ofVec_val_regularEquiv])

/-- The morphism attached to a vector is additive in the vector. -/
theorem ofVec_add {M : Rep Q} (x y : M.V) : ofVec (x + y) = ofVec x + ofVec y :=
  map_add (homRegularEquiv M).symm x y

/-- The morphism attached to a vector is homogeneous in the vector. -/
theorem ofVec_smul {M : Rep Q} (c : k) (x : M.V) : ofVec (c • x) = c • ofVec x :=
  map_smul (homRegularEquiv M).symm c x

variable (Q)

/-- The action of an element of `H ⊗ H` on the tensor square of the unit vector of the
regular representation is the element itself, in coordinates. -/
theorem extTensorRep_regular_cyc (s : H ⊗[k] H) :
    extTensorRep (regular Q).ρ (regular Q).ρ s (cyc Q ⊗ₜ[k] cyc Q) =
      TensorProduct.congr (regularEquiv Q) (regularEquiv Q) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [regular_ρ_cyc]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- An element of `H ⊗ H` is determined by its action on the tensor square of the regular
representation. -/
theorem extTensorRep_regular_injective {s t : H ⊗[k] H}
    (h : extTensorRep (regular Q).ρ (regular Q).ρ s (cyc Q ⊗ₜ[k] cyc Q) =
      extTensorRep (regular Q).ρ (regular Q).ρ t (cyc Q ⊗ₜ[k] cyc Q)) : s = t := by
  rw [extTensorRep_regular_cyc, extTensorRep_regular_cyc] at h
  exact (TensorProduct.congr (regularEquiv Q) (regularEquiv Q)).injective h

/-- The action of an element of `H ⊗ H ⊗ H` on the tensor cube of the unit vector of the
regular representation is the element itself, in coordinates. -/
theorem act₃_regular_cyc (t : (H ⊗[k] H) ⊗[k] H) :
    act₃ (regular Q).ρ (regular Q).ρ (regular Q).ρ t ((cyc Q ⊗ₜ[k] cyc Q) ⊗ₜ[k] cyc Q) =
      TensorProduct.congr (TensorProduct.congr (regularEquiv Q) (regularEquiv Q))
        (regularEquiv Q) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
    rw [extTensorRep_tmul, TensorProduct.map_tmul, extTensorRep_regular_cyc, regular_ρ_cyc]
    rfl
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- An element of `H ⊗ H ⊗ H` is determined by its action on the tensor cube of the regular
representation. -/
theorem act₃_regular_injective {s t : (H ⊗[k] H) ⊗[k] H}
    (h : act₃ (regular Q).ρ (regular Q).ρ (regular Q).ρ s
        ((cyc Q ⊗ₜ[k] cyc Q) ⊗ₜ[k] cyc Q) =
      act₃ (regular Q).ρ (regular Q).ρ (regular Q).ρ t
        ((cyc Q ⊗ₜ[k] cyc Q) ⊗ₜ[k] cyc Q)) : s = t := by
  rw [act₃_regular_cyc, act₃_regular_cyc] at h
  exact (TensorProduct.congr (TensorProduct.congr (regularEquiv Q) (regularEquiv Q))
    (regularEquiv Q)).injective h

/-- An element of `H` is determined by its action on the regular representation. -/
theorem regular_ρ_injective {a b : H}
    (h : (regular Q).ρ a (cyc Q) = (regular Q).ρ b (cyc Q)) : a = b := by
  rw [regular_ρ_cyc, regular_ρ_cyc] at h
  exact (regularEquiv Q).injective h

/-- A family of endomorphisms of the spaces `X ⊗ Y`, natural in the representations `X` and
`Y`, is the action of one element of `H ⊗ H`. -/
theorem exists_extTensorRep_eq_of_natural
    (j : ∀ X Y : Rep Q, X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V)
    (hj : ∀ {X Y X' Y' : Rep Q} (f : X ⟶ X') (g : Y ⟶ Y'),
      TensorProduct.map f.1 g.1 ∘ₗ j X Y = j X' Y' ∘ₗ TensorProduct.map f.1 g.1) :
    ∃ s : H ⊗[k] H, ∀ X Y : Rep Q, j X Y = extTensorRep X.ρ Y.ρ s := by
  refine ⟨(TensorProduct.congr (regularEquiv Q) (regularEquiv Q)).symm
    (j (regular Q) (regular Q) (cyc Q ⊗ₜ[k] cyc Q)), fun X Y => ?_⟩
  refine TensorProduct.ext' fun x y => ?_
  have h1 : x ⊗ₜ[k] y = TensorProduct.map (ofVec x).1 (ofVec y).1 (cyc Q ⊗ₜ[k] cyc Q) := by
    rw [TensorProduct.map_tmul, ofVec_val_cyc, ofVec_val_cyc]
  have h2 := LinearMap.congr_fun (hj (ofVec x) (ofVec y)) (cyc Q ⊗ₜ[k] cyc Q)
  have h3 := LinearMap.congr_fun (IsRepHom.extTensor (ofVec x).2 (ofVec y).2
    ((TensorProduct.congr (regularEquiv Q) (regularEquiv Q)).symm
      (j (regular Q) (regular Q) (cyc Q ⊗ₜ[k] cyc Q)))) (cyc Q ⊗ₜ[k] cyc Q)
  simp only [LinearMap.comp_apply] at h2 h3
  rw [extTensorRep_regular_cyc, LinearEquiv.apply_symm_apply] at h3
  rw [h1, ← h2, h3]

end Rep

end QuasiBialgebra

end Hopf
