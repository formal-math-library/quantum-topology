import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.RibbonSpherical
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Traces of braidings cut down to the summands of a direct sum

Let `C` be a braided monoidal category with duals and an automorphism `θ` of the identity
functor, and let `V` be a family of objects of `C` whose direct sum `⨁ V` exists.  The trace
with respect to `θ` of an endomorphism of a tensor power of `⨁ V`, composed with the
projections onto summands, is the trace of its block on these summands.  For the braid group
on two strands this gives:

* the generator, cut down to `V i ⊗ V i`: the trace of the braiding of `V i` with itself, which
  for a twist `θ` is the trace of the twist of `V i` (`ReshetikhinTuraev.ribbonTrace_cut_rep_σ`);
* the inverse of the generator: the trace of the inverse braiding
  (`ReshetikhinTuraev.ribbonTrace_cut_rep_σ_inv`);
* the square of the generator, cut down to `V i ⊗ V j`: the trace of the double braiding of
  `V i` and `V j` (`ReshetikhinTuraev.ribbonTrace_cut_rep_σ_mul_σ`).

The isomorphism of direct sums given by a bijection of the index types and isomorphisms of the
members carries the projections onto the summands to one another
(`ReshetikhinTuraev.π_ι_comp_whiskerEquiv_hom`).
-/

universe v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C]

variable {I : Type*} (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) [HasBiproduct V]

/-- The trace of the projection of `⨁ V` onto the summand `V i` is the dimension of `V i`. -/
theorem ribbonTrace_π_ι (i : I) :
    ribbonTrace θ (biproduct.π V i ≫ biproduct.ι V i) = ribbonDim θ (V i) := by
  rw [ribbonTrace_comm, biproduct.ι_π_self]
  rfl

/-- Cutting an endomorphism `G` of `(⨁ V) ⊗ (⨁ V)` down to the summand `V i ⊗ V j` before taking
the trace gives the trace of the block of `G` on `V i ⊗ V j`. -/
theorem ribbonTrace_cut_tensor (i j : I) (G : (⨁ V) ⊗ (⨁ V) ⟶ (⨁ V) ⊗ (⨁ V)) :
    ribbonTrace θ (((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ
        (biproduct.π V j ≫ biproduct.ι V j)) ≫ G) =
      ribbonTrace θ ((biproduct.ι V i ⊗ₘ biproduct.ι V j) ≫ G ≫
        (biproduct.π V i ⊗ₘ biproduct.π V j)) := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, ribbonTrace_comm, Category.assoc]

/-- The trace of the braiding of `⨁ V` with itself, cut down to the summand `V i ⊗ V i`, is
the trace of the braiding of `V i` with itself. -/
theorem ribbonTrace_cut_braiding (i : I) :
    ribbonTrace θ (((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ (biproduct.π V i ≫ biproduct.ι V i)) ≫
      (β_ (⨁ V) (⨁ V)).hom) = ribbonTrace θ (β_ (V i) (V i)).hom := by
  rw [ribbonTrace_cut_tensor, BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom, biproduct.ι_π_self, id_tensorHom_id, Category.comp_id]

/-- The trace of the double braiding of `⨁ V` with itself, cut down to the summand
`V i ⊗ V j`, is the trace of the double braiding of `V i` and `V j`. -/
theorem ribbonTrace_cut_braiding_braiding (i j : I) :
    ribbonTrace θ (((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ (biproduct.π V j ≫ biproduct.ι V j)) ≫
      (β_ (⨁ V) (⨁ V)).hom ≫ (β_ (⨁ V) (⨁ V)).hom) = sPairing θ (V i) (V j) := by
  rw [ribbonTrace_cut_tensor, Category.assoc, BraidedCategory.braiding_naturality_assoc,
    BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom, biproduct.ι_π_self, biproduct.ι_π_self, id_tensorHom_id,
    Category.comp_id]
  rfl

/-- The trace of the inverse braiding of `⨁ V` with itself, cut down to the summand
`V i ⊗ V i`, is the trace of the inverse braiding of `V i` with itself. -/
theorem ribbonTrace_cut_braiding_inv (i : I) :
    ribbonTrace θ (((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ (biproduct.π V i ≫ biproduct.ι V i)) ≫
      (β_ (⨁ V) (⨁ V)).inv) = ribbonTrace θ (β_ (V i) (V i)).inv := by
  rw [ribbonTrace_cut_tensor, BraidedCategory.braiding_inv_naturality_assoc,
    tensorHom_comp_tensorHom, biproduct.ι_π_self, id_tensorHom_id, Category.comp_id]

omit [Preadditive C] in
/-- For a twist `θ`, the trace of the braiding of `X` with itself is the trace of the twist
of `X`: a positive kink is removed at the cost of a twist. -/
theorem ribbonTrace_braiding_self (hθ : IsTwist θ) (X : C) :
    ribbonTrace θ (β_ X X).hom = ribbonTrace θ (θ.hom.app X) := by
  rw [ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]
  exact congrArg (ribbonTrace θ) (Pivotal.rightPartialTrace_braiding X Xᘁ (θ.app X))

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] in
/-- An endomorphism `R` of `X ⊗ (X ⊗ 𝟙)` that corresponds to the endomorphism `G` of `X ⊗ X`
under the unitor: cutting `R` down by `e ⊗ (e' ⊗ 𝟙)` is cutting `G` down by `e ⊗ e'`,
conjugated by the unitor. -/
theorem tensorHom_comp_eq_conj {X : C} (R : X ⊗ (X ⊗ 𝟙_ C) ⟶ X ⊗ (X ⊗ 𝟙_ C))
    (G : X ⊗ X ⟶ X ⊗ X) (h : R ≫ X ◁ (ρ_ X).hom = X ◁ (ρ_ X).hom ≫ G) (e e' : X ⟶ X) :
    (e ⊗ₘ (e' ⊗ₘ 𝟙 (𝟙_ C))) ≫ R =
      (whiskerLeftIso X (ρ_ X)).symm.inv ≫ ((e ⊗ₘ e') ≫ G) ≫
        (whiskerLeftIso X (ρ_ X)).symm.hom := by
  have h' : R = (X ◁ (ρ_ X).hom ≫ G) ≫ X ◁ (ρ_ X).inv :=
    (Iso.eq_comp_inv (whiskerLeftIso X (ρ_ X))).mpr h
  have h2 : (e ⊗ₘ (e' ⊗ₘ 𝟙 (𝟙_ C))) ≫ X ◁ (ρ_ X).hom = X ◁ (ρ_ X).hom ≫ (e ⊗ₘ e') := by
    rw [tensorHom_def, tensorHom_def e e', tensorHom_id, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, rightUnitor_naturality,
      MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
  rw [h']
  simp only [Category.assoc, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [reassoc_of% h2]

omit [RightRigidCategory C] [Preadditive C] in
/-- On two strands, with `X^{⊗2}` read as `X ⊗ X`, the inverse of the generator is the inverse
braiding. -/
theorem rep_two_σ_inv_hom (X : C) :
    (BraidRep.rep X 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹).hom ≫ X ◁ (ρ_ X).hom =
      X ◁ (ρ_ X).hom ≫ (β_ X X).inv := by
  have h := BraidRep.rep_two_σ_hom X
  let R : BraidRep.tensorPow X 2 ≅ BraidRep.tensorPow X 2 :=
    BraidRep.rep X 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))
  have hR : (BraidRep.rep X 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹).hom = R.inv := by
    rw [map_inv]
    rfl
  let w : BraidRep.tensorPow X 2 ⟶ X ⊗ X := X ◁ (ρ_ X).hom
  have h' : R.hom ≫ w = w ≫ (β_ X X).hom := h
  change (BraidRep.rep X 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹).hom ≫ w =
    w ≫ (β_ X X).inv
  rw [hR, Iso.inv_comp_eq, ← Category.assoc, h', Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] in
/-- Endomorphisms that correspond under a morphism `φ` compose to endomorphisms that
correspond under `φ`. -/
theorem comp_intertwine {A B : C} {R R' : A ⟶ A} {G G' : B ⟶ B} {φ : A ⟶ B}
    (h : R ≫ φ = φ ≫ G) (h' : R' ≫ φ = φ ≫ G') : (R ≫ R') ≫ φ = φ ≫ G ≫ G' := by
  rw [Category.assoc, h', reassoc_of% h]

/-- The trace of the generator of the braid group on two strands acting on the second tensor
power of `⨁ V`, cut down to the summand `V i ⊗ V i`, is the trace of the braiding of `V i`
with itself. -/
theorem ribbonTrace_cut_rep_σ_braiding (i : I) :
    ribbonTrace θ (((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ
        ((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ 𝟙 (𝟙_ C))) ≫
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom) =
      ribbonTrace θ (β_ (V i) (V i)).hom := by
  rw [tensorHom_comp_eq_conj
    (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom (β_ (⨁ V) (⨁ V)).hom
    (BraidRep.rep_two_σ_hom (⨁ V)), ribbonTrace_conj, ribbonTrace_cut_braiding]

/-- For a twist `θ`, the trace of the generator of the braid group on two strands acting on
the second tensor power of `⨁ V`, cut down to the summand `V i ⊗ V i`, is the trace of the
twist of `V i`. -/
theorem ribbonTrace_cut_rep_σ (hθ : IsTwist θ) (i : I) :
    ribbonTrace θ (((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ
        ((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ 𝟙 (𝟙_ C))) ≫
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom) =
      ribbonTrace θ (θ.hom.app (V i)) := by
  rw [ribbonTrace_cut_rep_σ_braiding, ribbonTrace_braiding_self θ hθ]

/-- The trace of the inverse of the generator of the braid group on two strands acting on the
second tensor power of `⨁ V`, cut down to the summand `V i ⊗ V i`, is the trace of the inverse
braiding of `V i` with itself. -/
theorem ribbonTrace_cut_rep_σ_inv (i : I) :
    ribbonTrace θ (((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ
        ((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ 𝟙 (𝟙_ C))) ≫
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹).hom) =
      ribbonTrace θ (β_ (V i) (V i)).inv := by
  rw [tensorHom_comp_eq_conj
    (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹).hom (β_ (⨁ V) (⨁ V)).inv
    (rep_two_σ_inv_hom (⨁ V)), ribbonTrace_conj, ribbonTrace_cut_braiding_inv]

/-- The trace of the square of the generator of the braid group on two strands acting on the
second tensor power of `⨁ V`, cut down to the summand `V i ⊗ V j`, is the trace of the double
braiding of `V i` and `V j`. -/
theorem ribbonTrace_cut_rep_σ_mul_σ (i j : I) :
    ribbonTrace θ (((biproduct.π V i ≫ biproduct.ι V i) ⊗ₘ
        ((biproduct.π V j ≫ biproduct.ι V j) ⊗ₘ 𝟙 (𝟙_ C))) ≫
      ((BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom ≫
        (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom)) =
      sPairing θ (V i) (V j) := by
  rw [tensorHom_comp_eq_conj
    ((BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom ≫
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom)
    ((β_ (⨁ V) (⨁ V)).hom ≫ (β_ (⨁ V) (⨁ V)).hom)
    (comp_intertwine (BraidRep.rep_two_σ_hom (⨁ V)) (BraidRep.rep_two_σ_hom (⨁ V))),
    ribbonTrace_conj, ribbonTrace_cut_braiding_braiding]

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The isomorphism of direct sums given by a bijection of the index types and isomorphisms of
the members carries the projection onto `V i` to the projection onto `V' (σ i)`. -/
theorem π_ι_comp_whiskerEquiv_hom {I' : Type*} (V' : I' → C) [HasBiproduct V'] (σ : I ≃ I')
    (e : ∀ i, V' (σ i) ≅ V i) (i : I) :
    (biproduct.π V i ≫ biproduct.ι V i) ≫ (biproduct.whiskerEquiv σ e).hom =
      (biproduct.whiskerEquiv σ e).hom ≫ biproduct.π V' (σ i) ≫ biproduct.ι V' (σ i) := by
  have h1 : biproduct.ι V i ≫ (biproduct.whiskerEquiv σ e).hom =
      (e i).inv ≫ biproduct.ι V' (σ i) := by
    rw [biproduct.whiskerEquiv_hom, biproduct.ι_desc]
  have h2 : (biproduct.whiskerEquiv σ e).inv ≫ biproduct.π V i =
      biproduct.π V' (σ i) ≫ (e i).hom := by
    rw [biproduct.whiskerEquiv_inv_eq_lift, biproduct.lift_π]
  have h3 : (biproduct.whiskerEquiv σ e).hom ≫ biproduct.π V' (σ i) =
      biproduct.π V i ≫ (e i).inv := by
    rw [← cancel_mono (e i).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← h2, Iso.hom_inv_id_assoc]
  rw [Category.assoc, h1, reassoc_of% h3]

end ReshetikhinTuraev
