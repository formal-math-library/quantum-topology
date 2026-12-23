import Canon.Lemmas.Pivotal.HaarDecomposition
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Comm
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Copairing
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Slide
import Canon.Lemmas.TensorCat.SeparableCopairing

/-!
# The coend `⨁ᵢ E (X'ᵢ, Xᵢ)` is a separable algebra

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid`, over a field `k`, let
`L = ⨁ᵢ E (X' i, X i)` and let `B` be braided, so that the right duals `X' i` are also left
duals.  Each member of the family gives a morphism

`copairingTerm (X i) (X' i) : 𝟙 ⟶ E (𝟙, 𝟙) ⟶ E (X' i ⊗ X i, X i ⊗ X' i) ⟶ L ⊗ L`

by its two coevaluations.  Let `d i` be the loop of `X i` closed by the inverse braiding and
`c i` the loop closed by the braiding.  The sum `b = ∑ᵢ d i • copairingTerm (X i) (X' i)`
satisfies `(x ⊗ 𝟙) b = b (𝟙 ⊗ x)` for the multiplication of `L`, and its product is
`(∑ᵢ d i * c i)` times the unit of `L`.  Hence `L` is a separable algebra when this sum is not
zero: `x ↦ x b` is a section of the multiplication by morphisms of bimodules.

* `iota_comp_whiskerLeft_copairingTerm`, `iota_comp_copairingTerm_whiskerRight`: the two
  products of a canonical morphism with `copairingTerm`, as morphisms `kl₂`;
* `sum_smul_kl₂_comm`: the weighted sums of the two products agree.  This is the sliding
  identity `Pivotal.sum_rotateIn_comp_rotateOut` carried to `P` by the dinaturality of `kl₂`;
* `copairingTerm_comp_mul`: the product of the two factors of `copairingTerm`;
* `isSeparableAlgebra`: the algebra `L` is separable.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂ w'

namespace TensorCat

namespace CanonicalAlgebra

section Mate

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- For the tensor pairing of `(Z', Z)` and `(Z, Z')`, where `Z'` is a two-sided dual of `Z`,
the coevaluation of `(Z', Z)` followed by the mate of a morphism `f : 𝟙 ⟶ Z' ⊗ Z` is `f`
followed by the evaluation of `(Z, Z')`. -/
theorem coevaluation_comp_rightMate (Z Z' : C) [ExactPairing Z Z'] [ExactPairing Z' Z]
    (f : 𝟙_ C ⟶ Z' ⊗ Z) :
    η_ Z' Z ≫ rightMate (𝟙_ C) (𝟙_ C) (Z' ⊗ Z) (Z' ⊗ Z) f = f ≫ ε_ Z Z' := by
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  dsimp only [rightMate]
  rw [ExactPairing.tensor_evaluation, hη]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Z' Z ▷ 𝟙_ C ≫ (Z' ⊗ Z) ◁ f) ⊗≫ Z' ◁ ε_ Z' Z ▷ Z ⊗≫ ε_ Z Z' := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ η_ Z' Z ▷ (Z' ⊗ Z)) ⊗≫ Z' ◁ ε_ Z' Z ▷ Z ⊗≫ ε_ Z Z' := by
      rw [← whisker_exchange]
    _ = f ⊗≫ (η_ Z' Z ▷ Z' ⊗≫ Z' ◁ ε_ Z' Z) ▷ Z ⊗≫ ε_ Z Z' := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

end Mate

variable {k : Type w} [Field k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P]
  {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]

variable (E) in
/-- The morphism `𝟙 ⟶ E (𝟙, 𝟙) ⟶ E (Z' ⊗ Z, Z ⊗ Z') ⟶ E (Z', Z) ⊗ E (Z, Z') ⟶ L ⊗ L` of `P`
given by the coevaluations of an object `Z` of `B` with a two-sided dual `Z'`. -/
noncomputable def copairingTerm (h : CenterInduction.IsSplitSemisimple k X) (Z Z' : B)
    [ExactPairing Z Z'] [ExactPairing Z' Z] : 𝟙_ P ⟶ coendObj E X X' ⊗ coendObj E X X' :=
  ε E ≫ kl₂ E X' h Z Z' Z' Z (η_ Z' Z) (η_ Z Z')

variable (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)

include hE in
/-- A canonical morphism multiplied on the left of the first factor of `copairingTerm`. -/
theorem iota_comp_whiskerLeft_copairingTerm (U U' Z Z' : B) [ExactPairing U U']
    [ExactPairing Z Z'] [ExactPairing Z' Z] :
    iota E X' h U U' ≫ (ρ_ (coendObj E X X')).inv ≫
        coendObj E X X' ◁ copairingTerm E X' h Z Z' ≫
        (α_ (coendObj E X X') (coendObj E X X') (coendObj E X X')).inv ≫
        mul E X' h ▷ coendObj E X X' =
      kl₂ E X' h (Z ⊗ U) (U' ⊗ Z') Z' Z ((ρ_ U').inv ≫ U' ◁ η_ Z' Z ≫ (α_ U' Z' Z).inv)
        ((ρ_ U).inv ≫ U ◁ η_ Z Z' ≫ (α_ U Z Z').inv ≫ (β_ U Z).hom ▷ Z') := by
  have h0 : emap E (ρ_ U').inv (ρ_ U).inv = E.map (ρ_ ((U', U) : B × B)).inv := rfl
  have h1 := Functor.LaxMonoidal.right_unitality_inv E ((U', U) : B × B)
  have e1 : iota E X' h U U' ≫ (ρ_ (coendObj E X X')).inv ≫
      coendObj E X X' ◁ copairingTerm E X' h Z Z' =
      (ρ_ (E.obj (U', U))).inv ≫ E.obj (U', U) ◁ ε E ≫
        (iota E X' h U U' ⊗ₘ kl₂ E X' h Z Z' Z' Z (η_ Z' Z) (η_ Z Z')) := by
    rw [copairingTerm, rightUnitor_inv_naturality_assoc, MonoidalCategory.whiskerLeft_comp,
      ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def]
  rw [reassoc_of% e1, iota_tensorHom_kl₂ X' hE h,
    ← emap_comp_kl₂ X' h _ _ _ _ (ρ_ U').inv (ρ_ U).inv, h0, ← h1]
  simp only [Category.assoc]
  rfl

include hE in
/-- A canonical morphism multiplied on the right of the second factor of `copairingTerm`. -/
theorem iota_comp_copairingTerm_whiskerRight (U U' Z Z' : B) [ExactPairing U U']
    [ExactPairing Z Z'] [ExactPairing Z' Z] :
    iota E X' h U U' ≫ (λ_ (coendObj E X X')).inv ≫
        copairingTerm E X' h Z Z' ▷ coendObj E X X' ≫
        (α_ (coendObj E X X') (coendObj E X X') (coendObj E X X')).hom ≫
        coendObj E X X' ◁ mul E X' h =
      kl₂ E X' h Z Z' (U ⊗ Z') (Z ⊗ U') ((λ_ U').inv ≫ η_ Z' Z ▷ U' ≫ (α_ Z' Z U').hom)
        ((λ_ U).inv ≫ η_ Z Z' ▷ U ≫ (α_ Z Z' U).hom ≫ Z ◁ (β_ Z' U).hom) := by
  have h0 : emap E (λ_ U').inv (λ_ U).inv = E.map (λ_ ((U', U) : B × B)).inv := rfl
  have h1 := Functor.LaxMonoidal.left_unitality_inv E ((U', U) : B × B)
  have e1 : iota E X' h U U' ≫ (λ_ (coendObj E X X')).inv ≫
      copairingTerm E X' h Z Z' ▷ coendObj E X X' =
      (λ_ (E.obj (U', U))).inv ≫ ε E ▷ E.obj (U', U) ≫
        (kl₂ E X' h Z Z' Z' Z (η_ Z' Z) (η_ Z Z') ⊗ₘ iota E X' h U U') := by
    rw [copairingTerm, leftUnitor_inv_naturality_assoc, comp_whiskerRight,
      whisker_exchange_assoc, MonoidalCategory.tensorHom_def']
  rw [reassoc_of% e1, kl₂_tensorHom_iota X' hE h,
    ← emap_comp_kl₂ X' h _ _ _ _ (λ_ U').inv (λ_ U).inv, h0, ← h1]
  simp only [Category.assoc]
  rfl

include hE in
/-- The product of the two factors of `copairingTerm` is a multiple of the unit of the coend:
the scalar is the loop of `Z` closed by the braiding. -/
theorem copairingTerm_comp_mul (Z Z' : B) [ExactPairing Z Z'] [ExactPairing Z' Z] (c : k)
    (hc : η_ Z Z' ≫ (β_ Z Z').hom ≫ ε_ Z Z' = c • 𝟙 (𝟙_ B)) :
    copairingTerm E X' h Z Z' ≫ mul E X' h = c • one E X' h := by
  have e1 := iota_dinatural X' hE h (𝟙_ B) (𝟙_ B) (Z' ⊗ Z) (Z' ⊗ Z) (η_ Z Z' ≫ (β_ Z Z').hom)
  have e2 : emap E (η_ Z' Z) (η_ Z Z' ≫ (β_ Z Z').hom) =
      emap E (η_ Z' Z) (𝟙 (𝟙_ B)) ≫ emap E (𝟙 (Z' ⊗ Z)) (η_ Z Z' ≫ (β_ Z Z').hom) := by
    rw [emap_comp, Category.comp_id, Category.id_comp]
  rw [copairingTerm, Category.assoc, kl₂_comp_mul X' hE h, e2, Category.assoc, ← e1,
    emap_comp_assoc, Category.comp_id, coevaluation_comp_rightMate, Category.assoc, hc,
    emap_smul_left hE, emap_id, one, Linear.smul_comp, Linear.comp_smul, Category.id_comp]

omit [MonoidalPreadditive P] in
include hE in
/-- **Centrality of the copairing**, on a canonical morphism.  Let `X' i` be two-sided duals
of the members `X i` of the family, the left duality being the right duality composed with the
braiding, and let `d i` be the left dimension of `X i`.  For an object `U` with a right dual
`U'`, the sum over `i` of the `d i`-multiples of the morphisms `E (U', U) ⟶ L ⊗ L` given by
`U' ⟶ X' i ⊗ (X i ⊗ U')` and `U ⟶ X i ⊗ (U ⊗ X' i)` equals the sum of the `d j`-multiples of
those given by `U' ⟶ (U' ⊗ X' j) ⊗ X j` and `U ⟶ (X j ⊗ U) ⊗ X' j`: decompose `U ⊗ X j` and
`X' i ⊗ U` over the family, and move the inclusions to the first variable. -/
theorem sum_smul_kl₂_comm [∀ i, ExactPairing (X' i) (X i)]
    (hη : ∀ i, η_ (X' i) (X i) = η_ (X i) (X' i) ≫ (β_ (X' i) (X i)).inv)
    (hε : ∀ i, ε_ (X' i) (X i) = (β_ (X i) (X' i)).hom ≫ ε_ (X i) (X' i))
    (hu : ∃ u, Nonempty (X u ≅ 𝟙_ B)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (d : ι → k)
    (hd : ∀ i, leftTrace (X i) (X' i) (𝟙 _) = d i • 𝟙 _) (U U' : B) [ExactPairing U U'] :
    ∑ i, d i • kl₂ E X' h (X i) (X' i) (U ⊗ X' i) (X i ⊗ U')
        ((λ_ U').inv ≫ η_ (X' i) (X i) ▷ U' ≫ (α_ (X' i) (X i) U').hom)
        ((λ_ U).inv ≫ η_ (X i) (X' i) ▷ U ≫ (α_ (X i) (X' i) U).hom ≫
          X i ◁ (β_ (X' i) U).hom) =
      ∑ j, d j • kl₂ E X' h (X j ⊗ U) (U' ⊗ X' j) (X' j) (X j)
        ((ρ_ U').inv ≫ U' ◁ η_ (X' j) (X j) ≫ (α_ U' (X' j) (X j)).inv)
        ((ρ_ U).inv ≫ U ◁ η_ (X j) (X' j) ≫ (α_ U (X j) (X' j)).inv ≫
          (β_ U (X j)).hom ▷ X' j) := by
  classical
  have hd0 : ∀ i, d i ≠ 0 := fun i =>
    dim_ne_zero_of_decomposition X X' d hd h.orth h.scalar h0 hu i (h.decomp _)
  have hunit : (𝟙 (𝟙_ B) : 𝟙_ B ⟶ 𝟙_ B) ≠ 0 := by
    obtain ⟨u, ⟨eu⟩⟩ := hu
    intro hz
    apply h0 u
    rw [← eu.hom_inv_id, ← Category.comp_id eu.hom, hz, Limits.comp_zero, Limits.zero_comp]
  let D : ∀ j, Decomposition X (U ⊗ X j) := fun j => (h.decomp _).some
  let D' : ∀ i, Decomposition X' (X' i ⊗ U) := fun i =>
    ((h.decomp (X' i ⊗ U)).some.nonempty_dual h.orth h.scalar h0 (fun i => h.decomp _)).some
  have hrot := fun i => sum_rotateIn_comp_rotateOut X X' hunit d hd hd0 h.scalar
    (fun i j hij f => h.orth.eq_zero hij f)
    (fun i => scalarEnd_dual (X i) (X' i) (h.scalar i))
    (fun i j hij f => (homOrthogonal_dual h.orth).eq_zero hij f) U
    (fun j i => (D j).incl i) (fun j i => (D j).proj i) (fun j => (D j).sum_proj_incl)
    (fun i j => (D' i).incl j) (fun i j => (D' i).proj j) (fun i => (D' i).sum_proj_incl) i
  -- the common terms of the two sums
  let T : ∀ j i : ι, {a : Fin (D j).n // (D j).idx a = i} →
      (E.obj (U', U) ⟶ coendObj E X X' ⊗ coendObj E X X') := fun j i t =>
    kl₂ E X' h (X i) (X' i) (X' j) (X j)
      ((λ_ U').inv ≫ η_ (X' i) (X i) ▷ U' ≫ (α_ (X' i) (X i) U').hom ≫
        X' i ◁ ((β_ (X i) U').hom ≫ (tensorLeftHomEquiv (X i) U U' (X j)).symm ((D j).incl i t)))
      (tensorRightHomEquiv U (X j) (X' j) (X i) ((D j).proj i t))
  have hL : ∀ i, kl₂ E X' h (X i) (X' i) (U ⊗ X' i) (X i ⊗ U')
        ((λ_ U').inv ≫ η_ (X' i) (X i) ▷ U' ≫ (α_ (X' i) (X i) U').hom)
        ((λ_ U).inv ≫ η_ (X i) (X' i) ▷ U ≫ (α_ (X i) (X' i) U).hom ≫
          X i ◁ (β_ (X' i) U).hom) = ∑ j, ∑ t, (d j / d i) • T j i t := by
    intro i
    have e1 : kl₂ E X' h (X i) (X' i) (U ⊗ X' i) (X i ⊗ U')
        ((λ_ U').inv ≫ η_ (X' i) (X i) ▷ U' ≫ (α_ (X' i) (X i) U').hom)
        ((λ_ U).inv ≫ η_ (X i) (X' i) ▷ U ≫ (α_ (X i) (X' i) U).hom ≫
          X i ◁ (β_ (X' i) U).hom) =
        kl₂ E X' h (X i) (X' i) (X' i ⊗ U) (U' ⊗ X i)
          (((λ_ U').inv ≫ η_ (X' i) (X i) ▷ U' ≫ (α_ (X' i) (X i) U').hom) ≫
            X' i ◁ (β_ (X i) U').hom)
          ((λ_ U).inv ≫ η_ (X i) (X' i) ▷ U ≫ (α_ (X i) (X' i) U).hom) := by
      rw [← rightMate_braiding_hom (X' i) (X i) U U', kl₂_dinatural_right X' hE h]
      simp only [Category.assoc]
    have e0 : ∀ j (t : {a : Fin (D j).n // (D j).idx a = i}),
        (λ_ U).inv ≫ η_ (X i) (X' i) ▷ U ≫ (α_ (X i) (X' i) U).hom ≫
          X i ◁ rotateIn (X i) (X' i) (X j) (X' j) U ((D j).proj i t) =
        tensorRightHomEquiv U (X j) (X' j) (X i) ((D j).proj i t) := fun j t =>
      (tensorLeftHomEquiv U (X i) (X' i) (X' j)).apply_symm_apply _
    have e2 : (λ_ U).inv ≫ η_ (X i) (X' i) ▷ U ≫ (α_ (X i) (X' i) U).hom =
        ∑ j, ∑ t, (d j / d i) • (tensorRightHomEquiv U (X j) (X' j) (X i) ((D j).proj i t) ≫
          X i ◁ rotateOut (X i) (X' i) (X j) (X' j) U ((D j).incl i t)) := by
      calc
        _ = (λ_ U).inv ≫ η_ (X i) (X' i) ▷ U ≫ (α_ (X i) (X' i) U).hom ≫
            X i ◁ 𝟙 (X' i ⊗ U) := by
          rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
        _ = _ := by
          rw [← hrot i]
          simp only [← e0, MonoidalCategory.whiskerLeft_comp, whiskerLeft_sum,
            MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum, Linear.comp_smul,
            Category.assoc]
    rw [e1, e2, kl₂_sum_right X' hE h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kl₂_sum_right X' hE h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [kl₂_smul_right X' hE h,
      ← kl₂_dinatural_right X' hE h (X i) (X' i) (X' j) (X j) (X' i ⊗ U) (U' ⊗ X i),
      rightMate_rotateOut]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, T]
  have hR : ∀ j, kl₂ E X' h (X j ⊗ U) (U' ⊗ X' j) (X' j) (X j)
        ((ρ_ U').inv ≫ U' ◁ η_ (X' j) (X j) ≫ (α_ U' (X' j) (X j)).inv)
        ((ρ_ U).inv ≫ U ◁ η_ (X j) (X' j) ≫ (α_ U (X j) (X' j)).inv ≫
          (β_ U (X j)).hom ▷ X' j) = ∑ i, ∑ t, T j i t := by
    intro j
    have e1 : kl₂ E X' h (X j ⊗ U) (U' ⊗ X' j) (X' j) (X j)
        ((ρ_ U').inv ≫ U' ◁ η_ (X' j) (X j) ≫ (α_ U' (X' j) (X j)).inv)
        ((ρ_ U).inv ≫ U ◁ η_ (X j) (X' j) ≫ (α_ U (X j) (X' j)).inv ≫
          (β_ U (X j)).hom ▷ X' j) =
        kl₂ E X' h (U ⊗ X j) (X' j ⊗ U') (X' j) (X j)
          (((ρ_ U').inv ≫ U' ◁ η_ (X' j) (X j) ≫ (α_ U' (X' j) (X j)).inv) ≫
            (β_ U' (X' j)).hom ▷ X j)
          ((ρ_ U).inv ≫ U ◁ η_ (X j) (X' j) ≫ (α_ U (X j) (X' j)).inv) := by
      rw [← rightMate_braiding_hom U U' (X j) (X' j), kl₂_dinatural_left X' hE h]
      simp only [Category.assoc]
    have e2 : (ρ_ U).inv ≫ U ◁ η_ (X j) (X' j) ≫ (α_ U (X j) (X' j)).inv =
        ∑ i, ∑ t, tensorRightHomEquiv U (X j) (X' j) (X i) ((D j).proj i t) ≫
          (D j).incl i t ▷ X' j := by
      calc
        _ = (ρ_ U).inv ≫ U ◁ η_ (X j) (X' j) ≫ (α_ U (X j) (X' j)).inv ≫
            𝟙 (U ⊗ X j) ▷ X' j := by
          rw [id_whiskerRight, Category.comp_id]
        _ = _ := by
          rw [← (D j).sum_proj_incl]
          simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, sum_whiskerRight,
            Preadditive.comp_sum, Category.assoc]
    rw [e1, e2, kl₂_sum_right X' hE h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [kl₂_sum_right X' hE h]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e3 := coevaluation_rightMate_eq_coevaluation_tensorLeftHomEquiv (X i) (X' i) (X j)
      (X' j) U U' (hη i) (hε j) ((D j).incl i t)
    rw [← kl₂_dinatural_left X' hE h (X i) (X' i) (U ⊗ X j) (X' j ⊗ U') (X' j) (X j)]
    simp only [Category.assoc, T]
    rw [← e3, comp_whiskerRight]
  calc
    _ = ∑ i, ∑ j, ∑ t, d j • T j i t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hL i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_smul]
      congr 1
      have := hd0 i
      field_simp
    _ = ∑ j, ∑ i, ∑ t, d j • T j i t := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hR j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]

include hE in
/-- The coend `⨁ᵢ E (X' i, X i)` is a separable algebra, for two-sided duals `X' i` whose left
duality is the right duality composed with the braiding: see `isSeparableAlgebra`. -/
theorem isSeparableAlgebra_of_exactPairing [MonoidalLinear k P] [∀ i, ExactPairing (X' i) (X i)]
    (hη : ∀ i, η_ (X' i) (X i) = η_ (X i) (X' i) ≫ (β_ (X' i) (X i)).inv)
    (hε : ∀ i, ε_ (X' i) (X i) = (β_ (X i) (X' i)).hom ≫ ε_ (X i) (X' i))
    (hu : ∃ u, Nonempty (X u ≅ 𝟙_ B)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (d c : ι → k)
    (hd : ∀ i, leftTrace (X i) (X' i) (𝟙 _) = d i • 𝟙 _)
    (hc : ∀ i, η_ (X i) (X' i) ≫ (β_ (X i) (X' i)).hom ≫ ε_ (X i) (X' i) = c i • 𝟙 (𝟙_ B))
    (hdim : ∑ i, d i * c i ≠ 0) :
    @IsSeparableAlgebra P _ _ (coendObj E X X') (monObj E X' hE h) := by
  let _ := monObj E X' hE h
  set b : 𝟙_ P ⟶ coendObj E X X' ⊗ coendObj E X X' :=
    (∑ i, d i * c i)⁻¹ • ∑ i, d i • copairingTerm E X' h (X i) (X' i) with hb
  refine isSeparableAlgebra_of_copairing b ?_ ?_
  · refine biproduct.hom_ext' _ _ fun u => ?_
    change inj E X X' u ≫ (λ_ (coendObj E X X')).inv ≫ b ▷ coendObj E X X' ≫
        (α_ (coendObj E X X') (coendObj E X X') (coendObj E X X')).hom ≫
        coendObj E X X' ◁ mul E X' h =
      inj E X X' u ≫ (ρ_ (coendObj E X X')).inv ≫ coendObj E X X' ◁ b ≫
        (α_ (coendObj E X X') (coendObj E X X') (coendObj E X X')).inv ≫
        mul E X' h ▷ coendObj E X X'
    rw [← iota_family X' hE h u]
    simp only [hb, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      sum_whiskerRight, whiskerLeft_sum, Linear.smul_comp, Linear.comp_smul,
      Preadditive.sum_comp, Preadditive.comp_sum,
      iota_comp_copairingTerm_whiskerRight X' hE h, iota_comp_whiskerLeft_copairingTerm X' hE h]
    rw [sum_smul_kl₂_comm X' hE h hη hε hu h0 d hd (X u) (X' u)]
  · change b ≫ mul E X' h = one E X' h
    rw [hb, Linear.smul_comp, Preadditive.sum_comp]
    simp only [Linear.smul_comp, copairingTerm_comp_mul X' hE h _ _ _ (hc _), smul_smul]
    rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hdim, one_smul]

include hE in
/-- **The coend `⨁ᵢ E (X' i, X i)` is a separable algebra.**  Let `X` be a finite split
semisimple family of non-zero objects of the braided category `B`, containing the unit object
up to isomorphism, with right duals `X' i`.  Let `d i` and `c i` be the scalars of the loops
`𝟙 ⟶ X i ⊗ X' i ⟶ X' i ⊗ X i ⟶ 𝟙` of `X i` closed by the inverse braiding and by the
braiding.  If `∑ᵢ d i * c i ≠ 0`, the multiplication of the coend has a section by morphisms
of bimodules. -/
theorem isSeparableAlgebra [MonoidalLinear k P] (hu : ∃ u, Nonempty (X u ≅ 𝟙_ B))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (d c : ι → k)
    (hd : ∀ i, η_ (X i) (X' i) ≫ (β_ (X' i) (X i)).inv ≫ ε_ (X i) (X' i) = d i • 𝟙 (𝟙_ B))
    (hc : ∀ i, η_ (X i) (X' i) ≫ (β_ (X i) (X' i)).hom ≫ ε_ (X i) (X' i) = c i • 𝟙 (𝟙_ B))
    (hdim : ∑ i, d i * c i ≠ 0) :
    @IsSeparableAlgebra P _ _ (coendObj E X X') (monObj E X' hE h) := by
  let _ : ∀ i, ExactPairing (X' i) (X i) := fun i =>
    BraidedCategory.exactPairing_swap (X i) (X' i)
  refine isSeparableAlgebra_of_exactPairing X' hE h (fun i => rfl) (fun i => rfl) hu h0 d c
    (fun i => ?_) hc hdim
  rw [← hd i, leftTrace, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact Category.assoc _ _ _

end CanonicalAlgebra

end TensorCat
