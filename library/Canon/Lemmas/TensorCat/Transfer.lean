/-
The linear maps that are a tensor power of a given map in the coordinates of a monoidal functor
to modules, and the monoidal natural transformation that they form.
-/
import Canon.Lemmas.TensorCat.Coordinate
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Extending a linear map on `F X` to a monoidal natural transformation

For monoidal functors `F`, `G` from a monoidal category to modules, an object `X` and a linear
map `h : F X → G X`, every labeling `φ : X^{⊗k} ≅ M` gives a linear map `F M → G M`: the map
that is `h^{⊗k}` in the coordinates at `φ`.  This file shows that these maps are the components
of a monoidal natural transformation as soon as they are compatible with the morphisms of the
category, for a family of labelings that reaches every object and is closed under tensor
products.

## Main definitions and results

* `TensorCat.transfer F G h φ : F M → G M`, the map that is `h^{⊗k}` in the coordinates at `φ`.
* `TensorCat.Intertwines F G h φ ψ w`: the maps at the labelings `φ` of `M` and `ψ` of `N`
  commute with the images of `w : M ⟶ N`.  It passes to composites, tensor products and
  `X ◁ w`, and holds for the braiding of two adjacent factors of a tensor power.
* `TensorCat.intertwines_of_map_mul`, `TensorCat.intertwines_of_map_unit`,
  `TensorCat.intertwines_of_map_comul`, `TensorCat.intertwines_of_map_counit`: a product, unit,
  coproduct or counit on `X` is compatible with `h` when `h` preserves the induced maps.
* `TensorCat.exists_natTrans_of_intertwines`: the monoidal natural transformation.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Module

variable {R : Type u} [CommSemiring R] {A B : Type v} [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]

/-- `appendEquiv` is natural in the module: `f^{⊗(l+k)}` corresponds to `f^{⊗k} ⊗ f^{⊗l}`. -/
theorem map_appendEquiv (f : A →ₗ[R] B) (k l : ℕ) (t : (⨂[R]^k A) ⊗[R] (⨂[R]^l A)) :
    PiTensorProduct.map (fun _ => f) (appendEquiv R A k l t) =
      appendEquiv R B k l (TensorProduct.map (PiTensorProduct.map fun _ => f)
        (PiTensorProduct.map fun _ => f) t) := by
  have key : ∀ (g : Fin k → A) (g' : Fin l → A),
      PiTensorProduct.map (fun _ => f) (appendEquiv R A k l
        (PiTensorProduct.tprod R g ⊗ₜ[R] PiTensorProduct.tprod R g')) =
      appendEquiv R B k l (TensorProduct.map (PiTensorProduct.map fun _ => f)
        (PiTensorProduct.map fun _ => f)
        (PiTensorProduct.tprod R g ⊗ₜ[R] PiTensorProduct.tprod R g')) := by
    intro g g'
    rw [appendEquiv_tprod, TensorProduct.map_tmul, PiTensorProduct.map_tprod,
      PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, appendEquiv_tprod]
    congr 1
    funext i
    generalize Fin.cast (Nat.add_comm l k) i = j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s s' =>
    induction s using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | smul_tprod r g =>
      induction s' using PiTensorProduct.induction_on with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | smul_tprod r' g' =>
        rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, map_smul, map_smul, key]

/-- Permuting tensor factors commutes with a tensor power of a linear map. -/
theorem map_reindex (f : A →ₗ[R] B) {n : ℕ} (e : Fin n ≃ Fin n) (t : ⨂[R]^n A) :
    PiTensorProduct.map (fun _ => f) (PiTensorProduct.reindex R (fun _ : Fin n => A) e t) =
      PiTensorProduct.reindex R (fun _ : Fin n => B) e (PiTensorProduct.map (fun _ => f) t) := by
  induction t using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r g =>
    simp only [map_smul, PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]

end Module

section Transfer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : Type w} [CommRing R]
variable (F G : C ⥤ ModuleCat.{w} R) [F.Monoidal] [G.Monoidal] {X : C}
  (h : F.obj X →ₗ[R] G.obj X)

/-- The linear map `F M → G M` that is `h^{⊗k}` in the coordinates at the labeling
`φ : X^{⊗k} ≅ M`. -/
noncomputable def transfer {M : C} {k : ℕ} (φ : BraidRep.tensorPow X k ≅ M) :
    F.obj M →ₗ[R] G.obj M :=
  (coordinate G φ).symm.toLinearMap ∘ₗ PiTensorProduct.map (fun _ => h) ∘ₗ
    (coordinate F φ).toLinearMap

variable {M N P : C} {k l n : ℕ}

/-- The coordinates of `transfer F G h φ a` at `φ`. -/
theorem coordinate_transfer (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj M) :
    coordinate G φ (transfer F G h φ a) =
      PiTensorProduct.map (fun _ => h) (coordinate F φ a) :=
  (coordinate G φ).apply_symm_apply _

/-- An element of `G M` with the coordinates of `transfer F G h φ a` is `transfer F G h φ a`. -/
theorem eq_transfer_of_coordinate (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj M) (b : G.obj M)
    (hb : coordinate G φ b = PiTensorProduct.map (fun _ => h) (coordinate F φ a)) :
    b = transfer F G h φ a :=
  (coordinate G φ).injective (hb.trans (coordinate_transfer F G h φ a).symm)

omit [MonoidalCategory C] [F.Monoidal] in
/-- `F e⁻¹ (F e a) = a` for an isomorphism `e`. -/
theorem map_inv_map_hom_apply (e : M ≅ N) (a : F.obj M) :
    (F.map e.inv).hom ((F.map e.hom).hom a) = a := by
  have h' : F.map e.hom ≫ F.map e.inv = 𝟙 _ := by rw [← F.map_comp, e.hom_inv_id, F.map_id]
  exact congrArg (fun f => f.hom a) h'

omit [MonoidalCategory C] [F.Monoidal] in
/-- `F e (F e⁻¹ b) = b` for an isomorphism `e`. -/
theorem map_hom_map_inv_apply (e : M ≅ N) (b : F.obj N) :
    (F.map e.hom).hom ((F.map e.inv).hom b) = b := by
  have h' : F.map e.inv ≫ F.map e.hom = 𝟙 _ := by rw [← F.map_comp, e.inv_hom_id, F.map_id]
  exact congrArg (fun f => f.hom b) h'

/-- Changing the labeling by an isomorphism `e` of the labeled object conjugates the map. -/
theorem transfer_trans (φ : BraidRep.tensorPow X k ≅ M) (e : M ≅ N) (b : F.obj N) :
    transfer F G h (φ ≪≫ e) b = (G.map e.hom).hom (transfer F G h φ ((F.map e.inv).hom b)) := by
  refine (eq_transfer_of_coordinate F G h (φ ≪≫ e) b _ ?_).symm
  rw [coordinate_trans, coordinate_transfer, coordinate_trans_apply]

/-- The maps `transfer` at the labelings `φ` of `M` and `ψ` of `N` are compatible with the
morphism `w : M ⟶ N`: in the coordinates at `φ` and `ψ`, the tensor powers of `h` intertwine
`F w` and `G w`. -/
def Intertwines (φ : BraidRep.tensorPow X k ≅ M) (ψ : BraidRep.tensorPow X l ≅ N)
    (w : M ⟶ N) : Prop :=
  ∀ a : F.obj M, transfer F G h ψ ((F.map w).hom a) = (G.map w).hom (transfer F G h φ a)

variable {F G h}

/-- Compatibility depends only on the morphism. -/
theorem Intertwines.of_eq {φ : BraidRep.tensorPow X k ≅ M} {ψ : BraidRep.tensorPow X l ≅ N}
    {w w' : M ⟶ N} (hw : Intertwines F G h φ ψ w) (e : w = w') : Intertwines F G h φ ψ w' :=
  e ▸ hw

/-- Compatibility passes to composites. -/
theorem Intertwines.comp {φ : BraidRep.tensorPow X k ≅ M} {ψ : BraidRep.tensorPow X l ≅ N}
    {χ : BraidRep.tensorPow X n ≅ P} {w : M ⟶ N} {w' : N ⟶ P}
    (hw : Intertwines F G h φ ψ w) (hw' : Intertwines F G h ψ χ w') :
    Intertwines F G h φ χ (w ≫ w') := by
  intro a
  have h1 : (F.map (w ≫ w')).hom a = (F.map w').hom ((F.map w).hom a) := by
    rw [F.map_comp]; rfl
  have h2 : (G.map (w ≫ w')).hom (transfer F G h φ a) =
      (G.map w').hom ((G.map w).hom (transfer F G h φ a)) := by
    rw [G.map_comp]; rfl
  rw [h1, h2, hw', hw]

/-- The identity is compatible with one labeling used on both sides. -/
theorem intertwines_id (φ : BraidRep.tensorPow X k ≅ M) : Intertwines F G h φ φ (𝟙 M) := by
  intro a
  rw [F.map_id, G.map_id]
  rfl

/-- Compatibility with `𝟙 M` at two labelings of `M` says that they give the same map. -/
theorem Intertwines.transfer_eq {φ : BraidRep.tensorPow X k ≅ M}
    {ψ : BraidRep.tensorPow X l ≅ M} (hw : Intertwines F G h φ ψ (𝟙 M)) (a : F.obj M) :
    transfer F G h ψ a = transfer F G h φ a := by
  have := hw a
  rw [F.map_id, G.map_id] at this
  exact this

/-- Compatibility at the labelings `φ ≪≫ e` and `ψ ≪≫ e'` is compatibility at `φ` and `ψ` of the
conjugated morphism. -/
theorem intertwines_trans_iff (φ : BraidRep.tensorPow X k ≅ M) (ψ : BraidRep.tensorPow X l ≅ N)
    {M' N' : C} (e : M ≅ M') (e' : N ≅ N') (w : M' ⟶ N') :
    Intertwines F G h (φ ≪≫ e) (ψ ≪≫ e') w ↔ Intertwines F G h φ ψ (e.hom ≫ w ≫ e'.inv) := by
  have hF : ∀ a, (F.map (e.hom ≫ w ≫ e'.inv)).hom a =
      (F.map e'.inv).hom ((F.map w).hom ((F.map e.hom).hom a)) := fun a => by
    rw [F.map_comp, F.map_comp]; rfl
  have hG : ∀ b, (G.map (e.hom ≫ w ≫ e'.inv)).hom b =
      (G.map e'.inv).hom ((G.map w).hom ((G.map e.hom).hom b)) := fun b => by
    rw [G.map_comp, G.map_comp]; rfl
  constructor
  · intro hw a
    have h1 := hw ((F.map e.hom).hom a)
    rw [transfer_trans, transfer_trans, map_inv_map_hom_apply] at h1
    rw [hF, hG, ← h1, map_inv_map_hom_apply]
  · intro hw b
    have h1 := hw ((F.map e.inv).hom b)
    rw [hF, hG, map_hom_map_inv_apply] at h1
    rw [transfer_trans, transfer_trans, h1, map_hom_map_inv_apply]

/-- Compatibility at the labelings `e` and `e'` is compatibility of the conjugated morphism at
the identity labelings. -/
theorem intertwines_iff_refl (e : BraidRep.tensorPow X k ≅ M) (e' : BraidRep.tensorPow X l ≅ N)
    (w : M ⟶ N) :
    Intertwines F G h e e' w ↔
      Intertwines F G h (Iso.refl (BraidRep.tensorPow X k)) (Iso.refl (BraidRep.tensorPow X l))
        (e.hom ≫ w ≫ e'.inv) := by
  have key := intertwines_trans_iff (F := F) (G := G) (h := h)
    (Iso.refl (BraidRep.tensorPow X k)) (Iso.refl (BraidRep.tensorPow X l)) e e' w
  rwa [Iso.refl_trans, Iso.refl_trans] at key

/-- `transfer` at the identity labeling is `h^{⊗k}` through the comparison isomorphisms. -/
theorem tensorPowEquiv_transfer_refl (b : F.obj (BraidRep.tensorPow X k)) :
    tensorPowEquiv G X k (transfer F G h (Iso.refl (BraidRep.tensorPow X k)) b) =
      PiTensorProduct.map (fun _ => h) (tensorPowEquiv F X k b) :=
  (coordinate_refl G _).symm.trans
    ((coordinate_transfer F G h _ b).trans (congrArg _ (coordinate_refl F b)))

/-- `transfer` at the identity labeling of `X^{⊗(k+1)}`, on `μ (a ⊗ b)`. -/
theorem transfer_refl_succ_μ (a : F.obj X) (b : F.obj (BraidRep.tensorPow X k)) :
    transfer F G h (Iso.refl (BraidRep.tensorPow X (k + 1)))
        ((μ F X (BraidRep.tensorPow X k)).hom (a ⊗ₜ[R] b)) =
      (μ G X (BraidRep.tensorPow X k)).hom
        (h a ⊗ₜ[R] transfer F G h (Iso.refl (BraidRep.tensorPow X k)) b) := by
  refine (eq_transfer_of_coordinate F G h (Iso.refl (BraidRep.tensorPow X (k + 1))) _ _ ?_).symm
  have h1 : coordinate G (Iso.refl (BraidRep.tensorPow X (k + 1)))
      ((μ G X (BraidRep.tensorPow X k)).hom
        (h a ⊗ₜ[R] transfer F G h (Iso.refl (BraidRep.tensorPow X k)) b)) =
      consEquiv R (G.obj X) k (h a ⊗ₜ[R]
        PiTensorProduct.map (fun _ => h) (tensorPowEquiv F X k b)) :=
    (coordinate_refl G (X := X) (k := k + 1) _).trans
      ((tensorPowEquiv_succ_μ G X k _ _).trans
        (congrArg (fun z => consEquiv R (G.obj X) k (h a ⊗ₜ[R] z))
          (tensorPowEquiv_transfer_refl b)))
  have h2 : coordinate F (Iso.refl (BraidRep.tensorPow X (k + 1)))
      ((μ F X (BraidRep.tensorPow X k)).hom (a ⊗ₜ[R] b)) =
      consEquiv R (F.obj X) k (a ⊗ₜ[R] tensorPowEquiv F X k b) :=
    (coordinate_refl F (X := X) (k := k + 1) _).trans (tensorPowEquiv_succ_μ F X k a b)
  refine h1.trans ?_
  refine Eq.trans ?_ (congrArg (PiTensorProduct.map fun _ => h) h2).symm
  rw [map_consEquiv, TensorProduct.map_tmul]

/-- Compatibility at the identity labelings passes from `v` to `X ◁ v`. -/
theorem Intertwines.whiskerLeft {v : BraidRep.tensorPow X k ⟶ BraidRep.tensorPow X l}
    (hv : Intertwines F G h (Iso.refl (BraidRep.tensorPow X k))
      (Iso.refl (BraidRep.tensorPow X l)) v) :
    Intertwines F G h (Iso.refl (BraidRep.tensorPow X (k + 1)))
      (Iso.refl (BraidRep.tensorPow X (l + 1))) (X ◁ v) := by
  intro x
  obtain ⟨t, rfl⟩ := exists_μ_eq F X (BraidRep.tensorPow X k) x
  let L₁ : F.obj X ⊗[R] F.obj (BraidRep.tensorPow X k) →ₗ[R]
      G.obj (BraidRep.tensorPow X (l + 1)) :=
    transfer F G h (Iso.refl (BraidRep.tensorPow X (l + 1))) ∘ₗ (F.map (X ◁ v)).hom ∘ₗ
      (μ F X (BraidRep.tensorPow X k)).hom
  let L₂ : F.obj X ⊗[R] F.obj (BraidRep.tensorPow X k) →ₗ[R]
      G.obj (BraidRep.tensorPow X (l + 1)) :=
    (G.map (X ◁ v)).hom ∘ₗ transfer F G h (Iso.refl (BraidRep.tensorPow X (k + 1))) ∘ₗ
      (μ F X (BraidRep.tensorPow X k)).hom
  have hL : L₁ = L₂ := by
    refine TensorProduct.ext' fun a b => ?_
    change transfer F G h (Iso.refl (BraidRep.tensorPow X (l + 1)))
        ((F.map (X ◁ v)).hom ((μ F X (BraidRep.tensorPow X k)).hom (a ⊗ₜ[R] b))) =
      (G.map (X ◁ v)).hom (transfer F G h (Iso.refl (BraidRep.tensorPow X (k + 1)))
        ((μ F X (BraidRep.tensorPow X k)).hom (a ⊗ₜ[R] b)))
    refine (congrArg _ (map_whiskerLeft_μ_apply F X v a b)).trans ?_
    refine (transfer_refl_succ_μ a _).trans ?_
    refine Eq.trans ?_ (congrArg _ (transfer_refl_succ_μ a b)).symm
    refine Eq.trans ?_ (map_whiskerLeft_μ_apply G X v _ _).symm
    rw [hv]
  exact LinearMap.congr_fun hL t

/-- `transfer` at the tensor product of two labelings, on `μ (a ⊗ b)`. -/
theorem transfer_tensorIso (φ : BraidRep.tensorPow X k ≅ M) (ψ : BraidRep.tensorPow X l ≅ N)
    (a : F.obj M) (b : F.obj N) :
    transfer F G h (tensorPowAdd X k l ≪≫ (φ ⊗ᵢ ψ)) ((μ F M N).hom (a ⊗ₜ[R] b)) =
      (μ G M N).hom (transfer F G h φ a ⊗ₜ[R] transfer F G h ψ b) := by
  refine (eq_transfer_of_coordinate F G h _ _ _ ?_).symm
  rw [coordinate_tensorIso, coordinate_tensorIso, coordinate_transfer, coordinate_transfer,
    map_appendEquiv, TensorProduct.map_tmul]

/-- Compatibility passes to tensor products of morphisms, at the tensor products of the
labelings. -/
theorem Intertwines.tensor {M' N' : C} {k' l' : ℕ} {φ : BraidRep.tensorPow X k ≅ M}
    {ψ : BraidRep.tensorPow X l ≅ N} {φ' : BraidRep.tensorPow X k' ≅ M'}
    {ψ' : BraidRep.tensorPow X l' ≅ N'} {w : M ⟶ N} {w' : M' ⟶ N'}
    (hw : Intertwines F G h φ ψ w) (hw' : Intertwines F G h φ' ψ' w') :
    Intertwines F G h (tensorPowAdd X k k' ≪≫ (φ ⊗ᵢ φ')) (tensorPowAdd X l l' ≪≫ (ψ ⊗ᵢ ψ'))
      (w ⊗ₘ w') := by
  intro x
  obtain ⟨t, rfl⟩ := exists_μ_eq F M M' x
  let L₁ : F.obj M ⊗[R] F.obj M' →ₗ[R] G.obj (N ⊗ N') :=
    transfer F G h (tensorPowAdd X l l' ≪≫ (ψ ⊗ᵢ ψ')) ∘ₗ (F.map (w ⊗ₘ w')).hom ∘ₗ
      (μ F M M').hom
  let L₂ : F.obj M ⊗[R] F.obj M' →ₗ[R] G.obj (N ⊗ N') :=
    (G.map (w ⊗ₘ w')).hom ∘ₗ transfer F G h (tensorPowAdd X k k' ≪≫ (φ ⊗ᵢ φ')) ∘ₗ
      (μ F M M').hom
  have hL : L₁ = L₂ := by
    refine TensorProduct.ext' fun a b => ?_
    change transfer F G h (tensorPowAdd X l l' ≪≫ (ψ ⊗ᵢ ψ'))
        ((F.map (w ⊗ₘ w')).hom ((μ F M M').hom (a ⊗ₜ[R] b))) =
      (G.map (w ⊗ₘ w')).hom (transfer F G h (tensorPowAdd X k k' ≪≫ (φ ⊗ᵢ φ'))
        ((μ F M M').hom (a ⊗ₜ[R] b)))
    rw [map_tensorHom_μ_apply, transfer_tensorIso, transfer_tensorIso, map_tensorHom_μ_apply,
      hw, hw']
  exact LinearMap.congr_fun hL t

/-- `transfer` at the labeling `X ⊗ 𝟙 ≅ X` of `X` by one copy of itself is `h`. -/
theorem transfer_rightUnitor (a : F.obj X) :
    transfer F G h (X := X) (k := 1) (ρ_ X) a = h a := by
  have key : ∀ (F : C ⥤ ModuleCat.{w} R) [F.Monoidal] (a : F.obj X),
      coordinate F (X := X) (k := 1) (ρ_ X) a = PiTensorProduct.tprod R ![a] := by
    intro F _ a
    have h1 : (F.map (ρ_ X).inv).hom a = (μ F X (𝟙_ C)).hom (a ⊗ₜ[R] (ε F).hom 1) := by
      have := congrArg (fun f => f.hom a) (right_unitality_inv F X)
      exact this.symm
    change tensorPowEquiv F X 1 ((F.map (ρ_ X).inv).hom a) = _
    rw [h1]
    refine (tensorPowEquiv_succ_μ F X 0 a ((ε F).hom 1)).trans ?_
    rw [tensorPowEquiv_zero_ε, one_smul, consEquiv_tmul_tprod]
    congr 1
  refine (eq_transfer_of_coordinate F G h (X := X) (k := 1) (ρ_ X) a (h a) ?_).symm
  rw [key G, key F, PiTensorProduct.map_tprod]
  congr 1
  funext i
  fin_cases i
  rfl

/-- `transfer` at the identity labeling of the unit object by no copy of `X` respects the unit
maps of `F` and `G`. -/
theorem transfer_refl_zero_ε (r : R) :
    transfer F G h (X := X) (k := 0) (Iso.refl (𝟙_ C)) ((ε F).hom r) = (ε G).hom r := by
  refine (eq_transfer_of_coordinate F G h (X := X) (k := 0) (Iso.refl (𝟙_ C)) _ _ ?_).symm
  have hG : coordinate G (X := X) (k := 0) (Iso.refl (𝟙_ C)) ((ε G).hom r) =
      r • PiTensorProduct.tprod R isEmptyElim :=
    (coordinate_refl G (X := X) (k := 0) _).trans (tensorPowEquiv_zero_ε G X r)
  have hF : coordinate F (X := X) (k := 0) (Iso.refl (𝟙_ C)) ((ε F).hom r) =
      r • PiTensorProduct.tprod R isEmptyElim :=
    (coordinate_refl F (X := X) (k := 0) _).trans (tensorPowEquiv_zero_ε F X r)
  refine hG.trans ?_
  refine Eq.trans ?_ (congrArg (PiTensorProduct.map fun _ => h) hF).symm
  rw [map_smul, PiTensorProduct.map_tprod]
  congr 2
  funext i
  exact i.elim0

/-- **Extension to a monoidal natural transformation.**  Let `L` be a family of labelings by
copies of `X` that reaches every object, contains the labeling of the unit object by no copy and
the labeling `ρ_ X` of `X` by one copy, and is closed under tensor products.  If the maps
`transfer F G h φ`, for `φ` in `L`, are compatible with every morphism of the category, then
they are the components of a monoidal natural transformation `τ : F ⟶ G` with `τ_X = h`, and
the coordinates of `τ_M a` at every labeling `φ` of `M` are `h^{⊗k}` of those of `a`. -/
theorem exists_natTrans_of_intertwines
    (L : ∀ {M : C} {k : ℕ}, (BraidRep.tensorPow X k ≅ M) → Prop)
    (hex : ∀ M : C, ∃ (k : ℕ) (φ : BraidRep.tensorPow X k ≅ M), L φ)
    (hzero : L (M := 𝟙_ C) (k := 0) (Iso.refl (𝟙_ C)))
    (hone : L (M := X) (k := 1) (ρ_ X))
    (htensor : ∀ {M N : C} {k l : ℕ} (φ : BraidRep.tensorPow X k ≅ M)
      (ψ : BraidRep.tensorPow X l ≅ N), L φ → L ψ → L (tensorPowAdd X k l ≪≫ (φ ⊗ᵢ ψ)))
    (hint : ∀ {M N : C} {k l : ℕ} (φ : BraidRep.tensorPow X k ≅ M)
      (ψ : BraidRep.tensorPow X l ≅ N) (w : M ⟶ N), L φ → L ψ → Intertwines F G h φ ψ w) :
    ∃ τ : F ⟶ G, NatTrans.IsMonoidal τ ∧ (τ.app X).hom = h ∧
      ∀ {M : C} {k : ℕ} (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj M),
        coordinate G φ ((τ.app M).hom a) =
          PiTensorProduct.map (fun _ => h) (coordinate F φ a) := by
  choose kk φφ hφφ using hex
  let τ : F ⟶ G :=
    { app := fun M => ModuleCat.ofHom (transfer F G h (φφ M))
      naturality := fun M N w => by
        refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
        exact hint (φφ M) (φφ N) w (hφφ M) (hφφ N) a }
  have hind : ∀ {M : C} {k : ℕ} (φ : BraidRep.tensorPow X k ≅ M), L φ →
      ∀ a, transfer F G h (φφ M) a = transfer F G h φ a :=
    fun φ hφ a => (hint φ (φφ _) (𝟙 _) hφ (hφφ _)).transfer_eq a
  have hmon : NatTrans.IsMonoidal τ := by
    refine ⟨?_, fun M N => ?_⟩
    · refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
      change transfer F G h (φφ (𝟙_ C)) ((ε F).hom r) = (ε G).hom r
      rw [hind (k := 0) (Iso.refl (𝟙_ C)) hzero, transfer_refl_zero_ε]
    · refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
      change transfer F G h (φφ (M ⊗ N)) ((μ F M N).hom (a ⊗ₜ[R] b)) =
        (μ G M N).hom (transfer F G h (φφ M) a ⊗ₜ[R] transfer F G h (φφ N) b)
      rw [hind _ (htensor (φφ M) (φφ N) (hφφ M) (hφφ N)), transfer_tensorIso]
  have hX : (τ.app X).hom = h := by
    refine LinearMap.ext fun a => ?_
    change transfer F G h (φφ X) a = h a
    rw [hind (k := 1) (ρ_ X) hone, transfer_rightUnitor]
  refine ⟨τ, hmon, hX, fun φ a => ?_⟩
  rw [coordinate_naturality τ φ a, hX]

/-! ### The four generators

The labeling of `X` by one copy of itself is `ρ_ X : X ⊗ 𝟙 ≅ X`, the labeling of `X ⊗ X` by two
copies is made of two of these, and the unit object is labeled by no copy.  At these labelings
the compatibility of `h` with a product `X ⊗ X ⟶ X`, a unit `𝟙 ⟶ X`, a coproduct `X ⟶ X ⊗ X` and
a counit `X ⟶ 𝟙` is the corresponding equation between the induced linear maps. -/

/-- The labeling of `X` by one copy of itself. -/
abbrev oneLabeling (X : C) : BraidRep.tensorPow X 1 ≅ X := ρ_ X

/-- The labeling of `X ⊗ X` by two copies of `X`. -/
abbrev twoLabeling (X : C) : BraidRep.tensorPow X (1 + 1) ≅ X ⊗ X :=
  tensorPowAdd X 1 1 ≪≫ (oneLabeling X ⊗ᵢ oneLabeling X)

/-- The labeling of the unit object by no copy of `X`. -/
abbrev zeroLabeling (X : C) : BraidRep.tensorPow X 0 ≅ 𝟙_ C := Iso.refl _

/-- `transfer` at the labeling of `X ⊗ X` by two copies of `X` is `h ⊗ h` through the structure
maps. -/
theorem transfer_twoLabeling_μ (t : F.obj X ⊗[R] F.obj X) :
    transfer F G h (twoLabeling X) ((μ F X X).hom t) =
      (μ G X X).hom (TensorProduct.map h h t) := by
  have key : transfer F G h (twoLabeling X) ∘ₗ (μ F X X).hom =
      (μ G X X).hom ∘ₗ TensorProduct.map h h := by
    refine TensorProduct.ext' fun a b => ?_
    change transfer F G h (twoLabeling X) ((μ F X X).hom (a ⊗ₜ[R] b)) =
      (μ G X X).hom (TensorProduct.map h h (a ⊗ₜ[R] b))
    rw [TensorProduct.map_tmul]
    refine (transfer_tensorIso (oneLabeling X) (oneLabeling X) a b).trans ?_
    rw [transfer_rightUnitor, transfer_rightUnitor]
  exact LinearMap.congr_fun key t

/-- `transfer` at the labeling of the unit object by no copy of `X`, through the unit maps. -/
theorem transfer_zeroLabeling (y : F.obj (𝟙_ C)) :
    transfer F G h (zeroLabeling X) y = (ε G).hom ((η F).hom y) := by
  obtain ⟨r, rfl⟩ : ∃ r : R, (ε F).hom r = y := ⟨(η F).hom y, ε_η_apply F y⟩
  rw [η_ε_apply]
  exact transfer_refl_zero_ε r

/-- A product `m : X ⊗ X ⟶ X` is compatible with `h` when `h` preserves the induced products. -/
theorem intertwines_of_map_mul {m : X ⊗ X ⟶ X}
    (hm : h ∘ₗ (μ F X X ≫ F.map m).hom = (μ G X X ≫ G.map m).hom ∘ₗ TensorProduct.map h h) :
    Intertwines F G h (twoLabeling X) (oneLabeling X) m := by
  intro x
  obtain ⟨t, rfl⟩ := exists_μ_eq F X X x
  rw [transfer_twoLabeling_μ, transfer_rightUnitor]
  exact LinearMap.congr_fun hm t

/-- A unit `u : 𝟙 ⟶ X` is compatible with `h` when `h` preserves the induced units. -/
theorem intertwines_of_map_unit {u : 𝟙_ C ⟶ X}
    (hu : h ∘ₗ (ε F ≫ F.map u).hom = (ε G ≫ G.map u).hom) :
    Intertwines F G h (zeroLabeling X) (oneLabeling X) u := by
  intro y
  obtain ⟨r, rfl⟩ : ∃ r : R, (ε F).hom r = y := ⟨(η F).hom y, ε_η_apply F y⟩
  rw [transfer_rightUnitor]
  refine (LinearMap.congr_fun hu r).trans ?_
  exact congrArg (G.map u).hom (transfer_refl_zero_ε r).symm

/-- A coproduct `c : X ⟶ X ⊗ X` is compatible with `h` when `h` preserves the induced
coproducts. -/
theorem intertwines_of_map_comul {c : X ⟶ X ⊗ X}
    (hc : (G.map c ≫ δ G X X).hom ∘ₗ h = TensorProduct.map h h ∘ₗ (F.map c ≫ δ F X X).hom) :
    Intertwines F G h (oneLabeling X) (twoLabeling X) c := by
  intro a
  rw [transfer_rightUnitor]
  have h1 : (F.map c).hom a = (μ F X X).hom ((δ F X X).hom ((F.map c).hom a)) :=
    (μ_δ_apply F X X _).symm
  have h2 : (G.map c).hom (h a) = (μ G X X).hom ((δ G X X).hom ((G.map c).hom (h a))) :=
    (μ_δ_apply G X X _).symm
  rw [h1, transfer_twoLabeling_μ, h2]
  exact congrArg (μ G X X).hom (LinearMap.congr_fun hc a).symm

/-- A counit `e : X ⟶ 𝟙` is compatible with `h` when `h` preserves the induced counits. -/
theorem intertwines_of_map_counit {e : X ⟶ 𝟙_ C}
    (he : (G.map e ≫ η G).hom ∘ₗ h = (F.map e ≫ η F).hom) :
    Intertwines F G h (oneLabeling X) (zeroLabeling X) e := by
  intro a
  rw [transfer_rightUnitor, transfer_zeroLabeling]
  refine (congrArg (ε G).hom (LinearMap.congr_fun he a).symm).trans ?_
  exact ε_η_apply G _

end Transfer

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {R : Type w} [CommRing R]
variable {F G : C ⥤ ModuleCat.{w} R} [F.Braided] [G.Braided] {X : C}
  {h : F.obj X →ₗ[R] G.obj X}

/-- For braided functors, the tensor powers of `h` are compatible with the braiding of two
adjacent factors of `X^{⊗(n+1)}`, at the identity labelings. -/
theorem intertwines_gen (n : ℕ) (i : Fin n) :
    Intertwines F G h (Iso.refl (BraidRep.tensorPow X (n + 1)))
      (Iso.refl (BraidRep.tensorPow X (n + 1))) (BraidRep.gen X n i).hom := by
  intro a
  refine (eq_transfer_of_coordinate F G h (Iso.refl _) _ _ ?_).symm
  rw [coordinate_refl, coordinate_refl, tensorPowEquiv_map_gen, tensorPowEquiv_map_gen,
    map_reindex, tensorPowEquiv_transfer_refl]

end Braided

end TensorCat
