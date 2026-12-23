/-
The state space of a disjoint union of extended surfaces and the operator of the cylinder over it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.LabelledCells
import Canon.Lemmas.StringNet.ExtendedCylinderUnit
import Canon.Lemmas.StringNet.ExtendedStateSpace
import Canon.TuraevViro.Extended.Projector
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The state space of a disjoint union

The state space of a disjoint union of two extended surfaces is the tensor product of their
state spaces, and the operator of the cylinder over it is the tensor product of theirs.

## Main definitions

* `ShortProofs.TuraevViro.CellEmbedding.splitEdges`: a labelling as a pair of labellings.
* `ShortProofs.TuraevViro.CellEmbedding.spaceUnion`: two vectors as one of the union.

## Main results

* `ShortProofs.TuraevViro.CellEmbedding.bijective_spaceUnion`: the state space is the product.
* `ShortProofs.TuraevViro.CellEmbedding.cylinderOperator_union`: so is the cylinder operator.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViro.CellEmbedding

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat
open scoped TensorProduct

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F : Type t} [Finite D₁] [Finite D₂] [Finite D]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {ι₁ : CellEmbedding M₁ o₁ base₁.1 M o base.1} {ι₂ : CellEmbedding M₂ o₂ base₂.1 M o base.1}
  (h : IsUnion ι₁ ι₂)

/-- A function on the edges of the union as its two restrictions. -/
def splitEdges (S : Type*) : (E → S) ≃ (E₁ → S) × (E₂ → S) :=
  (Equiv.arrowCongr (Equiv.ofBijective _ h.edge).symm (Equiv.refl S)).trans
    (Equiv.sumArrowEquivProdArrow E₁ E₂ S)

/-- A function on the vertices of the union as its two restrictions. -/
def splitVertices (S : Type*) : (V → S) ≃ (V₁ → S) × (V₂ → S) :=
  (Equiv.arrowCongr (Equiv.ofBijective _ h.vert).symm (Equiv.refl S)).trans
    (Equiv.sumArrowEquivProdArrow V₁ V₂ S)

/-- The glued labelling restricts to the first labelling. -/
theorem splitEdges_symm_fst {S : Type*} (p : (E₁ → S) × (E₂ → S)) (e : E₁) :
    (splitEdges h S).symm p (ι₁.edge e) = p.1 e :=
  congrFun (congrArg Prod.fst ((splitEdges h S).apply_symm_apply p)) e

/-- The glued labelling restricts to the second labelling. -/
theorem splitEdges_symm_snd {S : Type*} (p : (E₁ → S) × (E₂ → S)) (e : E₂) :
    (splitEdges h S).symm p (ι₂.edge e) = p.2 e :=
  congrFun (congrArg Prod.snd ((splitEdges h S).apply_symm_apply p)) e

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Y : F → Option (Center C)}
  (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f)) (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Vectors of two labellings, one of each part, have a union on the glued labelling. -/
theorem exists_spaceUnion :
    ∃ U : extendedStateSpace k C M₁ o₁ base₁ Y₁ ⊗[k] extendedStateSpace k C M₂ o₂ base₂ Y₂ →ₗ[k]
        extendedStateSpace k C M o base Y,
      ∀ {l₁ : E₁ → SimpleClass C} {l₂ : E₂ → SimpleClass C} {l : E → SimpleClass C}
        (h₁ : ∀ e, l₁ e = l (ι₁.edge e)) (h₂ : ∀ e, l₂ e = l (ι₂.edge e)) (x₁ x₂),
        U (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ x₁ ⊗ₜ discLabelIncl k M₂ o₂ base₂ Y₂ l₂ x₂) =
          discLabelIncl k M o base Y l
            (labelledUnion h k (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e))
              (fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e)) hY₁ hY₂ (x₁ ⊗ₜ x₂)) := by
  classical
  refine ⟨DirectSum.toModule k ((E₁ → SimpleClass C) × (E₂ → SimpleClass C))
      (extendedStateSpace k C M o base Y) (fun p =>
        discLabelIncl k M o base Y ((splitEdges h _).symm p) ∘ₗ
          labelledUnion h k (fun e => congrArg (fun i : SimpleClass C => i.out)
              (splitEdges_symm_fst h p e).symm)
            (fun e => congrArg (fun i : SimpleClass C => i.out) (splitEdges_symm_snd h p e).symm)
            hY₁ hY₂) ∘ₗ
    (TensorProduct.directSum k k
      (fun l₁ : E₁ → SimpleClass C =>
        ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 (fun e => (l₁ e).out) f)))
      (fun l₂ : E₂ → SimpleClass C =>
        ⨂[k] f, (𝟙_ C ⟶ discWord (Y₂ f)
          (boundaryWord M₂ o₂ base₂.1 (fun e => (l₂ e).out) f)))).toLinearMap, ?_⟩
  intro l₁ l₂ l h₁ h₂ x₁ x₂
  obtain rfl : l₁ = l ∘ ι₁.edge := funext h₁
  obtain rfl : l₂ = l ∘ ι₂.edge := funext h₂
  have key : ∀ (l' : E → SimpleClass C) (_ : l' = l)
      (h₁' : ∀ e, (l (ι₁.edge e)).out = (l' (ι₁.edge e)).out)
      (h₂' : ∀ e, (l (ι₂.edge e)).out = (l' (ι₂.edge e)).out),
      discLabelIncl k M o base Y l' (labelledUnion h k h₁' h₂' hY₁ hY₂ (x₁ ⊗ₜ x₂)) =
        discLabelIncl k M o base Y l (labelledUnion h k (fun _ => rfl) (fun _ => rfl) hY₁ hY₂
          (x₁ ⊗ₜ x₂)) := by
    intro l' hl h₁' h₂'
    subst hl
    rfl
  refine Eq.trans ?_ (key ((splitEdges h _).symm (l ∘ ι₁.edge, l ∘ ι₂.edge))
    ((splitEdges h _).symm_apply_apply l)
    (fun e => congrArg (fun i : SimpleClass C => i.out)
      (splitEdges_symm_fst h (l ∘ ι₁.edge, l ∘ ι₂.edge) e).symm)
    (fun e => congrArg (fun i : SimpleClass C => i.out)
      (splitEdges_symm_snd h (l ∘ ι₁.edge, l ∘ ι₂.edge) e).symm))
  exact (congrArg _ (TensorProduct.directSum_lof_tmul_lof (R := k) (S := k)
      (M₁ := fun l₁ : E₁ → SimpleClass C =>
        ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 (fun e => (l₁ e).out) f)))
      (M₂ := fun l₂ : E₂ → SimpleClass C =>
        ⨂[k] f, (𝟙_ C ⟶ discWord (Y₂ f) (boundaryWord M₂ o₂ base₂.1 (fun e => (l₂ e).out) f)))
      _ _ _ _)).trans (DirectSum.toModule_lof k _ _)

/-- Vectors of the state spaces of the two parts as one vector of the union. -/
def spaceUnion :
    extendedStateSpace k C M₁ o₁ base₁ Y₁ ⊗[k] extendedStateSpace k C M₂ o₂ base₂ Y₂ →ₗ[k]
      extendedStateSpace k C M o base Y :=
  (exists_spaceUnion h k hY₁ hY₂).choose

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The union of the vectors of two labellings lies in the summand of the glued labelling. -/
theorem spaceUnion_incl {l₁ : E₁ → SimpleClass C} {l₂ : E₂ → SimpleClass C}
    {l : E → SimpleClass C} (h₁ : ∀ e, l₁ e = l (ι₁.edge e)) (h₂ : ∀ e, l₂ e = l (ι₂.edge e))
    (x₁ : ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 (fun e => (l₁ e).out) f)))
    (x₂ : ⨂[k] f,
      (𝟙_ C ⟶ discWord (Y₂ f) (boundaryWord M₂ o₂ base₂.1 (fun e => (l₂ e).out) f))) :
    spaceUnion h k hY₁ hY₂
        (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ x₁ ⊗ₜ discLabelIncl k M₂ o₂ base₂ Y₂ l₂ x₂) =
      discLabelIncl k M o base Y l
        (labelledUnion h k (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e))
          (fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e)) hY₁ hY₂ (x₁ ⊗ₜ x₂)) :=
  (exists_spaceUnion h k hY₁ hY₂).choose_spec h₁ h₂ x₁ x₂

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Linear maps out of the product of the two state spaces agree when they do so on pure
vectors of two labellings. -/
theorem spaceUnion_hom_ext {N : Type*} [AddCommGroup N] [Module k N]
    {f g : extendedStateSpace k C M₁ o₁ base₁ Y₁ ⊗[k] extendedStateSpace k C M₂ o₂ base₂ Y₂ →ₗ[k]
      N}
    (hfg : ∀ l₁ x₁ l₂ x₂,
      f (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ x₁ ⊗ₜ discLabelIncl k M₂ o₂ base₂ Y₂ l₂ x₂) =
        g (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ x₁ ⊗ₜ discLabelIncl k M₂ o₂ base₂ Y₂ l₂ x₂)) :
    f = g :=
  TensorProduct.ext (discLabelIncl_hom_ext k M₁ o₁ base₁ Y₁ fun l₁ x₁ =>
    discLabelIncl_hom_ext k M₂ o₂ base₂ Y₂ fun l₂ x₂ => hfg l₁ x₁ l₂ x₂)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The state space of a disjoint union is the tensor product of the state spaces.** -/
theorem bijective_spaceUnion : Function.Bijective (spaceUnion h k hY₁ hY₂) := by
  classical
  obtain ⟨T, hT⟩ := DirectSum.exists_linearEquiv_lof
    (fun p : (E₁ → SimpleClass C) × (E₂ → SimpleClass C) =>
      (⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f)
          (boundaryWord M₁ o₁ base₁.1 (fun e => (p.1 e).out) f))) ⊗[k]
        (⨂[k] f, (𝟙_ C ⟶ discWord (Y₂ f)
          (boundaryWord M₂ o₂ base₂.1 (fun e => (p.2 e).out) f))))
    (fun l : E → SimpleClass C =>
      ⨂[k] f, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)))
    (splitEdges h _).symm fun p => LinearEquiv.ofBijective _ (bijective_labelledUnion h k
      (fun e => congrArg (fun i : SimpleClass C => i.out) (splitEdges_symm_fst h p e).symm)
      (fun e => congrArg (fun i : SimpleClass C => i.out) (splitEdges_symm_snd h p e).symm)
      hY₁ hY₂)
  let τ := TensorProduct.directSum k k
    (fun l₁ : E₁ → SimpleClass C =>
      ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 (fun e => (l₁ e).out) f)))
    (fun l₂ : E₂ → SimpleClass C =>
      ⨂[k] f, (𝟙_ C ⟶ discWord (Y₂ f) (boundaryWord M₂ o₂ base₂.1 (fun e => (l₂ e).out) f)))
  have hU : spaceUnion h k hY₁ hY₂ = T.toLinearMap ∘ₗ τ.toLinearMap :=
    spaceUnion_hom_ext k fun l₁ x₁ l₂ x₂ =>
      (spaceUnion_incl h k hY₁ hY₂ (fun e => (splitEdges_symm_fst h (l₁, l₂) e).symm)
        (fun e => (splitEdges_symm_snd h (l₁, l₂) e).symm) x₁ x₂).trans
      ((hT (l₁, l₂) (x₁ ⊗ₜ x₂)).symm.trans (congrArg T
        (TensorProduct.directSum_lof_tmul_lof (R := k) (S := k)
          (M₁ := fun l₁ : E₁ → SimpleClass C =>
            ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 (fun e => (l₁ e).out) f)))
          (M₂ := fun l₂ : E₂ → SimpleClass C =>
            ⨂[k] f, (𝟙_ C ⟶ discWord (Y₂ f)
              (boundaryWord M₂ o₂ base₂.1 (fun e => (l₂ e).out) f)))
          l₁ x₁ l₂ x₂).symm))
  rw [hU]
  exact T.bijective.comp τ.bijective

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The cylinder operator on the summand of a labelling, in any characteristic. -/
theorem cylinderOperator_incl (l : E → SimpleClass C)
    (y : ⨂[k] f, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))) :
    _root_.TuraevViro.cylinderOperator k M o base Y r (discLabelIncl k M o base Y l y) =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        (∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
          ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
            (discLabelIncl k M o base Y l' ∘ₗ
              discProject k M o base.1 Y (loopColour o (fun v => (κ v).out) fun e => (l e).out)
                (fun e => (l' e).out) ∘ₗ
              discLoopsTensor k M o base.1 Y (fun v => (κ v).out) fun e => (l e).out)) y := by
  classical
  exact congrArg (fun z : extendedStateSpace k C M o base Y =>
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V • z)
    (DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
      ⨂[k] f, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))) k l y)

/-- **The operator of the cylinder over a disjoint union is the tensor product of the two
operators.** -/
theorem cylinderOperator_union :
    _root_.TuraevViro.cylinderOperator k M o base Y r ∘ₗ spaceUnion h k hY₁ hY₂ =
      spaceUnion h k hY₁ hY₂ ∘ₗ TensorProduct.map
        (_root_.TuraevViro.cylinderOperator k M₁ o₁ base₁ Y₁ r)
        (_root_.TuraevViro.cylinderOperator k M₂ o₂ base₂ Y₂ r) := by
  classical
  let _ : Fintype (SimpleClass C) :=
    @Fintype.ofFinite _ (SimpleClass.finite_of_isFiniteAbelian k C)
  let _ : Fintype E := @Fintype.ofFinite _ (Finite.of_surjective M.edge M.edge_surjective)
  let _ : Fintype V := @Fintype.ofFinite _ (Finite.of_surjective M.vert M.vert_surjective)
  let _ : Fintype E₁ := @Fintype.ofFinite _ (Finite.of_surjective M₁.edge M₁.edge_surjective)
  let _ : Fintype V₁ := @Fintype.ofFinite _ (Finite.of_surjective M₁.vert M₁.vert_surjective)
  let _ : Fintype E₂ := @Fintype.ofFinite _ (Finite.of_surjective M₂.edge M₂.edge_surjective)
  let _ : Fintype V₂ := @Fintype.ofFinite _ (Finite.of_surjective M₂.vert M₂.vert_surjective)
  refine spaceUnion_hom_ext k fun l₁ x₁ l₂ x₂ => ?_
  set l := (splitEdges h (SimpleClass C)).symm (l₁, l₂) with hl
  have h₁ : ∀ e, l₁ e = l (ι₁.edge e) := fun e => (splitEdges_symm_fst h (l₁, l₂) e).symm
  have h₂ : ∀ e, l₂ e = l (ι₂.edge e) := fun e => (splitEdges_symm_snd h (l₁, l₂) e).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    spaceUnion_incl h k hY₁ hY₂ h₁ h₂, cylinderOperator_incl,
    cylinderOperator_incl, cylinderOperator_incl]
  have hcard : Nat.card V = Nat.card V₁ + Nat.card V₂ :=
    (Nat.card_congr (Equiv.ofBijective _ h.vert)).symm.trans Nat.card_sum
  have hprodV : ∀ g : V → k, ∏ v, g v = (∏ v, g (ι₁.vert v)) * ∏ v, g (ι₂.vert v) := fun g => by
    rw [← (Equiv.ofBijective _ h.vert).prod_comp g, Fintype.prod_sum_type]
    rfl
  have hprodE : ∀ g : E → k, ∏ e, g e = (∏ e, g (ι₁.edge e)) * ∏ e, g (ι₂.edge e) := fun g => by
    rw [← (Equiv.ofBijective _ h.edge).prod_comp g, Fintype.prod_sum_type]
    rfl
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.smul_sum, smul_smul,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.prodCongr (splitEdges h (SimpleClass C))
    (splitVertices h (SimpleClass C))).trans ((Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodComm _ _))) _ _ fun p => ?_
  obtain ⟨l', κ⟩ := p
  rw [discLoopsTensor_union h k (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e))
      (fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e)) hY₁ hY₂
      (a₁ := fun v => (κ (ι₁.vert v)).out) (a₂ := fun v => (κ (ι₂.vert v)).out)
      (fun _ => rfl) (fun _ => rfl),
    discProject_union h k (X₁' := fun e => (l' (ι₁.edge e)).out)
      (X₂' := fun e => (l' (ι₂.edge e)).out) _ _ (fun _ => rfl) (fun _ => rfl),
    hcard, pow_add, hprodV, hprodE]
  simp only [← h₁, ← h₂]
  rw [show ((splitEdges h (SimpleClass C)).prodCongr (splitVertices h (SimpleClass C))).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodComm _ _)) (l', κ) =
        ((l' ∘ ι₂.edge, κ ∘ ι₂.vert), (l' ∘ ι₁.edge, κ ∘ ι₁.vert)) from rfl]
  simp only [Function.comp_apply]
  refine Eq.trans ?_ ((congrArg (spaceUnion h k hY₁ hY₂) (TensorProduct.smul_tmul' _ _ _).symm
    ).trans (map_smul (spaceUnion h k hY₁ hY₂) _ _)).symm
  refine congrArg₂ (fun (c : k) (z : extendedStateSpace k C M o base Y) => c • z) ?_
    (spaceUnion_incl h k hY₁ hY₂ (fun _ => rfl) (fun _ => rfl) _ _).symm
  ring

end ShortProofs.TuraevViro.CellEmbedding
