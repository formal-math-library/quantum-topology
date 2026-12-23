/-
The operator of a composite of two combinatorial cobordisms.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.CompositeLabel
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.CompositeWeights

/-!
# The gluing law

The Turaev–Viro operator of a composite of two combinatorial cobordisms is the composite of the
operators of the two parts.

## Main results

* `TuraevViro.CombinatorialCobordism.operatorOf_trans`: the gluing law.
-/

universe w v u

namespace DirectSum

variable {k : Type*} [CommSemiring k] {ι κ τ : Type*} [DecidableEq κ] [DecidableEq τ]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] {N : κ → Type*}
  [∀ j, AddCommMonoid (N j)] [∀ j, Module k (N j)] {P : τ → Type*} [∀ j, AddCommMonoid (P j)]
  [∀ j, Module k (P j)]

/-- Maps with one entry compose like their entries. -/
theorem entryHom_comp_entryHom (i : ι) (j : κ) (t : τ) (f : M i →ₗ[k] N j) (g : N j →ₗ[k] P t) :
    entryHom k N P j t g ∘ₗ entryHom k M N i j f = entryHom k M P i t (g ∘ₗ f) :=
  LinearMap.ext fun x => congrArg (fun y => lof k τ P t (g y))
    (component.lof_self k j (f (component k ι M i x)))

/-- Maps with one entry compose to zero when the summands differ. -/
theorem entryHom_comp_entryHom_of_ne {i : ι} {j j' : κ} {t : τ} (h : j ≠ j') (f : M i →ₗ[k] N j)
    (g : N j' →ₗ[k] P t) : entryHom k N P j' t g ∘ₗ entryHom k M N i j f = 0 :=
  LinearMap.ext fun x => by
    have h' : component k κ N j' (lof k κ N j (f (component k ι M i x))) = 0 := by
      rw [component.of, dif_neg h]
    refine (congrArg (fun y => lof k τ P t (g y)) h').trans ?_
    rw [map_zero, map_zero]
    rfl

end DirectSum

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory MonoidalCategory TensorCat StringNet CellGluing.Seam
open scoped TensorProduct DirectSum

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ : Type} [Finite D₁] [Finite D₂] [Finite D₃]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₃ : CombinatorialMapB D₃ V₃ E₃ F₃} (W : CombinatorialCobordism N₁ N₂)
  (W' : CombinatorialCobordism N₂ N₃) {b : (W.trans W').manifold.FirstSides}
  {o : (W.trans W').manifold.EdgeOrientation} {o₁ : Orientation N₁}
  {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} {o₃ : Orientation N₃}
  {b₃ : {s : F₃ → D₃ // ∀ f, N₃.face (s f) = f}}
  (h : W.Restricts (orientationInl (W.isManifold_seam W') o)
    (firstSidesInl (W.isManifold_seam W') b) o₁ b₁ o₂ b₂)
  (h' : W'.Restricts (orientationInr (W.isManifold_seam W') o)
    (firstSidesInr (W.isManifold_seam W') b) o₂ b₂ o₃ b₃)
  (h'' : (W.trans W').Restricts o b o₁ b₁ o₃ b₃)
  (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The term of a labelling of a composite. -/
theorem labelOperator_trans (l : (W.trans W').manifold.toCellGluing.MEdge → SimpleClass C) :
    labelOperator h' k (l ∘ (W.seam W').edgeInr) ∘ₗ labelOperator h k (l ∘ (W.seam W').edgeInl) =
      labelOperator h'' k l := by
  classical
  have h₂ : (fun e => l ((W.seam W').edgeInr (W'.source.edge e).1)) =
      fun e => l ((W.seam W').edgeInl (W.target.edge e).1) :=
    funext fun e => congrArg l ((W.isGluedAlong_edge W').apply_eq e).symm
  refine (congrArg₂ (fun g f => g ∘ₗ f)
    (labelOperator_eq h' k (l := l ∘ (W.seam W').edgeInr) h₂ rfl)
    (labelOperator_eq h k (l := l ∘ (W.seam W').edgeInl) rfl rfl)).trans ?_
  refine (DirectSum.entryHom_comp_entryHom _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (labelOperator_eq h'' k (l := l)
    (l₁ := fun e => l ((W.seam W').edgeInl (W.source.edge e).1))
    (l₂ := fun e => l ((W.seam W').edgeInr (W'.target.edge e).1)) rfl rfl).symm
  exact congrArg _ (W.labelHom_trans W' h h' k (X := fun e => (l e).out) rfl
    (congrArg (fun l e => (l e).out) h₂) h'' rfl rfl rfl rfl).symm

/-- The terms of labellings that differ on the common surface compose to zero. -/
theorem labelOperator_comp_of_ne (l : W.manifold.toCellGluing.MEdge → SimpleClass C)
    (l' : W'.manifold.toCellGluing.MEdge → SimpleClass C)
    (hl : (l ∘ fun e => (W.target.edge e).1) ≠ l' ∘ fun e => (W'.source.edge e).1) :
    labelOperator h' k l' ∘ₗ labelOperator h k l = 0 := by
  classical
  exact DirectSum.entryHom_comp_entryHom_of_ne hl _ _

variable (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

/-- **The gluing law.**  The operator of a composite is the composite of the operators. -/
theorem operatorOf_trans :
    operatorOf h'' k r Dg = operatorOf h' k r Dg ∘ₗ operatorOf h k r Dg := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite W.manifold.toCellGluing.MEdge
  have := Fintype.ofFinite W'.manifold.toCellGluing.MEdge
  have hf : Fintype (W.seam W').cells.MEdge :=
    Fintype.ofFinite (W.trans W').manifold.toCellGluing.MEdge
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hT : ∑ᶠ l, (∏ᶠ e, (W.trans W').manifold.edgeWeight k r.1 l e) • labelOperator h'' k l =
      ∑ l : (W.seam W').cells.MEdge → SimpleClass C,
        ((∏ᶠ e, W.manifold.edgeWeight k r.1 (l ∘ (W.seam W').edgeInl) e) *
          ∏ᶠ e, W'.manifold.edgeWeight k r.1 (l ∘ (W.seam W').edgeInr) e) •
        (labelOperator h' k (l ∘ (W.seam W').edgeInr) ∘ₗ
          labelOperator h k (l ∘ (W.seam W').edgeInl)) := by
    refine (finsum_eq_sum_of_fintype (α := (W.seam W').cells.MEdge → SimpleClass C) _).trans ?_
    exact Finset.sum_congr rfl fun l _ => congrArg₂ (· • ·) (W.finprod_edgeWeight_trans W' k hr l)
      (W.labelOperator_trans W' h h' h'' k l).symm
  have hs := (W.isGluedAlong_edge W').sum_functions (fun l l' =>
    ((∏ᶠ e, W.manifold.edgeWeight k r.1 l e) * ∏ᶠ e, W'.manifold.edgeWeight k r.1 l' e) •
      (labelOperator h' k l' ∘ₗ labelOperator h k l)) fun l l' hl => by
    rw [W.labelOperator_comp_of_ne W' h h' k l l' hl, smul_zero]
  refine (congrArg (Dg.1⁻¹ ^ _ • ·) (hT.trans hs.symm)).trans ?_
  rw [W.twiceVertexNumber_trans W', operatorOf, operatorOf]
  generalize Dg.1⁻¹ = g
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, ← pow_add, add_comm W'.manifold.twiceVertexNumber]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul]

end TuraevViro.CombinatorialCobordism
