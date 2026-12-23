/-
The matrix entries of the operator of a layer of cells between two surfaces.
-/
import Canon.Lemmas.StringNet.VertexMoveStateSum
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.IsOperator

/-!
# The operator of a layer of cells

The edges of a layer of cells between two surfaces are those of the surfaces and edges between them.
When the linear maps of the labelled cobordism are given in terms of these labels, the matrix
entries of its operator are sums over the labels of the edges between the surfaces.

## Main results

* `TuraevViro.CombinatorialCobordism.labelProj_operatorOf_labelIncl`: the matrix entries.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct DirectSum

namespace DirectSum

variable {k : Type*} [CommSemiring k] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] {N : κ → Type*} [∀ j, AddCommMonoid (N j)]
  [∀ j, Module k (N j)]

/-- The entry of a map with one entry. -/
theorem component_entryHom_lof (i : ι) (j : κ) (f : M i →ₗ[k] N j) (x : M i) :
    component k κ N j (entryHom k M N i j f (lof k ι M i x)) = f x :=
  (component.lof_self k j _).trans (congrArg f (component.lof_self k i x))

/-- The other entries in the source are zero. -/
theorem component_entryHom_lof_of_ne {i i' : ι} (h : i' ≠ i) (j' : κ) (j : κ)
    (f : M i' →ₗ[k] N j') (x : M i) :
    component k κ N j (entryHom k M N i' j' f (lof k ι M i x)) = 0 := by
  have h' : component k ι M i' (lof k ι M i x) = 0 := by rw [component.of, dif_neg h.symm]
  refine (congrArg (fun y => component k κ N j (lof k κ N j' (f y))) h').trans ?_
  simp

omit [DecidableEq ι] in
/-- The other entries in the target are zero. -/
theorem component_entryHom_of_ne {j j' : κ} (h : j' ≠ j) (i : ι) (f : M i →ₗ[k] N j')
    (x : DirectSum ι M) : component k κ N j (entryHom k M N i j' f x) = 0 := by
  change component k κ N j (lof k κ N j' (f (component k ι M i x))) = 0
  rw [component.of, dif_neg h]

end DirectSum

namespace TuraevViro.CombinatorialCobordism

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {M : CombinatorialCobordism N₁ N₂} {o : M.manifold.EdgeOrientation} {b : M.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} (h : M.Restricts o b o₁ b₁ o₂ b₂)
  {A : Type} [Finite A] (vert : A → M.manifold.toCellGluing.MEdge)

/-- **The matrix entries of the operator of a layer.**  The edges of the cobordism `M` are those of
the two surfaces and the edges `vert a` in the interior, and `L` gives its linear map in terms of
the labels of these edges. -/
theorem labelProj_operatorOf_labelIncl
    (hbij : Function.Bijective (Sum.elim (fun e => (M.source.edge e).1)
      (Sum.elim vert fun e => (M.target.edge e).1)))
    (hvert : ∀ v, ¬ M.manifold.toCellGluing.IsBoundaryEdge (vert v))
    (L : ∀ (X₁ : E₁ → C) (_ : A → C) (X₂ : E₂ → C),
      (⨂[k] f : F₁, (𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f)) →ₗ[k]
        ⨂[k] f : F₂, (𝟙_ C ⟶ boundaryWord N₂ o₂ b₂.1 X₂ f))
    (hlab : ∀ X : M.manifold.toCellGluing.MEdge → C,
      labelHom h k rfl rfl (M.manifold.labelledInvariant k o b X) =
        L (fun e => X (M.source.edge e).1) (fun v => X (vert v)) fun e => X (M.target.edge e).1)
    (l₁ : E₁ → SimpleClass C) (l₂ : E₂ → SimpleClass C)
    (x : ⨂[k] f : F₁, (𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 (fun e => (l₁ e).out) f)) :
    labelProj k C N₂ o₂ b₂.1 l₂ (operatorOf h k r Dg (labelIncl k C N₁ o₁ b₁.1 l₁ x)) =
      (Dg.1⁻¹ ^ M.manifold.twiceVertexNumber * ((∏ᶠ e, r.1 (l₁ e)) * ∏ᶠ e, r.1 (l₂ e))) •
        (∑ᶠ κ : A → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          L (fun e => (l₁ e).out) (fun v => (κ v).out) (fun e => (l₂ e).out)) x := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite E₁ := Finite.of_surjective _ N₁.edge_surjective
  have : Finite E₂ := Finite.of_surjective _ N₂.edge_surjective
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite E₁
  have := Fintype.ofFinite E₂
  have := Fintype.ofFinite A
  let ε := Equiv.ofBijective _ hbij
  have := Fintype.ofEquiv _ ε
  let Φ : (E₁ → SimpleClass C) × (A → SimpleClass C) × (E₂ → SimpleClass C) ≃
      (M.manifold.toCellGluing.MEdge → SimpleClass C) :=
    (((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans (Equiv.arrowCongr ε (Equiv.refl _))
  have hΦ : ∀ t x, Φ t (ε x) = Sum.elim t.1 (Sum.elim t.2.1 t.2.2) x := fun t x => by
    change Sum.elim t.1 (Sum.elim t.2.1 t.2.2) (ε.symm (ε x)) = _
    rw [ε.symm_apply_apply]
  have h₁ : ∀ t, (fun e => Φ t (M.source.edge e).1) = t.1 := fun t => funext fun e => hΦ t (.inl e)
  have hv : ∀ t, (fun v => Φ t (vert v)) = t.2.1 := fun t => funext fun v => hΦ t (.inr (.inl v))
  have h₂ : ∀ t, (fun e => Φ t (M.target.edge e).1) = t.2.2 :=
    fun t => funext fun e => hΦ t (.inr (.inr e))
  have hw : ∀ t, (∏ᶠ e, M.manifold.edgeWeight k r.1 (Φ t) e) =
      ((∏ᶠ e, r.1 (t.1 e)) * ∏ᶠ e, r.1 (t.2.2 e)) *
        ∏ᶠ v, PivotalCategoryB.scalarDim k (t.2.1 v).out := by
    intro t
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype, ← ε.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
      mul_assoc, mul_comm (∏ e, r.1 (t.2.2 e))]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
    · refine Finset.prod_congr rfl fun e _ => (if_pos (M.source.edge e).2).trans ?_
      rw [hΦ t (.inl e)]
      rfl
    · refine Finset.prod_congr rfl fun v _ => (if_neg (hvert v)).trans ?_
      rw [hΦ t (.inr (.inl v))]
      rfl
    · refine Finset.prod_congr rfl fun e _ => (if_pos (M.target.edge e).2).trans ?_
      rw [hΦ t (.inr (.inr e))]
      rfl
  have hlab' : ∀ (X : M.manifold.toCellGluing.MEdge → C) {X₁ : E₁ → C} {X₂ : E₂ → C} {a : A → C}
      (e₁ : (fun e => X (M.source.edge e).1) = X₁) (_ : (fun v => X (vert v)) = a)
      (e₂ : (fun e => X (M.target.edge e).1) = X₂),
      labelHom h k e₁ e₂ (M.manifold.labelledInvariant k o b X) = L X₁ a X₂ := by
    rintro X _ _ _ rfl rfl rfl
    exact hlab X
  let y : surfaceStateSpace k C N₁ o₁ b₁ := labelIncl k C N₁ o₁ b₁.1 l₁ x
  let p : surfaceStateSpace k C N₂ o₂ b₂ →ₗ[k] labelledStateSpace k N₂ o₂ b₂ fun e => (l₂ e).out :=
    labelProj k C N₂ o₂ b₂.1 l₂
  let P := p ∘ₗ LinearMap.applyₗ (M₂ := surfaceStateSpace k C N₂ o₂ b₂) y
  let _ : DecidableEq (E₁ → SimpleClass C) := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (E₂ → SimpleClass C) := fun a b => Classical.propDecidable (a = b)
  have hO := fun t => (labelOperator_eq h k (h₁ t) (h₂ t)).trans (congrArg
    (DirectSum.entryHom k
      (fun l₁ : E₁ → SimpleClass C => labelledStateSpace k N₁ o₁ b₁ fun e => (l₁ e).out)
      (fun l₂ : E₂ → SimpleClass C => labelledStateSpace k N₂ o₂ b₂ fun e => (l₂ e).out) t.1 t.2.2)
    (hlab' (fun e => (Φ t e).out) _ (congrArg (fun κ v => (κ v).out) (hv t)) _))
  have h₀ : ∀ t : (E₁ → SimpleClass C) × (A → SimpleClass C) × (E₂ → SimpleClass C), t.1 ≠ l₁ →
      P (labelOperator h k (Φ t)) = 0 := fun t ht =>
    (congrArg P (hO t)).trans (DirectSum.component_entryHom_lof_of_ne ht _ _ _ _)
  have h₀' : ∀ t : (E₁ → SimpleClass C) × (A → SimpleClass C) × (E₂ → SimpleClass C), t.2.2 ≠ l₂ →
      P (labelOperator h k (Φ t)) = 0 := fun t ht =>
    (congrArg P (hO t)).trans (DirectSum.component_entryHom_of_ne ht _ _ _)
  have hL : ∀ κ, P (labelOperator h k (Φ (l₁, κ, l₂))) =
      L (fun e => (l₁ e).out) (fun v => (κ v).out) (fun e => (l₂ e).out) x := fun κ =>
    (congrArg P (hO (l₁, κ, l₂))).trans (DirectSum.component_entryHom_lof _ _ _ _)
  refine (map_smul P _ _).trans (Eq.trans ?_ (mul_smul _ _ _).symm)
  refine congrArg _ (((congrArg P (finsum_eq_sum_of_fintype _)).trans
    ((map_sum P _ _).trans (Φ.sum_comp _).symm)).trans ?_)
  refine (Fintype.sum_of_injective (fun κ => (l₁, κ, l₂))
    (fun κ κ' hκ => congrArg (fun t => t.2.1) hκ) (fun κ => (((∏ᶠ e, r.1 (l₁ e)) *
      ∏ᶠ e, r.1 (l₂ e)) * ∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
        L (fun e => (l₁ e).out) (fun v => (κ v).out) (fun e => (l₂ e).out) x) _ (fun t ht => ?_)
      fun κ => ?_).symm.trans ?_
  · refine (map_smul P _ _).trans ?_
    by_cases h₁ : t.1 = l₁
    · exact (congrArg _ (h₀' t fun h₂ => ht ⟨t.2.1, by rw [← h₁, ← h₂]⟩)).trans (smul_zero _)
    · exact (congrArg _ (h₀ t h₁)).trans (smul_zero _)
  · exact ((map_smul P _ _).trans (congrArg₂ _ (hw (l₁, κ, l₂)) (hL κ))).symm
  · rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    exact (Finset.sum_congr rfl fun κ _ => mul_smul _ _ _).trans Finset.smul_sum.symm

end TuraevViro.CombinatorialCobordism
