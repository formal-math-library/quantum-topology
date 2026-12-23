/-
The operator of a cobordism with the edges of a product.
-/
import Canon.Lemmas.StringNet.VertexMoveStateSum
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.IsOperator
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorValue
import Canon.StringNet.Cylinder

/-!
# The operator of a product

A combinatorial cobordism from a surface to itself has the edges of a product when these are the
edges of the two copies of the surface and one interior edge for every vertex. Its operator is the
state-sum operator of the cylinder as soon as this holds for every labelling of the edges.

## Main results

* `TuraevViro.CombinatorialCobordism.operatorOf_eq_cylinderStateSum`: the operator, when the linear
  maps of the labelled cobordism are those of the labelled cylinder.
* `TuraevViro.CombinatorialCobordism.isOperator_cylinderStateSum`: the same, said by matrix entries.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct DirectSum

namespace DirectSum

/-- A linear map from a finite direct sum is the sum of its restrictions to the summands. -/
theorem toModule_eq_sum {k ι P : Type*} [CommSemiring k] [Fintype ι] [hι : DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] [AddCommMonoid P] [Module k P]
    (B : ∀ i, M i →ₗ[k] P) : toModule k ι P B = ∑ i, B i ∘ₗ component k ι M i := by
  refine linearMap_ext k fun i => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, toModule_lof, LinearMap.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [component.lof_self]
  · intro j _ hj
    rw [component.of, dif_neg (Ne.symm hj), map_zero]
  · simp

end DirectSum

namespace TuraevViro.CombinatorialCobordism

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  {D V E F : Type} [Finite D] {N : CombinatorialMapB D V E F} {M : CombinatorialCobordism N N}
  {o : M.manifold.EdgeOrientation} {b : M.manifold.FirstSides} {oN : Orientation N}
  {bN : {s : F → D // ∀ f, N.face (s f) = f}} (h : M.Restricts o b oN bN oN bN)
  (vert : V → M.manifold.toCellGluing.MEdge)

/-- **The operator of a product.**  A cobordism has the edges of a product over the surface `N`: the
edges of the two copies of `N` and an interior edge `vert v` for every vertex `v`, and no vertices
but those of the two copies.  If for all labels of the edges its linear map is that of the labelled
cylinder, its operator is the state-sum operator of the cylinder. -/
theorem operatorOf_eq_cylinderStateSum
    (hbij : Function.Bijective (Sum.elim (fun e => (M.source.edge e).1)
      (Sum.elim vert fun e => (M.target.edge e).1)))
    (hvert : ∀ v, ¬ M.manifold.toCellGluing.IsBoundaryEdge (vert v))
    (hV : M.manifold.twiceVertexNumber = 2 * Nat.card V)
    (hlab : ∀ X : M.manifold.toCellGluing.MEdge → C,
      labelHom h k rfl rfl (M.manifold.labelledInvariant k o b X) =
        project k N oN bN.1 (loopColour oN (fun v => X (vert v)) fun e => X (M.source.edge e).1)
            (fun e => X (M.target.edge e).1) ∘ₗ
          loopsTensor k N oN bN.1 (fun v => X (vert v)) fun e => X (M.source.edge e).1) :
    operatorOf h k r Dg = cylinderStateSum k N oN bN r := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite E := Finite.of_surjective _ N.edge_surjective
  have : Finite V := Finite.of_surjective _ N.vert_surjective
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite E
  have := Fintype.ofFinite V
  let ε := Equiv.ofBijective _ hbij
  have := Fintype.ofEquiv _ ε
  let Φ : (E → SimpleClass C) × (V → SimpleClass C) × (E → SimpleClass C) ≃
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
      (∏ᶠ v, PivotalCategoryB.scalarDim k (t.2.1 v).out) * ∏ᶠ e, r.1 (t.1 e) * r.1 (t.2.2 e) := by
    intro t
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      ← ε.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.prod_mul_distrib,
      mul_left_comm]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
    · refine Finset.prod_congr rfl fun v _ => (if_neg (hvert v)).trans ?_
      rw [hΦ t (.inr (.inl v))]
      rfl
    · refine Finset.prod_congr rfl fun e _ => (if_pos (M.source.edge e).2).trans ?_
      rw [hΦ t (.inl e)]
      rfl
    · refine Finset.prod_congr rfl fun e _ => (if_pos (M.target.edge e).2).trans ?_
      rw [hΦ t (.inr (.inr e))]
      rfl
  have hD : Dg.1⁻¹ ^ M.manifold.twiceVertexNumber =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V := by
    rw [← sq_eq_finsum_scalarDim_sq k Dg.2, hV, pow_mul, inv_pow]
  unfold operatorOf cylinderStateSum weightedCylinderSum
  rw [hD]
  refine congrArg (_ • ·) ?_
  have hlab' : ∀ (X : M.manifold.toCellGluing.MEdge → C) {X₁ X₂ : E → C} {a : V → C}
      (e₁ : (fun e => X (M.source.edge e).1) = X₁) (_ : (fun v => X (vert v)) = a)
      (e₂ : (fun e => X (M.target.edge e).1) = X₂),
      labelHom h k e₁ e₂ (M.manifold.labelledInvariant k o b X) =
        project k N oN bN.1 (loopColour oN a X₁) X₂ ∘ₗ loopsTensor k N oN bN.1 a X₁ := by
    rintro X _ _ _ rfl rfl rfl
    exact hlab X
  refine Eq.trans ?_ (DirectSum.toModule_eq_sum (hι := Classical.decEq _) _).symm
  rw [finsum_eq_sum_of_fintype, ← Φ.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Fintype.sum_prod_type_right, finsum_eq_sum_of_fintype]
  refine Eq.trans ?_ (map_sum (LinearMap.lcomp k _ (DirectSum.component k _ _ l₁)) _ _).symm
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [finsum_eq_sum_of_fintype]
  refine Eq.trans ?_ (map_sum (LinearMap.lcomp k _ (DirectSum.component k _ _ l₁)) _ _).symm
  refine Finset.sum_congr rfl fun κ _ => ?_
  refine Eq.trans ?_ (map_smul (LinearMap.lcomp k _ (DirectSum.component k _ _ l₁)) _ _).symm
  rw [hw]
  refine congrArg (HSMul.hSMul _) ?_
  refine (labelOperator_eq h k (h₁ (l₁, κ, l₂)) (h₂ (l₁, κ, l₂))).trans ?_
  rw [hlab' _ _ (congrArg (fun κ v => (κ v).out) (hv (l₁, κ, l₂))) _]
  rfl

include h in
/-- The same, when the matrix entries of the labelled cobordism are those of the labelled
cylinder. -/
theorem isOperator_cylinderStateSum [Finite F]
    (hbij : Function.Bijective (Sum.elim (fun e => (M.source.edge e).1)
      (Sum.elim vert fun e => (M.target.edge e).1)))
    (hvert : ∀ v, ¬ M.manifold.toCellGluing.IsBoundaryEdge (vert v))
    (hV : M.manifold.twiceVertexNumber = 2 * Nat.card V)
    (hlab : ∀ (X : M.manifold.toCellGluing.MEdge → C)
      (u : ∀ f : F, 𝟙_ C ⟶ boundaryWord N oN bN.1 (fun e => X (M.source.edge e).1) f)
      (φ : ∀ f : F, 𝟙_ C ⟶ boundaryWord N.mirror (mirrorOrientation N oN) (mirrorBase N bN).1
        (fun e => X (M.target.edge e).1) f)
      (ψ : ∀ t : M.manifold.BoundaryFace, M.manifold.outerColours o b X t.1),
      (∀ f, HEq (ψ (M.source.face f)) (u f)) → (∀ f, HEq (ψ (M.target.face f)) (φ f)) →
      PiTensorProduct.dualDistrib (⨂ₜ[k] t : M.manifold.BoundaryFace,
            M.manifold.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
          (M.manifold.labelledInvariant k o b X) =
        PiTensorProduct.dualDistrib
            (⨂ₜ[k] f, faceDuality N oN k (fun e => X (M.target.edge e).1) bN f (φ f))
          (project k N oN bN.1 (loopColour oN (fun v => X (vert v)) fun e => X (M.source.edge e).1)
            (fun e => X (M.target.edge e).1)
            (loopsTensor k N oN bN.1 (fun v => X (vert v)) (fun e => X (M.source.edge e).1)
              (PiTensorProduct.tprod k u)))) :
    M.IsOperator k r Dg (o₁ := oN) (b₁ := bN) (o₂ := oN) (b₂ := bN)
      (cylinderStateSum k N oN bN r) :=
  ⟨o, b, h, (operatorOf_eq_cylinderStateSum k r Dg h vert hbij hvert hV fun X =>
    labelHom_eq k h rfl rfl _ _ (hlab X)).symm⟩

end TuraevViro.CombinatorialCobordism
