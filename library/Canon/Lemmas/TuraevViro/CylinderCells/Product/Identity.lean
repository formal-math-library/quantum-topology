/-
The operator of a product.
-/
import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Operator
import Canon.Lemmas.TuraevViro.CylinderCells.Product.PrismValue
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Square

/-!
# The operator of a product

The labelled product of a surface with an interval is the labelled cylinder: the squares over the
edges change the colours of the strands, and the vertical edges are loops around the vertices.

## Main results

* `TuraevViro.dualDistrib_labelledInvariant_product`: the labelled product.
* `TuraevViro.isOperator_product`: the operator of the product is the state-sum operator of the
  cylinder.
-/

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet PivotalCategoryB Function
  StateSum TensorNetwork
open scoped TensorProduct

namespace TuraevViro

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (o : Orientation N)
  (b : {s : F → D // ∀ f, N.face (s f) = f})

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (X : E → C) (a : V → C) (X' : E → C)

/-- A vertex with loops around the vertices of the surface, followed by morphisms of its legs. -/
theorem cornerVertex_comp_listMap (G : ∀ x, leg N o (loopColour o a X) x ⟶ leg N o X' x)
    (T : ∀ x, ((a (N.vert x))ᘁ : C) ⊗ leg N o X x ⟶
      leg N o X' x ⊗ ((a (N.vert ((N.rot⁻¹ * N.flip) x)))ᘁ : C))
    (hT : ∀ x, T x = (ρ_ _).inv ≫ _ ◁ η_ (a (N.vert ((N.rot⁻¹ * N.flip) x))) _ ≫
      (α_ _ _ _).inv ≫ (loopConv o a X x ≫ G x) ▷ _) (f : F)
    (u : 𝟙_ C ⟶ boundaryWord N o b.1 X f) :
    cornerVertex o b.1 a (fun d => η_ (a (N.vert ((N.rot⁻¹ * N.flip) d))) _) X f u ≫
        listMap G (walk N (b.1 f)) = passedVertex N X a X' o b f T u := by
  rw [cornerVertex, Category.assoc, ← listMap_comp]
  refine (discDressWord_comp_listMap _ _ (fun x => loopConv o a X x ≫ G x) T
    (fun x => (hT x).symm) _ _ _ _ none u).trans ?_
  exact congrArg (fun t => _ ≫ _ ≫ t) (Category.id_comp _)

end Vertex

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- The map of the labelled cylinder, by dual bases of the morphisms on the edges. -/
theorem dualDistrib_project_loopsTensor [Fintype F] [Fintype E] [DecidableEq E] (a : V → C)
    (X X' : E → C) {ι : E → Type*} [∀ e, Fintype (ι e)]
    {β : ∀ e, ι e → (loopColour o a X e ⟶ X' e)} {γ : ∀ e, ι e → (X' e ⟶ loopColour o a X e)}
    (hβγ : ∀ e, IsDualPair (tracePairing (scalarTraceForm k) (loopColour o a X e) (X' e))
      (β e) (γ e))
    (T : ∀ e, ι e → ∀ x, ((a (N.vert x))ᘁ : C) ⊗ leg N o X x ⟶
      leg N o X' x ⊗ ((a (N.vert ((N.rot⁻¹ * N.flip) x)))ᘁ : C))
    (hT : ∀ x i, T (N.edge x) i x = (ρ_ _).inv ≫
      _ ◁ η_ (a (N.vert ((N.rot⁻¹ * N.flip) x))) _ ≫ (α_ _ _ _).inv ≫
        (loopConv o a X x ≫ signedMap (o.1 x) (β _ i) (γ _ i)) ▷ _)
    (u : ∀ f : F, 𝟙_ C ⟶ boundaryWord N o b.1 X f)
    (ζ : ∀ f : F, Module.Dual k (𝟙_ C ⟶ boundaryWord N o b.1 X' f)) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] f, ζ f) (project k N o b.1 (loopColour o a X) X'
        (loopsTensor k N o b.1 a X (PiTensorProduct.tprod k u))) =
      ∑ s : ∀ e, ι e, ∏ f, ζ f
        (passedVertex N X a X' o b f (fun x => T (N.edge x) (s _) x) (u f)) := by
  rw [project_eq_sum k N o b.1 b.2 _ _ β γ hβγ, LinearMap.sum_apply, map_sum, loopsTensor,
    PiTensorProduct.map_tprod]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply]
  exact Finset.prod_congr rfl fun f _ => congrArg (ζ f)
    (cornerVertex_comp_listMap N o b X a X' _ _ (fun x => hT x _) f (u f))

variable [CharZero k] [IsSpherical C]

/-- **The labelled product is the labelled cylinder.** -/
theorem dualDistrib_labelledInvariant_product [Finite F]
    {Y : (CombinatorialCobordism.product N).manifold.toCellGluing.MEdge → C} {X X' : E → C}
    {a : V → C} (hY : ∀ f : F, (CombinatorialCobordism.product N).manifold.cellLabel Y f =
      prismLabel N X a X' f)
    (u : ∀ f : F, 𝟙_ C ⟶ boundaryWord N o b.1 X f)
    (φ : ∀ f : F, 𝟙_ C ⟶ boundaryWord N.mirror (mirrorOrientation N o) (mirrorBase N b).1 X' f)
    (ψ : ∀ t : (CombinatorialCobordism.product N).manifold.BoundaryFace,
      (CombinatorialCobordism.product N).manifold.outerColours (productOrientation N o)
        (productFirstSides N o b) Y t.1)
    (hu : ∀ f, HEq (ψ ((CombinatorialCobordism.product N).source.face f)) (u f))
    (hφ : ∀ f, HEq (ψ ((CombinatorialCobordism.product N).target.face f)) (φ f)) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : (CombinatorialCobordism.product N).manifold.BoundaryFace,
          (CombinatorialCobordism.product N).manifold.coFaceColours k (productOrientation N o)
            (productFirstSides N o b) Y t.1.1 t.1.2 (ψ t))
        ((CombinatorialCobordism.product N).manifold.labelledInvariant k (productOrientation N o)
          (productFirstSides N o b) Y) =
      PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N o k X' b f (φ f))
        (project k N o b.1 (loopColour o a X) X'
          (loopsTensor k N o b.1 a X (PiTensorProduct.tprod k u))) := by
  classical
  have : Finite E := Finite.of_surjective _ N.edge_surjective
  have := Fintype.ofFinite E
  let _ := Fintype.ofFinite F
  let _ : Fintype (CombinatorialCobordism.product N).manifold.Cell := Fintype.ofFinite F
  obtain ⟨n, β, γ, q, hβγ, hq, hxy⟩ := exists_squareVectors N o k X a X' b Y hY
  let S := positiveSquares N o b
  let d : S.chosen → D := fun s => s.2.choose
  have hd : ∀ s, o.1 (d s) = true := fun s => s.2.choose_spec.1
  have hds : ∀ s, productSquare N (d s) = s.1 := fun s => s.2.choose_spec.2
  have hd' : ∀ s, o.1 (N.flip (d s)) = false := fun s => (o.2 _).trans (congrArg not (hd s))
  have hds' : ∀ s, productSquare N (N.flip (d s)) =
      (CombinatorialCobordism.product N).manifold.partner (productFirstSides N o b) s.1 := fun s =>
    (partner_productSquare N o b (d s)).symm.trans (congrArg _ (hds s))
  have hxd : ∀ (s : S.chosen) x, productSquare N x = s.1 → d s = x := fun s x h =>
    productSquare_injective N ((hds s).trans h.symm)
  let ε : S.chosen ≃ E := Equiv.ofBijective (fun s => N.edge (d s)) (by
    refine ⟨fun s s' h => ?_, fun e => ?_⟩
    · obtain h | h := (N.edge_eq_iff _ _).1 h
      · exact Subtype.ext ((hds s).symm.trans ((congrArg (productSquare N) h.symm).trans (hds s')))
      · have h' := hd s'
        rw [h, hd' s] at h'
        exact nomatch h'
    · obtain ⟨x, rfl⟩ := N.edge_surjective e
      cases hx : o.1 x
      · refine ⟨⟨productSquare N (N.flip x), N.flip x, (o.2 x).trans (congrArg not hx), rfl⟩, ?_⟩
        exact (congrArg N.edge (hxd _ (N.flip x) rfl)).trans (N.edge_flip_eq x)
      · exact ⟨⟨productSquare N x, x, hx, rfl⟩, congrArg N.edge (hxd _ x rfl)⟩)
  have := Fintype.ofEquiv _ ε.symm
  choose χ hχ hχn hχp using exists_outerColours N o b hY ψ
  let ε' := Equiv.piCongrLeft (fun e => Fin (n e)) ε
  have hε : ∀ s i, ε' s (N.edge (d i)) = s i := fun s i =>
    Equiv.piCongrLeft_apply_apply (fun e => Fin (n e)) ε s i
  refine ((CombinatorialCobordism.product N).manifold.dualDistrib_labelledInvariant k
    (productOrientation N o) (productFirstSides N o b) Y S (J := fun s => Fin (n (ε s)))
    (fun s j => χ (q _ j) s.1) (fun s j => χ (q _ j) _)
    (fun s => hxy (d s) (hd s) s.1 (hds s).symm (S.partner_ne s.1 s.2) _ _
      (fun j => hχp _ s.1 (d s) (hds s) (hd s)) fun j => hχn _ _ (N.flip (d s)) (hds' s) (hd' s)) ψ
    (fun s => χ fun x => q _ (ε' s (N.edge x)) x) (fun s t => eq_of_heq (hχ _ _ t rfl))
    (fun s i => eq_of_heq ?_) fun s i => eq_of_heq ?_).trans ?_
  · refine (hχp _ i.1 (d i) (hds i) (hd i)).trans
      (HEq.trans ?_ (hχp _ i.1 (d i) (hds i) (hd i)).symm)
    rw [hε]
    rfl
  · refine (hχn _ _ (N.flip (d i)) (hds' i) (hd' i)).trans
      (HEq.trans ?_ (hχn _ _ (N.flip (d i)) (hds' i) (hd' i)).symm)
    rw [N.edge_flip_eq, hε]
    rfl
  · have hsq : ∀ (f : F) (x : {x // N.face x = f}), productSquare N x.1 = ⟨f, .inr x⟩ := by
      rintro _ ⟨x, rfl⟩
      rfl
    have hval := fun (Q : ∀ x, 𝟙_ C ⟶ squareWord N X a X' o x) f =>
      graphEvaluation_prism N o b f k X a X' Q (hY f) (u f) (φ f) (fun i => χ Q ⟨f, i⟩)
        ((hχ Q _ _ (source_face_product N f)).trans (hu f))
        ((hχ Q _ _ (target_face_product N f)).trans (hφ f)) (fun x => hχn Q _ x.1 (hsq f x))
        fun x => hχp Q _ x.1 (hsq f x)
    refine (Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun f _ => hval _ f _).trans ?_
    refine (Equiv.sum_comp ε' fun s => ∏ f : (CombinatorialCobordism.product N).manifold.Cell,
      faceDuality N o k X' b f (φ f) (passedVertex N X a X' o b f
        (fun x => squarePass N X a X' o x (q (N.edge x) (s _) x)) (u f))).trans ?_
    exact (dualDistrib_project_loopsTensor N o b k _ _ _ hβγ
      (fun e i x => squarePass N X a X' o x (q e i x)) hq u _).symm

/-- **The operator of the product of a surface with an interval** is the state-sum operator of the
cylinder. -/
theorem isOperator_product [Finite F]
    (r : {r : TensorCat.SimpleClass C → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
        ∀ i, r (TensorCat.SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : TensorCat.SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}) :
    (CombinatorialCobordism.product N).IsOperator k r Dg (o₁ := o) (b₁ := b) (o₂ := o) (b₂ := b)
      (cylinderStateSum k N o b r) :=
  CombinatorialCobordism.isOperator_cylinderStateSum k r Dg (restricts_product N o b)
    (verticalEdge N) (bijective_productEdge N) (not_isBoundaryEdge_verticalEdge N)
    (twiceVertexNumber_product N) fun X =>
      dualDistrib_labelledInvariant_product N o b k (cellLabel_product N X)

end TuraevViro
