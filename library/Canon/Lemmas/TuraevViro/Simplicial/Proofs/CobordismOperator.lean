/-
The operator of a triangulated cobordism is that of its cell decomposition.
-/
import Canon.Lemmas.TuraevViro.Simplicial.BoundaryHom
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.CobordismWeight

/-!
# The operator of a triangulated cobordism

A triangulated cobordism without discs is a combinatorial cobordism with the tetrahedra as 3-cells.
The state sum of the triangulation is the Turaev–Viro operator of this cobordism.

## Main definitions

* `TuraevViro.DiscClosure.spaceEquiv`: without discs the state space of a triangulated surface is
  that of its combinatorial map.

## Main results

* `TuraevViro.RelativeComplex.labelHom_comp_labelledEquiv`: a vector of the labelled boundary gives
  the same linear map in both theories.
* `TuraevViro.RelativeComplex.spaceEquiv_comp_map`: the two operators agree.
-/

universe w v u

open PreAbstractSimplicialComplex CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct DirectSum

namespace TuraevViro

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q)

section Hom

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  (ℓ : L.OrdEdge → SimpleClass C)

/-- On products, the colours of the first surface are evaluated and those of the second kept. -/
theorem RelativeComplex.boundaryHom_tprod [Fintype K.OrdTriangle] (hL) (w x) :
    W.boundaryHom hL k ℓ (PiTensorProduct.tprod k w) (PiTensorProduct.tprod k x) =
      (∏ t, faceDuality S.toMap S.orientation k (fun e => (ℓ (W.sourceEdge e)).out) S.base (.inl t)
        (w (W.endFace hL (.inl t)) ≫ eqToHom (W.boundaryWord_source (fun e => (ℓ e).out)
          (W.faceTriangle_endFace hL (.inl t)))) (x t)) •
      ⨂ₜ[k] t, w (W.endFace hL (.inr t)) ≫ eqToHom (W.boundaryWord_target (fun e => (ℓ e).out)
        (W.faceTriangle_endFace hL (.inr t))) :=
  PiTensorProduct.splitHom_tprod (W.endFace hL)
    (V := fun f => (cellManifold hL).faceColours (cellOrientation hL)
      (cellFirstSides hL W.corner_mem) (cellColours hL ℓ) f.1)
    (fun t => (faceDuality S.toMap S.orientation k (fun e => (ℓ (W.sourceEdge e)).out) S.base
        (.inl t)).toLinearMap ∘ₗ
      Linear.rightComp k (𝟙_ C) (eqToHom (W.boundaryWord_source (fun e => (ℓ e).out)
        (W.faceTriangle_endFace hL (.inl t)))))
    (fun t => Linear.rightComp k (𝟙_ C) (eqToHom (W.boundaryWord_target (fun e => (ℓ e).out)
      (W.faceTriangle_endFace hL (.inr t))))) w x

end Hom

variable [IsEmpty ι]

/-- The free faces at the first surface. -/
theorem RelativeComplex.source_face (t : K.OrdTriangle) :
    W.toCobordism.source.face (.inl t) = W.endFace _ (.inl t) := by
  obtain ⟨d, hd⟩ := S.toMap.mirror.face_surjective (.inl t)
  refine injective_faceTriangle _ (Eq.trans ?_ (W.faceTriangle_endFace _ _).symm)
  have h := W.toCobordism.source.face_apply d
  rw [hd] at h
  refine (congrArg (fun i : Σ p, W.manifold.Face p => i.1.triangle i.2) h).trans
    ((W.triangle_dartSide (.inl d)).trans (congrArg W.endTriangle ?_))
  exact congrArg (fun f => Sum.inl (Equiv.sumEmpty _ ι f)) hd

/-- The free faces at the second surface. -/
theorem RelativeComplex.target_face (t : K'.OrdTriangle) :
    W.toCobordism.target.face (.inl t) = W.endFace _ (.inr t) := by
  obtain ⟨d, hd⟩ := S'.toMap.face_surjective (.inl t)
  refine injective_faceTriangle _ (Eq.trans ?_ (W.faceTriangle_endFace _ _).symm)
  have h := W.toCobordism.target.face_apply d
  rw [hd] at h
  refine (congrArg (fun i : Σ p, W.manifold.Face p => i.1.triangle i.2) h).trans
    ((W.triangle_dartSide (.inr d)).trans (congrArg W.endTriangle ?_))
  exact congrArg (fun f => Sum.inr (Equiv.sumEmpty _ ι f)) hd

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [IsFusion k C] (Y : ι → Center C)

/-- Without discs a labelled state space is that of the combinatorial map. -/
noncomputable def DiscClosure.labelledEquiv (S : DiscClosure K P v) (X : K.OrdEdge → C) :
    extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y) X ≃ₗ[k]
      labelledStateSpace k S.toMap S.orientation S.base X :=
  PiTensorProduct.congr fun f => match f with
    | .inl _ => LinearEquiv.refl k _
    | .inr j => isEmptyElim j

open Classical in
/-- Without discs the state space of a triangulated surface is that of its combinatorial map. -/
noncomputable def DiscClosure.spaceEquiv (S : DiscClosure K P v) :
    S.space k Y ≃ₗ[k] surfaceStateSpace k C S.toMap S.orientation S.base :=
  DFinsupp.mapRange.linearEquiv fun l : K.OrdEdge → SimpleClass C =>
    S.labelledEquiv k Y fun e => (l e).out

open Classical in
/-- The summand of a labelling. -/
theorem DiscClosure.spaceEquiv_include (S : DiscClosure K P v) (l : K.OrdEdge → SimpleClass C) (x) :
    S.spaceEquiv k Y (S.include_ k Y l x) = DirectSum.lof k (K.OrdEdge → SimpleClass C)
      (fun l => labelledStateSpace k S.toMap S.orientation S.base fun e => (l e).out) l
      (S.labelledEquiv k Y _ x) :=
  DFinsupp.mapRange_single (hf := fun _ => map_zero _)

namespace RelativeComplex

open CombinatorialCobordism

variable [Fintype ι]

/-- A vector of the labelled boundary gives the same linear map between the state spaces of the two
surfaces, with the triangles or with the 2-cells as factors. -/
theorem labelHom_comp_labelledEquiv (ℓ : L.OrdEdge → SimpleClass C)
    (z : ⨂[k] t : W.manifold.BoundaryFace, W.manifold.faceColours (cellOrientation _)
      (cellFirstSides _ W.corner_mem) (cellColours _ ℓ) t.1)
    (h₁ : (fun e => cellColours _ ℓ (W.toCobordism.source.edge e).1) =
      fun e => (ℓ (W.sourceEdge e)).out)
    (h₂ : (fun e => cellColours _ ℓ (W.toCobordism.target.edge e).1) =
      fun e => (ℓ (W.targetEdge e)).out) (B) :
    labelHom W.restricts_toCobordism k h₁ h₂ z ∘ₗ (S.labelledEquiv k Y _).toLinearMap =
      (S'.labelledEquiv k Y _).toLinearMap ∘ₗ
        (PiTensorProduct.tmulEquivDep k fun f : K'.OrdTriangle ⊕ ι =>
          (𝟙_ C ⟶ discWord (S'.colours Y f) (boundaryWord S'.toMap S'.orientation S'.base.1
            (fun e => (ℓ (W.targetEdge e)).out) f))).toLinearMap ∘ₗ
        TensorProduct.map (W.boundaryHom _ k ℓ z) (PiTensorProduct.map B) ∘ₗ
        (PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
          (𝟙_ C ⟶ discWord (S.colours Y f) (boundaryWord S.toMap S.orientation S.base.1
            (fun e => (ℓ (W.sourceEdge e)).out) f))).symm.toLinearMap := by
  have : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
  let T := (S'.labelledEquiv k Y (fun e => (ℓ (W.targetEdge e)).out)).toLinearMap ∘ₗ
    (PiTensorProduct.tmulEquivDep k fun f : K'.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ discWord (S'.colours Y f) (boundaryWord S'.toMap S'.orientation S'.base.1
        (fun e => (ℓ (W.targetEdge e)).out) f))).toLinearMap
  let R := T ∘ₗ (TensorProduct.mk k _ _).flip (PiTensorProduct.tprod k fun j => B j (u (.inr j)))
  have key : LinearMap.applyₗ (S.labelledEquiv k Y _ (PiTensorProduct.tprod k u)) ∘ₗ
      labelHom W.restricts_toCobordism k h₁ h₂ =
    R ∘ₗ LinearMap.applyₗ (PiTensorProduct.tprod k fun t => u (.inl t)) ∘ₗ
      W.boundaryHom (twiceLinkEulerChar_cellGluing W.isOrientation W.isManifold) k ℓ := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
    have hw : ∀ {f f' : W.manifold.BoundaryFace} (_ : f = f') {Z : C} (h h'),
        w f ≫ eqToHom (Y := Z) h = w f' ≫ eqToHom h' := by
      rintro f _ rfl Z h h'
      rfl
    refine (congrArg (labelHom W.restricts_toCobordism k h₁ h₂ (PiTensorProduct.tprod k w))
      (PiTensorProduct.congr_tprod _ u)).trans ?_
    refine (labelHom_tprod W.restricts_toCobordism k h₁ h₂ w _).trans ?_
    refine Eq.trans (congrArg₂ (· • ·) ?_ ?_) ((congrArg R (W.boundaryHom_tprod k ℓ _ w _)).trans
      (map_smul R _ _)).symm
    · rw [Fintype.prod_sum_type]
      refine (congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ => ?_)
        (Finset.prod_of_isEmpty _)).trans (mul_one _)
      exact congrArg (fun x => faceDuality S.toMap S.orientation k _ S.base (.inl t) x (u (.inl t)))
        (hw (W.source_face t) _ _)
    · refine Eq.trans ?_ (congrArg (S'.labelledEquiv k Y fun e => (ℓ (W.targetEdge e)).out)
        (PiTensorProduct.tmulEquivDep_apply k _ _ _)).symm
      refine Eq.trans (congrArg _ (funext fun f => ?_)) (PiTensorProduct.congr_tprod _ _).symm
      obtain t | j := f
      exacts [hw (W.target_face t) _ _, isEmptyElim j]
  have h := (congrArg (TensorProduct.map (W.boundaryHom _ k ℓ z) (PiTensorProduct.map B))
    (PiTensorProduct.tmulEquivDep_symm_apply k _ u)).trans ((TensorProduct.map_tmul _ _ _ _).trans
      (congrArg _ (PiTensorProduct.map_tprod B _)))
  exact (LinearMap.congr_fun key z).trans (congrArg T h.symm)

variable [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]

open Classical in
/-- The term of a labelling in the two operators. -/
theorem labelOperator_comp_edgeEquiv (ℓ : L.OrdEdge → SimpleClass C) :
    labelOperator W.restricts_toCobordism k (ℓ ∘ W.edgeEquiv) ∘ₗ (S.spaceEquiv k Y).toLinearMap =
      (S'.spaceEquiv k Y).toLinearMap ∘ₗ S'.include_ k Y (ℓ ∘ W.targetEdge) ∘ₗ
        W.labelledMap k Y ℓ ∘ₗ DirectSum.component k (K.OrdEdge → SimpleClass C)
          (fun l => extendedLabelledStateSpace k S.toMap S.orientation S.base
            (S.colours Y) fun e => (l e).out) (ℓ ∘ W.sourceEdge) := by
  have h₁ : (fun e => (ℓ ∘ W.edgeEquiv) (W.toCobordism.source.edge e).1) = ℓ ∘ W.sourceEdge :=
    funext fun e => congrArg ℓ (W.edgeEquiv_source e)
  have h₂ : (fun e => (ℓ ∘ W.edgeEquiv) (W.toCobordism.target.edge e).1) = ℓ ∘ W.targetEdge :=
    funext fun e => congrArg ℓ (W.edgeEquiv_target e)
  let p := DirectSum.component k (K.OrdEdge → SimpleClass C)
    (fun l => extendedLabelledStateSpace k S.toMap S.orientation S.base
      (S.colours Y) fun e => (l e).out) (ℓ ∘ W.sourceEdge)
  let i := DirectSum.lof k (K'.OrdEdge → SimpleClass C)
    (fun l => labelledStateSpace k S'.toMap S'.orientation S'.base fun e => (l e).out)
    (ℓ ∘ W.targetEdge)
  have h := W.labelHom_comp_labelledEquiv k Y ℓ (W.manifold.labelledInvariant k (cellOrientation _)
    (cellFirstSides _ W.corner_mem) fun e => (ℓ (W.edgeEquiv e)).out)
    (congrArg (fun l e => (l e).out) h₁) (congrArg (fun l e => (l e).out) h₂)
    fun j : ι => Linear.rightComp k (𝟙_ C)
      ((Y j).1 ◁ eqToHom (W.boundaryWord_disc (fun e => (ℓ e).out) j))
  have hL := W.labelledMap_eq_boundaryHom
    (twiceLinkEulerChar_cellGluing W.isOrientation W.isManifold) k ℓ (fun t =>
      (hasConnectedLink W.isOrientation.2.2.2.1 W.isManifold t.verts_mem).1) Y
  refine (congrArg (· ∘ₗ (S.spaceEquiv k Y).toLinearMap)
    (labelOperator_eq W.restricts_toCobordism k h₁ h₂)).trans (LinearMap.ext fun x => ?_)
  refine (congrArg i (LinearMap.congr_fun h (p x))).trans
    (Eq.trans ?_ (S'.spaceEquiv_include k Y (ℓ ∘ W.targetEdge) _).symm)
  exact congrArg (fun f => i (S'.labelledEquiv k Y _ (f (p x)))) hL.symm

/-- **The operator of a triangulated cobordism** is that of its cell decomposition. -/
theorem spaceEquiv_comp_map
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}) :
    (S'.spaceEquiv k Y).toLinearMap ∘ₗ W.map k Y r ⟨Dg.1, sq_eq_finsum_scalarDim_sq k Dg.2⟩ =
      operatorOf W.restricts_toCobordism k ⟨r.1, r.2.1, r.2.2.1⟩ Dg ∘ₗ
        (S.spaceEquiv k Y).toLinearMap := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite W.manifold.toCellGluing.MEdge := Finite.of_equiv _ W.edgeEquiv.symm
  let Φ := LinearMap.compRight k (M := S.space k Y) (S'.spaceEquiv k Y).toLinearMap
  let Ψ := LinearMap.lcomp k (surfaceStateSpace k C S'.toMap S'.orientation S'.base)
    (S.spaceEquiv k Y).toLinearMap
  refine (map_finsum Φ (Set.toFinite _)).trans (Eq.trans ?_ (map_smul Ψ _ _).symm)
  refine Eq.trans ?_ (congrArg _ (map_finsum Ψ (Set.toFinite _)).symm)
  rw [smul_finsum]
  refine Eq.trans (finsum_congr fun ℓ => ?_)
    (finsum_comp_equiv (W.edgeEquiv.symm.arrowCongr (Equiv.refl (SimpleClass C))))
  refine (map_smul Φ _ _).trans (Eq.trans ?_ (congrArg _ (map_smul Ψ _ _).symm))
  refine Eq.trans ?_ (smul_smul _ _ _).symm
  refine congrArg₂ _ ?_ (W.labelOperator_comp_edgeEquiv k Y ℓ).symm
  exact congrArg₂ _ (W.finprod_cellFactor_vertices k ⟨Dg.1, sq_eq_finsum_scalarDim_sq k Dg.2⟩)
    (W.finprod_cellFactor_edges k r.1 ℓ)

end RelativeComplex

end TuraevViro
