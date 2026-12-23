/-
The state sum of a triangulated cobordism is natural in the colours of the discs.
-/
import Canon.Lemmas.TuraevViro.Extended.Composition.StateMaps

/-!
# The state sum map and morphisms of colours

A morphism of colours acts at the discs alone and the state sum of a triangulated cobordism
carries the discs along unchanged, so the two commute.

## Main results

* `ShortProofs.TuraevViroExtended.map_comp_colourMap`: the state sum map commutes with the maps
  of morphisms of colours.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat TuraevViro PreAbstractSimplicialComplex
open StringNet (boundaryWord discWord)
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')}
  {v' : ι → Fin n'}

section Surface

variable (S : DiscClosure K P v) {Y Y' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j)

/-- Morphisms of colours on the discs of a labelled surface. -/
def discsMap (l : K.OrdEdge → SimpleClass C) :
    S.discsSpace k Y l →ₗ[k] S.discsSpace k Y' l :=
  PiTensorProduct.map fun j => Linear.rightComp k (𝟙_ C)
    ((g j).f ▷ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inr j))

open Classical in
/-- A morphism of colours acts on a completed vector of the discs at the discs. -/
theorem colourMap_comp_stateInsert (l : K.OrdEdge → SimpleClass C)
    (σ : ∀ t : K.OrdTriangle, DiscClosure.State k l t) :
    S.colourMap k g ∘ₗ S.stateInsert k Y l σ = S.stateInsert k Y' l σ ∘ₗ discsMap k S g l := by
  let e := PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
    (𝟙_ C ⟶ discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
      S.base.1 (fun e => (l e).out) f))
  refine LinearMap.ext fun x => ?_
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c φ =>
    rw [map_smul, map_smul]
    refine congrArg (c • ·) ?_
    refine (DirectSum.toModule_lof (R := k) l _).trans (congrArg (S.include_ k Y' l) ?_)
    rw [StringNet.discWordMapTensor, discsMap, PiTensorProduct.map_tprod]
    refine (congrArg _ (PiTensorProduct.tmulEquivDep_apply k (fun f : K.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
        S.base.1 (fun e => (l e).out) f))) _ φ)).trans ?_
    refine (PiTensorProduct.map_tprod _ _).trans ?_
    refine (congrArg (PiTensorProduct.tprod k) (funext fun f => ?_)).trans
      (PiTensorProduct.tmulEquivDep_apply k _ _ _).symm
    cases f with
    | inl t => exact Category.comp_id _
    | inr j => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

open Classical in
/-- The coordinates at the states of the triangles of a labelled surface commute with morphisms
of colours. -/
theorem labelledExtract_comp_discWordMapTensor (l : K.OrdEdge → SimpleClass C)
    (σ : ∀ t : K.OrdTriangle, DiscClosure.State k l t) :
    S.labelledExtract k Y' l σ ∘ₗ StringNet.discWordMapTensor k S.toMap S.orientation S.base.1
        (Y := S.colours Y) (Y' := S.colours Y')
        (fun f => match f with | .inl _ => PUnit.unit | .inr j => g j) (fun e => (l e).out) =
      discsMap k S g l ∘ₗ S.labelledExtract k Y l σ := by
  let : Fintype K.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  refine PiTensorProduct.ext (MultilinearMap.ext fun φ => ?_)
  show S.labelledExtract k Y' l σ (StringNet.discWordMapTensor k S.toMap S.orientation S.base.1 _
      (fun e => (l e).out) (PiTensorProduct.tprod k φ)) =
    discsMap k S g l (S.labelledExtract k Y l σ (PiTensorProduct.tprod k φ))
  refine (congrArg (S.labelledExtract k Y' l σ) (PiTensorProduct.map_tprod _ φ)).trans ?_
  let c : (∀ t : K.OrdTriangle, 𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1
      (fun e => (l e).out) (Sum.inl t)) → k :=
    fun ψ => ∏ t, S.triangleCoordinates k l t (ψ t) (σ t)
  have key : ∀ (Z : ι → Center C) (ψ : ∀ f, 𝟙_ C ⟶ discWord (S.colours Z f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f)),
      S.labelledExtract k Z l σ (PiTensorProduct.tprod k ψ) =
        c (fun t => ψ (Sum.inl t)) • PiTensorProduct.tprod k fun j => ψ (Sum.inr j) := by
    intro Z ψ
    refine (congrArg (fun w => TensorProduct.lid k _ (TensorProduct.map _ LinearMap.id w))
      (PiTensorProduct.tmulEquivDep_symm_apply k (fun f : K.OrdTriangle ⊕ ι =>
        (𝟙_ C ⟶ discWord (S.colours Z f) (boundaryWord S.toMap S.orientation
          S.base.1 (fun e => (l e).out) f))) ψ)).trans ?_
    refine ((congrArg (TensorProduct.lid k _) (TensorProduct.map_tmul _ _ _ _)).trans
      (TensorProduct.lid_tmul _ _)).trans ?_
    congr 1
    exact (PiTensorProduct.lift.tprod _).trans rfl
  refine (key Y' _).trans (Eq.trans ?_ (congrArg (discsMap k S g l) (key Y φ)).symm)
  rw [map_smul, discsMap, PiTensorProduct.map_tprod]
  congr 1
  exact Finset.prod_congr rfl fun t _ =>
    congrFun (congrArg (S.triangleCoordinates k l t) (Category.comp_id (φ (Sum.inl t)))) (σ t)

/-- A morphism of colours commutes with the coordinates at the states of the triangles. -/
theorem stateExtract_comp_colourMap (l : K.OrdEdge → SimpleClass C)
    (σ : ∀ t : K.OrdTriangle, DiscClosure.State k l t) :
    S.stateExtract k Y' l σ ∘ₗ S.colourMap k g = discsMap k S g l ∘ₗ S.stateExtract k Y l σ := by
  classical
  let : Fintype K.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  refine DirectSum.linearMap_ext k fun l' => LinearMap.ext fun z => ?_
  show S.stateExtract k Y' l σ (S.colourMap k g (S.include_ k Y l' z)) =
    discsMap k S g l (S.stateExtract k Y l σ (S.include_ k Y l' z))
  have h1 : S.colourMap k g (S.include_ k Y l' z) = S.include_ k Y' l'
      (StringNet.discWordMapTensor k S.toMap S.orientation S.base.1 (Y := S.colours Y)
        (Y' := S.colours Y') (fun f => match f with | .inl _ => PUnit.unit | .inr j => g j)
        (fun e => (l' e).out) z) :=
    by
      rw [DiscClosure.colourMap]
      refine (DirectSum.toModule_lof (R := k) l' _).trans ?_
      rfl
  rw [h1]
  by_cases hl : l' = l
  · subst hl
    refine (congrArg (S.labelledExtract k Y' l' σ) (DirectSum.component.lof_self k l' _)).trans
      (Eq.trans ?_ (congrArg (fun w => discsMap k S g l' (S.labelledExtract k Y l' σ w))
        (DirectSum.component.lof_self (M := fun l : K.OrdEdge → SimpleClass C =>
          ↥(S.labelledSpace k Y l)) k l' z)).symm)
    exact LinearMap.congr_fun (labelledExtract_comp_discWordMapTensor k S g l' σ) z
  · refine (congrArg (S.labelledExtract k Y' l σ)
      ((DirectSum.component.of (R := k) l l' _).trans (dif_neg hl))).trans ?_
    rw [map_zero]
    exact (map_zero _).symm.trans (congrArg (discsMap k S g l)
      ((map_zero _).symm.trans (congrArg (S.labelledExtract k Y l σ)
        ((DirectSum.component.of (R := k) (M := fun l : K.OrdEdge → SimpleClass C =>
          ↥(S.labelledSpace k Y l)) l l' z).trans (dif_neg hl)).symm)))

end Surface

variable {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q) {Y Y' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j)

/-- The component of a labelled state commutes with morphisms of colours. -/
theorem stateTerm_comp_colourMap (x : RelativeComplex.LabelledState k C L) :
    W.stateTerm k Y' x ∘ₗ S.colourMap k g = S'.colourMap k g ∘ₗ W.stateTerm k Y x := by
  have hd : discTransport k (W.discSides_eq Y' x.1) ∘ₗ discsMap k S g (x.1 ∘ W.sourceEdge) =
      discsMap k S' g (x.1 ∘ W.targetEdge) ∘ₗ discTransport k (W.discSides_eq Y x.1) := by
    rw [discsMap, discsMap, discTransport, discTransport, ← PiTensorProduct.map_comp,
      ← PiTensorProduct.map_comp]
    refine congrArg _ (funext fun j => ?_)
    ext φ
    show (φ ≫ _) ≫ _ = (φ ≫ _) ≫ _
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (φ ≫ ·) ?_)
      (Category.assoc _ _ _).symm)
    have h := whisker_exchange (g j).f
      (eqToHom (W.boundaryWord_disc (fun e => (x.1 e).out) j))
    rw [whiskerLeft_eqToHom, whiskerLeft_eqToHom] at h
    exact h.symm
  calc W.stateTerm k Y' x ∘ₗ S.colourMap k g
      = S'.stateInsert k Y' _ (W.targetState k x) ∘ₗ discTransport k (W.discSides_eq Y' x.1) ∘ₗ
          (S.stateExtract k Y' _ (W.sourceState k x) ∘ₗ S.colourMap k g) := rfl
    _ = S'.stateInsert k Y' _ (W.targetState k x) ∘ₗ
          (discTransport k (W.discSides_eq Y' x.1) ∘ₗ discsMap k S g _) ∘ₗ
            S.stateExtract k Y _ (W.sourceState k x) := by
        rw [stateExtract_comp_colourMap]; rfl
    _ = (S'.stateInsert k Y' _ (W.targetState k x) ∘ₗ discsMap k S' g _) ∘ₗ
          discTransport k (W.discSides_eq Y x.1) ∘ₗ
            S.stateExtract k Y _ (W.sourceState k x) := by
        rw [hd]; rfl
    _ = S'.colourMap k g ∘ₗ W.stateTerm k Y x := by
        rw [← colourMap_comp_stateInsert]; rfl

/-- **The state sum map commutes with the maps of morphisms of colours.** -/
theorem map_comp_colourMap [Fintype ι]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W.map k Y' r D ∘ₗ S.colourMap k g = S'.colourMap k g ∘ₗ W.map k Y r D := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  let : Fintype (RelativeComplex.LabelledState k C L) := Fintype.ofFinite _
  rw [W.map_eq_sum k Y', W.map_eq_sum k Y]
  ext z
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg _ (LinearMap.congr_fun (stateTerm_comp_colourMap k W g x) z)

end ShortProofs.TuraevViroExtended
