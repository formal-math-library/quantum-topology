import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StringNet.DaggerPivotal
import Canon.Lemmas.StringNet.StateInner
import Canon.Lemmas.StringNet.VertexMoveWeights

/-!
# The addition of a vertex is adjoint to its erasure

In a unitary fusion category, whose coevaluations have the pivotal evaluations as daggers, the
trace pairing of daggers is the conjugate of the trace pairing. Hence the change of colours by
the canonical elements of the trace pairings is adjoint to the change of colours back, and, the
regrouping of legs being unitary, the operator of the addition of a vertex of valency two is
adjoint to the operator of its erasure, for real weights.

## Main results

* `StringNet.conj_scalarTrace`: the trace of a dagger is the conjugate of the trace.
* `StringNet.isTensorAdjoint_project`: the change of colours and the change back are adjoint.
* `StringNet.isStateAdjoint_weightedEraseVertex`: the two operators of the move are adjoint.
-/

universe v u t

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Autonomous TensorNetwork StateSum
open scoped TensorProduct ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- A composite of two unitary isomorphisms is unitary. -/
theorem dagger_trans_hom {X Y Z : C} {e : X ≅ Y} {e' : Y ≅ Z} (h : dagger e.hom = e.inv)
    (h' : dagger e'.hom = e'.inv) : dagger (e ≪≫ e').hom = (e ≪≫ e').inv := by
  rw [Iso.trans_hom, dagger_comp, h, h', Iso.trans_inv]

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- The identification of equal objects is unitary. -/
theorem dagger_eqToIso_hom {X Y : C} (e : X = Y) :
    dagger (eqToIso e).hom = (eqToIso e).inv := by
  subst e
  exact dagger_id _

/-- A whiskering of a unitary isomorphism is unitary. -/
theorem dagger_whiskerLeftIso_hom (X : C) {Y Z : C} (e : Y ≅ Z) (h : dagger e.hom = e.inv) :
    dagger (whiskerLeftIso X e).hom = (whiskerLeftIso X e).inv := by
  rw [whiskerLeftIso_hom, IsUnitaryFusion.dagger_whiskerLeft, h, whiskerLeftIso_inv]

omit [IsFusion ℂ C] [IsCStarFusion C] in
/-- The identification of products of equal lists is unitary. -/
theorem dagger_castIso_hom {L : Type*} (A : L → C) {X Y : List L} (e : X = Y) :
    dagger (castIso A e).hom = (castIso A e).inv := by
  subst e
  exact dagger_id _

/-- Regrouping by unitary isomorphisms is unitary. -/
theorem dagger_blockIso_hom {L L' : Type*} {A : L → C} {B : L' → C} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ≅ B x) (hg : ∀ x, dagger (g x).hom = (g x).inv) (l : List L') :
    dagger (blockIso s g l).hom = (blockIso s g l).inv := by
  induction l with
  | nil => exact dagger_id _
  | cons x l ih =>
    change dagger (appIso A (s x) (l.flatMap s) ≪≫ (g x ⊗ᵢ blockIso s g l)).hom = _
    refine dagger_trans_hom (dagger_appIso_hom _ _ _) ?_
    rw [tensorIso_hom, IsUnitaryFusion.dagger_tensorHom, hg, ih, tensorIso_inv]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

include hU

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The trace of the dagger of an endomorphism is the conjugate of its trace. -/
theorem conj_scalarTrace {X : C} (f : X ⟶ X) :
    conj (PivotalCategoryB.scalarTrace ℂ f) = PivotalCategoryB.scalarTrace ℂ (dagger f) := by
  have hbij := IsFusion.unit_end (k := ℂ) (C := C)
  have key : ∀ g : X ⟶ X, PivotalCategoryB.leftTrace g =
      pivotalCoevaluation X ≫ (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) := fun g => by
    rw [PivotalCategoryB.leftTrace, pivotalCoevaluation, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
  have h : PivotalCategoryB.leftTrace (dagger f) = dagger (PivotalCategoryB.leftTrace f) := by
    rw [key, key, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      dagger_evaluation hU, dagger_pivotalCoevaluation hU, Category.assoc]
  obtain ⟨c, hc⟩ := exists_smul_id_eq hbij (PivotalCategoryB.leftTrace f)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap hbij
  rw [PivotalCategoryB.scalarTrace, PivotalCategoryB.scalarTrace, h, ← hc, dagger_smul, dagger_id,
    endScalar_smul_id ℂ h1, endScalar_smul_id ℂ h1]

/-- The trace pairing of daggers is the conjugate of the trace pairing. -/
theorem tracePairing_dagger {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    tracePairing (scalarTraceForm ℂ) Y X (dagger f) (dagger g) =
      conj (tracePairing (scalarTraceForm ℂ) X Y f g) := by
  rw [tracePairing_apply, tracePairing_apply, scalarTraceForm_comp_comm ℂ f g,
    scalarTraceForm_apply ℂ (IsFusion.unit_end (k := ℂ) (C := C)),
    scalarTraceForm_apply ℂ (IsFusion.unit_end (k := ℂ) (C := C)), conj_scalarTrace hU,
    dagger_comp]

/-- The daggers of a dual pair for the trace pairing form a dual pair. -/
theorem isDualPair_dagger {X Y : C} {ι : Type*} [Fintype ι] {b : ι → (X ⟶ Y)}
    {b' : ι → (Y ⟶ X)} (h : IsDualPair (tracePairing (scalarTraceForm ℂ) X Y) b b') :
    IsDualPair (tracePairing (scalarTraceForm ℂ) Y X) (fun i => dagger (b i))
      fun i => dagger (b' i) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · conv_rhs => rw [← dagger_dagger x, ← h.1 (dagger x), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dagger_smul, ← tracePairing_dagger hU, dagger_dagger]
  · conv_rhs => rw [← dagger_dagger y, ← h.2 (dagger y), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dagger_smul, ← tracePairing_dagger hU, dagger_dagger]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The dagger of a pair acting on a signed strand is the pair of daggers. -/
theorem dagger_signedMap (b : Bool) {X Y : C} (β : X ⟶ Y) (γ : Y ⟶ X) :
    dagger (signedMap b β γ) = signedMap b (dagger β) (dagger γ) := by
  cases b
  · exact dagger_rightAdjointMate hU γ
  · rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The identification of the dual of a tensor product with the product of the duals is
unitary. -/
theorem dagger_rightDualTensorIso_hom (X Y : C) :
    dagger (rightDualTensorIso X Y).hom = (rightDualTensorIso X Y).inv := by
  have h1 := congrArg dagger (rightDualTensorIso_inv_comp_pivotalEvaluation X Y)
  simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_leftUnitor,
    dagger_pivotalEvaluation hU] at h1
  have h2 := coevaluation_comp_rightDualTensorIso X Y
  have h3 : η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) ≫ (X ⊗ Y) ◁ dagger (rightDualTensorIso X Y).inv =
      η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom := by
    rw [h1, h2]
    dsimp only [nestCorner, insertCorner]
    monoidal
  have h4 := congrArg (tensorLeftHomEquiv (𝟙_ C) (X ⊗ Y) ((X ⊗ Y)ᘁ : C) _).symm h3
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, cancel_epi] at h4
  rw [← h4, dagger_dagger]

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] [Fintype F] [Fintype F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype F] [Fintype F'] in
/-- The identification of the leg of the new graph with the legs of the old one is unitary. -/
theorem dagger_legIso_hom (X : E → C) (x : D') :
    dagger (legIso h ho X x).hom = (legIso h ho X x).inv := by
  have key : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b),
      dagger (legIsoAux h ho X x a b ha hb).hom = (legIsoAux h ho X x a b ha hb).inv := by
    intro a b ha hb
    cases a
    · exact dagger_trans_hom (IsUnitaryFusion.dagger_rightUnitor _) (dagger_eqToIso_hom _)
    · cases b
      · exact dagger_trans_hom
          (dagger_whiskerLeftIso_hom _ _ (IsUnitaryFusion.dagger_rightUnitor _))
          (dagger_trans_hom (dagger_eqToIso_hom _) (dagger_trans_hom
            (by rw [Iso.symm_hom, ← dagger_rightDualTensorIso_hom hU, dagger_dagger, Iso.symm_inv])
            (dagger_eqToIso_hom _)))
      · exact dagger_trans_hom
          (dagger_whiskerLeftIso_hom _ _ (IsUnitaryFusion.dagger_rightUnitor _))
          (dagger_eqToIso_hom _)
  exact key _ _ rfl rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype F] [Fintype F'] in
/-- The regrouping of the legs at the vertices is unitary. -/
theorem dagger_wordIso_hom (X : E → C) (f : F') :
    dagger (wordIso h ho hbase X f).hom = (wordIso h ho hbase X f).inv :=
  dagger_trans_hom (dagger_castIso_hom _ _)
    (dagger_blockIso_hom _ _ (dagger_legIso_hom hU h ho X) _)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The regrouping of the vertex colours is adjoint to the regrouping back. -/
theorem isTensorAdjoint_eraseVertexTensor (X : E → C) :
    IsTensorAdjoint (eraseVertexTensor ℂ h ho hbase hbase' X)
      (addVertexTensor ℂ h ho hbase hbase' X) := by
  refine IsTensorAdjoint.comp ?_ (isTensorAdjoint_reindex
    (W := fun f => boundaryWord M o base X f) (firstSideFace h hbase').symm)
  have key := isTensorAdjoint_map (fun f => (wordIso h ho hbase X f).hom)
  simp only [dagger_wordIso_hom hU] at key
  exact key

/-- The change of colours is adjoint to the change of colours back. -/
theorem isTensorAdjoint_project [Fintype E'] [DecidableEq E'] (hb : ∀ f, M'.face (base' f) = f)
    (X Y : E' → C) :
    IsTensorAdjoint (project ℂ M' o' base' X Y) (project ℂ M' o' base' Y X) := by
  rw [project_eq_sum ℂ M' o' base' hb X Y (fun e => traceBasis ℂ (X e) (Y e))
      (fun e => traceDualBasis ℂ (X e) (Y e)) (fun e => isDualPair_traceBasis ℂ (X e) (Y e)),
    project_eq_sum ℂ M' o' base' hb Y X (fun e i => dagger (traceBasis ℂ (X e) (Y e) i))
      (fun e i => dagger (traceDualBasis ℂ (X e) (Y e) i))
      (fun e => isDualPair_dagger hU (isDualPair_traceBasis ℂ (X e) (Y e)))]
  refine IsTensorAdjoint.sum _ fun s _ => ?_
  have key := isTensorAdjoint_map (W := fun f => boundaryWord M' o' base' X f)
    (W₁ := fun f => boundaryWord M' o' base' Y f) fun f =>
    listMap (fun x => signedMap (o'.1 x) (traceBasis ℂ (X (M'.edge x)) (Y (M'.edge x))
      (s (M'.edge x))) (traceDualBasis ℂ (X (M'.edge x)) (Y (M'.edge x)) (s (M'.edge x))))
      (walk M' (base' f))
  simp only [dagger_listMap, dagger_signedMap hU] at key
  exact key

/-- **The operator of the addition of a vertex is adjoint to the operator of its erasure**, for
real weights. -/
theorem isStateAdjoint_weightedEraseVertex (r : SimpleClass C → ℂ)
    (hreal : ∀ i, conj (r i) = r i) (Dg : ℂ) (hDg : conj Dg = Dg) :
    IsStateAdjoint (weightedEraseVertex ℂ h ho hbase hbase' r Dg)
      (weightedAddVertex ℂ h ho hbase hbase' r Dg) := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite E' := Finite.of_surjective _ M'.edge_surjective
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite E'
  refine IsStateAdjoint.of_pure fun l ψ l' χ => ?_
  change tensorBra χ (labelProj ℂ C M' o' base' l' (weightedEraseVertex ℂ h ho hbase hbase' r Dg _))
    = conj (tensorBra ψ (labelProj ℂ C M o base l (weightedAddVertex ℂ h ho hbase hbase' r Dg _)))
  rw [labelProj_weightedEraseVertex_labelIncl, labelProj_weightedAddVertex_labelIncl, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, map_mul]
  congr 1
  · simp only [map_mul, map_inv₀, hDg, finprod_eq_prod_of_fintype, map_prod, hreal]
  · exact ((isTensorAdjoint_project hU hbase' _ _).comp
      (isTensorAdjoint_eraseVertexTensor hU h ho hbase hbase' _)) ψ χ

end StringNet
