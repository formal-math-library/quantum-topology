import Canon.Lemmas.StringNet.DaggerPivotal
import Canon.Lemmas.StringNet.EdgeMoveCylinder
import Canon.Lemmas.StringNet.EdgeSlide
import Canon.Lemmas.StringNet.StateInner
import Canon.Lemmas.StringNet.UnitaryMergeBasis
import Canon.Lemmas.StringNet.Weights
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.StringNet.EdgeMove

/-!
# The move that erases an edge is unitary

In a unitary fusion category, whose coevaluations have the pivotal evaluations as daggers, let
`r i` be real square roots of the dimensions. Contracting the two vertices at the ends of a strand
along it is, summed over the labels of the strand with the weights `r`, a map that preserves inner
products. Hence the operator of the erasure of an edge preserves inner products and the operator
of the addition of the edge is its adjoint.

## Main definitions

* `StringNet.signedDual`: the pairing of a strand with the strand in the other direction.

## Main results

* `StringNet.stateInner_weightedEraseEdge`: the erasure preserves inner products.
* `StringNet.isStateAdjoint_weightedEraseEdge`: the addition is adjoint to the erasure.
-/

universe v u t

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Autonomous
open scoped ComplexConjugate

namespace StringNet

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The exact pairing of a signed strand with the strand of the opposite sign. -/
@[instance_reducible]
def signedDual : ∀ (b : Bool) (Z : C), ExactPairing (signed (!b) Z) (signed b Z)
  | true, Z => exactPairingCongrRight (X := (Zᘁ : C)) (Y' := ((Zᘁ : C)ᘁ : C))
      (PivotalCategoryB.pivotalIso Z)
  | false, Z => inferInstanceAs (ExactPairing Z (Zᘁ : C))

/-- The right duals of isomorphic objects are isomorphic. -/
def rightDualIsoOfIso {X Y : C} (e : X ≅ Y) : (Xᘁ : C) ≅ (Yᘁ : C) where
  hom := rightAdjointMate e.inv
  inv := rightAdjointMate e.hom
  hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]

/-- Isomorphic signed strands have isomorphic colours. -/
theorem nonempty_iso_of_signed : ∀ (b : Bool) {Z Z' : C},
    (signed b Z ≅ signed b Z') → Nonempty (Z ≅ Z')
  | true, _, _, e => ⟨e⟩
  | false, Z, Z', e => ⟨PivotalCategoryB.pivotalIso Z ≪≫ rightDualIsoOfIso e ≪≫
      (PivotalCategoryB.pivotalIso Z').symm⟩

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The comparison of concatenated products for two families that agree on the lists. -/
theorem appIso_inv_congr {L : Type*} {P Q : L → C} (l m : List L) (hl : ∀ x ∈ l, P x = Q x)
    (hm : ∀ x ∈ m, P x = Q x) (e₁ : listObj P (l ++ m) = listObj Q (l ++ m))
    (e₂ : listObj P l ⊗ listObj P m = listObj Q l ⊗ listObj Q m) :
    (appIso P l m).inv ≫ eqToHom e₁ = eqToHom e₂ ≫ (appIso Q l m).inv := by
  induction l with
  | nil =>
    have h : listObj P m = listObj Q m := listObj_congr hm
    have key : ∀ {Y Y' : C} (h : Y = Y') (p : Y = Y') (q : 𝟙_ C ⊗ Y = 𝟙_ C ⊗ Y'),
        (λ_ Y).hom ≫ eqToHom p = eqToHom q ≫ (λ_ Y').hom := by
      intro Y Y' h p q
      subst h
      simp
    exact key h _ _
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    have h1 : listObj P l = listObj Q l := listObj_congr fun y hy => hl y (List.mem_cons_of_mem x hy)
    have h2 : listObj P m = listObj Q m := listObj_congr hm
    have h3 : listObj P (l ++ m) = listObj Q (l ++ m) := listObj_congr fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      exacts [hl y (List.mem_cons_of_mem x hy), hm y hy]
    have key : ∀ {A A' U U' Y Y' R R' : C} (hA : A = A') (hU : U = U') (hY : Y = Y') (hR : R = R')
        (g : U ⊗ Y ⟶ R) (g' : U' ⊗ Y' ⟶ R') (_ : g ≫ eqToHom hR = eqToHom (by rw [hU, hY]) ≫ g')
        (p : A ⊗ R = A' ⊗ R') (q : (A ⊗ U) ⊗ Y = (A' ⊗ U') ⊗ Y'),
        ((α_ A U Y).hom ≫ A ◁ g) ≫ eqToHom p = eqToHom q ≫ (α_ A' U' Y').hom ≫ A' ◁ g' := by
      intro A A' U U' Y Y' R R' hA hU hY hR g g' hg p q
      subst hA hU hY hR
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hg ⊢
      rw [hg]
    have h := key hx h1 h2 h3 (appIso P l m).inv (appIso Q l m).inv
      (ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) h3 (by rw [h1, h2]))
    simp only [appIso_cons, Iso.trans_inv]
    exact h _ _

end Dual

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- Transports preserve inner products. -/
theorem daggerInner_comp_eqToHom {S X Y : C} (h : X = Y) (u v : S ⟶ X) :
    daggerInner (u ≫ eqToHom h) (v ≫ eqToHom h) = daggerInner u v := by
  subst h
  simp

omit [IsFusion ℂ C] [IsCStarFusion C] in
/-- Gluing transported vertices. -/
theorem mergeVertex_comp_eqToHom {X Y W₁ W₂ W₁' W₂' : C} (p : ExactPairing X Y) (h₁ : W₁ = W₁')
    (h₂ : W₂ = W₂') (φ : 𝟙_ C ⟶ X ⊗ W₂) (χ : 𝟙_ C ⟶ Y ⊗ W₁) (e : W₁ ⊗ W₂ = W₁' ⊗ W₂') :
    mergeVertex p φ χ ≫ eqToHom e =
      mergeVertex p (φ ≫ eqToHom (by rw [h₂])) (χ ≫ eqToHom (by rw [h₁])) := by
  subst h₁ h₂
  simp

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] in
include hU in
/-- The dagger of the coevaluation of a strand and the opposite strand is their pairing. -/
theorem dagger_coevaluation_signedDual (b : Bool) (Z : C) :
    dagger (signedDual b Z).coevaluation' = signedPairing b Z := by
  cases b
  · exact hU Z
  · exact dagger_pivotalCoevaluation hU Z

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hU in
/-- The loop of a strand and the opposite strand is the dimension. -/
theorem dagger_evaluation_signedDual (b : Bool) (Z : C) :
    dagger (signedDual b Z).evaluation' ≫ (signedDual b Z).evaluation' =
      PivotalCategoryB.scalarDim ℂ Z • 𝟙 (𝟙_ C) := by
  rw [scalarDim_smul_id]
  cases b
  · change dagger (ε_ Z (Zᘁ : C)) ≫ ε_ Z (Zᘁ : C) = _
    rw [dagger_evaluation hU, pivotalCoevaluation, Category.assoc, PivotalCategoryB.dim,
      PivotalCategoryB.leftTrace, Category.comp_id]
  · change dagger (pivotalEvaluation Z) ≫ pivotalEvaluation Z = _
    rw [dagger_pivotalEvaluation hU, PivotalCategoryB.dim, IsSpherical.leftTrace_eq_rightTrace,
      PivotalCategoryB.rightTrace, pivotalEvaluation, Category.id_comp]

omit [DaggerCategory C] [IsCStarFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [PivotalCategoryB C] [IsSpherical C] in
/-- A signed simple strand is simple. -/
theorem simple_signed (b : Bool) (Z : C) [hZ : Simple Z] : Simple (signed b Z) := by
  cases b
  · exact IsMultitensor.simple_of_exactPairing ℂ Z (Zᘁ : C)
  · exact hZ

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] [Fintype F] [Fintype F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)
  (r : SimpleClass C → ℂ) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out)
  (hreal : ∀ i, conj (r i) = r i)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] [Fintype F] [Fintype F'] in
include hU in
/-- The vertex in the new face is a glued vertex, read in the new face. -/
theorem eraseEdgeVertex_eq_mergeVertex (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) {f' : F'}
    (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d)
    (h₁ : boundaryWord M o base X (M.face d) =
      signed (o.1 d) (X (M.edge d)) ⊗ listObj (leg M o X) (walk M d).tail)
    (h₂ : boundaryWord M o base X (M.face (M.flip d)) =
      signed (!o.1 d) (X (M.edge d)) ⊗ listObj (leg M o X) (walk M (M.flip d)).tail) :
    eraseEdgeVertex h ho hd hd' hbase X ψ f' =
      mergeVertex (signedDual (o.1 d) (X (M.edge d)))
          (ψ (M.face (M.flip d)) ≫ eqToHom h₂) (ψ (M.face d) ≫ eqToHom h₁) ≫
        (appIso (leg M o X) (walk M d).tail (walk M (M.flip d)).tail).inv ≫
        eqToHom (boundaryWord_eraseEdge_merged h ho X hx) := by
  have hB : leg M o X (M.flip d) = signed (!o.1 d) (X (M.edge d)) := by
    rw [leg, o.2, M.edge_flip_eq]
  rw [eraseEdgeVertex, dif_pos hx, mergeVertex, ← contractLeg_dagger_coevaluation,
    dagger_coevaluation_signedDual hU, legPairing, contractLeg_eqToHom_comp hB, comp_whiskerRight,
    eqToHom_whiskerRight]
  simp only [Category.assoc, eqToHom_trans_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [Fintype F] [Fintype F']
  [PivotalCategoryB C] [IsSpherical C] in
/-- The reading of a glued vertex in the new face preserves inner products. -/
theorem daggerInner_comp_appIso_inv_eqToHom {L : Type*} (P : L → C) (l m : List L) {Z : C}
    (e : listObj P (l ++ m) = Z) (u w : 𝟙_ C ⟶ listObj P l ⊗ listObj P m) :
    daggerInner (u ≫ (appIso P l m).inv ≫ eqToHom e) (w ≫ (appIso P l m).inv ≫ eqToHom e) =
      daggerInner u w := by
  subst e
  rw [eqToHom_refl, Category.comp_id, daggerInner_comp_left, Category.assoc,
    ← dagger_appIso_hom, dagger_dagger, dagger_appIso_hom, Iso.inv_hom_id, Category.comp_id]

include h in
omit [Fintype F] [Fintype F'] in
/-- No side of the two faces at the erased edge after the first has that edge. -/
theorem edge_ne_of_mem_tail {y : D}
    (hy : y ∈ (walk M d).tail ∨ y ∈ (walk M (M.flip d)).tail) : M.edge y ≠ M.edge d := by
  have hmem : ∀ u : D, y ∈ (walk M u).tail → y ≠ u ∧ M.face y = M.face u := fun u hu => by
    refine ⟨CombinatorialMapB.ne_of_mem_tail_iterate
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts u) hu, ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 (List.mem_of_mem_tail hu)
    exact ((M.face_eq_iff _ _).2 ⟨(i : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩).symm
  intro he
  rcases (M.edge_eq_iff d y).1 he.symm with h1 | h1 <;> rcases hy with hy | hy
  · exact (hmem d hy).1 h1
  · exact h.face_ne (h1 ▸ (hmem _ hy).2)
  · exact h.face_ne (h1 ▸ (hmem _ hy).2).symm
  · exact (hmem _ hy).1 h1

omit [Fintype F] [Fintype F'] in
include hU hr hreal in
/-- Vertices in the new face: for one label of the erased edge the inner products multiply, and
for two labels they vanish. -/
theorem sq_mul_daggerInner_eraseEdgeVertex (l l₁ : E → SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l₁ e).out) f)
    (hl : ∀ e, e ≠ M.edge d → l e = l₁ e) {f' : F'} (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d)
    (e₀ : boundaryWord M' o' base' (fun e => (l (h.edgeMap e)).out) f' =
      boundaryWord M' o' base' (fun e => (l₁ (h.edgeMap e)).out) f') :
    (l ≠ l₁ → daggerInner (eraseEdgeVertex h ho hd hd' hbase _ ψ f' ≫ eqToHom e₀)
      (eraseEdgeVertex h ho hd hd' hbase _ χ f') = 0) ∧
    ∀ hll : l = l₁,
      r (l (M.edge d)) * conj (r (l (M.edge d))) *
          daggerInner (eraseEdgeVertex h ho hd hd' hbase _ ψ f' ≫ eqToHom e₀)
            (eraseEdgeVertex h ho hd hd' hbase _ χ f') =
        daggerInner (ψ (M.face d) ≫ eqToHom (by rw [hll])) (χ (M.face d)) *
          daggerInner (ψ (M.face (M.flip d)) ≫ eqToHom (by rw [hll])) (χ (M.face (M.flip d))) := by
  have hsimp : ∀ i : SimpleClass C, Simple (signed (!o.1 d) i.out) := fun i =>
    simple_signed _ i.out
  let P : ∀ i : SimpleClass C, ExactPairing (signed (!o.1 d) i.out) (signed (o.1 d) i.out) :=
    fun i => signedDual (o.1 d) i.out
  have hP : ∀ i, dagger (P i).evaluation' ≫ (P i).evaluation' =
      ((Complex.normSq (r i) : ℝ) : ℂ) • 𝟙 (𝟙_ C) := fun i => by
    rw [← Complex.mul_conj, hreal, ← sq, hr]
    exact dagger_evaluation_signedDual hU _ _
  have hne : ∀ i j : SimpleClass C, i ≠ j →
      IsEmpty (signed (!o.1 d) i.out ≅ signed (!o.1 d) j.out) := fun i j hij =>
    ⟨fun e => hij (SimpleClass.eq_of_nonempty_out_iso (nonempty_iso_of_signed _ e))⟩
  have hw : ∀ (X : E → C),
      boundaryWord M o base X (M.face d) =
        signed (o.1 d) (X (M.edge d)) ⊗ listObj (leg M o X) (walk M d).tail ∧
      boundaryWord M o base X (M.face (M.flip d)) =
        signed (!o.1 d) (X (M.edge d)) ⊗ listObj (leg M o X) (walk M (M.flip d)).tail := by
    intro X
    refine ⟨boundaryWord_eq_tensor X hd, (boundaryWord_eq_tensor X hd').trans ?_⟩
    rw [leg, o.2, M.edge_flip_eq]
  have hagree : ∀ y, y ∈ (walk M d).tail ∨ y ∈ (walk M (M.flip d)).tail →
      leg M o (fun e => (l e).out) y = leg M o (fun e => (l₁ e).out) y := fun y hy => by
    exact congrArg (fun i : SimpleClass C => signed (o.1 y) i.out)
      (hl _ (edge_ne_of_mem_tail h hy))
  have c1 := listObj_congr fun y hy => hagree y (Or.inl hy)
  have c2 := listObj_congr fun y hy => hagree y (Or.inr hy)
  have c3 : listObj (leg M o fun e => (l e).out)
      ((walk M d).tail ++ (walk M (M.flip d)).tail) =
      listObj (leg M o fun e => (l₁ e).out) ((walk M d).tail ++ (walk M (M.flip d)).tail) :=
    listObj_congr fun y hy => hagree y (List.mem_append.1 hy)
  have key : daggerInner (eraseEdgeVertex h ho hd hd' hbase _ ψ f' ≫ eqToHom e₀)
      (eraseEdgeVertex h ho hd hd' hbase _ χ f') =
    daggerInner
      (mergeVertex (P (l (M.edge d)))
        (ψ (M.face (M.flip d)) ≫ eqToHom (hw _).2 ≫ eqToHom (by rw [c2]))
        (ψ (M.face d) ≫ eqToHom (hw _).1 ≫ eqToHom (by rw [c1])))
      (mergeVertex (P (l₁ (M.edge d))) (χ (M.face (M.flip d)) ≫ eqToHom (hw _).2)
        (χ (M.face d) ≫ eqToHom (hw _).1)) := by
    rw [eraseEdgeVertex_eq_mergeVertex hU h ho hd hd' hbase _ ψ hx (hw _).1 (hw _).2,
      eraseEdgeVertex_eq_mergeVertex hU h ho hd hd' hbase _ χ hx (hw _).1 (hw _).2]
    simp only [Category.assoc, eqToHom_trans]
    rw [← eqToHom_trans c3 (boundaryWord_eraseEdge_merged h ho _ hx),
      reassoc_of% (appIso_inv_congr _ _ (fun y hy => hagree y (Or.inl hy))
        (fun y hy => hagree y (Or.inr hy)) c3 (by rw [c1, c2])),
      ← Category.assoc, mergeVertex_comp_eqToHom _ c1 c2,
      daggerInner_comp_appIso_inv_eqToHom]
    simp only [Category.assoc, eqToHom_trans]
    rfl
  constructor
  · intro hne'
    rw [key]
    exact daggerInner_mergeVertex_of_ne P hne
      (fun hi => hne' (funext fun e => by by_cases he : e = M.edge d
                                          · rw [he, hi]
                                          · exact hl e he)) _ _ _ _
  · intro hll
    subst hll
    rw [key, Complex.mul_conj,
      daggerInner_mergeVertex P (fun i => Complex.normSq (r i)) hP, mul_comm]
    simp only [eqToHom_refl, Category.comp_id, daggerInner_comp_eqToHom]

omit [IsCStarFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The inner product of pure tensors in equal summands. -/
theorem stateBra_labelIncl_of_eq {l l' : E → SimpleClass C} (hl : l' = l)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l' e).out) f) :
    stateBra l χ (labelIncl ℂ C M o base l' (labelTprod ℂ M o base l' ψ)) =
      ∏ f, daggerInner (ψ f ≫ eqToHom (by rw [hl])) (χ f) := by
  subst hl
  rw [stateBra_labelIncl_self]
  simp

include hU hr hreal hbase' in
/-- **The operator of the erasure of an edge preserves inner products.** -/
theorem stateInner_weightedEraseEdge (x z : labelSumSpace ℂ C M o base) :
    stateInner (weightedEraseEdge ℂ h ho hd hd' hbase hbase' r x)
      (weightedEraseEdge ℂ h ho hd hd' hbase hbase' r z) = stateInner x z := by
  classical
  refine stateInner_map_of_pure (fun l ψ l₁ χ => ?_) x z
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  have key : ∀ (l : E → SimpleClass C) ψ, weightedEraseEdge ℂ h ho hd hd' hbase hbase' r
      (labelIncl ℂ C M o base l (labelTprod ℂ M o base l ψ)) =
      r (l (M.edge d)) • labelIncl ℂ C M' o' base' (fun e => l (h.edgeMap e))
        (labelTprod ℂ M' o' base' (fun e => l (h.edgeMap e))
          (eraseEdgeVertex h ho hd hd' hbase (fun e => (l e).out) ψ)) := fun l ψ => by
    have key := weightedEraseEdge_labelIncl ℂ h ho hd hd' hbase hbase' r l
      (PiTensorProduct.tprod ℂ ψ)
    rw [eraseEdgeTensor_tprod] at key
    exact key
  rw [key, key, stateInner_smul_left, stateInner_smul_right, stateInner_labelIncl_labelTprod]
  by_cases hl' : (fun e => l (h.edgeMap e)) = fun e => l₁ (h.edgeMap e)
  swap
  · have hne : l ≠ l₁ := fun hll => hl' (by rw [hll])
    rw [stateBra_labelIncl_of_ne hl', stateBra_labelIncl_of_ne hne, mul_zero, mul_zero]
  have hl : ∀ e, e ≠ M.edge d → l e = l₁ e := fun e he => by
    obtain ⟨e', rfl⟩ : e ∈ Set.range h.edgeMap := h.range_edgeMap.symm ▸ he
    exact congrFun hl' e'
  obtain ⟨f₀, hout, hin⟩ := hc.exists_user (M.face d)
  have hx₀ : ι (base' f₀) = (M.rot⁻¹ * M.flip) d := by
    rcases hin with ⟨hx, -⟩ | ⟨hx, hu⟩
    · exact hx
    · exact absurd ((hc.new_iff f₀).1 (Or.inl hu)) hx
  have hnew : ∀ f', f' ≠ f₀ → ι (base' f') ≠ (M.rot⁻¹ * M.flip) d := fun f' hf hx =>
    ((hout f' hf).1 hx).1 rfl
  have hW : ∀ f', boundaryWord M' o' base' (fun e => (l (h.edgeMap e)).out) f' =
      boundaryWord M' o' base' (fun e => (l₁ (h.edgeMap e)).out) f' := fun f' =>
    congrArg (fun L : E' → SimpleClass C => boundaryWord M' o' base' (fun e => (L e).out) f') hl'
  obtain ⟨hzero, hmul⟩ := sq_mul_daggerInner_eraseEdgeVertex hU h ho hd hd' hbase r hr hreal l l₁
    ψ χ hl hx₀ (hW f₀)
  rw [stateBra_labelIncl_of_eq hl', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f₀)]
  by_cases hll : l = l₁
  swap
  · rw [hzero hll, stateBra_labelIncl_of_ne hll, zero_mul, mul_zero, mul_zero]
  specialize hmul hll
  subst hll
  simp only [eqToHom_refl, Category.comp_id] at hmul ⊢
  rw [stateBra_labelIncl_self, ← mul_assoc, ← mul_assoc, hmul]
  have h12 : M.face (M.flip d) ∈ (Finset.univ : Finset F).erase (M.face d) :=
    Finset.mem_erase.2 ⟨h.face_ne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (M.face d)),
    ← Finset.mul_prod_erase _ _ h12, mul_assoc]
  congr 2
  refine Finset.prod_bij (fun f' _ => M.face (ι (base' f'))) (fun f' hf => ?_) (fun a ha b hb hab =>
    ?_) (fun f hf => ?_) (fun f' hf => ?_)
  · have hx := hnew f' (Finset.ne_of_mem_erase hf)
    have := (hc.new_iff f').not.2 hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h2 => this (Or.inr h2), fun h1 => this (Or.inl h1)⟩
  · obtain ⟨g, hg, -⟩ := hc.exists_user (M.face (ι (base' a)))
    have h1 : a = g := by
      by_contra hne
      exact ((hg a hne).2 (hnew a (Finset.ne_of_mem_erase ha))) rfl
    have h2 : b = g := by
      by_contra hne
      exact ((hg b hne).2 (hnew b (Finset.ne_of_mem_erase hb))) hab.symm
    exact h1.trans h2.symm
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hf
    obtain ⟨g, -, hg⟩ := hc.exists_user f
    rcases hg with ⟨-, hf12⟩ | ⟨hx, hu⟩
    · exact absurd hf12 (by rintro (h1 | h1); exacts [hf.2 h1, hf.1 h1])
    · exact ⟨g, Finset.mem_erase.2 ⟨fun hg0 => hx (hg0 ▸ hx₀), Finset.mem_univ _⟩, hu⟩
  · simp only [eraseEdgeVertex, dif_neg (hnew f' (Finset.ne_of_mem_erase hf))]
    exact daggerInner_comp_eqToHom _ _ _

include hU hr hreal hbase' in
/-- **The addition of an edge is adjoint to its erasure.** -/
theorem isStateAdjoint_weightedEraseEdge :
    IsStateAdjoint (weightedEraseEdge ℂ h ho hd hd' hbase hbase' r)
      (weightedAddEdge ℂ h ho hd hd' hbase hbase' r) :=
  IsStateAdjoint.of_isometry (stateInner_weightedEraseEdge hU h ho hd hd' hbase hbase' r hr hreal)
    (LinearMap.congr_fun (weightedEraseEdge_comp_weightedAddEdge ℂ h ho hd hd' hbase hbase' r hr))

end StringNet
