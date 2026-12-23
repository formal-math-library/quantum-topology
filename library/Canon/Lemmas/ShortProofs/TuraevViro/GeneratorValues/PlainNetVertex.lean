/-
The empty graph of an extended surface without discs, under the erasure of a vertex.
-/
import Canon.Lemmas.CategoryTheory.RightDualMonoidal
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereValue
import Canon.Lemmas.StringNet.VertexMoveSlide

/-!
# The empty graph under the erasure of a vertex

Erasing a vertex of valency two bundles two trivial strands into one, which is a trivial strand
again up to the unitor.  So the erasure carries the empty graph to the empty graph.

## Main results

* `extendedEraseVertexNet_plainNet`: the erasure of a vertex.
* `hasSphereValue_eraseVertex_iff`: sphere values pass through it.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat

namespace ShortProofs.TuraevViroExtended

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A bundle of trivial strands is a trivial strand. -/
def mergeUnitIso : ∀ b : Bool, mergeColour b (𝟙_ C) (𝟙_ C) ≅ 𝟙_ C
  | true => λ_ _
  | false => Iso.refl _

/-- Two trivial dual strands bundled are the dual of the bundle. -/
theorem unitDualIso_tensor_comp_rightDualTensorIso_inv :
    letI : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
    ((unitDualIso C).inv ⊗ₘ (unitDualIso C).inv) ≫ (rightDualTensorIso (𝟙_ C) (𝟙_ C)).inv =
      (λ_ (𝟙_ C)).hom ≫ (unitDualIso C).inv ≫ ((λ_ (𝟙_ C)).hom)ᘁ := by
  let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
  let : HasRightDual (𝟙_ C ⊗ 𝟙_ C) := RightRigidCategory.rightDual _
  have hu : (rightDualUnitIso C).hom = (unitDualIso C).hom := rfl
  have key : (rightDualTensorIso (𝟙_ C) (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv)ᘁ =
      (unitDual C) ◁ (unitDualIso C).hom ≫ (ρ_ (unitDual C)).hom := by
    rw [← cancel_mono (ρ_ (unitDual C)).inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, rightDualTensorIso_hom_left_unitality (𝟙_ C), hu,
      ← Category.assoc (((λ_ (𝟙_ C)).inv)ᘁ), ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id, Category.id_comp, Iso.inv_hom_id_assoc]
  calc
    _ = ((unitDualIso C).inv ⊗ₘ (unitDualIso C).inv) ≫
          ((rightDualTensorIso (𝟙_ C) (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv)ᘁ) ≫
          ((λ_ (𝟙_ C)).hom)ᘁ := by
      rw [Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
        Category.comp_id]
    _ = _ := by
      rw [key, tensorHom_def, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc,
        Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, unitors_equal]
      exact rightUnitor_naturality_assoc _ _

end Word

section Leg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

/-- The trivial strands at one side of the new map are the trivial strand of that side. -/
theorem unitWordIso_comp_legIso (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (x : D') :
    (unitWordIso (C := C) o.1 (sides M (isMerged M ι d x) (ι x))).inv ≫
        (legIso h ho (fun _ => 𝟙_ C) x).hom =
      (signedUnitIso (o'.1 x)).inv ≫
        signedMap (o'.1 x) (mergeUnitIso (isMerged M ι d (posDart M' o' (M'.edge x)))).inv
          (mergeUnitIso (isMerged M ι d (posDart M' o' (M'.edge x)))).hom := by
  have hone : ∀ (s b m : Bool) (_ : s = b) (_ : m = false)
      (e : signed s (𝟙_ C) = signed b (mergeColour m (𝟙_ C) (𝟙_ C))),
      (λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (C := C) s).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom ≫ eqToHom e =
        (signedUnitIso b).inv ≫ signedMap b (mergeUnitIso m).inv (mergeUnitIso m).hom := by
    rintro s b m rfl rfl e
    change (λ_ (𝟙_ C)).inv ≫ _ ≫ (ρ_ (signed s (𝟙_ C))).hom ≫ 𝟙 (signed s (𝟙_ C)) = _
    rw [Category.comp_id, tensorHom_id, rightUnitor_naturality, unitors_equal.symm,
      Iso.inv_hom_id_assoc]
    cases s
    · exact ((congrArg (_ ≫ ·) (@rightAdjointMate_id _ _ _ (𝟙_ C)
        (RightRigidCategory.rightDual _))).trans (Category.comp_id _)).symm
    · exact (Category.comp_id _).symm
  have hpos : ∀ (s₁ s₂ b m : Bool) (_ : s₁ = b) (_ : s₂ = b) (_ : m = true) (_ : b = true)
      (e : signed s₁ (𝟙_ C) ⊗ signed s₂ (𝟙_ C) = signed b (mergeColour m (𝟙_ C) (𝟙_ C))),
      (λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (C := C) s₁).inv ⊗ₘ
          ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (C := C) s₂).inv ⊗ₘ 𝟙 (𝟙_ C)))) ≫
          signed s₁ (𝟙_ C) ◁ (ρ_ _).hom ≫ eqToHom e =
        (signedUnitIso b).inv ≫ signedMap b (mergeUnitIso m).inv (mergeUnitIso m).hom := by
    rintro s₁ s₂ b m rfl rfl rfl rfl e
    change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)))) ≫
      𝟙_ C ◁ (ρ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C ⊗ 𝟙_ C) = 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv
    monoidal
  have hneg : ∀ (s₁ s₂ b m : Bool) (_ : s₁ = b) (_ : s₂ = b) (_ : m = true) (_ : b = false)
      (e₁ : signed s₁ (𝟙_ C) ⊗ signed s₂ (𝟙_ C) = unitDual C ⊗ unitDual C)
      (e₂ : (@HasRightDual.rightDual C _ _ (𝟙_ C ⊗ 𝟙_ C) (RightRigidCategory.rightDual _)) =
        signed b (mergeColour m (𝟙_ C) (𝟙_ C))),
      letI : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
      (λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (C := C) s₁).inv ⊗ₘ
          ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (C := C) s₂).inv ⊗ₘ 𝟙 (𝟙_ C)))) ≫
          signed s₁ (𝟙_ C) ◁ (ρ_ _).hom ≫ eqToHom e₁ ≫
          (rightDualTensorIso (𝟙_ C) (𝟙_ C)).inv ≫ eqToHom e₂ =
        (signedUnitIso b).inv ≫ signedMap b (mergeUnitIso m).inv (mergeUnitIso m).hom := by
    rintro s₁ s₂ b m rfl rfl rfl rfl e₁ e₂
    let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
    change (λ_ (𝟙_ C)).inv ≫ ((unitDualIso C).inv ⊗ₘ
        ((λ_ (𝟙_ C)).inv ≫ ((unitDualIso C).inv ⊗ₘ 𝟙 (𝟙_ C)))) ≫
        unitDual C ◁ (ρ_ (unitDual C)).hom ≫ 𝟙 (unitDual C ⊗ unitDual C) ≫
        @CategoryTheory.Iso.inv C _ _ _ (rightDualTensorIso (𝟙_ C) (𝟙_ C)) ≫
        𝟙 _ = (unitDualIso C).inv ≫ _
    rw [Category.id_comp, Category.comp_id]
    have h2 : ((unitDualIso C).inv ⊗ₘ
        ((λ_ (𝟙_ C)).inv ≫ ((unitDualIso C).inv ⊗ₘ 𝟙 (𝟙_ C)))) ≫
        unitDual C ◁ (ρ_ (unitDual C)).hom = (unitDualIso C).inv ⊗ₘ (unitDualIso C).inv := by
      monoidal
    rw [reassoc_of% h2]
    exact (congrArg ((λ_ (𝟙_ C)).inv ≫ ·) unitDualIso_tensor_comp_rightDualTensorIso_inv).trans
      (Iso.inv_hom_id_assoc _ _)
  have hm : isMerged M ι d (posDart M' o' (M'.edge x)) = isMerged M ι d x := by
    cases hb : o'.1 x with
    | true => rw [posDart_edge_of_pos M' o' hb]
    | false => rw [posDart_edge_of_neg M' o' hb, isMerged_flip h]
  have main : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b),
      (unitWordIso (C := C) o.1 (sides M a (ι x))).inv ≫
          (legIsoAux h ho (fun _ => 𝟙_ C) x a b ha hb).hom =
        (signedUnitIso b).inv ≫
          signedMap b (mergeUnitIso (isMerged M ι d (posDart M' o' (M'.edge x)))).inv
            (mergeUnitIso (isMerged M ι d (posDart M' o' (M'.edge x)))).hom := by
    intro a b ha hb
    match a, b with
    | false, b =>
      exact (Category.assoc _ _ _).trans (hone _ b _ ((ho x).symm.trans hb) (hm.trans ha)
        (by rw [hm.trans ha, (ho x).symm.trans hb]; rfl))
    | true, true =>
      exact (Category.assoc _ _ _).trans (hpos _ _ true _ ((ho x).symm.trans hb)
        ((apply_faceStep_of_isMerged h ho ha).trans hb) (hm.trans ha) rfl
        (by rw [hm.trans ha, (ho x).symm.trans hb,
          (apply_faceStep_of_isMerged h ho ha).trans hb]; rfl))
    | true, false =>
      exact (Category.assoc _ _ _).trans (hneg _ _ false _ ((ho x).symm.trans hb)
        ((apply_faceStep_of_isMerged h ho ha).trans hb) (hm.trans ha) rfl
        (by rw [(ho x).symm.trans hb, (apply_faceStep_of_isMerged h ho ha).trans hb]; rfl)
        (by rw [hm.trans ha]; rfl))
  exact main _ _ rfl rfl

end Leg

section Block

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : Type t} {L' : Type*} (s : L → Bool) (s' : L' → Bool) (σ : L' → List L) {B : L' → C}
  (g : ∀ x, listObj (fun d => signed (s d) (𝟙_ C)) (σ x) ⟶ B x)
  (c : ∀ x, signed (s' x) (𝟙_ C) ⟶ B x)

/-- Trivial vertices of blocks of strands, bundled block by block. -/
theorem unitWordIso_comp_blockMap
    (hg : ∀ x, (unitWordIso (C := C) s (σ x)).inv ≫ g x = (signedUnitIso (s' x)).inv ≫ c x) :
    ∀ l : List L', (unitWordIso (C := C) s (l.flatMap σ)).inv ≫ blockMap σ g l =
      (unitWordIso s' l).inv ≫ listMap c l
  | [] => rfl
  | x :: l => by
    have ih := unitWordIso_comp_blockMap hg l
    change (unitWordIso (C := C) s (σ x ++ l.flatMap σ)).inv ≫ _ = _
    rw [blockMap_cons, listMap_cons, unitWordIso_append]
    change _ = ((λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s' x)).inv ⊗ₘ (unitWordIso s' l).inv)) ≫ _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, hg x, ih]

end Block

section Net

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

include h ho hbase hbase'

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **Erasing a vertex carries the empty graph to the empty graph.** -/
theorem extendedEraseVertexNet_plainNet :
    extendedEraseVertexNet k (Y := fun _ => none) (Y' := fun _ => none) h ho hbase hbase'
      (fun _ => rfl) (plainNet k (C := C) M o base) = plainNet k M' o' base' := by
  set μ := fun e => mergeUnitIso (C := C) (isMerged M ι d (posDart M' o' e)) with hμ
  have key := extendedMk_comp_signedMap k o' base' (fun _ => none) (X := fun _ => 𝟙_ C)
    (X' := eraseVertexColour M ι d o' fun _ => 𝟙_ C) (fun e => (μ e).inv) (fun e => (μ e).hom)
    fun f => (unitWordIso o'.1 (walk M' (base' f))).inv
  refine (extendedEraseVertexNet_mk k h ho hbase hbase' _ _ _).trans
    (Eq.trans (congrArg _ (funext fun f => ?_))
      (key.trans (congrArg _ (funext fun f => (congrArg (_ ≫ ·)
        (((listMap_congr fun x _ => (congrArg (fun m => signedMap (o'.1 x) m (𝟙 _))
          (μ (M'.edge x)).inv_hom_id).trans (signedMap_id _ _))).trans (listMap_id _))).trans
          (Category.comp_id _)))))
  simp only [restrictVertices, eqToHom_refl]
  rw [wordIso, Iso.trans_hom, blockIso_hom]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((congrArg (· ≫ _) (Category.id_comp _)).trans
      (unitWordIso_inv_comp_castIso (C := C) o.1
        ((congrArg (walk M) (hbase f)).trans (walk_eq_flatMap_sides h (base' f)))))).trans
    (unitWordIso_comp_blockMap o.1 o'.1 _ _ _ (fun x => unitWordIso_comp_legIso h ho x) _))

/-- **A sphere value passes through the erasure of a vertex.** -/
theorem hasSphereValue_eraseVertex_iff [IsSpherical C] [IsAlgClosed k] [IsFusion k C]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    HasSphereValue k C M o base ↔ HasSphereValue k C M' o' base' :=
  hasSphereValue_eraseVertex_iff_of_plainNet h ho hbase hbase' hdim hunit
    (extendedEraseVertexNet_plainNet h ho hbase hbase')

/-- The sphere values on either side of the erasure of a vertex. -/
theorem sphereValue_comp_extendedEraseVertexNet [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hv : HasSphereValue k C M o base) (hv' : HasSphereValue k C M' o' base') :
    sphereValue hv' ∘ₗ extendedEraseVertexNet k (Y := fun _ => none) (Y' := fun _ => none) h ho
      hbase hbase' (fun _ => rfl) = sphereValue hv :=
  sphereValue_comp_of_transfer hv hv' (extendedEraseVertexNet_plainNet h ho hbase hbase')
    fun _ hψ' => hψ'.comp_extendedEraseVertexNet h ho hbase hbase' hunit

end Net

end ShortProofs.TuraevViroExtended
