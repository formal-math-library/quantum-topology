/-
The states of isomorphic cell decompositions with arbitrary orientations and first sides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandVertices
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelCells
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelReorient

/-!
# Relabelled cell decompositions

An isomorphism of combinatorial maps that keeps the first sides of the discs carries the states
to those of the other decomposition, whatever the orientations of the edges and the first sides
of the ordinary 2-cells are: the legs are re-oriented, every vertex is read from its new first
side, and the cells are renamed.

## Main definitions

* `TuraevViro.Excision.CellRelabel`: an isomorphism of combinatorial maps.
* `TuraevViro.Excision.CellRelabel.vertexImage`: the vertex of the image of a 2-cell.
* `TuraevViro.Excision.CellRelabel.state`: the isomorphism of the state spaces.

## Main results

* `TuraevViro.Excision.CellRelabel.state_tprod`: its value, for any choice of the isomorphisms.
* `TuraevViro.Excision.CellRelabel.state_comp_cylinder`: it intertwines the cylinder operators.
* `TuraevViro.Excision.CellRelabel.vertexImage_of_agree`: a 2-cell with the same first side and
  orientations keeps its vertex.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended
open ShortProofs.TuraevViro (CellEmbedding)

/-- An isomorphism of combinatorial maps. -/
structure CellRelabel {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') where
  /-- The darts. -/
  dart : D ≃ D'
  /-- The vertices. -/
  vert : V ≃ V'
  /-- The edges. -/
  edge : E ≃ E'
  /-- The 2-cells. -/
  face : F ≃ F'
  map_rot : ∀ d, dart (M.rot d) = M'.rot (dart d)
  map_flip : ∀ d, dart (M.flip d) = M'.flip (dart d)
  map_vert : ∀ d, vert (M.vert d) = M'.vert (dart d)
  map_edge : ∀ d, edge (M.edge d) = M'.edge (dart d)
  map_face : ∀ d, face (M.face d) = M'.face (dart d)

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

namespace CellRelabel

variable (R : CellRelabel M M')

/-- An orientation of the edges of the image, pulled back. -/
def pullOrientation (o' : Orientation M') : Orientation M :=
  ⟨fun d => o'.1 (R.dart d), fun d => (congrArg o'.1 (R.map_flip d)).trans (o'.2 _)⟩

/-- The first sides of the 2-cells of the image, pulled back. -/
def pullBase (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    {b : F → D // ∀ f, M.face (b f) = f} :=
  ⟨fun f => R.dart.symm (base'.1 (R.face f)), fun f => R.face.injective (by
    rw [R.map_face, Equiv.apply_symm_apply, base'.2])⟩

/-- The decomposition with the pulled-back choices inside the image. -/
def embedding (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    CellEmbedding M (R.pullOrientation o') (R.pullBase base').1 M' o' base'.1 where
  dart := R.dart
  vert := R.vert
  edge := R.edge
  face := R.face
  dart_injective := R.dart.injective
  map_rot := R.map_rot
  map_flip := R.map_flip
  map_vert := R.map_vert
  map_edge := R.map_edge
  map_base _ := R.dart.apply_symm_apply _
  map_orientation _ := rfl

/-- It is bijective on the cells. -/
theorem isIso_embedding (o' : Orientation M')
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    CellEmbedding.IsIso (R.embedding o' base') :=
  ⟨R.vert.bijective, R.edge.bijective, R.face.bijective⟩

end CellRelabel

section Agree

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsMultifusion k C]
  (o o' : Orientation M) (l : E → SimpleClass C)

open Classical in
/-- Isomorphisms of the representatives for two orientations: equalities where they agree. -/
def outIso (e : E) :
    reverseColour M o o' (fun e => (l e).out) e ≅ (reverseLabel k M o o' l e).out :=
  if h : agree M o o' e = true then
    eqToIso (by rw [reverseColour, h, reverseLabel_of_agree k M o o' l h]; rfl)
  else reverseOutIso k M o o' l e

omit [PivotalCategoryB C] in
/-- Where the orientations agree the chosen isomorphisms are equalities. -/
theorem outIso_of_agree {e : E} (h : agree M o o' e = true)
    (H : reverseColour M o o' (fun e => (l e).out) e = (reverseLabel k M o o' l e).out) :
    outIso k o o' l e = eqToIso H :=
  dif_pos h

/-- A leg on which the orientations agree is kept. -/
theorem leg_of_agree {d : D} (h : o.1 d = o'.1 d)
    (g : ∀ e, reverseColour M o o' (fun e => (l e).out) e ≅ (reverseLabel k M o o' l e).out)
    (hg : ∀ H, g (M.edge d) = eqToIso H)
    (H : leg M o (fun e => (l e).out) d =
      leg M o' (fun e => (reverseLabel k M o o' l e).out) d) :
    (reverseLegIso M o o' (fun e => (l e).out) d).hom ≫
        signedHom (o'.1 d) (g (M.edge d)) = eqToHom H := by
  have hA : agree M o o' (M.edge d) = true := by
    rw [← beq_eq_agree, h]
    exact beq_self_eq_true _
  have key : ∀ (b b' t : Bool) (ht : (b == b') = t) (_ : t = true) {Z W : C}
      (g : cond t Z (Zᘁ : C) ≅ W) (hW : cond t Z (Zᘁ : C) = W) (_ : g = eqToIso hW)
      (H : signed b Z = signed b' W),
      (reverseLeg b b' t ht Z).hom ≫ signedHom b' g = eqToHom H := by
    rintro b b' t ht rfl Z W g rfl rfl H
    obtain rfl : b = b' := beq_iff_eq.1 ht
    cases b
    · exact (Category.id_comp _).trans (rightAdjointMate_id.trans (eqToHom_refl _ _).symm)
    · exact (Category.id_comp _).trans (eqToHom_refl _ _).symm
  exact key _ _ _ (beq_eq_agree M o o' d) hA _
    (by simp only [hA, cond_true, reverseLabel_of_agree k M o o' l hA]) (hg _) H

end Agree

/-- A product of morphisms of equalities along a list is the morphism of an equality. -/
theorem listMap_eq_eqToHom {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type t}
    {A B : L → C} (G : ∀ x, A x ⟶ B x) :
    ∀ {W : List L}, (∀ x ∈ W, ∃ H : A x = B x, G x = eqToHom H) →
      ∃ H : listObj A W = listObj B W, listMap G W = eqToHom H
  | [], _ => ⟨rfl, rfl⟩
  | x :: W, hG => by
    obtain ⟨H₁, h₁⟩ := hG x List.mem_cons_self
    obtain ⟨H₂, h₂⟩ := listMap_eq_eqToHom G fun y hy => hG y (List.mem_cons_of_mem _ hy)
    refine ⟨congrArg₂ (fun X Y : C => X ⊗ Y) H₁ H₂, ?_⟩
    rw [eqToHom_tensorObj H₁ H₂]
    exact congrArg₂ (fun g g' => g ⊗ₘ g') h₁ h₂

namespace CellRelabel

variable (R : CellRelabel M M') (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (hY : ∀ f, Y f = Y' (R.face f)) (hb : ∀ f, Y f ≠ none → R.dart (base.1 f) = base'.1 (R.face f))

include hb in
omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [IsSpherical C] in
/-- The discs have the pulled-back first sides. -/
theorem base_eq_pullBase (f : F) (hf : Y f ≠ none) : base.1 f = (R.pullBase base').1 f :=
  (R.dart.symm_apply_eq.2 (hb f hf).symm).symm

section Vertex

variable {l : E → SimpleClass C} {L : E' → SimpleClass C}
  (hL : ∀ e, reverseLabel k M o (R.pullOrientation o') l e = L (R.edge e))
  (g : ∀ e, reverseColour M o (R.pullOrientation o') (fun e => (l e).out) e ≅
    (reverseLabel k M o (R.pullOrientation o') l e).out)

/-- The vertex of the image of a 2-cell: re-oriented, read from the new first side, renamed. -/
def vertexImage (f : F)
    (ψ : 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    𝟙_ C ⟶ discWord (Y' (R.face f)) (boundaryWord M' o' base'.1 (fun e => (L e).out) (R.face f)) :=
  (R.embedding o' base').factorMap (fun e => congrArg (fun i : SimpleClass C => i.out) (hL e))
    hY k f (discWordTurn (leg M (R.pullOrientation o')
        fun e => (reverseLabel k M o (R.pullOrientation o') l e).out)
      ((base.2 f).trans ((R.pullBase base').2 f).symm) (Y f) (R.base_eq_pullBase hb f)
      (ψ ≫ discMap (Y f) (listMap (fun d =>
        (reverseLegIso M o (R.pullOrientation o') (fun e => (l e).out) d).hom ≫
          signedHom ((R.pullOrientation o').1 d) (g (M.edge d))) (walk M (base.1 f)))))

omit [IsAlgClosed k] [IsSpherical C] in
/-- A 2-cell with the first side and the orientations of its image keeps its vertex. -/
theorem vertexImage_of_agree {f : F} (hf : R.dart (base.1 f) = base'.1 (R.face f))
    (ho : ∀ d ∈ walk M (base.1 f), o.1 d = o'.1 (R.dart d))
    (hg : ∀ d ∈ walk M (base.1 f), ∀ H, g (M.edge d) = eqToIso H)
    (H : discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f) =
      discWord (Y' (R.face f)) (boundaryWord M' o' base'.1 (fun e => (L e).out) (R.face f)))
    (ψ : 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    R.vertexImage k hY hb hL g f ψ = ψ ≫ eqToHom H := by
  have hside : base.1 f = (R.pullBase base').1 f := (R.dart.symm_apply_eq.2 hf.symm).symm
  obtain ⟨H₁, h₁⟩ := listMap_eq_eqToHom (fun d =>
      (reverseLegIso M o (R.pullOrientation o') (fun e => (l e).out) d).hom ≫
        signedHom ((R.pullOrientation o').1 d) (g (M.edge d)))
    (W := walk M (base.1 f)) fun d hd => by
      have hA : agree M o (R.pullOrientation o') (M.edge d) = true := by
        rw [← beq_eq_agree]
        exact beq_iff_eq.2 (ho d hd)
      have H' : leg M o (fun e => (l e).out) d = leg M (R.pullOrientation o')
          (fun e => (reverseLabel k M o (R.pullOrientation o') l e).out) d := by
        simp only [leg, reverseLabel_of_agree k M o (R.pullOrientation o') l hA]
        rw [show (R.pullOrientation o').1 d = o.1 d from (ho d hd).symm]
      exact ⟨H', leg_of_agree k o (R.pullOrientation o') l (ho d hd) g (hg d hd) H'⟩
  have key : ∀ (y : Option (Center C)) {W W' : C} (h : W = W'),
      discMap y (eqToHom h) = eqToHom (congrArg (discWord y) h) := by
    rintro y W W' rfl
    rw [eqToHom_refl, discMap_id, eqToHom_refl]
  rw [vertexImage, h₁, key, discWordTurn_of_side_eq _ hside]
  simp only [CellEmbedding.factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]
  rfl

end Vertex

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- The states of a decomposition are those of its image: they are re-oriented, read from the
first sides of the image and renamed. -/
theorem exists_state :
    ∃ e : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M' o' base' Y',
      ∀ x, e x = CellEmbedding.pushState (R.isIso_embedding o' base') k hY
        (rebaseState k (R.pullOrientation o') (base := base) (base' := R.pullBase base') Y
          (R.base_eq_pullBase hb) r (reorientState k o (R.pullOrientation o') base Y r x)) :=
  ⟨(reorientState k o (R.pullOrientation o') base Y r).trans <|
    (rebaseState k (R.pullOrientation o') (base := base) (base' := R.pullBase base') Y
      (R.base_eq_pullBase hb) r).trans
      (CellEmbedding.pushState (R.isIso_embedding o' base') k hY), fun _ => rfl⟩

/-- The states of a decomposition as states of its image. -/
def state : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M' o' base' Y' :=
  (R.exists_state k hY hb r).choose

omit [IsSpherical C] in
/-- The image of a state. -/
theorem state_apply (x : extendedStateSpace k C M o base Y) :
    R.state k hY hb r x = CellEmbedding.pushState (R.isIso_embedding o' base') k hY
      (rebaseState k (R.pullOrientation o') (base := base) (base' := R.pullBase base') Y
        (R.base_eq_pullBase hb) r (reorientState k o (R.pullOrientation o') base Y r x)) :=
  (R.exists_state k hY hb r).choose_spec x

/-- **Relabelling intertwines the cylinder operators.** -/
theorem state_comp_cylinder :
    (R.state k hY hb r).toLinearMap ∘ₗ cylinderOperator k M o base Y r =
      cylinderOperator k M' o' base' Y' r ∘ₗ (R.state k hY hb r).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun
    (reorientState_comp_cylinder k o (R.pullOrientation o') base Y r) x
  have h2 := fun y => LinearMap.congr_fun (rebaseState_comp_cylinder k (R.pullOrientation o')
    (base := base) (base' := R.pullBase base') Y (R.base_eq_pullBase hb) r) y
  have h3 := fun y => LinearMap.congr_fun
    (CellEmbedding.pushState_comp_cylinder (R.isIso_embedding o' base') k hY r) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, state_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

omit [IsSpherical C] in
/-- **The value on the vertices of a labelling**, for any isomorphisms of the representatives. -/
theorem state_tprod (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) {l : E → SimpleClass C}
    {L : E' → SimpleClass C}
    (hL : ∀ e, reverseLabel k M o (R.pullOrientation o') l e = L (R.edge e))
    (g : ∀ e, reverseColour M o (R.pullOrientation o') (fun e => (l e).out) e ≅
      (reverseLabel k M o (R.pullOrientation o') l e).out)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))
    (x : ∀ f', 𝟙_ C ⟶ discWord (Y' f') (boundaryWord M' o' base'.1 (fun e => (L e).out) f'))
    (hx : ∀ f, x (R.face f) = R.vertexImage k hY hb hL g f (ψ f)) :
    R.state k hY hb r (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      discLabelIncl k M' o' base' Y' L (PiTensorProduct.tprod k x) := by
  rw [state_apply, reorientState_tprod k o (R.pullOrientation o') base Y r hr l g,
    rebaseState_tprod, CellEmbedding.pushState_incl _ k hY hL]
  exact congrArg _ (CellEmbedding.cellTensor_tprod _ k _ hY _ x hx)

section Colours

variable {Z : F → Option (Center C)} {Z' : F' → Option (Center C)}
  (hZ : ∀ f, Z f = Z' (R.face f)) (hbZ : ∀ f, Z f ≠ none → R.dart (base.1 f) = base'.1 (R.face f))
  (h : ∀ f, DiscHom (Y f) (Z f)) (h' : ∀ f, DiscHom (Y' f) (Z' f))
  (hh : ∀ f W, discWordMap (h f) W ≫ eqToHom (congrArg (fun y => discWord y W) (hZ f)) =
    eqToHom (congrArg (fun y => discWord y W) (hY f)) ≫ discWordMap (h' (R.face f)) W)

include hh in
omit [IsAlgClosed k] [IsSpherical C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The vertex of the image is natural in the colours. -/
theorem vertexImage_comp_discWordMap {l : E → SimpleClass C} {L : E' → SimpleClass C}
    (hL : ∀ e, reverseLabel k M o (R.pullOrientation o') l e = L (R.edge e))
    (g : ∀ e, reverseColour M o (R.pullOrientation o') (fun e => (l e).out) e ≅
      (reverseLabel k M o (R.pullOrientation o') l e).out) (f : F)
    (ψ : 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    R.vertexImage k hZ hbZ hL g f (ψ ≫ discWordMap (h f) _) =
      R.vertexImage k hY hb hL g f ψ ≫ discWordMap (h' (R.face f)) _ := by
  simp only [vertexImage, CellEmbedding.factorMap, Linear.rightComp_apply]
  rw [Category.assoc ψ, ← discMap_comp_discWordMap, ← Category.assoc ψ,
    discWordTurn_comp_discWordMap _ _ _ (R.base_eq_pullBase hb f) (R.base_eq_pullBase hbZ f)]
  have key : ∀ {W₀ W : C} (hW : W₀ = W),
      discWordMap (h f) W₀ ≫ eqToHom (congrArg₂ discWord (hZ f) hW) =
        eqToHom (congrArg₂ discWord (hY f) hW) ≫ discWordMap (h' (R.face f)) W := by
    rintro W₀ W rfl
    exact hh f W₀
  simp only [Category.assoc]
  exact (congrArg (CategoryStruct.comp _) (key ((R.embedding o' base').boundaryWord_eq
    (X₁ := fun e => (reverseLabel k M o (R.pullOrientation o') l e).out)
    (X := fun e => (L e).out) (fun e => congrArg (fun i : SimpleClass C => i.out) (hL e)) f))
      ).trans (Category.assoc _ _ _).symm

include hh in
omit [IsSpherical C] in
/-- **Relabelling is natural in the colours of the discs.** -/
theorem state_comp_map (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) :
    (R.state k hZ hbZ r).toLinearMap ∘ₗ extendedStateSpaceMap k M o base h =
      extendedStateSpaceMap k M' o' base' h' ∘ₗ (R.state k hY hb r).toLinearMap := by
  refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    obtain ⟨L, hL⟩ : ∃ L : E' → SimpleClass C,
        ∀ e, reverseLabel k M o (R.pullOrientation o') l e = L (R.edge e) :=
      ⟨fun e => reverseLabel k M o (R.pullOrientation o') l (R.edge.symm e),
        fun e => congrArg _ (R.edge.symm_apply_apply e).symm⟩
    let g := outIso k o (R.pullOrientation o') l
    let x := Equiv.piCongrLeft
      (fun f' => 𝟙_ C ⟶ discWord (Y' f') (boundaryWord M' o' base'.1 (fun e => (L e).out) f'))
      R.face fun f => R.vertexImage k hY hb hL g f (ψ f)
    have hx : ∀ f, x (R.face f) = R.vertexImage k hY hb hL g f (ψ f) := fun f =>
      Equiv.piCongrLeft_apply_apply _ _ _ f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [extendedStateSpaceMap_discLabelIncl, R.state_tprod k hY hb r hr hL g ψ x hx,
      extendedStateSpaceMap_discLabelIncl]
    simp only [discWordMapTensor, PiTensorProduct.map_tprod, Linear.rightComp_apply]
    refine R.state_tprod k hZ hbZ r hr hL g _ _ fun f => ?_
    exact (congrArg (· ≫ _) (hx f)).trans
      (R.vertexImage_comp_discWordMap k hY hb hZ hbZ h h' hh hL g f (ψ f)).symm
  | add y y' hy hy' => simp only [map_add, hy, hy']

end Colours

end CellRelabel

end TuraevViro.Excision
