/-
The evaluation of string nets on a tree sphere after the erasure of a vertex on its tree.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeVertexSphere
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeVertexValue
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeIso
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.VertexReduction
import Canon.Lemmas.StringNet.ExtendedVertexNet

/-!
# Erasing a vertex on the tree

The erasure of a vertex of valency two on an edge of the tree bundles the two strands across that
edge.  The evaluations of string nets before and after differ by the isomorphism that drops the
unit object at the vertex.

## Main definitions

* `IsTreeSphere.vertexBlockIso`: the products of the colours of the leaves.

## Main results

* `twoMap_dartLeg_pairTo`: the pairing of two bundles.
* `evalTree_extendedEraseVertexNet`: the evaluations.
* `treeNetEquiv_extendedEraseVertexNet`: the fixed nets, in the centre.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

section Cast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι ι' : Type t} {A : ι → C}
  {B : ι' → C} {S S' : ι' → List ι}

/-- Equal blocks give equal block maps. -/
theorem castIso_comp_blockMap_of_eq (h : S = S') (g : ∀ y, listObj A (S y) ⟶ B y)
    (g' : ∀ y, listObj A (S' y) ⟶ B y)
    (hg : ∀ y, g' y = (castIso A (congrFun h y).symm).hom ≫ g y) (L : List ι')
    (hL : L.flatMap S' = L.flatMap S) :
    (castIso A hL).hom ≫ Autonomous.blockMap S g L = Autonomous.blockMap S' g' L := by
  subst h
  have : g' = g := funext fun y => (hg y).trans (by rw [castIso_refl]; exact Category.id_comp _)
  subst this
  rw [castIso_refl]
  exact Category.id_comp _

variable [Preadditive C]

/-- The projection onto the one side, after a block map with one block of one side. -/
theorem castIso_comp_blockMap_sideTo (g : ∀ y, listObj A (S y) ⟶ B y) {l : ι'} {a : ι}
    (hS : S l = [a]) (L : List ι') (hL : L = [l]) (LM : List ι) (hLM : LM = L.flatMap S) :
    (castIso A hLM).hom ≫ Autonomous.blockMap S g L ≫ sideTo B l L =
      sideTo A a LM ≫ (ρ_ (A a)).inv ≫ (castIso A hS.symm).hom ≫ g l := by
  subst hL
  obtain rfl : LM = [a] := by rw [hLM, List.flatMap_cons, hS]; rfl
  unfold sideTo
  rw [dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
    blockMap_cons]
  have key : ∀ (Dl : List ι) (hD : Dl = [a]) (γ : listObj A Dl ⟶ B l) (h : [a] = Dl ++ []),
      (castIso A h).hom ≫ ((appIso A Dl []).hom ≫ (γ ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ (B l)).hom =
        (ρ_ (A a)).hom ≫ (ρ_ (A a)).inv ≫ (castIso A hD.symm).hom ≫ γ := by
    intro Dl hD γ h
    subst hD
    rw [castIso_refl, appIso_cons_hom]
    simp only [Iso.refl_hom, Category.id_comp, tensorHom_def, appIso]
    dsimp only [listObj, Iso.symm_hom, List.nil_append, List.cons_append]
    monoidal
  exact key _ hS (g l) hLM

end Cast

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- A bent leg with renamed legs and colours. -/
theorem comp_mateThrough_treeColour {y y' : Option (Center C)} (hy : y = y') {A A' A₂ A₂' : C}
    (u : A ⟶ A₂) (u' : A' ⟶ A₂') (e₂ : A₂ ⊗ A₂' ⟶ 𝟙_ C) {e : A ⊗ A' ⟶ 𝟙_ C}
    (he : (u ⊗ₘ u') ≫ e₂ = e) (χ : discSource y ⟶ A') :
    u ≫ mateThrough (yd := HasRightDual.rightDual (discSource y')) e₂
        (eqToHom (congrArg discSource hy).symm ≫ χ ≫ u') ≫
          (eqToHom (congrArg treeColour hy.symm)).f =
      mateThrough (yd := HasRightDual.rightDual (discSource y)) e χ := by
  subst hy he
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Center.id_f]
  exact (congrArg (u ≫ ·) (Category.comp_id _)).trans
    (comp_mateThrough (yd := HasRightDual.rightDual (discSource y)) e₂ u u' χ)

variable [Preadditive C] [PivotalCategoryB C] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F}

/-- The pairing of two legs across an edge. -/
theorem pairTo_of_eq (o : Orientation M) (X : E → C) {i j : D} (h : i = M.flip j) :
    pairTo o X i j = eqToHom ((congrArg (fun i => leg M o X i ⊗ leg M o X j) h).trans
      (congrArg₂ (fun b Z => signed b Z ⊗ signed (o.1 j) (X (M.edge j))) (o.2 j)
        (congrArg X (M.edge_flip_eq j)))) ≫ signedPairing (o.1 j) (X (M.edge j)) := by
  subst h
  rw [pairTo_flip]
  rfl

/-- A bent leg, for names of its disc and of its partner. -/
theorem leafMate_of_eq {o : Orientation M} {base : F → D} {Y : F → Option (Center C)}
    (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) {x a : D} {f : F}
    (hf : M.face (M.flip x) = f) (ha : M.flip x = a) :
    leafMate M o base Y X ψ x ≫ (eqToHom (congrArg (fun g => treeColour (Y g)) hf)).f =
      mateThrough (yd := HasRightDual.rightDual (discSource (Y f))) (pairTo o X x a)
        (ψ f ≫ sideTo (leg M o X) a (walk M (base f))) := by
  subst hf ha
  rw [eqToHom_refl, Center.id_f]
  exact Category.comp_id _

end Mate

section Erasure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))

omit [Finite D'] in
/-- The sides over a side are the darts over it. -/
theorem sides_eq_darts :
    (fun y => sides M (isMerged M ι d y) (ι y)) =
      TreeShape.darts (isMerged M ι d) (⇑(M.rot⁻¹ * M.flip)) ι :=
  funext fun _ => sides_eq _ _

/-- The legs over a side as one leg. -/
def dartLeg (X : E → C) (y : D') :
    listObj (leg M o X) (TreeShape.darts (isMerged M ι d) (⇑(M.rot⁻¹ * M.flip)) ι y) ⟶
      leg M' o' (eraseVertexColour M ι d o' X) y :=
  (castIso (leg M o X) (congrFun sides_eq_darts y).symm).hom ≫ (legIso h ho X y).hom

/-- Away from the merged edge the leg is kept. -/
theorem oneMap_dartLeg (X : E → C) (y : D') (hy : isMerged M ι d y = false) :
    oneMap (dartLeg h ho X) y hy = eqToHom (show leg M o X (ι y) = _ by
      rw [leg, leg, ho, eraseVertexColour_edge_of_isMerged_eq_false h X hy]) := by
  have key : ∀ (a b : Bool) (ha : isMerged M ι d y = a) (hb : o'.1 y = b) (h0 : a = false)
      (hc : [ι y] = sides M a (ι y))
      (e : leg M o X (ι y) = signed b (eraseVertexColour M ι d o' X (M'.edge y))),
      (ρ_ _).inv ≫ (castIso (leg M o X) hc).hom ≫ (legIsoAux h ho X y a b ha hb).hom =
        eqToHom e := by
    rintro a b ha hb rfl hc e
    show (ρ_ _).inv ≫ 𝟙 _ ≫ ((ρ_ _).hom ≫ eqToHom e) = _
    rw [Category.id_comp, Iso.inv_hom_id_assoc]
  unfold oneMap dartLeg legIso
  rw [← Category.assoc (castIso _ _).hom, castIso_hom_trans]
  exact key _ _ rfl rfl hy _ _

/-- At an end of the merged edge the two legs are bundled. -/
theorem twoMap_dartLeg (X : E → C) (y : D') (hy : isMerged M ι d y = true) :
    twoMap (dartLeg h ho X) y hy =
      eqToHom (congrArg₂ (· ⊗ ·)
        (show leg M o X (ι y) = signed (o'.1 y) (X (M.edge (ι y))) from
          congrArg (fun b => signed b _) (ho y).symm)
        (show leg M o X ((M.rot⁻¹ * M.flip) (ι y)) =
            signed (o'.1 y) (X (M.edge ((M.rot⁻¹ * M.flip) (ι y)))) from
          congrArg (fun b => signed b _) (apply_faceStep_of_isMerged h ho hy))) ≫
      bundleLegs (o'.1 y) (X (M.edge (ι y))) (X (M.edge ((M.rot⁻¹ * M.flip) (ι y)))) ≫
      eqToHom (show signed (o'.1 y) (cond (o'.1 y) _ _) =
          leg M' o' (eraseVertexColour M ι d o' X) y by
        rw [leg]
        cases hb : o'.1 y with
        | true => rw [eraseVertexColour_edge_of_pos X hy hb]; rfl
        | false => rw [eraseVertexColour_edge_of_neg h X hy hb]; rfl) := by
  have key : ∀ (a b : Bool) (ha : isMerged M ι d y = a) (hb : o'.1 y = b) (h1 : a = true)
      (hc : [ι y, (M.rot⁻¹ * M.flip) (ι y)] = sides M a (ι y))
      (p : leg M o X (ι y) = signed b (X (M.edge (ι y))))
      (q : leg M o X ((M.rot⁻¹ * M.flip) (ι y)) =
        signed b (X (M.edge ((M.rot⁻¹ * M.flip) (ι y)))))
      (e : signed b (cond b (X (M.edge (ι y)) ⊗ X (M.edge ((M.rot⁻¹ * M.flip) (ι y))))
          (X (M.edge ((M.rot⁻¹ * M.flip) (ι y))) ⊗ X (M.edge (ι y)))) =
        signed b (eraseVertexColour M ι d o' X (M'.edge y))),
      leg M o X (ι y) ◁ (ρ_ _).inv ≫ (castIso (leg M o X) hc).hom ≫
          (legIsoAux h ho X y a b ha hb).hom =
        eqToHom (congrArg₂ (· ⊗ ·) p q) ≫ bundleLegs b _ _ ≫ eqToHom e := by
    rintro a b ha hb rfl hc p q e
    have drop : ∀ {P Q R : C} (I : P ⊗ Q ≅ R),
        P ◁ (ρ_ Q).inv ≫ 𝟙 _ ≫ (whiskerLeftIso P (ρ_ Q) ≪≫ I).hom = I.hom := fun I => by simp
    cases b with
    | true =>
      exact (drop _).trans ((eqToHom_trans _ _).symm.trans
        (congrArg (fun m => eqToHom (congrArg₂ (· ⊗ ·) p q) ≫ m) (Category.id_comp _).symm))
    | false => exact (drop _).trans rfl
  unfold twoMap dartLeg legIso
  rw [← Category.assoc (castIso _ _).hom, castIso_hom_trans]
  exact key _ _ rfl rfl hy _ (congrArg (fun b => signed b _) (ho y).symm)
    (congrArg (fun b => signed b _) (apply_faceStep_of_isMerged h ho hy)) _

end Erasure

section Bundles

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} (h : M.IsVertexErasure M' ι d)
  (ho : ∀ x, o'.1 x = o.1 (ι x))

/-- **The pairing of two bundles** is the nested pairing of their strands. -/
theorem twoMap_dartLeg_pairTo (X : E → C) {y : D'}
    (hy : isMerged M ι d y = true) (hfy : isMerged M ι d (M'.flip y) = true) :
    (twoMap (dartLeg h ho X) y hy ⊗ₘ twoMap (dartLeg h ho X) (M'.flip y) hfy) ≫
        pairTo o' (eraseVertexColour M ι d o' X) y (M'.flip y) =
      nestEval (pairTo o X (ι y) ((M.rot⁻¹ * M.flip) (ι (M'.flip y))))
        (pairTo o X ((M.rot⁻¹ * M.flip) (ι y)) (ι (M'.flip y))) := by
  obtain ⟨hf, hf'⟩ := flip_of_merged h hy
  rw [twoMap_dartLeg, twoMap_dartLeg, pairTo_of_eq o' _ (M'.flip_flip y).symm,
    pairTo_of_eq o X (show ι y = M.flip ((M.rot⁻¹ * M.flip) (ι (M'.flip y))) from
      (M.flip_flip _).symm.trans (congrArg M.flip hf)),
    pairTo_of_eq o X (show (M.rot⁻¹ * M.flip) (ι y) = M.flip (ι (M'.flip y)) from
      (M.flip_flip _).symm.trans (congrArg M.flip hf'))]
  refine bundleLegs_comp_pairing (b := o'.1 (M'.flip y)) ?_ (apply_faceStep_of_isMerged h ho hfy)
    (ho _).symm ?_ ?_ ?_ rfl rfl (congrArg (fun b => signed b _) (ho y).symm)
    (congrArg (fun b => signed b _) (apply_faceStep_of_isMerged h ho hy))
    (congrArg (fun b => signed b _) (ho _).symm)
    (congrArg (fun b => signed b _) (apply_faceStep_of_isMerged h ho hfy)) ?_ ?_ ?_ ?_ ?_
  · rw [o'.2, Bool.not_not]
  · rw [← hf, M.edge_flip_eq]
  · rw [← hf', M.edge_flip_eq]
  · cases hb : o'.1 (M'.flip y) with
    | true => exact eraseVertexColour_edge_of_pos X hfy hb
    | false => exact eraseVertexColour_edge_of_neg h X hfy hb

end Bundles

section Eval

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {f₀ : F'} {T : TreeShape}
  (he : M.IsVertexErasure M' ι d) (h' : IsTreeSphere M' base' Y' f₀ T)
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
  (hY : ∀ f, Y (M.face (ι (base' f))) = Y' f)
  (hl : ∀ x ∈ T.leaves (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀), isMerged M ι d x = false)

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [RigidCategory C] in
include he hY in
/-- The colours behind the sides. -/
theorem colour_face_flip (hbase' : ∀ f, M'.face (base' f) = f) (y : D') :
    Y (M.face (M.flip (ι y))) = Y' (M'.face (M'.flip y)) := by
  rw [face_flip_image he, ← hY]
  exact congrArg Y ((he.face_eq_iff _ _).1 (hbase' _).symm)

/-- **The products of the colours of the leaves**, with and without the vertex. -/
def IsTreeSphere.vertexBlockIso :
    treeBlock M base Y (M.face (ι (base' f₀)))
        (T.subdivide (⇑(M'.rot⁻¹ * M'.flip)) (isMerged M ι d) (base' f₀)) ≅
      treeBlock M' base' Y' f₀ T :=
  eqToIso (congrArg (TreeShape.block _ _ _) (hbase f₀)) ≪≫
    subdivideBlockIso (z := fun i => treeColour (Y (M.face (M.flip i)))) (b := isMerged M ι d)
      (j := ι) (s' := ⇑(M'.rot⁻¹ * M'.flip)) (s := ⇑(M.rot⁻¹ * M.flip))
      (fun _ hy => faceStep_of_not_merged he hy) (fun _ hy => faceStep_of_merged he hy) T
      (base' f₀) (marked_isMerged he h'.paired hl) ≪≫
    eqToIso (congrArg (fun w => T.block (⇑(M'.rot⁻¹ * M'.flip)) w (base' f₀))
      (funext fun y => (congrArg treeColour (colour_face_flip he hY h'.face_base y)).symm).symm)

variable (ho : ∀ x, o'.1 x = o.1 (ι x))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The evaluation of a graph with the strands at the vertex bundled. -/
theorem evalGraph_bundled (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) :
    evalGraph o' h' (eraseVertexColour M ι d o' X)
        (fun f => restrictVertices hY ψ f ≫ (wordIso he ho hbase X f).hom) =
      evalGraph o (IsTreeSphere.subdivide he h' hbase hY hl) X ψ ≫
        (h'.vertexBlockIso he hbase hY hl).hom.f := by
  have hz : (fun y => treeColour (Y' (M'.face (M'.flip y)))) =
      (fun i => treeColour (Y (M.face (M.flip i)))) ∘ ι :=
    funext fun y => (congrArg treeColour (colour_face_flip he hY h'.face_base y)).symm
  -- a vertex, written with the darts over the sides
  have hvert : ∀ f, (wordIso he ho hbase X f).hom =
      (castIso (leg M o X) (show walk M (base (M.face (ι (base' f)))) =
        (walk M' (base' f)).flatMap (TreeShape.darts (isMerged M ι d) (⇑(M.rot⁻¹ * M.flip)) ι) by
          rw [hbase, walk_eq_flatMap_sides he, sides_eq_darts])).hom ≫
        Autonomous.blockMap (TreeShape.darts (isMerged M ι d) (⇑(M.rot⁻¹ * M.flip)) ι)
          (dartLeg he ho X) (walk M' (base' f)) := fun f => by
    rw [wordIso, Iso.trans_hom, blockIso_hom,
      ← castIso_comp_blockMap_of_eq sides_eq_darts (fun y => (legIso he ho X y).hom)
        (dartLeg he ho X)
        (fun y => rfl) _ (congrArg (fun S => List.flatMap S _) sides_eq_darts.symm),
      ← Category.assoc, castIso_hom_trans]
  have hpair₀ : ∀ y (hy : isMerged M ι d y = false) (hfy : isMerged M ι d (M'.flip y) = false),
      (oneMap (dartLeg he ho X) y hy ⊗ₘ oneMap (dartLeg he ho X) (M'.flip y) hfy) ≫
          pairTo o' (eraseVertexColour M ι d o' X) y (M'.flip y) =
        pairTo o X (ι y) (ι (M'.flip y)) := fun y hy hfy => by
    rw [oneMap_dartLeg, oneMap_dartLeg, pairTo_of_eq o' _ (M'.flip_flip y).symm,
      pairTo_of_eq o X (show ι y = M.flip (ι (M'.flip y)) by
        rw [flip_of_not_merged he hfy, M'.flip_flip])]
    exact eqToHom_tensor_comp_signedPairing (ho _)
      (eraseVertexColour_edge_of_isMerged_eq_false he X hfy) _ _ _ _
  have hpair₁ : ∀ y (hy : isMerged M ι d y = true) (hfy : isMerged M ι d (M'.flip y) = true),
      (twoMap (dartLeg he ho X) y hy ⊗ₘ twoMap (dartLeg he ho X) (M'.flip y) hfy) ≫
          pairTo o' (eraseVertexColour M ι d o' X) y (M'.flip y) =
        nestEval (pairTo o X (ι y) ((M.rot⁻¹ * M.flip) (ι (M'.flip y))))
          (pairTo o X ((M.rot⁻¹ * M.flip) (ι y)) (ι (M'.flip y))) := fun _ =>
    twoMap_dartLeg_pairTo he ho X
  have hleaf : ∀ y ∈ T.leaves (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀), ∀ hy : isMerged M ι d y = false,
      oneMap (dartLeg he ho X) y hy ≫ leafMate M' o' base' Y' (eraseVertexColour M ι d o' X)
          (fun f => restrictVertices hY ψ f ≫ (wordIso he ho hbase X f).hom) y ≫
        (eqToHom (congrFun hz y)).f = leafMate M o base Y X ψ (ι y) := by
    intro y hy hby
    have hfy : isMerged M ι d (M'.flip y) = false := (isMerged_flip he y).trans hby
    have hd := h'.disc y hy
    have hf : M.face (M.flip (ι y)) = M.face (ι (base' (M'.face (M'.flip y)))) :=
      (face_flip_image he y).trans ((he.face_eq_iff _ _).1 (h'.face_base _).symm)
    have hM := leafMate_of_eq (o := o) (base := base) (Y := Y) X ψ hf
      (flip_of_not_merged he hby)
    have hψ : (restrictVertices hY ψ (M'.face (M'.flip y)) ≫
          (wordIso he ho hbase X (M'.face (M'.flip y))).hom) ≫
        sideTo (leg M' o' (eraseVertexColour M ι d o' X)) (M'.flip y)
          (walk M' (base' (M'.face (M'.flip y)))) =
        eqToHom (congrArg discSource (hY (M'.face (M'.flip y)))).symm ≫
          (ψ (M.face (ι (base' (M'.face (M'.flip y))))) ≫
            sideTo (leg M o X) (ι (M'.flip y)) _) ≫ oneMap (dartLeg he ho X) (M'.flip y) hfy := by
      rw [restrictVertices, hvert]
      simp only [Category.assoc]
      rw [castIso_comp_blockMap_sideTo (dartLeg he ho X) (TreeShape.darts_of_false hfy) _ hd]
      rfl
    have key := comp_mateThrough_treeColour (hY (M'.face (M'.flip y)))
      (oneMap (dartLeg he ho X) y hby)
      (oneMap (dartLeg he ho X) (M'.flip y) hfy) _ (hpair₀ y hby hfy)
      (ψ (M.face (ι (base' (M'.face (M'.flip y))))) ≫ sideTo (leg M o X) (ι (M'.flip y)) _)
    rw [← hψ, ← hM] at key
    have key₂ : oneMap (dartLeg he ho X) y hby ≫
        leafMate M' o' base' Y' (eraseVertexColour M ι d o' X)
            (fun f => restrictVertices hY ψ f ≫ (wordIso he ho hbase X f).hom) y ≫
          (eqToHom (congrArg treeColour (hY (M'.face (M'.flip y))).symm)).f =
        leafMate M o base Y X ψ (ι y) ≫
          (eqToHom (congrArg (fun f => treeColour (Y f)) hf)).f := key
    have key₃ := congrArg
      (· ≫ (eqToHom (congrArg (fun f => treeColour (Y f)) hf).symm).f) key₂
    simp only [Category.assoc, ← Center.comp_f, eqToHom_trans, eqToHom_refl, Center.id_f,
      Category.comp_id] at key₃
    exact key₃
  have key := TreeShape.value_subdivide_closed (s := ⇑(M.rot⁻¹ * M.flip))
    (s' := ⇑(M'.rot⁻¹ * M'.flip)) (b := isMerged M ι d) (j := ι)
    (z := fun i => treeColour (Y (M.face (M.flip i))))
    (fun _ hy => faceStep_of_not_merged he hy) (fun _ hy => faceStep_of_merged he hy) hz
    (v := leafMate M o base Y X ψ) (e := pairTo o X) (g := dartLeg he ho X)
    hpair₀ hpair₁ T (base' f₀) (marked_isMerged he h'.paired hl) h'.paired hleaf
    h'.word_eq (show walk M (base (M.face (ι (base' f₀)))) =
      (walk M' (base' f₀)).flatMap (TreeShape.darts (isMerged M ι d) (⇑(M.rot⁻¹ * M.flip)) ι) by
        rw [hbase, walk_eq_flatMap_sides he, sides_eq_darts])
    (hbase f₀) (IsTreeSphere.subdivide he h' hbase hY hl).word_eq
  unfold evalGraph wordValue
  have hh : eqToHom (congrArg discSource h'.ordinary).symm ≫ restrictVertices hY ψ f₀ =
      eqToHom (congrArg discSource (IsTreeSphere.subdivide he h' hbase hY hl).ordinary).symm ≫
        ψ (M.face (ι (base' f₀))) := by
    rw [restrictVertices, eqToHom_trans_assoc]
  simp only [Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hh).trans ?_)
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Eq.trans ?_ key))
  rw [hvert f₀]
  simp only [Category.assoc]

/-- **Erasing a vertex on the tree.** The evaluations differ by the isomorphism of the products
of the colours of the leaves. -/
theorem evalTree_extendedEraseVertexNet (x : extendedSpace k C M o base Y) :
    evalTree k o' h' (extendedEraseVertexNet k he ho hbase h'.face_base hY x) =
      evalTree k o (IsTreeSphere.subdivide he h' hbase hY hl) x ≫
        (h'.vertexBlockIso he hbase hY hl).hom.f := by
  refine LinearMap.congr_fun (extendedHom_ext (k := k) (φ := (evalTree k o' h').comp
    (extendedEraseVertexNet k he ho hbase h'.face_base hY))
    (φ' := (Linear.rightComp k (𝟙_ C) (h'.vertexBlockIso he hbase hY hl).hom.f).comp
      (evalTree k o (IsTreeSphere.subdivide he h' hbase hY hl))) fun X ψ => ?_) x
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, extendedEraseVertexNet_mk, evalTree_mk]
  exact evalGraph_bundled he h' hbase hY hl ho X ψ

end Eval

section Fixed

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {f₀ : F'} {T : TreeShape}
  (he : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
  (hY : ∀ f, Y (M.face (ι (base' f))) = Y' f)
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)

include hdim in
/-- The erasure of a vertex carries fixed graphs to fixed graphs. -/
theorem extendedEraseVertexNet_mem_fixedNets (hbase' : ∀ f, M'.face (base' f) = f)
    {x : extendedSpace k C M o base Y} (hx : x ∈ fixedNets k M o base Y) :
    extendedEraseVertexNet k he ho hbase hbase' hY x ∈ fixedNets k M' o' base' Y' := by
  obtain rfl : Y' = fun f => Y (M.face (ι (base' f))) := funext fun f => (hY f).symm
  obtain ⟨T, hT, -⟩ := exists_eraseVertex_fixedNets k he ho hbase hbase' hdim
    (face_base_of_compatible he hbase hbase')
  exact hT Y ⟨x, hx⟩ ▸ (T Y ⟨x, hx⟩).2

/-- **The fixed nets with a vertex on the tree erased**, as morphisms of the centre. -/
theorem treeNetEquiv_extendedEraseVertexNet (h' : IsTreeSphere M' base' Y' f₀ T)
    (hl : ∀ x ∈ T.leaves (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀), isMerged M ι d x = false)
    (x : fixedNets k M o base Y) :
    treeNetEquiv k o' h' hdim ⟨extendedEraseVertexNet k he ho hbase h'.face_base hY x.1,
        extendedEraseVertexNet_mem_fixedNets k he ho hbase hY hdim h'.face_base x.2⟩ =
      treeNetEquiv k o (IsTreeSphere.subdivide he h' hbase hY hl) hdim x ≫
        (IsTreeSphere.vertexBlockIso he h' hbase hY hl).hom := by
  apply (DrinfeldCenter.forget C).map_injective
  exact evalTree_extendedEraseVertexNet k he h' hbase hY hl ho x.1

end Fixed

end ShortProofs.TuraevViroExtended
