/-
The words of contracted vertices as words of a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.EdgeErasure
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingVertex
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeThread
import Canon.Lemmas.StringNet.MergeDress

/-!
# The words of the contractions

The contraction of two vertices at an edge, with the words of the two 2-cells named, and the
words of the contractions on the tube with two edges as words of a tube.

## Main results

* `tubeListIso_hom_of_map`: the word of a tube along a map of lists.
* `discEraseVertex_of_new`: the contraction with named words.
* `contract_bend_eq_tubeListIso`, `snocVertex_bend_eq_tubeListIso`: the words of the results.
* `discLabelIncl_congr`: the summand of an equal labelling.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Words

variable {ι₁ ι₂ : Type t}

/-- The word of a tube does not change along a map of the lists. -/
theorem tubeListIso_hom_of_map (f : ι₁ → ι₂) {B₁ : ι₁ → C} {B₂ : ι₂ → C}
    (hB : ∀ x, B₁ x = B₂ (f x)) {L L₁ L₂ : List ι₁} {i₁ i₂ : ι₁}
    (hl : L = L₁ ++ i₁ :: (L₂ ++ [i₂])) {M₁ M₂ : List ι₂}
    (h₁ : L₁.map f = M₁) (h₂ : L₂.map f = M₂) {L' : List ι₂}
    (hl' : L' = M₁ ++ f i₁ :: (M₂ ++ [f i₂]))
    (e : listObj B₁ L₁ ⊗ (B₁ i₁ ⊗ (listObj B₁ L₂ ⊗ B₁ i₂)) =
      listObj B₂ M₁ ⊗ (B₂ (f i₁) ⊗ (listObj B₂ M₂ ⊗ B₂ (f i₂))))
    (e' : listObj B₂ L' = listObj B₁ L) :
    (tubeListIso B₁ hl).hom = eqToHom e ≫ (tubeListIso B₂ hl').hom ≫ eqToHom e' := by
  obtain rfl : B₁ = fun x => B₂ (f x) := funext hB
  subst hl hl' h₁ h₂
  have key : ∀ {X X' Y Y' W W' P P' Q Q' R : C} (hX : X = X') (hY : Y = Y') (hW : W = W')
      (hP : P = P') (hQ : Q' = Q) (g : W' ⊗ (P' ⊗ 𝟙_ C) ⟶ Q') (h : X' ⊗ (Y' ⊗ Q') ⟶ R)
      (eA : W ⊗ (P ⊗ 𝟙_ C) = W' ⊗ (P' ⊗ 𝟙_ C)) (eC : X ⊗ (Y ⊗ Q) = X' ⊗ (Y' ⊗ Q'))
      (e₀ : X ⊗ (Y ⊗ (W ⊗ P)) = X' ⊗ (Y' ⊗ (W' ⊗ P'))),
      X ◁ Y ◁ (W ◁ (ρ_ P).inv ≫ eqToHom eA ≫ g ≫ eqToHom hQ) ≫ eqToHom eC ≫ h =
        eqToHom e₀ ≫ X' ◁ Y' ◁ (W' ◁ (ρ_ P').inv ≫ g) ≫ h := by
    intro X X' Y Y' W W' P P' Q Q' R hX hY hW hP hQ g h eA eC e₀
    subst hX hY hW hP hQ
    simp
  have hl1 : listObj (fun x => B₂ (f x)) L₁ = listObj B₂ (L₁.map f) :=
    listObj_eq_listObj_map f (fun _ => rfl) L₁
  have hl2 : listObj (fun x => B₂ (f x)) L₂ = listObj B₂ (L₂.map f) :=
    listObj_eq_listObj_map f (fun _ => rfl) L₂
  have hl12 : listObj (fun x => B₂ (f x)) (L₂ ++ [i₂]) = listObj B₂ (L₂.map f ++ [f i₂]) := by
    rw [listObj_eq_listObj_map f (B₁ := fun x => B₂ (f x)) (B₂ := B₂) (fun _ => rfl),
      List.map_append]
    rfl
  have hW₂ : listObj (fun x => B₂ (f x)) (i₁ :: (L₂ ++ [i₂])) =
      listObj B₂ (f i₁ :: (L₂.map f ++ [f i₂])) :=
    congrArg (B₂ (f i₁) ⊗ ·) hl12
  have k₁ := appIso_inv_eq_of_map f (B₁ := fun x => B₂ (f x)) (B₂ := B₂) (fun _ => rfl)
    (l := L₁) (l' := i₁ :: (L₂ ++ [i₂])) (m' := f i₁ :: (L₂.map f ++ [f i₂])) rfl (by simp)
    (by rw [hl1, hW₂]) e'
  have k₂ := appIso_inv_eq_of_map f (B₁ := fun x => B₂ (f x)) (B₂ := B₂) (fun _ => rfl)
    (l := L₂) (l' := [i₂]) (m' := [f i₂]) rfl rfl (by rw [hl2]) hl12.symm
  simp only [tubeListIso, castIso_refl, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Iso.refl_symm, Iso.refl_hom, Category.comp_id]
  rw [k₁, k₂]
  simpa only [Category.assoc] using key hl1 rfl hl2 rfl hl12.symm _ _ _ _ e

end Words

variable [Preadditive C]

section New

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

open TuraevViro.Excision in
/-- **The contracted vertex, with the words of the two 2-cells named.** -/
theorem discEraseVertex_of_new (hc : EraseCompatible M M' ι d o o' base base')
    {Y' : F' → Option (Center C)} (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ discWord (Y' (hc.1.faceMap f))
      (listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f)))) {f' : F'}
    (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d) {T₁ T₂ : List D}
    (h₁ : walk M d = d :: T₁) (h₂ : walk M (M.flip d) = M.flip d :: T₂) {dd df : F}
    (hd : M.face d = dd) (hdf : M.face (M.flip d) = df)
    (χ₁ : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) T₁)
    (χ₂ : 𝟙_ C ⟶ Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗
      listObj (fun y => Q (o.1 y) (M.edge y)) T₂)
    (e₁ : Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) T₁ =
      discWord (Y' (hc.1.faceMap dd)) (listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base dd))))
    (e₂ : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗
        listObj (fun y => Q (o.1 y) (M.edge y)) T₂ =
      discWord (Y' (hc.1.faceMap df)) (listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base df))))
    (hψ₁ : ψ dd = χ₁ ≫ eqToHom e₁) (hψ₂ : ψ df = χ₂ ≫ eqToHom e₂)
    (e : listObj (fun y => Q (o.1 y) (M.edge y)) (T₁ ++ T₂) = discWord (Y' f')
      (listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')))) :
    discEraseVertex hc hY Q ev ψ f' =
      (χ₂ ≫ contractLeg ev χ₁ ▷ listObj (fun y => Q (o.1 y) (M.edge y)) T₂ ≫
        (appIso (fun y => Q (o.1 y) (M.edge y)) T₁ T₂).inv) ≫ eqToHom e := by
  classical
  subst hd hdf
  have ht₁ : (walk M d).tail = T₁ := by rw [h₁]; rfl
  have ht₂ : (walk M (M.flip d)).tail = T₂ := by rw [h₂]; rfl
  subst ht₁ ht₂
  simp only [discEraseVertex, dif_pos hx, eraseVertex, discHollow, dif_pos hY,
    dif_pos (show Y' (hc.1.faceMap (M.face (M.flip d))) = none by rw [hc.faceMap_face_flip, hY]),
    hψ₁, hψ₂, Category.assoc, castIso, eqToIso.hom, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

end New

section Results

variable [RightRigidCategory C] {J : Type w} (P : J → C)

omit [Preadditive C] [RightRigidCategory C] in
/-- The contraction at the first edge, as the word of a tube. -/
theorem contract_bend_eq_tubeListIso (A B : List J) (q p : J) {K : C}
    (g : K ⟶ listObj P A ⊗ P q) (Y : 𝟙_ C ⟶ K ⊗ (listObj P B ⊗ P p))
    (hl : (A ++ [q]) ++ (B ++ [p]) = A ++ q :: (B ++ [p])) :
    (Y ≫ K ◁ (listObj P B ◁ (ρ_ (P p)).inv ≫ (appIso P B [p]).inv)) ≫
        (g ≫ listObj P A ◁ (ρ_ (P q)).inv ≫ (appIso P A [q]).inv) ▷ listObj P (B ++ [p]) ≫
        (appIso P (A ++ [q]) (B ++ [p])).inv =
      (Y ≫ g ▷ (listObj P B ⊗ P p) ≫ (α_ _ _ _).hom) ≫ (tubeListIso P hl).hom := by
  rw [← cancel_mono (castIso P hl).hom]
  simp only [Category.assoc]
  have h := contract_bend_comp_appIso P A B q p g Y
  simp only [Category.assoc] at h
  refine h.trans ?_
  simp [tubeListIso]

omit [Preadditive C] in
/-- The contraction at the second edge, turned, as the word of a tube. -/
theorem snocVertex_bend_eq_tubeListIso (A B : List J) (e e' : J) {K : C}
    (eη : 𝟙_ C ⟶ K ⊗ P e') (g : K ⟶ listObj P A ⊗ (P e ⊗ listObj P B))
    (hl : (A ++ e :: B) ++ [e'] = A ++ e :: (B ++ [e'])) :
    snocVertex P (A ++ e :: B) e' (eη ≫ (g ≫ (appIso P A (e :: B)).inv) ▷ P e') =
      (eη ≫ g ▷ P e' ≫ (α_ _ _ _).hom ≫ listObj P A ◁ (α_ _ _ _).hom) ≫
        (tubeListIso P hl).hom := by
  rw [← cancel_mono (castIso P hl).hom]
  refine (snocVertex_bend P A B e e' eη g).trans ?_
  simp [tubeListIso]

end Results

section Incl

variable (k : Type w) [Field k] [Linear k C] [RigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

/-- The summand of an equal labelling. -/
theorem discLabelIncl_congr {l l' : E → SimpleClass C} (hl : l = l')
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ) =
      discLabelIncl k M o base Y l' (PiTensorProduct.tprod k fun f => ψ f ≫ eqToHom (by rw [hl])) := by
  subst hl
  simp

end Incl

end ShortProofs.TuraevViroExtended
