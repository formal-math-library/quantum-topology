/-
Merging two 2-cells and reading the coloured graphs for another orientation.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainMerge
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.NetRelabel
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.ExtendedReorient

/-!
# Merges and orientations

The contraction of two vertices along a side is natural in the legs, and so are the vertices that
a merged 2-cell takes over.  Hence a merge read for other orientations of the edges is the merge
of the graphs for those orientations.

## Main results

* `contractLeg_comp_listMap`: the contraction is natural in the legs.
* `HasMergedCell.vertices_comp_listMap`: the vertices are natural in the legs.
* `IsMergeAlong.reorient`: **the merge for other orientations.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o p : Orientation M} {o' p' : Orientation M'} {base : F → D} {base' : F' → D'}
  {em : E' → E} {g : F'}

omit [RightRigidCategory C] [Finite D] in
/-- Contracting along a side is natural in the legs of the two vertices. -/
theorem contractLeg_comp_listMap {A B : D → C} (u : ∀ y, A y ⟶ B y) {x y : D} (K₁ K₂ : List D)
    {ev : A y ⊗ A x ⟶ 𝟙_ C} {ev' : B y ⊗ B x ⟶ 𝟙_ C} (hu : (u y ⊗ₘ u x) ≫ ev' = ev)
    (φ₁ : 𝟙_ C ⟶ listObj A (x :: K₁)) (φ₂ : 𝟙_ C ⟶ listObj A (y :: K₂)) :
    (φ₂ ≫ listMap u (y :: K₂)) ≫ contractLeg ev' (φ₁ ≫ listMap u (x :: K₁)) ▷ listObj B K₂ ≫
        (appIso B K₁ K₂).inv =
      (φ₂ ≫ contractLeg ev φ₁ ▷ listObj A K₂ ≫ (appIso A K₁ K₂).inv) ≫ listMap u (K₁ ++ K₂) := by
  have happ : (appIso A K₁ K₂).inv ≫ listMap u (K₁ ++ K₂) =
      (listMap u K₁ ⊗ₘ listMap u K₂) ≫ (appIso B K₁ K₂).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% listMap_append u K₁ K₂, Iso.hom_inv_id, Category.comp_id]
  rw [listMap_cons, listMap_cons, ← Category.assoc, comp_contractLeg_whiskerRight_natural, hu]
  simp only [Category.assoc, happ]

variable {K : List D} {Z : F → Option (Center C)} {Z' : F' → Option (Center C)}

/-- The vertices below are natural in the legs. -/
theorem HasMergedCell.vertices_comp_listMap
    (hM : HasMergedCell M M' ι o o' base base' em g K)
    (hMp : HasMergedCell M M' ι p p' base base' em g K) (hg : Z' g = none)
    (hY : ∀ f, f ≠ g → Z (M.face (ι (base' f))) = Z' f) {X X' : E → C}
    (u : ∀ y, leg M o X y ⟶ leg M p X' y)
    (u' : ∀ x, leg M' o' (fun e => X (em e)) x ⟶ leg M' p' (fun e => X' (em e)) x)
    (hu : ∀ x, u' x ≫ eqToHom (hMp.leg_eq X' x) = eqToHom (hM.leg_eq X x) ≫ u (ι x))
    (χ : 𝟙_ C ⟶ listObj (leg M o X) K)
    (ψ : ∀ f, discSource (Z f) ⟶ boundaryWord M o base X f) (f : F') :
    hMp.vertices hg hY X' (χ ≫ listMap u K) (fun f => ψ f ≫ listMap u (walk M (base f))) f =
      hM.vertices hg hY X χ ψ f ≫ listMap u' (walk M' (base' f)) := by
  have key : ∀ {W : List D} (hW : (walk M' (base' f)).map ι = W)
      (a : listObj (leg M' o' fun e => X (em e)) (walk M' (base' f)) = listObj (leg M o X) W)
      (b : listObj (leg M' p' fun e => X' (em e)) (walk M' (base' f)) = listObj (leg M p X') W),
      eqToHom a.symm ≫ listMap u' (walk M' (base' f)) = listMap u W ≫ eqToHom b.symm := by
    intro W hW a b
    rw [← cancel_mono (eqToHom b), Category.assoc, Category.assoc,
      listMap_eqToHom_map ι u' u (fun x => ⟨_, _, hu x⟩) hW a b]
    simp
  by_cases hf : f = g
  · subst hf
    simp only [HasMergedCell.vertices, dite_true, Category.assoc]
    rw [key hM.walk_new (hM.boundaryWord_new X) (hMp.boundaryWord_new X')]
  · rw [hMp.vertices_of_ne hg hY X' _ _ hf, hM.vertices_of_ne hg hY X χ ψ hf]
    simp only [Category.assoc]
    rw [key (hM.walk_old f hf) (hM.boundaryWord_old X hf) (hMp.boundaryWord_old X' hf)]

omit [Finite D] [Finite D'] [RightRigidCategory C] in
/-- Hollow vertices after morphisms on the legs, read from a given word. -/
theorem hollowVertex_listMap [Preadditive C] {A B : D → C} (u : ∀ y, A y ⟶ B y) {W : F → List D}
    (ψ : ∀ f, discSource (Z f) ⟶ listObj A (W f)) {f : F} {L : List D} (h : W f = L)
    (a : listObj A (W f) = listObj A L) (b : listObj B (W f) = listObj B L) :
    hollowVertex Z (fun f => ψ f ≫ listMap u (W f)) f ≫ eqToHom b =
      (hollowVertex Z ψ f ≫ eqToHom a) ≫ listMap u L := by
  subst h
  rw [hollowVertex_comp]
  simp

variable [Preadditive C] [PivotalCategoryB C] (k : Type w) [Field k]
  [Linear k C] {L : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- **A merge read for other orientations is a merge.** -/
theorem IsMergeAlong.reorient (hL : IsMergeAlong k M o base Z M' o' base' Z' ι d L)
    (p : Orientation M) (p' : Orientation M') (hp' : ∀ x, p'.1 x = p.1 (ι x)) :
    IsMergeAlong k M p base Z M' p' base' Z' ι d
      ((extendedReorient k M' o' p' base' Z').toLinearMap ∘ₗ L ∘ₗ
        (extendedReorient k M o p base Z).symm.toLinearMap) := by
  obtain ⟨hr, hb₁, hb₂, hn₁, hn₂, em, g, K₁, K₂, hM, hg, hY, hw₁, hw₂, hf⟩ := hL
  have hMp : HasMergedCell M M' ι p p' base base' em g (K₁ ++ K₂) :=
    ⟨hM.injective, hM.flip_apply, hp', hM.edge_eq, hM.face_base, hM.walk_new, hM.base_old,
      hM.walk_old, hM.face_old⟩
  refine ⟨hr, hb₁, hb₂, hn₁, hn₂, em, g, K₁, K₂, hMp, hg, hY, hw₁, hw₂, fun X ψ p₁ p₂ => ?_⟩
  refine (extendedReorient k M' o' p' base' Z').symm.injective ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe]
  show L (extendedReorient k M p o base Z (extendedMk k M p base Z X ψ)) =
    extendedReorient k M' p' o' base' Z' _
  rw [extendedReorient_mk, extendedReorient_mk,
    hf _ _ (by rw [boundaryWord, hb₁, hw₁]) (by rw [boundaryWord, hb₂, hw₂])]
  have hag : ∀ e, agree M' p' o' e = agree M p o (em e) := fun e => by
    obtain ⟨x, rfl⟩ := M'.edge_surjective e
    rw [hM.edge_eq, ← beq_eq_agree, ← beq_eq_agree, hp', hM.orientation_eq]
  have hX : (fun e => reverseColour M p o X (em e)) =
      reverseColour M' p' o' fun e => X (em e) := funext fun e => by
    simp only [reverseColour, hag]
  refine extendedMk_eq_extendedMk_of_eqToHom k _ hX _ _ fun f e => ?_
  have hlegX : ∀ x, leg M' o' (fun e => reverseColour M p o X (em e)) x =
      leg M' o' (reverseColour M' p' o' fun e => X (em e)) x := fun x =>
    congrArg (fun X => leg M' o' X x) hX
  have hu : ∀ x, ((reverseLegIso M' p' o' (fun e => X (em e)) x).hom ≫
      eqToHom (hlegX x).symm) ≫ eqToHom (hM.leg_eq (reverseColour M p o X) x) =
      eqToHom (hMp.leg_eq X x) ≫ (reverseLegIso M p o X (ι x)).hom := fun x => by
    have key : ∀ (b b' c c' : Bool) (A A' : C) (t t' : Bool) (_ : b = c) (_ : b' = c')
        (_ : A = A') (_ : t = t') (h₁ : (b == b') = t) (h₂ : (c == c') = t')
        (a : signed b A = signed c A')
        (q : signed b' (cond t A (Aᘁ : C)) = signed c' (cond t' A' (A'ᘁ : C))),
        (reverseLeg b b' t h₁ A).hom ≫ eqToHom q =
          eqToHom a ≫ (reverseLeg c c' t' h₂ A').hom := by
      rintro b b' c c' A A' t t' rfl rfl rfl rfl h₁ h₂ a q
      simp
    rw [Category.assoc, eqToHom_trans]
    exact key _ _ _ _ _ _ _ _ (hp' x) (hM.orientation_eq x) (congrArg X (hM.edge_eq x))
      ((hag _).trans (congrArg _ (hM.edge_eq x))) _ _ _ _
  rw [hollowVertex_listMap (fun y => (reverseLegIso M p o X y).hom) ψ
      ((congrArg (walk M) hb₂).trans hw₂) p₂ _,
    hollowVertex_listMap (fun y => (reverseLegIso M p o X y).hom) ψ
      ((congrArg (walk M) hb₁).trans hw₁) p₁ _,
    contractLeg_comp_listMap (fun y => (reverseLegIso M p o X y).hom) K₁ K₂
      (reverseLegIso_tensor_comp_legPairing M p o X d),
    hMp.vertices_comp_listMap hM hg hY (fun y => (reverseLegIso M p o X y).hom) _ hu _ ψ f,
    Category.assoc, listMap_comp]
  obtain ⟨q, hq⟩ := exists_listMap_eq_eqToHom (fun x => eqToHom (hlegX x).symm)
    (walk M' (base' f)) fun x _ => ⟨_, rfl⟩
  rw [hq]
  simp only [Category.assoc, eqToHom_trans]
  erw [eqToHom_refl, Category.comp_id]

end ShortProofs.TuraevViroExtended

end
