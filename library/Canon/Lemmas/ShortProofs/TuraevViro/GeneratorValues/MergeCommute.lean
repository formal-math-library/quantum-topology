/-
A merged 2-cell commutes with the bundling at a vertex of valency two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeSquare

/-!
# Merging and bundling

In the square of a merged 2-cell and a vertex of valency two, bundling the strands at the vertex
sends the graph with a given vertex on the merged cell to the graph with that vertex bundled.
The contraction of two vertices along a side off the erased vertex commutes with bundling.

## Main results

* `HasMergedCell.eraseVertexNet_vertices`: **the graphs correspond.**
* `contractLeg_restrict_wordIso`: **the contraction of bundled vertices.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D₁ V₁ E₁ F₁ D' V' E' F' D₁' V₁' E₁' F₁' : Type t}
  [Finite D] [Finite D₁] [Finite D'] [Finite D₁']
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M' : CombinatorialMapB D' V' E' F'} {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'}
  {κ : D₁ → D} {v : D} {ι : D' → D} {κ' : D₁' → D'} {v' : D'} {ι₁ : D₁' → D₁}
  {o : Orientation M} {o₁ : Orientation M₁} {o' : Orientation M'} {o₁' : Orientation M₁'}
  {base : F → D} {base₁ : F₁ → D₁} {base' : F' → D'} {base₁' : F₁' → D₁'}
  {em : E' → E} {em₁ : E₁' → E₁} {g : F'} {g₁ : F₁'} {K : List D} {K' : List D₁}
  (hM : HasMergedCell M M' ι o o' base base' em g K)
  (hM₁ : HasMergedCell M₁ M₁' ι₁ o₁ o₁' base₁ base₁' em₁ g₁ K')
  (h : M.IsVertexErasure M₁ κ v) (h' : M'.IsVertexErasure M₁' κ' v')
  (hι : ∀ x, o₁.1 x = o.1 (κ x)) (hι' : ∀ x, o₁'.1 x = o'.1 (κ' x))
  (hsq : ∀ x, ι (κ' x) = κ (ι₁ x)) (hv : ι v' = v) (hrv : ι (M'.rot v') = M.rot v)

include hM hsq hv hrv in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Finite D₁'] [Finite D₁] in
/-- The sides at the erased vertex are merged alike. -/
theorem isMerged_merge (x : D₁') : isMerged M' κ' v' x = isMerged M κ v (ι₁ x) := by
  rw [Bool.eq_iff_iff, isMerged_eq_true_iff, isMerged_eq_true_iff, ← hsq, ← hrv, ← hv,
    ← hM.flip_apply, ← hM.flip_apply, hM.injective.eq_iff, hM.injective.eq_iff]

include hM hM₁ h h' hsq hv hrv in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Over a merged side the following side corresponds. -/
theorem apply_next_merge (x : D₁') (hx : isMerged M' κ' v' x = true) :
    ι ((M'.rot⁻¹ * M'.flip) (κ' x)) = (M.rot⁻¹ * M.flip) (κ (ι₁ x)) := by
  rw [h'.faceStep_eq_flip x ((isMerged_eq_true_iff x).1 hx), hM.flip_apply, hsq, hM₁.flip_apply,
    ← h.faceStep_eq_flip (ι₁ x) ((isMerged_eq_true_iff (ι₁ x)).1
      ((isMerged_merge hM hsq hv hrv x).symm.trans hx))]

include hM hM₁ h h' hsq hv hrv in
omit [RightRigidCategory C] in
/-- The colours after the vertex is erased do not depend on the order. -/
theorem eraseVertexColour_merge (X : E → C) (e : E₁') :
    eraseVertexColour M' κ' v' o₁' (fun e => X (em e)) e =
      eraseVertexColour M κ v o₁ X (em₁ e) := by
  obtain ⟨x, rfl⟩ := M₁'.edge_surjective e
  rw [hM₁.edge_eq]
  refine eraseVertexColour_edge_congr h' h (isMerged_merge hM hsq hv hrv x)
    (hM₁.orientation_eq x) (by rw [hM.edge_eq, hsq]) fun hx => ?_
  rw [hM.edge_eq, apply_next_merge hM hM₁ h h' hsq hv hrv x hx]

include hM hM₁ h h' hι hι' hsq hv hrv in
/-- Bundling along corresponding lists of sides. -/
theorem blockMap_merge (X : E → C) (l : List D₁')
    (a : listObj (leg M' o' fun e => X (em e))
        (l.flatMap fun y => sides M' (isMerged M' κ' v' y) (κ' y)) =
      listObj (leg M o X) ((l.map ι₁).flatMap fun y => sides M (isMerged M κ v y) (κ y)))
    (b : listObj (leg M₁' o₁' (eraseVertexColour M' κ' v' o₁' fun e => X (em e))) l =
      listObj (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) (l.map ι₁)) :
    Autonomous.blockMap _ (fun y => (legIso h' hι' (fun e => X (em e)) y).hom) l ≫ eqToHom b =
      eqToHom a ≫ Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) (l.map ι₁) :=
  blockMap_eqToHom_map ι ι₁ (hM.leg_eq X)
    (fun y => by
      simp only [leg, hM₁.orientation_eq y, eraseVertexColour_merge hM hM₁ h h' hsq hv hrv,
        hM₁.edge_eq])
    (fun y => by
      rw [← isMerged_merge hM hsq hv hrv]
      cases hx : isMerged M' κ' v' y
      · exact congrArg (fun z => [z]) (hsq y)
      · exact congrArg₂ (fun z z' => [z, z']) (hsq y)
          (apply_next_merge hM hM₁ h h' hsq hv hrv y hx))
    _ _
    (fun y => legIso_congr h' h hι' hι (isMerged_merge hM hsq hv hrv y) (hM₁.orientation_eq y)
      (by rw [hM.edge_eq, hsq])
      (fun hx => by rw [hM.edge_eq, apply_next_merge hM hM₁ h h' hsq hv hrv y hx]) _ _)
    l a b

variable [Preadditive C] (k : Type w) [Field k] [Linear k C]
  {Z : F → Option (Center C)} {Z₁ : F₁ → Option (Center C)} {Z' : F' → Option (Center C)}
  {Z₁' : F₁' → Option (Center C)}

include hM hM₁ h h' hι hι' hsq hv hrv in
/-- **Bundling a graph with a vertex on the merged cell.** -/
theorem HasMergedCell.eraseVertexNet_vertices
    (hbase : ∀ f, base (M.face (κ (base₁ f))) = κ (base₁ f))
    (hbase' : ∀ f, base' (M'.face (κ' (base₁' f))) = κ' (base₁' f))
    (hnew : ∀ f, M'.face (κ' (base₁' f)) = g ↔ f = g₁)
    (hY₀ : ∀ f, Z (M.face (κ (base₁ f))) = Z₁ f) (hg : Z' g = none) (hg₁ : Z₁' g₁ = none)
    (hY : ∀ f, f ≠ g → Z (M.face (ι (base' f))) = Z' f)
    (hY₁ : ∀ f, f ≠ g₁ → Z₁ (M₁.face (ι₁ (base₁' f))) = Z₁' f)
    (hY' : ∀ f, Z' (M'.face (κ' (base₁' f))) = Z₁' f) (X : E → C)
    (ψ : ∀ f, discSource (Z f) ⟶ boundaryWord M o base X f)
    (hK : K = K'.flatMap fun y => sides M (isMerged M κ v y) (κ y))
    (χ : 𝟙_ C ⟶ listObj (leg M o X) K) :
    extendedEraseVertexNet k h' hι' hbase' hM₁.face_base hY'
        (extendedMk k M' o' base' Z' (fun e => X (em e)) (hM.vertices hg hY X χ ψ)) =
      extendedMk k M₁' o₁' base₁' Z₁' (fun e => eraseVertexColour M κ v o₁ X (em₁ e))
        (hM₁.vertices hg₁ hY₁ (eraseVertexColour M κ v o₁ X)
          (χ ≫ (castIso (leg M o X) hK).hom ≫
            Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) K')
          fun f => restrictVertices hY₀ ψ f ≫ (wordIso h hι hbase X f).hom) := by
  rw [extendedEraseVertexNet_mk]
  refine extendedMk_eq_extendedMk_of_eqToHom k _
    (funext (eraseVertexColour_merge hM hM₁ h h' hsq hv hrv X)) _ _ fun f e => ?_
  have key : ∀ (W : List D₁) (hW : (walk M₁' (base₁' f)).map ι₁ = W) (U : List D)
      (p : U = W.flatMap fun y => sides M (isMerged M κ v y) (κ y)) (Q : C)
      (c : listObj (leg M o X) U = listObj (leg M' o' fun e => X (em e))
        ((walk M₁' (base₁' f)).flatMap fun y => sides M' (isMerged M' κ' v' y) (κ' y)))
      (r : listObj (leg M₁' o₁' (eraseVertexColour M' κ' v' o₁' fun e => X (em e)))
        (walk M₁' (base₁' f)) = Q)
      (r' : listObj (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) W = Q),
      eqToHom c ≫ Autonomous.blockMap _
          (fun y => (legIso h' hι' (fun e => X (em e)) y).hom) (walk M₁' (base₁' f)) ≫ eqToHom r =
        (castIso (leg M o X) p).hom ≫
          Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) W ≫ eqToHom r' := by
    rintro _ rfl U p Q c r r'
    rw [show eqToHom r = eqToHom (r.trans r'.symm) ≫ eqToHom r' from (eqToHom_trans _ _).symm,
      reassoc_of% blockMap_merge hM hM₁ h h' hι hι' hsq hv hrv X (walk M₁' (base₁' f))
        (c.symm.trans (congrArg (listObj _) p)) _]
    simp [castIso]
  by_cases hf : f = g₁
  · have hf' : M'.face (κ' (base₁' f)) = g := (hnew f).2 hf
    simp only [restrictVertices, HasMergedCell.vertices, dif_pos hf, dif_pos hf', wordIso,
      Iso.trans_hom, blockIso_hom, castIso, eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
    simp only [castIso, eqToIso.hom] at key
    refine congrArg (eqToHom _ ≫ ·) (congrArg (χ ≫ ·) ?_)
    exact key K' (hf ▸ hM₁.walk_new) K hK _ _ _ _
  · have hf' : M'.face (κ' (base₁' f)) ≠ g := fun e => hf ((hnew f).1 e)
    simp only [restrictVertices, HasMergedCell.vertices, dif_neg hf, dif_neg hf', wordIso,
      Iso.trans_hom, blockIso_hom, castIso, eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
    simp only [castIso, eqToIso.hom] at key
    have hb : base₁ (M₁.face (ι₁ (base₁' f))) = ι₁ (base₁' f) := hM₁.base_old f hf
    have hface : M.face (ι (base' (M'.face (κ' (base₁' f))))) =
        M.face (κ (base₁ (M₁.face (ι₁ (base₁' f))))) := by
      rw [hM.face_old _ hf', hsq, hb]
    have key₂ : ∀ (a a' : F) (he : a' = a) (S Q : C) (s : S = discSource (Z a))
        (s' : S = discSource (Z a')) (m : boundaryWord M o base X a ⟶ Q)
        (m' : boundaryWord M o base X a' ⟶ Q),
        (∀ p : boundaryWord M o base X a' = boundaryWord M o base X a, m' = eqToHom p ≫ m) →
        eqToHom s' ≫ ψ a' ≫ m' = eqToHom s ≫ ψ a ≫ m := by
      rintro a _ rfl S Q s s' m m' hmm
      rw [hmm rfl, eqToHom_refl, Category.id_comp]
    refine key₂ _ _ hface _ _ _ _ _ _ fun p => ?_
    rw [eqToHom_trans_assoc]
    exact key _ (hM₁.walk_old f hf) _ ((congrArg (fun a => walk M (base a)) hface).trans
      ((congrArg (walk M) (hbase _)).trans (walk_eq_flatMap_sides h _))) _ _ _ _

omit [Linear k C] in
include h hι in
/-- **The contraction of two bundled vertices along a side off the erased vertex** is the
contraction bundled. -/
theorem contractLeg_restrict_wordIso [MonoidalPreadditive C] [PivotalCategoryB C]
    (hbase : ∀ f, base (M.face (κ (base₁ f))) = κ (base₁ f))
    (hY₀ : ∀ f, Z (M.face (κ (base₁ f))) = Z₁ f) {d : D} {d₁ : D₁} (hd : κ d₁ = d)
    (hm : isMerged M κ v d₁ = false) (hb₁ : base₁ (M₁.face d₁) = d₁)
    (hb₂ : base₁ (M₁.face (M₁.flip d₁)) = M₁.flip d₁) (hZ₁ : Z₁ (M₁.face d₁) = none)
    (hZ₂ : Z₁ (M₁.face (M₁.flip d₁)) = none) {K₁ K₂ : List D} {K₁' K₂' : List D₁}
    (hw₁ : walk M d = d :: K₁) (hw₂ : walk M (M.flip d) = M.flip d :: K₂)
    (hw₁' : walk M₁ d₁ = d₁ :: K₁') (hw₂' : walk M₁ (M₁.flip d₁) = M₁.flip d₁ :: K₂')
    (X : E → C) (ψ : ∀ f, discSource (Z f) ⟶ boundaryWord M o base X f)
    (p₁ : boundaryWord M o base X (M.face d) = listObj (leg M o X) (d :: K₁))
    (p₂ : boundaryWord M o base X (M.face (M.flip d)) = listObj (leg M o X) (M.flip d :: K₂))
    (q₁ : boundaryWord M₁ o₁ base₁ (eraseVertexColour M κ v o₁ X) (M₁.face d₁) =
      listObj (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) (d₁ :: K₁'))
    (q₂ : boundaryWord M₁ o₁ base₁ (eraseVertexColour M κ v o₁ X) (M₁.face (M₁.flip d₁)) =
      listObj (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) (M₁.flip d₁ :: K₂'))
    (hK : K₁ ++ K₂ = (K₁' ++ K₂').flatMap fun y => sides M (isMerged M κ v y) (κ y)) :
    (hollowVertex Z₁ (fun f => restrictVertices hY₀ ψ f ≫ (wordIso h hι hbase X f).hom)
          (M₁.face (M₁.flip d₁)) ≫ eqToHom q₂) ≫
        contractLeg (legPairing o₁ (eraseVertexColour M κ v o₁ X) d₁)
            (hollowVertex Z₁ (fun f => restrictVertices hY₀ ψ f ≫ (wordIso h hι hbase X f).hom)
              (M₁.face d₁) ≫ eqToHom q₁) ▷
            listObj (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) K₂' ≫
          (appIso (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) K₁' K₂').inv =
      ((hollowVertex Z ψ (M.face (M.flip d)) ≫ eqToHom p₂) ≫
          contractLeg (legPairing o X d) (hollowVertex Z ψ (M.face d) ≫ eqToHom p₁) ▷
              listObj (leg M o X) K₂ ≫ (appIso (leg M o X) K₁ K₂).inv) ≫
        (castIso (leg M o X) hK).hom ≫
          Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) (K₁' ++ K₂') := by
  subst hd
  obtain rfl : K₁' = (walk M₁ d₁).tail := by rw [hw₁']; rfl
  obtain rfl : K₂' = (walk M₁ (M₁.flip d₁)).tail := by rw [hw₂']; rfl
  have hfl := apply_flip_of_isMerged_eq_false h rfl hm
  have hm₂ : isMerged M κ v (M₁.flip d₁) = false := (isMerged_flip h d₁).trans hm
  have hwalk : ∀ x, base₁ (M₁.face x) = x → walk M (base (M.face (κ x))) = walk M (κ x) :=
    fun x hx => congrArg (walk M) (by
      have := hbase (M₁.face x)
      rwa [hx] at this)
  obtain ⟨et, ht⟩ := hollowVertex_restrict_wordIso h hι hbase hY₀ X ψ d₁ hm hb₁ hZ₁
    ((hwalk _ hb₁).trans (hw₁.trans (by rw [hw₁]; rfl)))
    (by rw [hb₁]; exact hw₁')
  obtain ⟨eu, hu⟩ := hollowVertex_restrict_wordIso h hι hbase hY₀ X ψ (M₁.flip d₁) hm₂ hb₂ hZ₂
    ((hwalk _ hb₂).trans (by rw [hfl, hw₂]; rfl))
    (by rw [hb₂]; exact hw₂')
  simp only [castIso, eqToIso.hom] at ht hu ⊢
  rw [ht, hu, ← Category.assoc, comp_contractLeg_whiskerRight_natural]
  have key : ∀ (q : D) (hq : q = κ (M₁.flip d₁)) (T₁ T₂ : List D)
      (pT : (walk M (κ d₁)).tail = T₁) (pS : (walk M q).tail = T₂)
      (fT : (walk M (κ d₁)).tail = (walk M₁ d₁).tail.flatMap
        fun y => sides M (isMerged M κ v y) (κ y))
      (fS : (walk M (κ (M₁.flip d₁))).tail = (walk M₁ (M₁.flip d₁)).tail.flatMap
        fun y => sides M (isMerged M κ v y) (κ y))
      (c₁ : boundaryWord M o base X (M.face (κ d₁)) = listObj (leg M o X) (κ d₁ :: T₁))
      (c₂ : boundaryWord M o base X (M.face q) = listObj (leg M o X) (q :: T₂))
      (d₁' : boundaryWord M o base X (M.face (κ d₁)) =
        listObj (leg M o X) (κ d₁ :: (walk M (κ d₁)).tail))
      (d₂' : boundaryWord M o base X (M.face (κ (M₁.flip d₁))) =
        listObj (leg M o X) (κ (M₁.flip d₁) :: (walk M (κ (M₁.flip d₁))).tail))
      (a : leg M o X (κ (M₁.flip d₁)) ⊗ leg M o X (κ d₁) = leg M o X q ⊗ leg M o X (κ d₁))
      (ev : leg M o X q ⊗ leg M o X (κ d₁) ⟶ 𝟙_ C)
      (hK : T₁ ++ T₂ = ((walk M₁ d₁).tail ++ (walk M₁ (M₁.flip d₁)).tail).flatMap
        fun y => sides M (isMerged M κ v y) (κ y)),
      (((hollowVertex Z ψ (M.face (κ (M₁.flip d₁))) ≫ eqToHom d₂') ≫
          contractLeg (eqToHom a ≫ ev) (hollowVertex Z ψ (M.face (κ d₁)) ≫ eqToHom d₁') ▷
            listObj (leg M o X) (walk M (κ (M₁.flip d₁))).tail) ≫
        ((eqToHom (congrArg (listObj (leg M o X)) fT) ≫
              Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) (walk M₁ d₁).tail) ⊗ₘ
          (eqToHom (congrArg (listObj (leg M o X)) fS) ≫
              Autonomous.blockMap _ (fun y => (legIso h hι X y).hom)
                (walk M₁ (M₁.flip d₁)).tail))) ≫
          (appIso (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) (walk M₁ d₁).tail
            (walk M₁ (M₁.flip d₁)).tail).inv =
      ((hollowVertex Z ψ (M.face q) ≫ eqToHom c₂) ≫
          contractLeg ev (hollowVertex Z ψ (M.face (κ d₁)) ≫ eqToHom c₁) ▷
              listObj (leg M o X) T₂ ≫ (appIso (leg M o X) T₁ T₂).inv) ≫
        eqToHom (congrArg (listObj (leg M o X)) hK) ≫ Autonomous.blockMap _
          (fun y => (legIso h hι X y).hom)
            ((walk M₁ d₁).tail ++ (walk M₁ (M₁.flip d₁)).tail) := by
    rintro q rfl T₁ T₂ rfl rfl fT fS c₁ c₂ d₁' d₂' a ev hK
    rw [eqToHom_refl, Category.id_comp]
    have hcast : ∀ (U U' : List D) (hU : U = _) (hU' : U' = _)
        (q : U ++ U' = ((walk M₁ d₁).tail ++ (walk M₁ (M₁.flip d₁)).tail).flatMap
          fun y => sides M (isMerged M κ v y) (κ y)),
        (eqToHom (congrArg (listObj (leg M o X)) hU) ≫
            Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) (walk M₁ d₁).tail) ⊗ₘ
          (eqToHom (congrArg (listObj (leg M o X)) hU') ≫
            Autonomous.blockMap _ (fun y => (legIso h hι X y).hom)
              (walk M₁ (M₁.flip d₁)).tail) =
        (appIso (leg M o X) U U').inv ≫ eqToHom (congrArg (listObj (leg M o X)) q) ≫
          Autonomous.blockMap _ (fun y => (legIso h hι X y).hom)
              ((walk M₁ d₁).tail ++ (walk M₁ (M₁.flip d₁)).tail) ≫
            (appIso (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) (walk M₁ d₁).tail
              (walk M₁ (M₁.flip d₁)).tail).hom := by
      rintro _ _ rfl rfl q
      rw [← blockMap_append]
      simp [castIso]
    rw [hcast _ _ fT fS hK]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hev : ∀ a : leg M o X (κ (M₁.flip d₁)) ⊗ leg M o X (κ d₁) =
      leg M o X (M.flip (κ d₁)) ⊗ leg M o X (κ d₁),
      (eqToHom eu ⊗ₘ eqToHom et) ≫ legPairing o₁ (eraseVertexColour M κ v o₁ X) d₁ =
        eqToHom a ≫ legPairing o X (κ d₁) := by
    intro a
    have hk : ∀ (b b' : Bool) (hb : b = b') (A A' : C) (hA : A = A') (P : C)
        (p : P = signed (!b) A ⊗ signed b A) (p' : P = signed (!b') A' ⊗ signed b' A'),
        eqToHom p ≫ signedPairing b A = eqToHom p' ≫ signedPairing b' A' := by
      rintro b _ rfl A _ rfl P p p'
      rfl
    have hA : eraseVertexColour M κ v o₁ X (M₁.edge d₁) = X (M.edge (κ d₁)) :=
      eraseVertexColour_edge_of_isMerged_eq_false h X hm
    rw [← eqToHom_tensorObj eu et]
    simp only [legPairing, eqToHom_trans_assoc]
    exact hk _ _ (hι d₁) _ _ hA _ _ _
  rw [hev (by rw [hfl])]
  exact key _ hfl.symm K₁ K₂ (by rw [hw₁]; rfl) (by rw [hw₂]; rfl)
    (tail_walk_eq_flatMap h d₁ hm) (tail_walk_eq_flatMap h _ hm₂) p₁ p₂ _ _ _ _ hK

end ShortProofs.TuraevViroExtended

end
