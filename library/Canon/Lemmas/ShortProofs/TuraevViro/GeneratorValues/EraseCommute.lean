/-
The erasure of an edge commutes with the erasure of a vertex off that edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseWords
import Canon.Lemmas.StringNet.ExtendedEdgeNet

/-!
# Erasing an edge and a vertex in either order

When a square of erasures, of an edge and of a vertex of valency two off that edge, commutes on
darts, the contraction along the edge commutes with the bundling of the strands at the vertex.

## Main results

* `extendedEraseEdgeNet_extendedEraseVertexNet`: the square commutes on string nets.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D₁ V₁ E₁ F₁ D' V' E' F' D₁' V₁' E₁' F₁' : Type t}
  [Finite D] [Finite D₁] [Finite D'] [Finite D₁']
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M' : CombinatorialMapB D' V' E' F'} {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'}
  {κ : D₁ → D} {v : D} {ι : D' → D} {d : D} {κ' : D₁' → D'} {v' : D'} {ι₁ : D₁' → D₁} {d₁ : D₁}
  {o : Orientation M} {o₁ : Orientation M₁} {o' : Orientation M'} {o₁' : Orientation M₁'}
  {base : F → D} {base₁ : F₁ → D₁} {base' : F' → D'} {base₁' : F₁' → D₁'}
  (h : M.IsVertexErasure M₁ κ v) (h' : M'.IsVertexErasure M₁' κ' v')
  (hc : EraseCompatible M M' ι d o o' base base')
  (hc₁ : EraseCompatible M₁ M₁' ι₁ d₁ o₁ o₁' base₁ base₁')
  (hι : ∀ x, o₁.1 x = o.1 (κ x)) (hι' : ∀ x, o₁'.1 x = o'.1 (κ' x))
  (hsq : ∀ x, ι (κ' x) = κ (ι₁ x)) (hd : κ d₁ = d) (hv : ι v' = v)
  (hm : isMerged M κ v d₁ = false)

include h hd hm in
omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- The other end of the erased edge lies over the other end. -/
theorem apply_flip_of_isMerged_eq_false : κ (M₁.flip d₁) = M.flip d := by
  rw [← hd]
  refine h.flip_apply d₁ (fun e => ?_) fun e => ?_
  · rw [(isMerged_eq_true_iff d₁).2 (Or.inl e)] at hm
    cases hm
  · rw [(isMerged_eq_true_iff d₁).2 (Or.inr e)] at hm
    cases hm

include h hc hd hv hm hsq in
omit [RightRigidCategory C] [Finite D₁'] in
/-- The sides at the erased vertex are merged alike in the two maps. -/
theorem isMerged_erase (x : D₁') : isMerged M' κ' v' x = isMerged M κ v (ι₁ x) := by
  have hrot : ι (M'.rot v') = M.rot v := by
    obtain ⟨n, hn, hlt⟩ := hc.1.rot_apply v'
    rcases n with _ | m
    · rw [hn, hv]
      rfl
    · exfalso
      have hnot : M.rot v ∉ Set.range κ := by simp [h.range_eq]
      have := hlt 0 (Nat.succ_pos _)
      rw [hv] at this
      rcases this with e | e
      · exact hnot ⟨d₁, hd.trans e.symm⟩
      · exact hnot ⟨M₁.flip d₁, (apply_flip_of_isMerged_eq_false h hd hm).trans e.symm⟩
  rw [Bool.eq_iff_iff, isMerged_eq_true_iff, isMerged_eq_true_iff, ← hsq, ← hrot, ← hv,
    ← hc.1.flip_apply, ← hc.1.flip_apply, hc.1.injective.eq_iff, hc.1.injective.eq_iff]

include h h' hc hc₁ hd hv hm hsq in
omit [RightRigidCategory C] in
/-- Over a merged side the following side corresponds. -/
theorem apply_next_of_isMerged (x : D₁') (hx : isMerged M' κ' v' x = true) :
    ι ((M'.rot⁻¹ * M'.flip) (κ' x)) = (M.rot⁻¹ * M.flip) (κ (ι₁ x)) := by
  rw [h'.faceStep_eq_flip x ((isMerged_eq_true_iff x).1 hx), hc.1.flip_apply, hsq,
    hc₁.1.flip_apply, ← h.faceStep_eq_flip (ι₁ x) ((isMerged_eq_true_iff (ι₁ x)).1
      ((isMerged_erase h hc hsq hd hv hm x).symm.trans hx))]

include h h' hc hc₁ hd hv hm hsq in
omit [RightRigidCategory C] in
/-- The sides under corresponding sides correspond. -/
theorem map_sides_erase (x : D₁') :
    (sides M' (isMerged M' κ' v' x) (κ' x)).map ι =
      sides M (isMerged M κ v (ι₁ x)) (κ (ι₁ x)) := by
  rw [← isMerged_erase h hc hsq hd hv hm]
  cases hx : isMerged M' κ' v' x
  · exact congrArg (fun y => [y]) (hsq x)
  · exact congrArg₂ (fun y z => [y, z]) (hsq x)
      (apply_next_of_isMerged h h' hc hc₁ hsq hd hv hm x hx)

include h h' hc hc₁ hd hv hm hsq in
omit [RightRigidCategory C] [Preadditive C] in
/-- The colours after both erasures do not depend on their order. -/
theorem eraseVertexColour_erase (X : E → C) (e : E₁') :
    eraseVertexColour M' κ' v' o₁' (fun g => X (hc.1.edgeMap g)) e =
      eraseVertexColour M κ v o₁ X (hc₁.1.edgeMap e) := by
  obtain ⟨x, rfl⟩ := M₁'.edge_surjective e
  rw [hc₁.1.edgeMap_edge]
  refine eraseVertexColour_edge_congr h' h (isMerged_erase h hc hsq hd hv hm x) (hc₁.2.1 x)
    (by rw [hc.1.edgeMap_edge, hsq]) fun hx => ?_
  rw [hc.1.edgeMap_edge, apply_next_of_isMerged h h' hc hc₁ hsq hd hv hm x hx]

include h h' hc hc₁ hι hι' hsq hd hv hm in
omit [Preadditive C] [PivotalCategoryB C] in
/-- Bundling along corresponding lists of sides. -/
theorem blockMap_erase (X : E → C) (l : List D₁')
    (a : listObj (leg M' o' fun g => X (hc.1.edgeMap g))
        (l.flatMap fun y => sides M' (isMerged M' κ' v' y) (κ' y)) =
      listObj (leg M o X) ((l.map ι₁).flatMap fun y => sides M (isMerged M κ v y) (κ y)))
    (b : listObj (leg M₁' o₁' (eraseVertexColour M' κ' v' o₁' fun g => X (hc.1.edgeMap g))) l =
      listObj (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) (l.map ι₁)) :
    Autonomous.blockMap _ (fun y => (legIso h' hι' (fun g => X (hc.1.edgeMap g)) y).hom) l ≫
        eqToHom b =
      eqToHom a ≫ Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) (l.map ι₁) :=
  blockMap_eqToHom_map ι ι₁ (fun y => hc.obj_eq (fun b e => signed b (X e)) y)
    (fun y => by
      simp only [leg, hc₁.2.1 y, eraseVertexColour_erase h h' hc hc₁ hsq hd hv hm,
        hc₁.1.edgeMap_edge])
    (map_sides_erase h h' hc hc₁ hsq hd hv hm) _ _
    (fun y => legIso_congr h' h hι' hι (isMerged_erase h hc hsq hd hv hm y) (hc₁.2.1 y)
      (by rw [hc.1.edgeMap_edge, hsq])
      (fun hx => by rw [hc.1.edgeMap_edge, apply_next_of_isMerged h h' hc hc₁ hsq hd hv hm y hx])
      _ _)
    l a b

include h in
omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- The sides after the erased edge are those of the erased map. -/
theorem tail_walk_eq_flatMap (x : D₁) (hx : isMerged M κ v x = false) :
    (walk M (κ x)).tail = (walk M₁ x).tail.flatMap fun y => sides M (isMerged M κ v y) (κ y) := by
  rw [walk_eq_flatMap_sides h, walk, CombinatorialMapB.iterate_eq_cons_tail _ _
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M₁.rot⁻¹ * M₁.flip).injective.mem_periodicPts x)), List.flatMap_cons, hx]
  rfl

section Net

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {Y' : F' → Option (Center C)} {Y₁' : F₁' → Option (Center C)}

omit [PivotalCategoryB C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
include h in
/-- The first cell at the erased edge, after the vertex is erased. -/
theorem hollowVertex_restrict_wordIso {Y : F → Option (Center C)} {Y₁ : F₁ → Option (Center C)}
    (hbase : ∀ f, base (M.face (κ (base₁ f))) = κ (base₁ f))
    (hY : ∀ f, Y (M.face (κ (base₁ f))) = Y₁ f) (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) (x : D₁)
    (hx : isMerged M κ v x = false) (hbx : base₁ (M₁.face x) = x) (hY₁ : Y₁ (M₁.face x) = none)
    (hw : walk M (base (M.face (κ x))) = κ x :: (walk M (κ x)).tail)
    (hw₁ : walk M₁ (base₁ (M₁.face x)) = x :: (walk M₁ x).tail) :
    ∃ e : leg M o X (κ x) = leg M₁ o₁ (eraseVertexColour M κ v o₁ X) x,
      hollowVertex Y₁ (fun f => restrictVertices hY ψ f ≫ (wordIso h hι hbase X f).hom)
          (M₁.face x) ≫ (castIso (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) hw₁).hom =
        (hollowVertex Y ψ (M.face (κ x)) ≫ (castIso (leg M o X) hw).hom) ≫
          (eqToHom e ⊗ₘ ((castIso (leg M o X) (tail_walk_eq_flatMap h x hx)).hom ≫
            Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) (walk M₁ x).tail)) := by
  obtain ⟨hl, e, he⟩ := blockMap_cons_legIso (o := o) h hι X x hx (walk M₁ x).tail
  refine ⟨e, ?_⟩
  have key : ∀ (W : List D₁) (hW : W = x :: (walk M₁ x).tail) (g : F) (hg : g = M.face (κ x))
      (hYg : Y g = none) (p : walk M (base g) =
        W.flatMap fun y => sides M (isMerged M κ v y) (κ y)),
      (eqToHom (discSource_eq_unit hYg).symm ≫ ψ g ≫
          (castIso (leg M o X) p).hom ≫
            Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) W) ≫
        (castIso (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) hW).hom =
      (hollowVertex Y ψ (M.face (κ x)) ≫ (castIso (leg M o X) hw).hom) ≫
          (eqToHom e ⊗ₘ ((castIso (leg M o X) (tail_walk_eq_flatMap h x hx)).hom ≫
            Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) (walk M₁ x).tail)) := by
    rintro _ rfl _ rfl hYg p
    rw [castIso_refl, hollowVertex_of_eq ψ hYg, he, ← whiskerLeft_comp_tensorHom,
      ← castIso_cons]
    simp only [Iso.refl_hom, Category.comp_id, Category.assoc, castIso_hom_trans_assoc]
  rw [hollowVertex_of_eq _ hY₁]
  have hf : M.face (κ (base₁ (M₁.face x))) = M.face (κ x) := by rw [hbx]
  have := key _ hw₁ _ hf ((hY _).trans hY₁) ((congrArg (walk M) (hbase _)).trans
    (walk_eq_flatMap_sides h _))
  rw [wordIso, Iso.trans_hom, blockIso_hom, restrictVertices]
  simp only [Category.assoc, eqToHom_trans_assoc] at this ⊢
  exact this

include h h' hc hc₁ hι hι' hsq hd hv hm in
/-- **Contracting along an edge commutes with bundling at a vertex off the edge.** -/
theorem extendedEraseEdgeNet_extendedEraseVertexNet
    (hYd : Y' (hc.1.faceMap (M.face d)) = none)
    (hYd₁ : Y₁' (hc₁.1.faceMap (M₁.face d₁)) = none)
    (hbase : ∀ f, base (M.face (κ (base₁ f))) = κ (base₁ f))
    (hbase₁ : ∀ f, M₁.face (base₁ f) = f)
    (hbase' : ∀ f, base' (M'.face (κ' (base₁' f))) = κ' (base₁' f))
    (hY₁ : ∀ f, Y' (hc.1.faceMap (M.face (κ (base₁ f)))) = Y₁' (hc₁.1.faceMap f))
    (hY' : ∀ f, Y' (M'.face (κ' (base₁' f))) = Y₁' f)
    (z : extendedSpace k C M o base fun f => Y' (hc.1.faceMap f)) :
    extendedEraseVertexNet k h' hι' hbase' hc₁.2.2.2.2.1 hY' (extendedEraseEdgeNet k hc hYd z) =
      extendedEraseEdgeNet k hc₁ hYd₁
        (extendedEraseVertexNet k (Y' := fun f => Y₁' (hc₁.1.faceMap f))
          h hι hbase hbase₁ hY₁ z) := by
  suffices key : extendedEraseVertexNet k h' hι' hbase' hc₁.2.2.2.2.1 hY' ∘ₗ
      extendedEraseEdgeNet k hc hYd =
      extendedEraseEdgeNet k hc₁ hYd₁ ∘ₗ
        extendedEraseVertexNet k (Y' := fun f => Y₁' (hc₁.1.faceMap f))
          h hι hbase hbase₁ hY₁ from
    LinearMap.congr_fun key z
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, extendedEraseEdgeNet_mk, extendedEraseVertexNet_mk]
  refine extendedMk_eq_extendedMk_of_eqToHom k _
    (funext (eraseVertexColour_erase h h' hc hc₁ hsq hd hv hm X)) _ _ fun f e => ?_
  have hstep : κ ((M₁.rot⁻¹ * M₁.flip) d₁) = (M.rot⁻¹ * M.flip) d := by
    rw [h.faceStep_of_ne d₁ (fun hx => by rw [(isMerged_eq_true_iff d₁).2 hx] at hm; cases hm), hd]
  by_cases hx : ι₁ (base₁' f) = (M₁.rot⁻¹ * M₁.flip) d₁
  · have hx' : ι (base' (M'.face (κ' (base₁' f)))) = (M.rot⁻¹ * M.flip) d := by
      rw [hbase', hsq, hx, hstep]
    simp only [restrictVertices, extendedEraseVertex, dif_pos hx, dif_pos hx', eraseVertex]
    subst hd
    have hfl := apply_flip_of_isMerged_eq_false h rfl hm
    have hm₂ : isMerged M κ v (M₁.flip d₁) = false := (isMerged_flip h d₁).trans hm
    have hY₁' : Y₁' (hc₁.1.faceMap (M₁.face (M₁.flip d₁))) = none := by
      rw [hc₁.faceMap_face_flip, hYd₁]
    obtain ⟨et, ht⟩ := hollowVertex_restrict_wordIso h hι (Y := fun f => Y' (hc.1.faceMap f))
      (Y₁ := fun f => Y₁' (hc₁.1.faceMap f)) hbase hY₁ X ψ d₁ hm hc₁.2.2.1 hYd₁ hc.walk_face
      hc₁.walk_face
    obtain ⟨eu, hu⟩ := hollowVertex_restrict_wordIso h hι (Y := fun f => Y' (hc.1.faceMap f))
      (Y₁ := fun f => Y₁' (hc₁.1.faceMap f)) hbase hY₁ X ψ (M₁.flip d₁) hm₂ hc₁.2.2.2.1 hY₁'
      (by rw [hfl]; exact hc.walk_face_flip) hc₁.walk_face_flip
    simp only [restrictVertices] at ht hu
    rw [ht, hu]
    simp only [← Category.assoc _ (contractLeg _ _ ▷ _)]
    rw [comp_contractLeg_whiskerRight_natural]
    have key : ∀ (q : D) (hq : q = κ (M₁.flip d₁))
        (hw : walk M (base (M.face q)) = q :: (walk M q).tail)
        (ev : leg M o X q ⊗ leg M o X (κ d₁) ⟶ 𝟙_ C)
        (a : leg M o X (κ (M₁.flip d₁)) ⊗ leg M o X (κ d₁) = leg M o X q ⊗ leg M o X (κ d₁))
        (T S : List D₁) (L : List D₁') (hL : L.map ι₁ = T ++ S)
        (pT : (walk M (κ d₁)).tail = T.flatMap fun y => sides M (isMerged M κ v y) (κ y))
        (pS : (walk M (κ (M₁.flip d₁))).tail =
          S.flatMap fun y => sides M (isMerged M κ v y) (κ y))
        (Z : C) (c : listObj (leg M o X) ((walk M (κ d₁)).tail ++ (walk M q).tail) =
          listObj (leg M' o' fun g => X (hc.1.edgeMap g))
            (L.flatMap fun y => sides M' (isMerged M' κ' v' y) (κ' y)))
        (r : listObj (leg M₁' o₁'
          (eraseVertexColour M' κ' v' o₁' fun g => X (hc.1.edgeMap g))) L = Z)
        (r' : listObj (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) (T ++ S) = Z),
        (hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ (M.face q) ≫
            (castIso (leg M o X) hw).hom) ≫
          contractLeg ev (hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ (M.face (κ d₁)) ≫
              (castIso (leg M o X) hc.walk_face).hom) ▷
              listObj (leg M o X) (walk M q).tail ≫
            (appIso (leg M o X) (walk M (κ d₁)).tail (walk M q).tail).inv ≫ eqToHom c ≫
              Autonomous.blockMap _
                (fun y => (legIso h' hι' (fun g => X (hc.1.edgeMap g)) y).hom) L ≫ eqToHom r =
        ((hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ (M.face (κ (M₁.flip d₁))) ≫
            (castIso (leg M o X) (hq ▸ hw :
              walk M (base (M.face (κ (M₁.flip d₁)))) =
                κ (M₁.flip d₁) :: (walk M (κ (M₁.flip d₁))).tail)).hom) ≫
          contractLeg (eqToHom a ≫ ev)
            (hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ (M.face (κ d₁)) ≫
              (castIso (leg M o X) hc.walk_face).hom) ▷
              listObj (leg M o X) (walk M (κ (M₁.flip d₁))).tail) ≫
          (((castIso (leg M o X) pT).hom ≫
              Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) T) ⊗ₘ
            ((castIso (leg M o X) pS).hom ≫
              Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) S)) ≫
          (appIso (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) T S).inv ≫ eqToHom r' := by
      rintro q rfl hw ev a T S L hL pT pS Z c r r'
      have hcast : ∀ (U U' : List D) (hU : U = _) (hU' : U' = _)
          (q : U ++ U' = (T ++ S).flatMap fun y => sides M (isMerged M κ v y) (κ y)),
          ((castIso (leg M o X) hU).hom ≫
              Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) T) ⊗ₘ
            ((castIso (leg M o X) hU').hom ≫
              Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) S) =
          (appIso (leg M o X) U U').inv ≫ (castIso (leg M o X) q).hom ≫
            Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) (T ++ S) ≫
              (appIso (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) T S).hom := by
        rintro _ _ rfl rfl q
        rw [← blockMap_append, castIso_hom_trans_assoc]
        simp [castIso_refl]
      have hfm : (walk M (κ d₁)).tail ++ (walk M (κ (M₁.flip d₁))).tail =
          (T ++ S).flatMap fun y => sides M (isMerged M κ v y) (κ y) := by
        rw [List.flatMap_append, pT, pS]
      rw [hcast _ _ pT pS hfm, show eqToHom a = 𝟙 _ from eqToHom_refl _ a, Category.id_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
      have hb : ∀ (W : List D₁) (hW : L.map ι₁ = W)
          (p : (walk M (κ d₁)).tail ++ (walk M (κ (M₁.flip d₁))).tail =
            W.flatMap fun y => sides M (isMerged M κ v y) (κ y))
          (r' : listObj (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) W = Z),
          eqToHom c ≫ Autonomous.blockMap _
              (fun y => (legIso h' hι' (fun g => X (hc.1.edgeMap g)) y).hom) L ≫ eqToHom r =
            (castIso (leg M o X) p).hom ≫
              Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) W ≫ eqToHom r' := by
        rintro _ rfl p r'
        rw [show eqToHom r = eqToHom (r.trans r'.symm) ≫ eqToHom r' from
            (eqToHom_trans _ _).symm,
          reassoc_of% blockMap_erase h h' hc hc₁ hι hι' hsq rfl hv hm X L
            (c.symm.trans (congrArg (listObj _) p)) _]
        simp [castIso]
      exact hb _ hL hfm r'
    have hev : ∀ (a : leg M o X (κ (M₁.flip d₁)) ⊗ leg M o X (κ d₁) =
        leg M o X (M.flip (κ d₁)) ⊗ leg M o X (κ d₁)),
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
    simp only [wordIso, Iso.trans_hom, blockIso_hom, castIso, eqToIso.hom, Category.assoc,
      eqToHom_trans_assoc] at key ⊢
    refine congrArg (eqToHom _ ≫ ·) ?_
    exact key _ hfl.symm hc.walk_face_flip (legPairing o X (κ d₁)) _ _ _ _ (hc₁.map_walk_new f hx)
      (tail_walk_eq_flatMap h d₁ hm) (tail_walk_eq_flatMap h _ hm₂) _ _ _ _
  · have hx' : ι (base' (M'.face (κ' (base₁' f)))) ≠ (M.rot⁻¹ * M.flip) d := by
      rw [hbase', hsq, ← hstep]
      exact fun e => hx (h.injective e)
    simp only [restrictVertices, extendedEraseVertex, dif_neg hx, dif_neg hx']
    have hb : base₁ (M₁.face (ι₁ (base₁' f))) = ι₁ (base₁' f) := hc₁.base_old f hx
    have key : ∀ (W : List D₁) (hW : (walk M₁' (base₁' f)).map ι₁ = W) (g g' : F) (hg : g' = g)
        (p : walk M (base g) = W.flatMap fun y => sides M (isMerged M κ v y) (κ y))
        (S Z : C) (s' : S = discSource (Y' (hc.1.faceMap g')))
        (s : S = discSource (Y' (hc.1.faceMap g)))
        (c : boundaryWord M o base X g' = listObj (leg M' o' fun g => X (hc.1.edgeMap g))
          ((walk M₁' (base₁' f)).flatMap fun y => sides M' (isMerged M' κ' v' y) (κ' y)))
        (r : listObj (leg M₁' o₁' (eraseVertexColour M' κ' v' o₁' fun g => X (hc.1.edgeMap g)))
          (walk M₁' (base₁' f)) = Z)
        (r' : listObj (leg M₁ o₁ (eraseVertexColour M κ v o₁ X)) W = Z),
        eqToHom s' ≫ ψ g' ≫ eqToHom c ≫ Autonomous.blockMap _
            (fun y => (legIso h' hι' (fun g => X (hc.1.edgeMap g)) y).hom)
            (walk M₁' (base₁' f)) ≫ eqToHom r =
          eqToHom s ≫ ψ g ≫ (castIso (leg M o X) p).hom ≫
            Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) W ≫ eqToHom r' := by
      rintro _ rfl g _ rfl p S Z s' s c r r'
      rw [show eqToHom r = eqToHom (r.trans r'.symm) ≫ eqToHom r' from (eqToHom_trans _ _).symm,
        reassoc_of% blockMap_erase h h' hc hc₁ hι hι' hsq hd hv hm X (walk M₁' (base₁' f))
          (c.symm.trans (congrArg (listObj _) p)) _]
      simp [castIso]
    simp only [wordIso, Iso.trans_hom, blockIso_hom, castIso, eqToIso.hom, Category.assoc,
      eqToHom_trans_assoc]
    simp only [castIso, eqToIso.hom] at key
    exact key _ (hc₁.map_walk_old f hx) _ _ (by rw [hb, hbase', hsq])
      ((congrArg (walk M) (hbase _)).trans (walk_eq_flatMap_sides h _)) _ _ _ _ _ _ _

end Net

end ShortProofs.TuraevViroExtended
