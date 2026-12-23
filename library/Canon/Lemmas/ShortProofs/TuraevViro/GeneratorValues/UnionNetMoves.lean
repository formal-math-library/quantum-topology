/-
Moves in a part act on coloured graphs of the union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.WalkTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNet
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.ExtendedEdgeNet

/-!
# Moves in a part of a union

Other first sides, other orientations of the edges and the erasure of an edge in a part of a
union act on graphs side by side as in the part.

## Main results

* `netUnion_extendedRebase`: other first sides in both parts.
* `netUnion_extendedReorient`: other orientations in both parts.
* `netUnion_extendedEraseEdgeNet`: an edge erased in the first part.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (CellEmbedding)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F D' V' E' F' D₁' V₁' E₁' F₁' : Type t}
  [Finite D₁] [Finite D₂] [Finite D] [Finite D'] [Finite D₁']
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {b₁ : F₁ → D₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂} {b₂ : F₂ → D₂}
  {M : CombinatorialMapB D V E F} {o : Orientation M} {b : F → D}

section Parts

variable (ι : CellEmbedding M₁ o₁ b₁ M o b)

omit [Category.{v} C] [MonoidalCategory C] in
/-- The sides from any dart of a part are its sides in the whole. -/
theorem map_walk_part (x : D₁) : (walk M₁ x).map ι.dart = walk M (ι.dart x) := by
  show List.map ι.dart (List.iterate _ _ _) = List.iterate _ _ _
  rw [ShortProofs.TuraevViro.map_iterate_eq (φ := ι.dart) ι.map_next _ _ _ rfl,
    ι.minimalPeriod_eq _ rfl]

omit [Category.{v} C] [MonoidalCategory C] in
/-- The 2-cell of a dart of a part is the image of its 2-cell. -/
theorem face_part_dart (hb₁ : ∀ f, M₁.face (b₁ f) = f) (hb : ∀ f, M.face (b f) = f) (x : D₁) :
    M.face (ι.dart x) = ι.face (M₁.face x) := by
  have hx : x ∈ walk M₁ (b₁ (M₁.face x)) := (mem_walk_iff M₁ _ _).2 (hb₁ _).symm
  have h := List.mem_map_of_mem (f := ι.dart) hx
  rw [ι.walk_map] at h
  exact ((mem_walk_iff M _ _).1 h).trans (hb _)

omit [Finite D] in
/-- A vertex read at an equal 2-cell. -/
theorem vertex_congr {Y : F → Option (Center C)} {W : F → C} (ψ : ∀ f, discSource (Y f) ⟶ W f)
    {f f' : F} (e : f' = f) :
    ψ f' = eqToHom (congrArg (fun g => discSource (Y g)) e) ≫ ψ f ≫
      eqToHom (congrArg W e.symm) := by
  subst e
  simp

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Turning a vertex of a part is turning it in the whole. -/
theorem discTurn_part {A : D → C} {A₁ : D₁ → C} (hA : ∀ d, A₁ d = A (ι.dart d)) {a a' : D₁}
    (hf : M₁.face a = M₁.face a') {c c' : D} (hc : ι.dart a = c) (hc' : ι.dart a' = c')
    (hf' : M.face c = M.face c') {y y' : Option (Center C)} (hy : y = y')
    (hya : y ≠ none → a = a') (hya' : y' ≠ none → c = c')
    (s : discSource y' = discSource y) (ψ : discSource y ⟶ listObj A₁ (walk M₁ a))
    (p : listObj A₁ (walk M₁ a) = listObj A (walk M c))
    (q : listObj A₁ (walk M₁ a') = listObj A (walk M c')) :
    discTurn M A hf' y' hya' (eqToHom s ≫ ψ ≫ eqToHom p) =
      eqToHom s ≫ discTurn M₁ A₁ hf y hya ψ ≫ eqToHom q := by
  subst hy hc hc'
  simp only [eqToHom_refl, Category.id_comp]
  cases y with
  | none => exact turnWalk_map hA hf hf' (map_walk_part ι a) (map_walk_part ι a') ψ
  | some y =>
    obtain rfl := hya (Option.some_ne_none y)
    show (ψ ≫ eqToHom p) ≫ eqToHom _ = (ψ ≫ eqToHom _) ≫ eqToHom q
    simp

end Parts

variable [RightRigidCategory C] [PivotalCategoryB C] (k : Type w) [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {ι₁ : CellEmbedding M₁ o₁ b₁ M o b} {ι₂ : CellEmbedding M₂ o₂ b₂ M o b}
  (h : CellEmbedding.IsUnion ι₁ ι₂) {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {Y : F → Option (Center C)} (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f))
  (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))

section Rebase

variable {b₁' : F₁ → D₁} {b₂' : F₂ → D₂} {b' : F → D}
  {ι₁' : CellEmbedding M₁ o₁ b₁' M o b'} {ι₂' : CellEmbedding M₂ o₂ b₂' M o b'}
  (h' : CellEmbedding.IsUnion ι₁' ι₂')

/-- **Other first sides in the parts** of two graphs side by side. -/
theorem netUnion_extendedRebase (hd₁ : ι₁'.dart = ι₁.dart) (hd₂ : ι₂'.dart = ι₂.dart)
    (he₁ : ∀ e, ι₁'.edge e = ι₁.edge e) (he₂ : ∀ e, ι₂'.edge e = ι₂.edge e)
    (hf₁ : ∀ f, ι₁'.face f = ι₁.face f) (hf₂ : ∀ f, ι₂'.face f = ι₂.face f)
    (hY₁' : ∀ f, Y₁ f = Y (ι₁'.face f)) (hY₂' : ∀ f, Y₂ f = Y (ι₂'.face f))
    (g₁ : ∀ f, M₁.face (b₁ f) = M₁.face (b₁' f)) (k₁ : ∀ f, Y₁ f ≠ none → b₁ f = b₁' f)
    (g₂ : ∀ f, M₂.face (b₂ f) = M₂.face (b₂' f)) (k₂ : ∀ f, Y₂ f ≠ none → b₂ f = b₂' f)
    (g : ∀ f, M.face (b f) = M.face (b' f)) (kb : ∀ f, Y f ≠ none → b f = b' f)
    (x : extendedSpace k C M₁ o₁ b₁ Y₁) (y : extendedSpace k C M₂ o₂ b₂ Y₂) :
    netUnion h' hY₁' hY₂' k (extendedRebase k o₁ g₁ k₁ x) (extendedRebase k o₂ g₂ k₂ y) =
      extendedRebase k o g kb (netUnion h hY₁ hY₂ k x y) := by
  suffices key : (netUnion h' hY₁' hY₂' k).compl₁₂ (extendedRebase k o₁ g₁ k₁).toLinearMap
      (extendedRebase k o₂ g₂ k₂).toLinearMap =
      (netUnion h hY₁ hY₂ k).compr₂ (extendedRebase k o g kb).toLinearMap from
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine netUnion_hom_ext k fun X₁ ψ₁ X₂ ψ₂ => ?_
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
    extendedRebase_mk, netUnion_mk, unionMk]
  refine (extendedMk_eq_unionMk h' hY₁' hY₂' k _ _
    (fun e => (unionColour_left h X₁ X₂ e).trans (congrArg _ (he₁ e).symm))
    (fun e => (unionColour_right h X₁ X₂ e).trans (congrArg _ (he₂ e).symm)) _ (fun f => ?_)
    fun f => ?_).symm
  · rw [vertex_congr (fun f => discTurn M (leg M o (unionColour h X₁ X₂)) (g f) (Y f) (kb f) _)
      (hf₁ f)]
    simp only [unionVertices_left, partVertex]
    rw [discTurn_part ι₁ (ι₁.leg_eq (unionColour_left h X₁ X₂)) (g₁ f) (ι₁.map_base f)
      ((congrFun hd₁ _).symm.trans ((ι₁'.map_base f).trans (congrArg b' (hf₁ f)))) (g _) (hY₁ f)
      (k₁ f) (kb _) _ (ψ₁ f) _ (listObj_eq_of_map (ι₁.leg_eq (unionColour_left h X₁ X₂))
        ((map_walk_part ι₁ _).trans (congrArg (walk M) ((congrFun hd₁ _).symm.trans
          ((ι₁'.map_base f).trans (congrArg b' (hf₁ f)))))))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · rw [vertex_congr (fun f => discTurn M (leg M o (unionColour h X₁ X₂)) (g f) (Y f) (kb f) _)
      (hf₂ f)]
    simp only [unionVertices_right, partVertex]
    rw [discTurn_part ι₂ (ι₂.leg_eq (unionColour_right h X₁ X₂)) (g₂ f) (ι₂.map_base f)
      ((congrFun hd₂ _).symm.trans ((ι₂'.map_base f).trans (congrArg b' (hf₂ f)))) (g _) (hY₂ f)
      (k₂ f) (kb _) _ (ψ₂ f) _ (listObj_eq_of_map (ι₂.leg_eq (unionColour_right h X₁ X₂))
        ((map_walk_part ι₂ _).trans (congrArg (walk M) ((congrFun hd₂ _).symm.trans
          ((ι₂'.map_base f).trans (congrArg b' (hf₂ f)))))))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Rebase

section Reorient

variable {o₁' : Orientation M₁} {o₂' : Orientation M₂} {o' : Orientation M}
  {ι₁' : CellEmbedding M₁ o₁' b₁ M o' b} {ι₂' : CellEmbedding M₂ o₂' b₂ M o' b}
  (h' : CellEmbedding.IsUnion ι₁' ι₂')

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Preadditive C] [Linear k C] [Finite D₂] in
/-- Orientations agree alike in a part and in the whole. -/
theorem agree_part (hd : ι₁'.dart = ι₁.dart) (e : E₁) :
    agree M₁ o₁ o₁' e = agree M o o' (ι₁.edge e) := by
  obtain ⟨x, rfl⟩ := M₁.edge_surjective e
  rw [ι₁.map_edge, ← beq_eq_agree, ← beq_eq_agree, ← ι₁.map_orientation, ι₁'.map_orientation,
    congrFun hd]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive C] [Linear k C] [Finite D₂] in
/-- A leg of a part with the other orientation is that of the whole. -/
theorem reverseLegIso_part (hd : ι₁'.dart = ι₁.dart) {X₁ : E₁ → C} {X : E → C}
    (hX : ∀ e, X₁ e = X (ι₁.edge e)) (x : D₁) (p : leg M₁ o₁ X₁ x = leg M o X (ι₁.dart x))
    (q : leg M₁ o₁' (reverseColour M₁ o₁ o₁' X₁) x =
      leg M o' (reverseColour M o o' X) (ι₁.dart x)) :
    (reverseLegIso M₁ o₁ o₁' X₁ x).hom ≫ eqToHom q =
      eqToHom p ≫ (reverseLegIso M o o' X (ι₁.dart x)).hom := by
  have key : ∀ (s s₂ u u₂ a a₂ : Bool) (e : (s == u) = a) (e₂ : (s₂ == u₂) = a₂) (Z Z₂ : C),
      s = s₂ → u = u₂ → a = a₂ → Z = Z₂ → ∀ (p : signed s Z = signed s₂ Z₂)
      (q : signed u (cond a Z (Zᘁ : C)) = signed u₂ (cond a₂ Z₂ (Z₂ᘁ : C))),
      (reverseLeg s u a e Z).hom ≫ eqToHom q = eqToHom p ≫ (reverseLeg s₂ u₂ a₂ e₂ Z₂).hom := by
    intro s s₂ u u₂ a a₂ e e₂ Z Z₂ hs hu ha hZ p q
    subst hs hu ha hZ
    simp
  exact key _ _ _ _ _ _ _ _ _ _ (ι₁.map_orientation x)
    ((ι₁'.map_orientation x).trans (congrArg o'.1 (congrFun hd x)))
    ((agree_part hd _).trans (congrArg _ (ι₁.map_edge x)))
    ((hX _).trans (congrArg X (ι₁.map_edge x)))
    p q

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Other orientations in the parts** of two graphs side by side. -/
theorem netUnion_extendedReorient (hd₁ : ι₁'.dart = ι₁.dart) (hd₂ : ι₂'.dart = ι₂.dart)
    (he₁ : ∀ e, ι₁'.edge e = ι₁.edge e) (he₂ : ∀ e, ι₂'.edge e = ι₂.edge e)
    (hf₁ : ∀ f, ι₁'.face f = ι₁.face f) (hf₂ : ∀ f, ι₂'.face f = ι₂.face f)
    (hY₁' : ∀ f, Y₁ f = Y (ι₁'.face f)) (hY₂' : ∀ f, Y₂ f = Y (ι₂'.face f))
    (x : extendedSpace k C M₁ o₁ b₁ Y₁) (y : extendedSpace k C M₂ o₂ b₂ Y₂) :
    netUnion h' hY₁' hY₂' k (extendedReorient k M₁ o₁ o₁' b₁ Y₁ x)
        (extendedReorient k M₂ o₂ o₂' b₂ Y₂ y) =
      extendedReorient k M o o' b Y (netUnion h hY₁ hY₂ k x y) := by
  suffices key : (netUnion h' hY₁' hY₂' k).compl₁₂ (extendedReorient k M₁ o₁ o₁' b₁ Y₁).toLinearMap
      (extendedReorient k M₂ o₂ o₂' b₂ Y₂).toLinearMap =
      (netUnion h hY₁ hY₂ k).compr₂ (extendedReorient k M o o' b Y).toLinearMap from
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine netUnion_hom_ext k fun X₁ ψ₁ X₂ ψ₂ => ?_
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
    extendedReorient_mk, netUnion_mk, unionMk]
  have hX₁ : ∀ e, reverseColour M₁ o₁ o₁' X₁ e =
      reverseColour M o o' (unionColour h X₁ X₂) (ι₁.edge e) := fun e => by
    rw [reverseColour, reverseColour, agree_part hd₁, ← unionColour_left h X₁ X₂]
  have hX₂ : ∀ e, reverseColour M₂ o₂ o₂' X₂ e =
      reverseColour M o o' (unionColour h X₁ X₂) (ι₂.edge e) := fun e => by
    rw [reverseColour, reverseColour, agree_part hd₂, ← unionColour_right h X₁ X₂]
  refine (extendedMk_eq_unionMk h' hY₁' hY₂' k _ _ (fun e => (he₁ e).symm ▸ hX₁ e)
    (fun e => (he₂ e).symm ▸ hX₂ e) _ (fun f => ?_) fun f => ?_).symm
  · have hl : ∀ d, leg M₁ o₁' (reverseColour M₁ o₁ o₁' X₁) d =
        leg M o' (reverseColour M o o' (unionColour h X₁ X₂)) (ι₁.dart d) := fun d =>
      (ι₁'.leg_eq (fun e => (he₁ e).symm ▸ hX₁ e) d).trans (by rw [hd₁])
    rw [vertex_congr (fun f => unionVertices h (A := leg M o (unionColour h X₁ X₂)) _ _ hY₁ hY₂
      ψ₁ ψ₂ f ≫ listMap (fun d => (reverseLegIso M o o' (unionColour h X₁ X₂) d).hom)
        (walk M (b f))) (hf₁ f)]
    simp only [unionVertices_left]
    rw [← partVertex_comp_listMap ι₁ _ hY₁ hl (fun d => (reverseLegIso M₁ o₁ o₁' X₁ d).hom) _
      (fun d => reverseLegIso_part hd₁ (unionColour_left h X₁ X₂) d _ _) f (ψ₁ f)]
    simp only [partVertex, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · have hl : ∀ d, leg M₂ o₂' (reverseColour M₂ o₂ o₂' X₂) d =
        leg M o' (reverseColour M o o' (unionColour h X₁ X₂)) (ι₂.dart d) := fun d =>
      (ι₂'.leg_eq (fun e => (he₂ e).symm ▸ hX₂ e) d).trans (by rw [hd₂])
    rw [vertex_congr (fun f => unionVertices h (A := leg M o (unionColour h X₁ X₂)) _ _ hY₁ hY₂
      ψ₁ ψ₂ f ≫ listMap (fun d => (reverseLegIso M o o' (unionColour h X₁ X₂) d).hom)
        (walk M (b f))) (hf₂ f)]
    simp only [unionVertices_right]
    rw [← partVertex_comp_listMap ι₂ _ hY₂ hl (fun d => (reverseLegIso M₂ o₂ o₂' X₂ d).hom) _
      (fun d => reverseLegIso_part hd₂ (unionColour_right h X₁ X₂) d _ _) f (ψ₂ f)]
    simp only [partVertex, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Reorient

section EraseEdge

variable {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'} {M' : CombinatorialMapB D' V' E' F'}
  {o₁' : Orientation M₁'} {o' : Orientation M'} {b₁' : F₁' → D₁'} {b' : F' → D'}
  {ι₁' : CellEmbedding M₁' o₁' b₁' M' o' b'} {ι₂' : CellEmbedding M₂ o₂ b₂ M' o' b'}
  (h' : CellEmbedding.IsUnion ι₁' ι₂') {κ₁ : D₁' → D₁} {d₁ : D₁} {κ : D' → D} {d : D}
  (hc₁ : EraseCompatible M₁ M₁' κ₁ d₁ o₁ o₁' b₁ b₁')
  (hc : EraseCompatible M M' κ d o o' b b')
  {Y₁' : F₁' → Option (Center C)} {Y' : F' → Option (Center C)}

/-- **An edge erased in the first part** of two graphs side by side. -/
theorem netUnion_extendedEraseEdgeNet (hsq₁ : ∀ x, κ (ι₁'.dart x) = ι₁.dart (κ₁ x))
    (hsq₂ : ∀ x, κ (ι₂'.dart x) = ι₂.dart x) (hd : ι₁.dart d₁ = d)
    (hb₂ : ∀ f, M₂.face (b₂ f) = f) (hY₁' : ∀ f, Y₁' f = Y' (ι₁'.face f))
    (hY₂' : ∀ f, Y₂ f = Y' (ι₂'.face f))
    (hc₁Y : ∀ f, Y₁' (hc₁.1.faceMap f) = Y' (hc.1.faceMap (ι₁.face f)))
    (hc₂Y : ∀ f, Y₂ f = Y' (hc.1.faceMap (ι₂.face f)))
    (hd₁Y : Y₁' (hc₁.1.faceMap (M₁.face d₁)) = none) (hdY : Y' (hc.1.faceMap (M.face d)) = none)
    (x : extendedSpace k C M₁ o₁ b₁ fun f => Y₁' (hc₁.1.faceMap f))
    (y : extendedSpace k C M₂ o₂ b₂ Y₂) :
    netUnion h' hY₁' hY₂' k (extendedEraseEdgeNet k hc₁ hd₁Y x) y =
      extendedEraseEdgeNet k hc hdY
        (netUnion h (Y := fun f => Y' (hc.1.faceMap f)) hc₁Y hc₂Y k x y) := by
  suffices key : netUnion h' hY₁' hY₂' k ∘ₗ extendedEraseEdgeNet k hc₁ hd₁Y =
      (netUnion h (Y := fun f => Y' (hc.1.faceMap f)) hc₁Y hc₂Y k).compr₂
        (extendedEraseEdgeNet k hc hdY) from
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine netUnion_hom_ext k fun X₁ ψ₁ X₂ ψ₂ => ?_
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, extendedEraseEdgeNet_mk, netUnion_mk,
    unionMk]
  subst hd
  have hface₁ : ∀ z, M.face (ι₁.dart z) = ι₁.face (M₁.face z) :=
    face_part_dart ι₁ hc₁.face_base hc.face_base
  have hface₂ : ∀ z, M.face (ι₂.dart z) = ι₂.face (M₂.face z) :=
    face_part_dart ι₂ hb₂ hc.face_base
  have he₁ : ∀ e, X₁ (hc₁.1.edgeMap e) =
      unionColour h X₁ X₂ (hc.1.edgeMap (ι₁'.edge e)) := fun e => by
    obtain ⟨z, rfl⟩ := M₁'.edge_surjective e
    rw [ι₁'.map_edge, hc.1.edgeMap_edge, hsq₁, ← ι₁.map_edge, hc₁.1.edgeMap_edge,
      ← unionColour_left h X₁ X₂]
  have he₂ : ∀ e, X₂ e = unionColour h X₁ X₂ (hc.1.edgeMap (ι₂'.edge e)) := fun e => by
    obtain ⟨z, rfl⟩ := M₂.edge_surjective e
    rw [ι₂'.map_edge, hc.1.edgeMap_edge, hsq₂, ← ι₂.map_edge, ← unionColour_right h X₁ X₂]
  refine (extendedMk_eq_unionMk h' hY₁' hY₂' k _ _ he₁ he₂ _ (fun f => ?_) fun f => ?_).symm
  · have hb' : κ (b' (ι₁'.face f)) = ι₁.dart (κ₁ (b₁' f)) := by rw [← ι₁'.map_base, hsq₁]
    have hg : M.face (κ (b' (ι₁'.face f))) = ι₁.face (M₁.face (κ₁ (b₁' f))) :=
      (congrArg M.face hb').trans (hface₁ _)
    by_cases hx : κ₁ (b₁' f) = (M₁.rot⁻¹ * M₁.flip) d₁
    · have hx' : κ (b' (ι₁'.face f)) = (M.rot⁻¹ * M.flip) (ι₁.dart d₁) := by
        rw [hb', hx, ι₁.map_next]
      simp only [extendedEraseVertex, dif_pos hx, dif_pos hx', eraseVertex, partVertex]
      have hfl : Y₁' (hc₁.1.faceMap (M₁.face (M₁.flip d₁))) = none := by
        rw [hc₁.faceMap_face_flip, hd₁Y]
      have hflM : Y' (hc.1.faceMap (M.face (M.flip (ι₁.dart d₁)))) = none := by
        rw [hc.faceMap_face_flip, hdY]
      have g₁ : M.face (ι₁.dart d₁) = ι₁.face (M₁.face d₁) := hface₁ _
      have g₂ : M.face (M.flip (ι₁.dart d₁)) = ι₁.face (M₁.face (M₁.flip d₁)) := by
        rw [← ι₁.map_flip, hface₁]
      rw [hollowVertex_of_eq (Y := fun f => Y' (hc.1.faceMap f)) _ hdY,
        hollowVertex_of_eq (Y := fun f => Y' (hc.1.faceMap f)) _ hflM,
        hollowVertex_of_eq (Y := fun f => Y₁' (hc₁.1.faceMap f)) _ hd₁Y,
        hollowVertex_of_eq (Y := fun f => Y₁' (hc₁.1.faceMap f)) _ hfl]
      rw [vertex_congr (unionVertices h (A := leg M o (unionColour h X₁ X₂)) _ _
          (Y := fun f => Y' (hc.1.faceMap f)) hc₁Y hc₂Y ψ₁ ψ₂) g₁,
        vertex_congr (unionVertices h (A := leg M o (unionColour h X₁ X₂)) _ _
          (Y := fun f => Y' (hc.1.faceMap f)) hc₁Y hc₂Y ψ₁ ψ₂) g₂]
      simp only [unionVertices_left, partVertex, castIso, eqToIso.hom, Category.assoc,
        eqToHom_trans, eqToHom_trans_assoc]
      have hA := ι₁.leg_eq (unionColour_left h X₁ X₂)
      have ht : ∀ z, (walk M₁ z).tail.map ι₁.dart = (walk M (ι₁.dart z)).tail := fun z =>
        List.map_tail.trans (congrArg List.tail (map_walk_part ι₁ z))
      have key := TuraevViro.Excision.contract_map (B := leg M o (unionColour h X₁ X₂)) hA rfl
        (ι₁.map_flip d₁) (ht d₁) ((ht _).trans (by rw [ι₁.map_flip]))
        (ev := legPairing o₁ X₁ d₁) (ev' := legPairing o (unionColour h X₁ X₂) (ι₁.dart d₁)) ?_
        (eqToHom (discSource_eq_unit hd₁Y).symm ≫ ψ₁ (M₁.face d₁) ≫
          eqToHom (congrArg (listObj (leg M₁ o₁ X₁)) hc₁.walk_face))
        (eqToHom (discSource_eq_unit hfl).symm ≫ ψ₁ (M₁.face (M₁.flip d₁)) ≫
          eqToHom (congrArg (listObj (leg M₁ o₁ X₁)) hc₁.walk_face_flip))
        (listObj_eq_of_map hA (by rw [List.map_cons, ht]))
        (listObj_eq_of_map hA (by rw [List.map_cons, ι₁.map_flip, ht, ι₁.map_flip]))
        (listObj_eq_of_map hA (by rw [List.map_append, ht, ht, ι₁.map_flip]))
      · simp only [Category.assoc, eqToHom_trans] at key
        rw [← reassoc_of% ((cancel_epi _).1 key)]
        simp only [eqToHom_trans]
      · have hk : ∀ (s s' : Bool) (hs : s = s') (Z Z' : C) (hZ : Z = Z') (P : C)
            (p : P = signed (!s) Z ⊗ signed s Z) (P' : C)
            (p' : P' = signed (!s') Z' ⊗ signed s' Z') (q : P = P'),
            eqToHom p ≫ signedPairing s Z = eqToHom q ≫ eqToHom p' ≫ signedPairing s' Z' := by
          rintro s _ rfl Z _ rfl P p P' p' q
          rw [eqToHom_trans_assoc]
        exact hk _ _ (ι₁.map_orientation d₁) _ _
          ((unionColour_left h X₁ X₂ _).trans (congrArg _ (ι₁.map_edge d₁))) _ _ _ _ _
    · have hx' : κ (b' (ι₁'.face f)) ≠ (M.rot⁻¹ * M.flip) (ι₁.dart d₁) := by
        rw [hb', ← ι₁.map_next]
        exact fun e => hx (ι₁.dart_injective e)
      simp only [extendedEraseVertex, dif_neg hx, dif_neg hx']
      rw [vertex_congr (unionVertices h (A := leg M o (unionColour h X₁ X₂)) _ _
        (Y := fun f => Y' (hc.1.faceMap f)) hc₁Y hc₂Y ψ₁ ψ₂) hg]
      simp only [unionVertices_left, partVertex, Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc]
  · have hb' : κ (b' (ι₂'.face f)) = ι₂.dart (b₂ f) := by rw [← ι₂'.map_base, hsq₂]
    have hg : M.face (κ (b' (ι₂'.face f))) = ι₂.face f := by rw [hb', hface₂, hb₂]
    have hx' : κ (b' (ι₂'.face f)) ≠ (M.rot⁻¹ * M.flip) (ι₁.dart d₁) := by
      rw [hb', ← ι₁.map_next]
      intro e
      have he := (congrArg M.edge e).trans (ι₁.map_edge _).symm
      rw [← ι₂.map_edge] at he
      exact Sum.inr_ne_inl (h.edge.injective (a₁ := Sum.inr _) (a₂ := Sum.inl _) he)
    simp only [extendedEraseVertex, dif_neg hx']
    rw [vertex_congr (unionVertices h (A := leg M o (unionColour h X₁ X₂)) _ _
      (Y := fun f => Y' (hc.1.faceMap f)) hc₁Y hc₂Y ψ₁ ψ₂) hg]
    simp only [unionVertices_right, partVertex, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]

end EraseEdge

end ShortProofs.TuraevViroExtended

end
