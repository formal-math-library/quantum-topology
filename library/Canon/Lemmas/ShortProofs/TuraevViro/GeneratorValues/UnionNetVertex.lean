/-
A vertex erased in a part of a union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseWords
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNetMoves

/-!
# A vertex erased in a part of a union

Bundling the strands at a vertex of valency two in the first part of a union acts on graphs side
by side as in the part.

## Main results

* `netUnion_extendedEraseVertexNet`: the square commutes.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (CellEmbedding)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F D' V' E' F' D₁' V₁' E₁' F₁' : Type t}
  [Finite D₁] [Finite D₂] [Finite D] [Finite D'] [Finite D₁']
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {b₁ : F₁ → D₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂} {b₂ : F₂ → D₂}
  {M : CombinatorialMapB D V E F} {o : Orientation M} {b : F → D}
  {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'} {M' : CombinatorialMapB D' V' E' F'}
  {o₁' : Orientation M₁'} {o' : Orientation M'} {b₁' : F₁' → D₁'} {b' : F' → D'}
  {ι₁ : CellEmbedding M₁ o₁ b₁ M o b} {ι₂ : CellEmbedding M₂ o₂ b₂ M o b}
  (h : CellEmbedding.IsUnion ι₁ ι₂)
  {ι₁' : CellEmbedding M₁' o₁' b₁' M' o' b'} {ι₂' : CellEmbedding M₂ o₂ b₂ M' o' b'}
  (h' : CellEmbedding.IsUnion ι₁' ι₂')
  {κ₁ : D₁' → D₁} {v₁ : D₁} {κ : D' → D}
  (hsq₁ : ∀ x, κ (ι₁'.dart x) = ι₁.dart (κ₁ x)) (hsq₂ : ∀ x, κ (ι₂'.dart x) = ι₂.dart x)

include h in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The darts of two parts are apart. -/
theorem dart_part_ne (x : D₂) (y : D₁) : ι₂.dart x ≠ ι₁.dart y := fun e => by
  have he : ι₂.edge (M₂.edge x) = ι₁.edge (M₁.edge y) :=
    (ι₂.map_edge x).trans ((congrArg M.edge e).trans (ι₁.map_edge y).symm)
  exact Sum.inr_ne_inl (h.edge.injective (a₁ := Sum.inr _) (a₂ := Sum.inl _) he)

include hsq₁ in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Sides of the part are merged as in the part. -/
theorem isMerged_part_left (x : D₁') :
    isMerged M₁ κ₁ v₁ x = isMerged M κ (ι₁.dart v₁) (ι₁'.dart x) := by
  rw [Bool.eq_iff_iff, isMerged_eq_true_iff, isMerged_eq_true_iff, hsq₁, ← ι₁.map_rot,
    ← ι₁.map_flip, ← ι₁.map_flip, ι₁.dart_injective.eq_iff, ι₁.dart_injective.eq_iff]

include h hsq₂ in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Finite D₁'] in
/-- Sides of the other part are not merged. -/
theorem isMerged_part_right (x : D₂) : isMerged M κ (ι₁.dart v₁) (ι₂'.dart x) = false := by
  rw [Bool.eq_false_iff]
  intro e
  rw [isMerged_eq_true_iff, hsq₂, ← ι₁.map_rot, ← ι₁.map_flip, ← ι₁.map_flip] at e
  exact e.elim (dart_part_ne h x _) (dart_part_ne h x _)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] {Y₁ : F₁ → Option (Center C)}
  {Y₂ : F₂ → Option (Center C)} {Y : F → Option (Center C)} {Y₁' : F₁' → Option (Center C)}
  {Y' : F' → Option (Center C)} (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f))
  (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))

include hsq₁ hsq₂ in
/-- **A vertex erased in the first part** of two graphs side by side. -/
theorem netUnion_extendedEraseVertexNet (hv₁ : M₁.IsVertexErasure M₁' κ₁ v₁)
    (hv : M.IsVertexErasure M' κ (ι₁.dart v₁)) (hι₁ : ∀ x, o₁'.1 x = o₁.1 (κ₁ x))
    (hι : ∀ x, o'.1 x = o.1 (κ x))
    (hbase₁ : ∀ f, b₁ (M₁.face (κ₁ (b₁' f))) = κ₁ (b₁' f))
    (hbase : ∀ f, b (M.face (κ (b' f))) = κ (b' f)) (hbase₁' : ∀ f, M₁'.face (b₁' f) = f)
    (hbase' : ∀ f, M'.face (b' f) = f) (hb₁ : ∀ f, M₁.face (b₁ f) = f)
    (hb₂ : ∀ f, M₂.face (b₂ f) = f) (hb : ∀ f, M.face (b f) = f)
    (hYv₁ : ∀ f, Y₁ (M₁.face (κ₁ (b₁' f))) = Y₁' f)
    (hYv : ∀ f, Y (M.face (κ (b' f))) = Y' f) (hY₁' : ∀ f, Y₁' f = Y' (ι₁'.face f))
    (hY₂' : ∀ f, Y₂ f = Y' (ι₂'.face f))
    (x : extendedSpace k C M₁ o₁ b₁ Y₁) (y : extendedSpace k C M₂ o₂ b₂ Y₂) :
    netUnion h' hY₁' hY₂' k (extendedEraseVertexNet k hv₁ hι₁ hbase₁ hbase₁' hYv₁ x) y =
      extendedEraseVertexNet k hv hι hbase hbase' hYv (netUnion h hY₁ hY₂ k x y) := by
  suffices key : netUnion h' hY₁' hY₂' k ∘ₗ
      extendedEraseVertexNet k hv₁ hι₁ hbase₁ hbase₁' hYv₁ =
      (netUnion h hY₁ hY₂ k).compr₂ (extendedEraseVertexNet k hv hι hbase hbase' hYv) from
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine netUnion_hom_ext k fun X₁ ψ₁ X₂ ψ₂ => ?_
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, extendedEraseVertexNet_mk, netUnion_mk,
    unionMk]
  have hm₁ := isMerged_part_left (v₁ := v₁) hsq₁
  have hm₂ := isMerged_part_right (v₁ := v₁) h hsq₂
  have e₁ : ∀ x, X₁ (M₁.edge (κ₁ x)) = unionColour h X₁ X₂ (M.edge (κ (ι₁'.dart x))) := fun x => by
    rw [hsq₁, ← ι₁.map_edge, ← unionColour_left h X₁ X₂]
  have e₂ : ∀ x, X₁ (M₁.edge ((M₁.rot⁻¹ * M₁.flip) (κ₁ x))) =
      unionColour h X₁ X₂ (M.edge ((M.rot⁻¹ * M.flip) (κ (ι₁'.dart x)))) := fun x => by
    rw [hsq₁, ← ι₁.map_next, ← ι₁.map_edge, ← unionColour_left h X₁ X₂]
  have hX₁ : ∀ e, eraseVertexColour M₁ κ₁ v₁ o₁' X₁ e =
      eraseVertexColour M κ (ι₁.dart v₁) o' (unionColour h X₁ X₂) (ι₁'.edge e) := fun e => by
    obtain ⟨z, rfl⟩ := M₁'.edge_surjective e
    rw [ι₁'.map_edge]
    exact eraseVertexColour_edge_congr hv₁ hv (hm₁ z) (ι₁'.map_orientation z) (e₁ z) fun _ => e₂ z
  have hX₂ : ∀ e, X₂ e =
      eraseVertexColour M κ (ι₁.dart v₁) o' (unionColour h X₁ X₂) (ι₂'.edge e) := fun e => by
    obtain ⟨z, rfl⟩ := M₂.edge_surjective e
    rw [ι₂'.map_edge, eraseVertexColour_edge_of_isMerged_eq_false hv _ (hm₂ z), hsq₂,
      ← ι₂.map_edge, ← unionColour_right h X₁ X₂]
  refine (extendedMk_eq_unionMk h' hY₁' hY₂' k _ _ hX₁ hX₂ _ (fun f => ?_) fun f => ?_).symm
  · have hb' : κ (b' (ι₁'.face f)) = ι₁.dart (κ₁ (b₁' f)) := by rw [← ι₁'.map_base, hsq₁]
    have hg : M.face (κ (b' (ι₁'.face f))) = ι₁.face (M₁.face (κ₁ (b₁' f))) :=
      (congrArg M.face hb').trans (face_part_dart ι₁ hb₁ hb _)
    simp only [restrictVertices]
    rw [vertex_congr (unionVertices h (A := leg M o (unionColour h X₁ X₂)) _ _ hY₁ hY₂ ψ₁ ψ₂) hg]
    simp only [unionVertices_left, partVertex, wordIso, Iso.trans_hom, blockIso_hom, castIso,
      eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    refine congrArg (eqToHom _ ≫ ·) (congrArg (ψ₁ _ ≫ ·) ?_)
    have hs : ∀ z, (sides M₁ (isMerged M₁ κ₁ v₁ z) (κ₁ z)).map ι₁.dart =
        sides M (isMerged M κ (ι₁.dart v₁) (ι₁'.dart z)) (κ (ι₁'.dart z)) := fun z => by
      rw [← hm₁ z, hsq₁]
      cases isMerged M₁ κ₁ v₁ z
      · rfl
      · exact congrArg (fun w => [ι₁.dart (κ₁ z), w]) (ι₁.map_next _)
    have key : ∀ (W : List D') (hW : (walk M₁' (b₁' f)).map ι₁'.dart = W) (S Z : C)
        (a : S = listObj (leg M o (unionColour h X₁ X₂))
          (W.flatMap fun z => sides M (isMerged M κ (ι₁.dart v₁) z) (κ z)))
        (a' : S = listObj (leg M₁ o₁ X₁) ((walk M₁' (b₁' f)).flatMap
          fun z => sides M₁ (isMerged M₁ κ₁ v₁ z) (κ₁ z)))
        (r : listObj (leg M' o'
          (eraseVertexColour M κ (ι₁.dart v₁) o' (unionColour h X₁ X₂))) W = Z)
        (r' : listObj (leg M₁' o₁' (eraseVertexColour M₁ κ₁ v₁ o₁' X₁))
          (walk M₁' (b₁' f)) = Z),
        eqToHom a ≫ Autonomous.blockMap _
            (fun z => (legIso hv hι (unionColour h X₁ X₂) z).hom) W ≫ eqToHom r =
          eqToHom a' ≫ Autonomous.blockMap _ (fun z => (legIso hv₁ hι₁ X₁ z).hom)
            (walk M₁' (b₁' f)) ≫ eqToHom r' := by
      rintro _ rfl S Z a a' r r'
      rw [show eqToHom r' = eqToHom (r'.trans r.symm) ≫ eqToHom r from (eqToHom_trans _ _).symm,
        reassoc_of% blockMap_eqToHom_map ι₁.dart ι₁'.dart
          (A := leg M₁ o₁ X₁) (B := leg M₁' o₁' (eraseVertexColour M₁ κ₁ v₁ o₁' X₁))
          (A₂ := leg M o (unionColour h X₁ X₂))
          (B₂ := leg M' o' (eraseVertexColour M κ (ι₁.dart v₁) o' (unionColour h X₁ X₂)))
          (ι₁.leg_eq (unionColour_left h X₁ X₂)) (ι₁'.leg_eq hX₁) hs
          (fun z => (legIso hv₁ hι₁ X₁ z).hom)
          (fun z => (legIso hv hι (unionColour h X₁ X₂) z).hom)
          (fun z => legIso_congr hv₁ hv hι₁ hι (hm₁ z) (ι₁'.map_orientation z) (e₁ z)
            (fun _ => e₂ z) _ _) _ (a'.symm.trans a) _]
      simp only [eqToHom_trans_assoc]
    exact (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans
      ((congrArg (_ ≫ _ ≫ ·) (eqToHom_refl _ rfl).symm).trans
        (key _ (ι₁'.walk_map f) _ _ _ _ rfl _))
  · have hb' : κ (b' (ι₂'.face f)) = ι₂.dart (b₂ f) := by rw [← ι₂'.map_base, hsq₂]
    have hg : M.face (κ (b' (ι₂'.face f))) = ι₂.face f := by
      rw [hb', face_part_dart ι₂ hb₂ hb, hb₂]
    obtain ⟨e, he⟩ := exists_blockMap_legIso_eq_eqToHom (o := o) hv hι (unionColour h X₁ X₂)
      (walk M' (b' (ι₂'.face f))) fun z hz => by
        rw [← ι₂'.walk_map] at hz
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
        exact hm₂ w
    simp only [restrictVertices]
    rw [vertex_congr (unionVertices h (A := leg M o (unionColour h X₁ X₂)) _ _ hY₁ hY₂ ψ₁ ψ₂) hg]
    simp only [unionVertices_right, partVertex, wordIso, Iso.trans_hom, blockIso_hom, castIso,
      eqToIso.hom, he, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end ShortProofs.TuraevViroExtended

end
