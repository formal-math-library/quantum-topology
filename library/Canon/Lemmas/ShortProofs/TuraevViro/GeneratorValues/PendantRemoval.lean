/-
An edge with a free end removed.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.WalkTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorErasures
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BundleVertex
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseBack
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergedCell
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PendantChord
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PendantWords

/-!
# An edge with a free end

An edge with a free end lies on one 2-cell.  A chord from the free end makes it an edge between
two 2-cells at a vertex of valency two; erasing that vertex and then the merged edge removes the
edge.  On coloured graphs the vertex of the 2-cell has the two ends of the edge paired, and bands
off the edge are passed.

## Main definitions

* `pendantVertex`: the word with the ends of a pendant paired.

## Main results

* `extendedEraseVertex_eq_contract_map`: the vertex of one erasure on other darts.
* `exists_pendantRemoval`: the edge is removed.
-/

universe w v u' t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours leftDualColours_faceMap_face eraseEdgeNetEquiv
  base_eq_of_leftDualColours_ne_none contract_map)

section Cells

variable {D V E F V₂ E₂ F₂ D₁ V₁ E₁ F₁ D' V' E' F' : Type t} [Finite D] [Finite D₁] [Finite D']
  {M : CombinatorialMapB D V E F} {M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂}
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M' : CombinatorialMapB D' V' E' F'}
  {ι₁ : D₁ → D ⊕ Bool} {ι₂ : D' → D₁} {y₁ : D₁} {u x : D} {W₁ W₂ : List D}

/-- The orientation with a chord that runs as the pendant edge from the free end. -/
def chordOrientation (he : M₂.IsEdgeErasure M Sum.inl (Sum.inr false))
    (hflip : M₂.flip (Sum.inr false) = Sum.inr true) (o : Orientation M) (u : D) :
    Orientation M₂ :=
  ⟨Sum.elim o.1 fun b => bif b then !o.1 u else o.1 u, by
    rintro (y | (_ | _))
    · rw [← he.flip_apply]
      exact o.2 y
    · rw [hflip]
      rfl
    · rw [← hflip, M₂.flip_flip, hflip]
      exact (Bool.not_not _).symm⟩

/-- The dart below a dart left by the removal. -/
def pendantDart (ι₁ : D₁ → D ⊕ Bool) (ι₂ : D' → D₁) (u : D) (z : D') : D :=
  Sum.elim id (fun _ => u) (ι₁ (ι₂ z))

variable (he : M₂.IsEdgeErasure M Sum.inl (Sum.inr false))
  (hflip : M₂.flip (Sum.inr false) = Sum.inr true)
  (hwF : walk M₂ (Sum.inr false) = Sum.inr false :: (u :: W₁).map Sum.inl)
  (hwT : walk M₂ (Sum.inr true) = Sum.inr true :: (x :: W₂ ++ [M.flip u]).map Sum.inl)
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (hbase : base.1 (M.face u) = u)

include hwF in
/-- The pendant edge starts on the first side of the chord. -/
theorem face_inl_first : M₂.face (Sum.inl u) = M₂.face (Sum.inr false) :=
  (mem_walk_iff M₂ _ _).1 (by rw [hwF]; simp)

include hwT in
/-- The pendant edge ends on the second side of the chord. -/
theorem face_inl_last : M₂.face (Sum.inl (M.flip u)) = M₂.face (Sum.inr true) :=
  (mem_walk_iff M₂ _ _).1 (by rw [hwT]; simp)

include hwF in
/-- The 2-cell of the pendant edge is the new one. -/
theorem faceMap_face_chord : he.faceMap (M₂.face (Sum.inr false)) = M.face u := by
  rw [← face_inl_first hwF, he.faceMap_face]

include hwT in
/-- The pendant edge read from its fixed end. -/
theorem walk_inl_last : walk M₂ (Sum.inl (M.flip u)) =
    Sum.inl (M.flip u) :: Sum.inr true :: (x :: W₂).map Sum.inl :=
  walk_of_eq_append (L₁ := Sum.inr true :: (x :: W₂).map Sum.inl) (L₂ := [])
    (hwT.trans (by simp))

include hwF hbase in
/-- The first sides with the chord are compatible. -/
theorem eraseCompatible_chord (o : Orientation M) :
    EraseCompatible M₂ M Sum.inl (Sum.inr false) (chordOrientation he hflip o u) o
      (splitFirstSide he base.1) base.1 := by
  refine ⟨he, fun _ => rfl, splitFirstSide_face he, splitFirstSide_face_flip he, base.2,
    fun f => ?_⟩
  by_cases hf : f = M.face u
  · refine Or.inl ?_
    rw [hf, hbase, faceStep_eq_of_walk_eq_cons (L := W₁.map Sum.inl) hwF]
  · obtain ⟨h₁, h₂⟩ := face_ι_ne_of_ne_faceMap he (x := base.1 f)
      (by rw [base.2, faceMap_face_chord he hwF]; exact hf)
    refine Or.inr ?_
    rw [splitFirstSide, if_neg h₁, if_neg h₂, he.faceMap_face, base.2]

variable (hv : M₂.IsVertexErasure M₁ ι₁ (Sum.inr true))
  (hrt : M₂.rot (Sum.inr true) = Sum.inl u) (hy₁ : ι₁ y₁ = Sum.inr false)
  {o : Orientation M} {o₁ : Orientation M₁} {o' : Orientation M'} {base₁ : F₁ → D₁}
  {base₃ : F₂ → D ⊕ Bool} {base' : F' → D'}
  (hc : EraseCompatible M₁ M' ι₂ y₁ o₁ o' base₁ base')
  (hb₃ : ∀ f, f ≠ M₂.face (Sum.inr true) → base₃ f = splitFirstSide he base.1 f)
  (hbo : ∀ f, base₃ (M₂.face (ι₁ (base₁ f))) = ι₁ (base₁ f))

include hflip hy₁ in
omit [Finite D₁] in
/-- The vertex erasure merges the chord with the pendant edge. -/
theorem isMerged_chord : isMerged M₂ ι₁ (Sum.inr true) y₁ = true := by
  rw [isMerged_eq_true_iff]
  exact Or.inl (by rw [hy₁, ← hflip, M₂.flip_flip])

include he hflip hrt hy₁ hv in
/-- The other end of the merged edge. -/
theorem apply_flip_merged : ι₁ (M₁.flip y₁) = Sum.inl (M.flip u) := by
  rw [hv.flip_apply_flip y₁ (by rw [hy₁, ← hflip, M₂.flip_flip]), hrt, ← he.flip_apply]

include hv hy₁ hc in
/-- A dart left by the removal is a dart below. -/
theorem apply_pendantDart (z : D') : ι₁ (ι₂ z) = Sum.inl (pendantDart ι₁ ι₂ u z) := by
  rcases h : ι₁ (ι₂ z) with y | (_ | _)
  · simp [pendantDart, h]
  · exact absurd (hv.injective (h.trans hy₁.symm)) (hc.1.ne_left z)
  · exact absurd h (hv.ne_left _)

include he hflip hv hy₁ hrt hc in
/-- The darts left by the removal are those off the pendant edge. -/
theorem range_pendantDart : Set.range (pendantDart ι₁ ι₂ u) = {u, M.flip u}ᶜ := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩ (h | h) <;> have hz := apply_pendantDart (u := u) hv hy₁ hc z <;> rw [h] at hz
    · exact hv.ne_right _ (hz.trans hrt.symm)
    · exact hc.1.ne_right z
        (hv.injective (hz.trans (apply_flip_merged he hflip hv hrt hy₁).symm))
  · intro hy
    obtain ⟨y', hy'⟩ := hv.exists_eq (y := Sum.inl y) Sum.inl_ne_inr
      (by rw [hrt]; exact fun e => hy (Or.inl (Sum.inl.inj e)))
    obtain ⟨z, rfl⟩ := hc.1.exists_eq (y := y')
      (fun e => Sum.inl_ne_inr (hy'.symm.trans ((congrArg ι₁ e).trans hy₁)))
      (fun e => hy (Or.inr (Sum.inl.inj (hy'.symm.trans
        ((congrArg ι₁ e).trans (apply_flip_merged he hflip hv hrt hy₁))))))
    exact ⟨z, Sum.inl_injective ((apply_pendantDart (u := u) hv hy₁ hc z).symm.trans hy')⟩

include hflip hv hy₁ hc in
/-- The sides after the merged edge are those between the ends of the pendant. -/
theorem isMerged_pendant (z : D') : isMerged M₂ ι₁ (Sum.inr true) (ι₂ z) = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  rcases (M₁.edge_eq_iff _ _).1
    ((isMerged_eq_true_iff_edge_eq hv (isMerged_chord hflip hy₁) _).1 h) with e | e
  · exact hc.1.ne_left z e.symm
  · exact hc.1.ne_right z (by rw [e, M₁.flip_flip])

include he hflip hwF hwT hv hrt hy₁ hc in
/-- The walks of the two 2-cells at the merged edge. -/
theorem tail_walk_pendant :
    (walk M₁ y₁).tail.map ι₁ = W₁.map Sum.inl ∧
      (walk M₁ (M₁.flip y₁)).tail.map ι₁ = (x :: W₂).map Sum.inl := by
  have hm := isMerged_chord hflip hy₁
  obtain ⟨ht, ht'⟩ := isMerged_tail_of_merged hv hc hm
  have h₁ := walk_merged hv hm ht
  have h₂ := walk_merged hv ((isMerged_flip hv y₁).trans hm) ht'
  rw [hy₁, hwF] at h₁
  rw [apply_flip_merged he hflip hv hrt hy₁, walk_inl_last hwT] at h₂
  simp only [List.map_cons, List.cons.injEq] at h₁ h₂
  exact ⟨h₁.2.2.symm, h₂.2.2.symm⟩

include he hflip hwF hwT hv hrt hy₁ hc hb₃ hbo in
/-- A 2-cell off the pendant keeps its first side and its sides. -/
theorem pendant_old {f : F'} (hf : ι₂ (base' f) ≠ (M₁.rot⁻¹ * M₁.flip) y₁) :
    base₁ (M₁.face (ι₂ (base' f))) = ι₂ (base' f) ∧
      M.face (pendantDart ι₁ ι₂ u (base' f)) ≠ M.face u ∧
      base.1 (M.face (pendantDart ι₁ ι₂ u (base' f))) = pendantDart ι₁ ι₂ u (base' f) ∧
      (walk M' (base' f)).map (pendantDart ι₁ ι₂ u) =
        walk M (base.1 (M.face (pendantDart ι₁ ι₂ u (base' f)))) := by
  set w := pendantDart ι₁ ι₂ u (base' f)
  have hw : ι₁ (ι₂ (base' f)) = Sum.inl w := apply_pendantDart hv hy₁ hc _
  have hb := hc.base_old f hf
  have hn := (hc.new_iff f).not.2 hf
  have hne : M₂.face (Sum.inl w) ≠ M₂.face (Sum.inr false) ∧
      M₂.face (Sum.inl w) ≠ M₂.face (M₂.flip (Sum.inr false)) := by
    refine ⟨fun e => hn (Or.inl ((hv.face_eq_iff _ _).2 ?_)),
      fun e => hn (Or.inr ((hv.face_eq_iff _ _).2 ?_))⟩
    · rw [hw, hy₁, e]
    · rw [hw, apply_flip_merged he hflip hv hrt hy₁, e, hflip, face_inl_last hwT]
  have hfu : M.face w ≠ M.face u := fun e => by
    rcases (he.face_eq_iff _ _).1 e with e | ⟨e, -⟩
    · exact hne.1 (e.trans (face_inl_first hwF))
    · rcases e with e | e
      exacts [hne.1 e.symm, hne.2 e.symm]
  have hbw : base.1 (M.face w) = w := by
    have := hbo (M₁.face (ι₂ (base' f)))
    rw [hb, hw, hb₃ _ (fun e => hne.2 (e.trans (congrArg M₂.face hflip.symm))), splitFirstSide,
      if_neg hne.1, if_neg hne.2, he.faceMap_face] at this
    exact Sum.inl_injective this
  refine ⟨hb, hfu, hbw, List.map_injective_iff.2 (Sum.inl_injective (β := Bool)) ?_⟩
  have h₁ := walk_eq_map_of_not_isMerged hv (z := ι₂ (base' f)) (fun y hy => by
    have hold := hc.map_walk_old f hf
    rw [hb] at hold
    rw [← hold, List.mem_map] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact isMerged_pendant hflip hv hy₁ hc z)
  have h₂ := he.map_iterate_faceStep_of_ne w hne.1 hne.2
  rw [hw] at h₁
  have hold := hc.map_walk_old f hf
  rw [hb] at hold
  rw [hbw, List.map_map]
  refine Eq.trans ?_ (h₁.symm.trans h₂.symm)
  rw [← hold, List.map_map]
  exact List.map_congr_left fun z _ => (apply_pendantDart hv hy₁ hc z).symm

include he hflip hwF hwT hv hrt hy₁ hc hb₃ hbo in
/-- **The cells left by removing the pendant.** -/
theorem hasMergedCell_pendant (ho₁ : ∀ y, o₁.1 y = (chordOrientation he hflip o u).1 (ι₁ y)) :
    HasMergedCell M M' (pendantDart ι₁ ι₂ u) o o' base.1 base'
      (fun e => M.edge (pendantDart ι₁ ι₂ u (Function.surjInv M'.edge_surjective e)))
      (hc.1.faceMap (M₁.face y₁)) (W₁ ++ x :: W₂) := by
  have hι := apply_pendantDart (u := u) hv hy₁ hc
  have hflip' : ∀ z, pendantDart ι₁ ι₂ u (M'.flip z) = M.flip (pendantDart ι₁ ι₂ u z) := by
    intro z
    have h := isMerged_pendant hflip hv hy₁ hc z
    rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff, not_or] at h
    refine Sum.inl_injective (β := Bool) ?_
    rw [← hι, hc.1.flip_apply, hv.flip_apply _ h.1 h.2, hι, he.flip_apply]
  have hold : ∀ f, f ≠ hc.1.faceMap (M₁.face y₁) → ι₂ (base' f) ≠ (M₁.rot⁻¹ * M₁.flip) y₁ :=
    fun f hf e => hf (hc.eq_faceMap_of_new f e)
  refine ⟨fun a b e => hc.1.injective (hv.injective (by rw [hι, hι, e])), hflip', fun z => ?_,
    fun z => ?_, hc.2.2.2.2.1, ?_,
    fun f hf => (pendant_old he hflip hwF hwT hv hrt hy₁ hc hb₃ hbo (hold f hf)).2.2.1,
    fun f hf => (pendant_old he hflip hwF hwT hv hrt hy₁ hc hb₃ hbo (hold f hf)).2.2.2,
    fun z hz => ?_⟩
  · rw [hc.2.1, ho₁, hι]
    rfl
  · rcases (M'.edge_eq_iff _ _).1 (Function.surjInv_eq M'.edge_surjective (M'.edge z)).symm
      with h | h <;> simp only [h, hflip', M.edge_flip_eq]
  · refine List.map_injective_iff.2 (Sum.inl_injective (β := Bool)) ?_
    obtain ⟨h₁, h₂⟩ := tail_walk_pendant he hflip hwF hwT hv hrt hy₁ hc
    rw [List.map_append, ← h₁, ← h₂, ← List.map_append, ← hc.map_walk_new _ hc.new_faceMap,
      List.map_map, List.map_map]
    exact List.map_congr_left fun z _ => (hι z).symm
  · set y := base' (M'.face z)
    rcases (hc.1.face_eq_iff _ _).1 (hc.2.2.2.2.1 (M'.face z)) with h | ⟨h, -⟩
    · rw [hv.face_eq_iff, hι, hι] at h
      rw [← he.faceMap_face, h, he.faceMap_face]
    · exact absurd (hc.eq_faceMap_of_new _ ((hc.new_iff _).1 (h.imp Eq.symm Eq.symm))) hz

end Cells

variable {C : Type u'} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

/-- The word with the ends of a pendant paired. -/
def pendantVertex {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    (o : Orientation M) (X : E → C) {u : D} {W : List D}
    (φ : 𝟙_ C ⟶ listObj (leg M o X) (u :: W ++ [M.flip u])) : 𝟙_ C ⟶ listObj (leg M o X) W :=
  turnList (leg M o X) (u :: W) [M.flip u] rfl rfl φ ≫
    (α_ (leg M o X (M.flip u)) (leg M o X u) (listObj (leg M o X) W)).inv ≫
      legPairing o X u ▷ listObj (leg M o X) W ≫ (λ_ _).hom

section Merged

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'} {Y : F → Option (Center C)}
  {Y' : F' → Option (Center C)} {X : E → C}

/-- **The vertex in the merged 2-cell, on darts below.** -/
theorem extendedEraseVertex_eq_contract_map (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (hY' : ∀ f, Y' (hc.1.faceMap f) = Y f)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) {f' : F'}
    (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d) {D₀ : Type t} {B : D₀ → C} {κ : D → D₀}
    (hA : ∀ x, leg M o X x = B (κ x)) {u w : D₀} {K₁ K₂ : List D₀} (hu : κ d = u)
    (hw : κ (M.flip d) = w) (h₁ : (walk M d).tail.map κ = K₁)
    (h₂ : (walk M (M.flip d)).tail.map κ = K₂) {ev : B w ⊗ B u ⟶ 𝟙_ C}
    (hev : legPairing o X d = eqToHom (by rw [hA, hA, hu, hw]) ≫ ev)
    {φ₁ : 𝟙_ C ⟶ listObj B (u :: K₁)} {φ₂ : 𝟙_ C ⟶ listObj B (w :: K₂)}
    {p₁ : boundaryWord M o base X (M.face d) = listObj B (u :: K₁)}
    (hφ₁ : hollowVertex Y ψ (M.face d) ≫ eqToHom p₁ = φ₁)
    {p₂ : boundaryWord M o base X (M.face (M.flip d)) = listObj B (w :: K₂)}
    (hφ₂ : hollowVertex Y ψ (M.face (M.flip d)) ≫ eqToHom p₂ = φ₂) :
    ∃ q : boundaryWord M' o' base' (fun e => X (hc.1.edgeMap e)) f' = listObj B (K₁ ++ K₂),
      hollowVertex Y' (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d)
          fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f) f' ≫ eqToHom q =
        φ₂ ≫ contractLeg ev φ₁ ▷ listObj B K₂ ≫ (appIso B K₁ K₂).inv := by
  have h₃ : walk M (base (M.face d)) = d :: (walk M d).tail := by
    rw [hc.2.2.1]
    exact CombinatorialMapB.iterate_eq_cons_tail _ _ (walk_period_pos M d)
  have h₄ : walk M (base (M.face (M.flip d))) = M.flip d :: (walk M (M.flip d)).tail := by
    rw [hc.2.2.2.1]
    exact CombinatorialMapB.iterate_eq_cons_tail _ _ (walk_period_pos M (M.flip d))
  have e : listObj (leg M o X) ((walk M d).tail ++ (walk M (M.flip d)).tail) =
      listObj B (K₁ ++ K₂) := listObj_eq_of_map hA (by rw [List.map_append, h₁, h₂])
  have hn : Y' f' = none := by rw [hc.eq_faceMap_of_new f' hx, hY]
  refine ⟨(hc.listObj_new (fun b e => signed b (X e)) f' hx).trans e, ?_⟩
  rw [hollowVertex_of_eq _ hn, extendedEraseVertex_eq_contract hc hY hY' ψ hx (u := d)
    (v := M.flip d) rfl rfl rfl rfl (ev := legPairing o X d) (p := rfl) (by simp)
    (p₁ := congrArg (listObj (leg M o X)) h₃) rfl (p₂ := congrArg (listObj (leg M o X)) h₄) rfl]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have k := contract_map hA hu hw h₁ h₂ hev
    (hollowVertex Y ψ (M.face d) ≫ eqToHom (congrArg (listObj (leg M o X)) h₃))
    (hollowVertex Y ψ (M.face (M.flip d)) ≫ eqToHom (congrArg (listObj (leg M o X)) h₄))
    (listObj_eq_of_map hA (by rw [List.map_cons, hu, h₁]))
    (listObj_eq_of_map hA (by rw [List.map_cons, hw, h₂])) e
  simp only [Category.assoc, eqToHom_trans] at k
  rw [← hφ₁, ← hφ₂]
  simp only [Category.assoc]
  exact k

end Merged

section Vertices

variable {D V E F V₂ E₂ F₂ D₁ V₁ E₁ F₁ D' V' E' F' : Type t} [Finite D] [Finite D₁] [Finite D']
  {M : CombinatorialMapB D V E F} {M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂}
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M' : CombinatorialMapB D' V' E' F'}
  {ι₁ : D₁ → D ⊕ Bool} {ι₂ : D' → D₁} {y₁ : D₁} {u x : D} {W₁ W₂ : List D}
  (he : M₂.IsEdgeErasure M Sum.inl (Sum.inr false))
  (hflip : M₂.flip (Sum.inr false) = Sum.inr true)
  (hwF : walk M₂ (Sum.inr false) = Sum.inr false :: (u :: W₁).map Sum.inl)
  (hwT : walk M₂ (Sum.inr true) = Sum.inr true :: (x :: W₂ ++ [M.flip u]).map Sum.inl)
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (hbase : base.1 (M.face u) = u)
  {o : Orientation M} {Z : F → Option (Center C)}
  (hd : Z (he.faceMap (M₂.face (Sum.inr false))) = none) (X : E₂ → C)
  (ψ : ∀ f, discSource (Z (he.faceMap f)) ⟶
    boundaryWord M₂ (chordOrientation he hflip o u) (splitFirstSide he base.1) X f)
  (p₁ : boundaryWord M₂ (chordOrientation he hflip o u) (splitFirstSide he base.1) X
      (M₂.face (Sum.inr false)) =
    listObj (leg M₂ (chordOrientation he hflip o u) X)
      (Sum.inr false :: Sum.inl u :: W₁.map Sum.inl))
  (p₂ : boundaryWord M₂ (chordOrientation he hflip o u) (splitFirstSide he base.1) X
      (M₂.face (Sum.inr true)) =
    listObj (leg M₂ (chordOrientation he hflip o u) X)
      (Sum.inr true :: ((x :: W₂).map Sum.inl ++ [Sum.inl (M.flip u)])))

/-- The two vertices at the chord contracted along it and along the pendant. -/
def pendantPair : 𝟙_ C ⟶ listObj (leg M₂ (chordOrientation he hflip o u) X)
    (W₁.map Sum.inl ++ (x :: W₂).map Sum.inl) :=
  nestContract (pairTo (chordOrientation he hflip o u) X (Sum.inl (M.flip u)) (Sum.inl u))
      (pairTo (chordOrientation he hflip o u) X (Sum.inr true) (Sum.inr false))
      (hollowVertex (fun f => Z (he.faceMap f)) ψ (M₂.face (Sum.inr false)) ≫ eqToHom p₁)
      (turnList _ (K' := Sum.inl (M.flip u) :: Sum.inr true :: (x :: W₂).map Sum.inl)
        (Sum.inr true :: (x :: W₂).map Sum.inl) [Sum.inl (M.flip u)] rfl rfl
        (hollowVertex (fun f => Z (he.faceMap f)) ψ (M₂.face (Sum.inr true)) ≫ eqToHom p₂)) ≫
    (appIso _ (W₁.map Sum.inl) ((x :: W₂).map Sum.inl)).inv

include hwF hwT in
/-- **The ends of the pendant paired, on a graph with the chord.** -/
theorem pendantVertex_eraseEdge
    (hc₂ : EraseCompatible M₂ M Sum.inl (Sum.inr false) (chordOrientation he hflip o u) o
      (splitFirstSide he base.1) base.1)
    (p : boundaryWord M o base.1 (fun e => X (he.edgeMap e)) (M.face u) =
      listObj (leg M o fun e => X (he.edgeMap e)) (u :: (W₁ ++ x :: W₂) ++ [M.flip u]))
    (e : listObj (leg M o fun e => X (he.edgeMap e)) (W₁ ++ x :: W₂) =
      listObj (leg M₂ (chordOrientation he hflip o u) X)
        (W₁.map Sum.inl ++ (x :: W₂).map Sum.inl)) :
    pendantVertex o (fun e => X (he.edgeMap e))
        (hollowVertex Z (extendedEraseVertex hc₂ hd (fun b e => signed b (X e))
          (legPairing (chordOrientation he hflip o u) X (Sum.inr false)) ψ) (M.face u) ≫
            eqToHom p) ≫ eqToHom e =
      pendantPair he hflip X ψ p₁ p₂ := by
  have hA : ∀ y, leg M o (fun e => X (he.edgeMap e)) y =
      leg M₂ (chordOrientation he hflip o u) X (Sum.inl y) := fun y =>
    congrArg (fun e => signed (o.1 y) (X e)) (he.edgeMap_edge y)
  have hK₁ : (walk M₂ (Sum.inr false)).tail.map id = Sum.inl u :: W₁.map Sum.inl := by
    rw [hwF]
    simp
  have hK₂ : (walk M₂ (M₂.flip (Sum.inr false))).tail.map id =
      (x :: W₂).map Sum.inl ++ [Sum.inl (M.flip u)] := by
    rw [hflip, hwT]
    simp
  have hnew : Sum.inl (base.1 (M.face u)) = (M₂.rot⁻¹ * M₂.flip) (Sum.inr false) := by
    rw [← faceMap_face_chord he hwF]
    exact hc₂.new_faceMap
  have p₂' : boundaryWord M₂ (chordOrientation he hflip o u) (splitFirstSide he base.1) X
      (M₂.face (M₂.flip (Sum.inr false))) =
    listObj (leg M₂ (chordOrientation he hflip o u) X)
      (Sum.inr true :: ((x :: W₂).map Sum.inl ++ [Sum.inl (M.flip u)])) := by
    rw [hflip]
    exact p₂
  obtain ⟨q, hq⟩ := extendedEraseVertex_eq_contract_map hc₂ hd (fun _ => rfl) ψ hnew
    (κ := id) (fun _ => rfl) (u := Sum.inr false) (w := Sum.inr true) rfl hflip hK₁ hK₂
    (ev := pairTo (chordOrientation he hflip o u) X (Sum.inr true) (Sum.inr false))
    (by rw [← pairTo_flip]
        simp only [pairTo_of_eq _ _ (hflip.symm : Sum.inr true = M₂.flip (Sum.inr false)),
          pairTo_of_eq _ _ (rfl : M₂.flip (Sum.inr false) = _), eqToHom_trans_assoc])
    (p₁ := p₁) rfl
    (φ₂ := hollowVertex (fun f => Z (he.faceMap f)) ψ (M₂.face (Sum.inr true)) ≫ eqToHom p₂)
    (p₂ := p₂') (by
      have key : ∀ (a b : F₂) (_ : a = b) {T : C} (r : _ = T) (r' : _ = T),
          hollowVertex (fun f => Z (he.faceMap f)) ψ a ≫ eqToHom r =
            hollowVertex (fun f => Z (he.faceMap f)) ψ b ≫ eqToHom r' := by
        rintro a _ rfl T r r'
        rfl
      exact key _ _ (congrArg M₂.face hflip) _ _)
  simp only [eqToHom_refl, Category.id_comp] at hq
  refine turnList_contractLeg_close_map _ hA _ _ _ ((pairTo_flip o _ u).symm.trans
    (pairTo_map (M := M₂) (o := chordOrientation he hflip o u) (X := X)
      (X' := fun e => X (he.edgeMap e)) he.injective he.flip_apply (fun _ => rfl)
      (fun y => congrArg X (he.edgeMap_edge y)) _ _)) _ _ _ (p.symm.trans q) ?_ e
  rw [Category.assoc, eqToHom_trans]
  exact hq

variable (hv : M₂.IsVertexErasure M₁ ι₁ (Sum.inr true))
  (hrt : M₂.rot (Sum.inr true) = Sum.inl u) (hy₁ : ι₁ y₁ = Sum.inr false)
  {o₁ : Orientation M₁} {o' : Orientation M'} {base₁ : F₁ → D₁} {base₃ : F₂ → D ⊕ Bool}
  {base' : F' → D'} (hc : EraseCompatible M₁ M' ι₂ y₁ o₁ o' base₁ base')
  (hb₃ : ∀ f, f ≠ M₂.face (Sum.inr true) → base₃ f = splitFirstSide he base.1 f)
  (hbT : base₃ (M₂.face (Sum.inr true)) = Sum.inl (M.flip u))
  (hbo : ∀ f, base₃ (M₂.face (ι₁ (base₁ f))) = ι₁ (base₁ f))
  (ho₁ : ∀ y, o₁.1 y = (chordOrientation he hflip o u).1 (ι₁ y))
  {Z₁ : F₁ → Option (Center C)} {Z' : F' → Option (Center C)}
  (hZ₁ : ∀ f, Z (he.faceMap (M₂.face (ι₁ (base₁ f)))) = Z₁ f)
  (hZ' : ∀ f, Z₁ f = Z' (hc.1.faceMap f)) (hd' : Z' (hc.1.faceMap (M₁.face y₁)) = none)
  (hB : ∀ f, M₂.face (splitFirstSide he base.1 f) = M₂.face (base₃ f))
  (hBY : ∀ f, Z (he.faceMap f) ≠ none → splitFirstSide he base.1 f = base₃ f)

include hwF hwT hrt hy₁ hb₃ hbT hd in
/-- **The vertex left in the 2-cell of the pendant.** -/
theorem hollowVertex_pendantRemoval
    {g : F'} (hg : ι₂ (base' g) = (M₁.rot⁻¹ * M₁.flip) y₁) :
    ∃ w, hollowVertex Z' (extendedEraseVertex hc hd'
        (fun s e => signed s (eraseVertexColour M₂ ι₁ (Sum.inr true) o₁ X e))
        (legPairing o₁ (eraseVertexColour M₂ ι₁ (Sum.inr true) o₁ X) y₁)
        fun f => eqToHom (congrArg discSource (hZ' f)).symm ≫
          restrictVertices hZ₁ (fun f => discTurn M₂ (leg M₂ (chordOrientation he hflip o u) X)
              (hB f) (Z (he.faceMap f)) (hBY f) (ψ f)) f ≫
            (wordIso hv ho₁ hbo X f).hom) g =
      pendantPair he hflip X ψ p₁ p₂ ≫ eqToHom w := by
  have hm := isMerged_chord hflip hy₁
  have hfy : ι₁ (M₁.flip y₁) = Sum.inl (M.flip u) := apply_flip_merged he hflip hv hrt hy₁
  have hF₁ : M₂.face (ι₁ y₁) = M₂.face (Sum.inr false) := by rw [hy₁]
  have hF₂ : M₂.face (ι₁ (M₁.flip y₁)) = M₂.face (Sum.inr true) := by
    rw [hfy, face_inl_last hwT]
  have hneFT : M₂.face (Sum.inr false) ≠ M₂.face (Sum.inr true) := hflip ▸ he.face_ne
  have hw₁ : walk M₂ (ι₁ y₁) = Sum.inr false :: Sum.inl u :: W₁.map Sum.inl := by
    rw [hy₁, hwF]
    rfl
  have hw₂ : walk M₂ (ι₁ (M₁.flip y₁)) =
      Sum.inl (M.flip u) :: Sum.inr true :: (x :: W₂).map Sum.inl := by
    rw [hfy, walk_inl_last hwT]
  have hs₁ : base₃ (M₂.face (ι₁ y₁)) = ι₁ y₁ := by
    rw [hF₁, hb₃ _ hneFT, splitFirstSide_face, hy₁]
  have hs₂ : base₃ (M₂.face (ι₁ (M₁.flip y₁))) = ι₁ (M₁.flip y₁) := by rw [hF₂, hbT, hfy]
  obtain ⟨w, hw⟩ := exists_eraseVertex_merged hv ho₁ hbo hc hm hZ₁ hZ' hd' X
    (fun f => discTurn M₂ (leg M₂ (chordOrientation he hflip o u) X) (hB f) (Z (he.faceMap f))
      (hBY f) (ψ f)) hg hw₁ hw₂
    (congrArg (listObj _) ((congrArg (walk M₂) hs₁).trans hw₁))
    (congrArg (listObj _) ((congrArg (walk M₂) hs₂).trans hw₂))
  refine ⟨w, hw.trans (congrArg (fun v => (v ≫ _) ≫ eqToHom w) ?_)⟩
  have hnT : Z (he.faceMap (M₂.face (Sum.inr true))) = none := by
    rw [← hd]
    exact congrArg Z ((he.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr (congrArg M₂.face hflip.symm),
      Or.inl rfl⟩))
  have hwT₂ : walk M₂ (splitFirstSide he base.1 (M₂.face (Sum.inr true))) =
      (Sum.inr true :: (x :: W₂).map Sum.inl) ++ [Sum.inl (M.flip u)] := by
    rw [← hflip, splitFirstSide_face_flip, hflip, hwT]
    simp
  have hwT₃ : walk M₂ (base₃ (M₂.face (Sum.inr true))) =
      [Sum.inl (M.flip u)] ++ (Sum.inr true :: (x :: W₂).map Sum.inl) := by
    rw [hbT, walk_inl_last hwT]
    rfl
  have key : ∀ (a b : F₂) (_ : a = b) {T : C} (r : _ = T) (r' : _ = T),
      hollowVertex (fun f => Z (he.faceMap f)) (fun f => discTurn M₂
          (leg M₂ (chordOrientation he hflip o u) X) (hB f) (Z (he.faceMap f)) (hBY f) (ψ f)) a ≫
          eqToHom r =
        hollowVertex (fun f => Z (he.faceMap f)) (fun f => discTurn M₂
          (leg M₂ (chordOrientation he hflip o u) X) (hB f) (Z (he.faceMap f)) (hBY f) (ψ f)) b ≫
          eqToHom r' := by
    rintro a _ rfl T r r'
    rfl
  refine congrArg₂ (nestContract _ _) ((key _ _ hF₁ _ ((congrArg (listObj _)
    (congrArg (walk M₂) (hb₃ _ hneFT))).trans p₁)).trans ?_) ?_
  · rw [hollowVertex_of_eq (Y := fun f => Z (he.faceMap f)) _ hd,
      hollowVertex_of_eq (Y := fun f => Z (he.faceMap f)) _ hd,
      discTurn_of_side_eq _ (hb₃ _ hneFT).symm]
    simp only [Category.assoc, eqToHom_trans]
  · exact (key _ _ hF₂ _ (congrArg (listObj _) hwT₃)).trans
      (hollowVertex_discTurn hB hBY hnT hwT₂ hwT₃ _ rfl)

include hwF hwT hrt hy₁ hb₃ hbT hd in
/-- **The vertices below are those of the graph with the pendant removed.** -/
theorem vertices_pendantRemoval
    (hc₂ : EraseCompatible M₂ M Sum.inl (Sum.inr false) (chordOrientation he hflip o u) o
      (splitFirstSide he base.1) base.1) {em : E' → E}
    (hM : HasMergedCell M M' (pendantDart ι₁ ι₂ u) o o' base.1 base' em
      (hc.1.faceMap (M₁.face y₁)) (W₁ ++ x :: W₂))
    (hg : Z' (hc.1.faceMap (M₁.face y₁)) = none)
    (hY' : ∀ f, f ≠ hc.1.faceMap (M₁.face y₁) →
      Z (M.face (pendantDart ι₁ ι₂ u (base' f))) = Z' f)
    (p : boundaryWord M o base.1 (fun e => X (he.edgeMap e)) (M.face u) =
      listObj (leg M o fun e => X (he.edgeMap e)) (u :: (W₁ ++ x :: W₂) ++ [M.flip u]))
    (f : F')
    (e : boundaryWord M' o' base' (fun e => X (he.edgeMap (em e))) f =
      boundaryWord M' o' base'
        (fun e => eraseVertexColour M₂ ι₁ (Sum.inr true) o₁ X (hc.1.edgeMap e)) f) :
    hM.vertices hg hY' (fun e => X (he.edgeMap e))
        (pendantVertex o (fun e => X (he.edgeMap e))
          (hollowVertex Z (extendedEraseVertex hc₂ hd (fun b e => signed b (X e))
            (legPairing (chordOrientation he hflip o u) X (Sum.inr false)) ψ) (M.face u) ≫
              eqToHom p))
        (extendedEraseVertex hc₂ hd (fun b e => signed b (X e))
          (legPairing (chordOrientation he hflip o u) X (Sum.inr false)) ψ) f ≫ eqToHom e =
      extendedEraseVertex hc hd'
        (fun s e => signed s (eraseVertexColour M₂ ι₁ (Sum.inr true) o₁ X e))
        (legPairing o₁ (eraseVertexColour M₂ ι₁ (Sum.inr true) o₁ X) y₁)
        (fun f => eqToHom (congrArg discSource (hZ' f)).symm ≫
          restrictVertices hZ₁ (fun f => discTurn M₂ (leg M₂ (chordOrientation he hflip o u) X)
              (hB f) (Z (he.faceMap f)) (hBY f) (ψ f)) f ≫
            (wordIso hv ho₁ hbo X f).hom) f := by
  have hA : ∀ y, leg M o (fun e => X (he.edgeMap e)) y =
      leg M₂ (chordOrientation he hflip o u) X (Sum.inl y) := fun y =>
    congrArg (fun e => signed (o.1 y) (X e)) (he.edgeMap_edge y)
  by_cases hf : f = hc.1.faceMap (M₁.face y₁)
  · subst hf
    have q₁ : boundaryWord M₂ (chordOrientation he hflip o u) (splitFirstSide he base.1) X
        (M₂.face (Sum.inr false)) = listObj (leg M₂ (chordOrientation he hflip o u) X)
          (Sum.inr false :: Sum.inl u :: W₁.map Sum.inl) :=
      congrArg (listObj _) (by rw [splitFirstSide_face, hwF]; rfl)
    have q₂ : boundaryWord M₂ (chordOrientation he hflip o u) (splitFirstSide he base.1) X
        (M₂.face (Sum.inr true)) = listObj (leg M₂ (chordOrientation he hflip o u) X)
          (Sum.inr true :: ((x :: W₂).map Sum.inl ++ [Sum.inl (M.flip u)])) :=
      congrArg (listObj _) (by rw [← hflip, splitFirstSide_face_flip, hflip, hwT]; simp)
    obtain ⟨w, hw⟩ := hollowVertex_pendantRemoval he hflip hwF hwT hd X ψ q₁ q₂
      hv hrt hy₁ hc hb₃ hbT hbo ho₁ hZ₁ hZ' hd' hB hBY hc.new_faceMap
    rw [← cancel_epi (eqToHom (discSource_eq_unit hg).symm), ← hollowVertex_of_eq _ hg,
      ← Category.assoc, ← hollowVertex_of_eq _ hg, hw,
      ← pendantVertex_eraseEdge he hflip hwF hwT hd X ψ q₁ q₂ hc₂ p
        (listObj_eq_of_map hA (by simp))]
    have key : ∀ {A B B' T : C} {f : 𝟙_ C ⟶ A} {v : 𝟙_ C ⟶ B} {q : B = A}
        (_ : v ≫ eqToHom q = f) (a : A = B') (b : B' = T) (c : B = T),
        v ≫ eqToHom c = (f ≫ eqToHom a) ≫ eqToHom b := by
      intro A B B' T f v q h a b c
      subst h q
      simp
    rw [Category.assoc, eqToHom_trans]
    refine (key (hM.hollowVertex_vertices hg hY' _ _ _) ?_ rfl _).trans ?_
    · exact (listObj_eq_of_map hA (by simp)).trans w
    · simp only [Category.assoc, eqToHom_trans]
  · have hold : ι₂ (base' f) ≠ (M₁.rot⁻¹ * M₁.flip) y₁ := fun h =>
      hf (hc.eq_faceMap_of_new f h)
    obtain ⟨hb, hfu, hbw, -⟩ := pendant_old he hflip hwF hwT hv hrt hy₁ hc hb₃ hbo hold
    set w := pendantDart ι₁ ι₂ u (base' f)
    have hw : ι₁ (ι₂ (base' f)) = Sum.inl w := apply_pendantDart (u := u) hv hy₁ hc _
    have hnew₂ : Sum.inl (base.1 (M.face w)) ≠ (M₂.rot⁻¹ * M₂.flip) (Sum.inr false) := by
      intro h
      rw [faceStep_eq_of_walk_eq_cons (L := W₁.map Sum.inl) hwF, hbw] at h
      exact hfu (congrArg M.face (Sum.inl.inj h))
    have hneT : M₂.face (Sum.inl w) ≠ M₂.face (Sum.inr true) := fun h => by
      refine hfu ?_
      rw [← he.faceMap_face, h, ← faceMap_face_chord he hwF]
      exact (he.faceMap_eq_iff _ _).2
        (Or.inr ⟨Or.inr (congrArg M₂.face hflip.symm), Or.inl rfl⟩)
    have hside : splitFirstSide he base.1 (M₂.face (ι₁ (base₁ (M₁.face (ι₂ (base' f)))))) =
        base₃ (M₂.face (ι₁ (base₁ (M₁.face (ι₂ (base' f)))))) := by
      rw [hb, hw, hb₃ _ hneT]
    obtain ⟨eB, hbl⟩ := exists_blockMap_legIso_eq_eqToHom (o := chordOrientation he hflip o u)
      hv ho₁ X (walk M₁ (base₁ (M₁.face (ι₂ (base' f))))) fun z hz => by
        rw [← hc.map_walk_old f hold, List.mem_map] at hz
        obtain ⟨z, -, rfl⟩ := hz
        exact isMerged_pendant hflip hv hy₁ hc z
    simp only [hM.vertices_of_ne hg hY' _ _ _ hf, extendedEraseVertex, dif_neg hold,
      dif_neg (show ¬ Sum.inl (base.1 (M.face (pendantDart ι₁ ι₂ u (base' f)))) = _ from hnew₂),
      restrictVertices, discTurn_of_side_eq _ hside, wordIso, Iso.trans_hom,
      blockIso_hom, hbl, castIso, eqToIso.hom, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]
    have hface : M₂.face (Sum.inl (base.1 (M.face w))) =
        M₂.face (ι₁ (base₁ (M₁.face (ι₂ (base' f))))) := by rw [hbw, hb, hw]
    have key : ∀ (a b : F₂) (_ : a = b) {S T : C} (r : S = discSource (Z (he.faceMap a)))
        (r' : S = discSource (Z (he.faceMap b))) (q : _ = T) (q' : _ = T),
        eqToHom r ≫ ψ a ≫ eqToHom q = eqToHom r' ≫ ψ b ≫ eqToHom q' := by
      rintro a _ rfl S T r r' q q'
      rfl
    exact key _ _ hface _ _ _ _

end Vertices

variable (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}

section Nets

variable {V₂ E₂ F₂ D₁ V₁ E₁ F₁ D' V' E' F' : Type t} [Finite D₁] [Finite D']
  {M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂}
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M' : CombinatorialMapB D' V' E' F'}
  {ι₁ : D₁ → D ⊕ Bool} {ι₂ : D' → D₁} {y₁ : D₁} {u x : D} {W₁ W₂ : List D}
  (he : M₂.IsEdgeErasure M Sum.inl (Sum.inr false))
  (hflip : M₂.flip (Sum.inr false) = Sum.inr true)
  (hwF : walk M₂ (Sum.inr false) = Sum.inr false :: (u :: W₁).map Sum.inl)
  (hwT : walk M₂ (Sum.inr true) = Sum.inr true :: (x :: W₂ ++ [M.flip u]).map Sum.inl)
  (hv : M₂.IsVertexErasure M₁ ι₁ (Sum.inr true))
  (hrt : M₂.rot (Sum.inr true) = Sum.inl u) (hy₁ : ι₁ y₁ = Sum.inr false)
  {o₁ : Orientation M₁} {o' : Orientation M'} {base₁ : F₁ → D₁} {base₃ : F₂ → D ⊕ Bool}
  {base' : F' → D'} (hc : EraseCompatible M₁ M' ι₂ y₁ o₁ o' base₁ base')
  (hb₃ : ∀ f, f ≠ M₂.face (Sum.inr true) → base₃ f = splitFirstSide he base.1 f)
  (hbT : base₃ (M₂.face (Sum.inr true)) = Sum.inl (M.flip u))
  (hbo : ∀ f, base₃ (M₂.face (ι₁ (base₁ f))) = ι₁ (base₁ f))
  (hbase₁ : ∀ f, M₁.face (base₁ f) = f)
  (ho₁ : ∀ y, o₁.1 y = (chordOrientation he hflip o u).1 (ι₁ y))
  {Z : F → Option (Center C)} (hd : Z (he.faceMap (M₂.face (Sum.inr false))) = none)
  {Z₁ : F₁ → Option (Center C)} {Z' : F' → Option (Center C)}
  (hZ₁ : ∀ f, Z (he.faceMap (M₂.face (ι₁ (base₁ f)))) = Z₁ f)
  (hZ' : ∀ f, Z₁ f = Z' (hc.1.faceMap f)) (hd' : Z' (hc.1.faceMap (M₁.face y₁)) = none)
  (hB : ∀ f, M₂.face (splitFirstSide he base.1 f) = M₂.face (base₃ f))
  (hBY : ∀ f, Z (he.faceMap f) ≠ none → splitFirstSide he base.1 f = base₃ f)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
include hwF hwT hrt hy₁ hb₃ hbT hd in
/-- **The value of the three moves on a graph with the chord.** -/
theorem extendedNets_pendantRemoval
    (hc₂ : EraseCompatible M₂ M Sum.inl (Sum.inr false) (chordOrientation he hflip o u) o
      (splitFirstSide he base.1) base.1) {em : E' → E}
    (hM : HasMergedCell M M' (pendantDart ι₁ ι₂ u) o o' base.1 base' em
      (hc.1.faceMap (M₁.face y₁)) (W₁ ++ x :: W₂))
    (hg : Z' (hc.1.faceMap (M₁.face y₁)) = none)
    (hY' : ∀ f, f ≠ hc.1.faceMap (M₁.face y₁) →
      Z (M.face (pendantDart ι₁ ι₂ u (base' f))) = Z' f) (X : E₂ → C)
    (ψ : ∀ f, discSource (Z (he.faceMap f)) ⟶
      boundaryWord M₂ (chordOrientation he hflip o u) (splitFirstSide he base.1) X f)
    (p : boundaryWord M o base.1 (fun e => X (he.edgeMap e)) (M.face u) =
      listObj (leg M o fun e => X (he.edgeMap e)) (u :: (W₁ ++ x :: W₂) ++ [M.flip u])) :
    extendedEraseEdgeNet k hc hd'
        (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ' f)).symm)
          (extendedEraseVertexNet k hv ho₁ hbo hbase₁ hZ₁
            (extendedRebase k (chordOrientation he hflip o u) hB hBY
              (extendedMk k M₂ (chordOrientation he hflip o u) (splitFirstSide he base.1)
                (fun f => Z (he.faceMap f)) X ψ)))) =
      extendedMk k M' o' base' Z' (fun e => X (he.edgeMap (em e)))
        (hM.vertices hg hY' (fun e => X (he.edgeMap e))
          (pendantVertex o (fun e => X (he.edgeMap e))
            (hollowVertex Z (extendedEraseVertex hc₂ hd (fun b e => signed b (X e))
              (legPairing (chordOrientation he hflip o u) X (Sum.inr false)) ψ) (M.face u) ≫
                eqToHom p))
          (extendedEraseVertex hc₂ hd (fun b e => signed b (X e))
            (legPairing (chordOrientation he hflip o u) X (Sum.inr false)) ψ)) := by
  rw [extendedRebase_mk, extendedEraseVertexNet_mk, extendedPrecomp_mk, extendedEraseEdgeNet_mk]
  refine (extendedMk_eq_extendedMk_of_eqToHom k _ (funext fun e => ?_) _ _ fun f e => ?_).symm
  · obtain ⟨z, rfl⟩ := M'.edge_surjective e
    rw [hM.edge_eq, hc.1.edgeMap_edge, eraseVertexColour_edge_of_isMerged_eq_false hv X
      (isMerged_pendant hflip hv hy₁ hc z), apply_pendantDart (u := u) hv hy₁ hc,
      he.edgeMap_edge]
  · exact vertices_pendantRemoval he hflip hwF hwT hd X ψ hv hrt hy₁ hc hb₃ hbT hbo ho₁ hZ₁ hZ'
      hd' hB hBY hc₂ hM hg hY' p f e

end Nets

/-- **An edge with a free end is removed.** -/
theorem exists_pendantRemoval
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {u : D} {W : List D} (hY : Y (M.face u) = none) (hbase : base.1 (M.face u) = u)
    (hw : walk M u = u :: W ++ [M.flip u]) (hu : M.edge u ∉ Γ)
    (hW : ∃ x ∈ W, M.vert x ≠ M.vert (M.flip u)) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
      (Y' : F' → Option (Center C)) (ι : D' → D) (em : E' → E) (g : F')
      (hM : HasMergedCell M M' ι o o' base.1 base'.1 em g W)
      (hg : leftDualColours Y' g = none)
      (hY' : ∀ f, f ≠ g →
        leftDualColours Y (M.face (ι (base'.1 f))) = leftDualColours Y' f)
      (L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M' o' base'.1 (leftDualColours Y')),
      Set.range ι = {u, M.flip u}ᶜ ∧
      (∀ f, f ≠ g → M.face (ι (base'.1 f)) ≠ M.face u) ∧
      (∀ (X : E → C) (ψ : ∀ f, discSource (leftDualColours Y f) ⟶ boundaryWord M o base.1 X f)
        (p : boundaryWord M o base.1 X (M.face u) = listObj (leg M o X) (u :: W ++ [M.flip u])),
        L (extendedMk k M o base.1 (leftDualColours Y) X ψ) =
          extendedMk k M' o' base'.1 (leftDualColours Y') (fun e => X (em e))
            (hM.vertices hg hY' X (pendantVertex o X
              (hollowVertex (leftDualColours Y) ψ (M.face u) ≫ eqToHom p)) ψ)) ∧
      PassesBands k C M o base Y Γ M' o' base' Y' ι 1 L := by
  classical
  obtain ⟨V₂, E₂, F₂, M₂, W₁, W₂, x, rfl, he, hflip, hru, hrt, hvne, hwF, hwT⟩ :=
    exists_pendantChord hw hW
  have hnew := faceMap_face_chord he hwF
  have hc₂ := eraseCompatible_chord he hflip hwF hbase o
  set o₂ := chordOrientation he hflip o u
  let base₂ : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨splitFirstSide he base.1, face_splitFirstSide he base.2⟩
  have hd₂ : Y (he.faceMap (M₂.face (Sum.inr false))) = none := by rw [hnew, hY]
  have hnT : Y (he.faceMap (M₂.face (Sum.inr true))) = none := by
    rw [← hflip, hc₂.faceMap_face_flip]
    exact hd₂
  -- the other first sides
  let base₃ : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨Function.update base₂.1 (M₂.face (Sum.inr true)) (Sum.inl (M.flip u)), fun f => by
      by_cases h : f = M₂.face (Sum.inr true)
      · rw [h, Function.update_self, face_inl_last hwT]
      · rw [Function.update_of_ne h, base₂.2]⟩
  have hb₃ : ∀ f, f ≠ M₂.face (Sum.inr true) → base₃.1 f = base₂.1 f := fun f h =>
    Function.update_of_ne h _ _
  have hbT : base₃.1 (M₂.face (Sum.inr true)) = Sum.inl (M.flip u) :=
    Function.update_self (f := base₂.1) (M₂.face (Sum.inr true)) (Sum.inl (M.flip u))
  have hbF : base₃.1 (M₂.face (Sum.inr false)) = Sum.inr false := by
    rw [hb₃ _ (hflip ▸ he.face_ne)]
    exact splitFirstSide_face he
  have hbY : ∀ f, Y (he.faceMap f) ≠ none → base₂.1 f = base₃.1 f := fun f hf =>
    (hb₃ f fun h => hf (h ▸ hnT)).symm
  -- the vertex erased
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, ι₁, hv⟩ := M₂.exists_isVertexErasure (d := Sum.inr true)
    (by rw [hrt, hru]) (by rw [hrt]; exact Sum.inl_ne_inr)
    (by rw [hrt, ← hflip, M₂.flip_flip]; exact Sum.inl_ne_inr)
  obtain ⟨y₁, hy₁⟩ := hv.exists_eq (y := Sum.inr false) (by simp)
    (by rw [hrt]; exact Sum.inr_ne_inl)
  have hrange : ∀ f, ∃ y, ι₁ y = base₃.1 f := fun f => by
    by_cases h : f = M₂.face (Sum.inr true)
    · rw [h, hbT]
      exact hv.exists_eq Sum.inl_ne_inr
        (by rw [hrt]; exact fun e => M.flip_ne u (Sum.inl.inj e))
    rw [hb₃ f h]
    by_cases h' : f = M₂.face (Sum.inr false)
    · exact ⟨y₁, by rw [hy₁, h']; exact (splitFirstSide_face he).symm⟩
    refine hv.exists_eq (fun e => h (by rw [← base₂.2 f, e])) ?_
    rw [hrt]
    exact fun e => h' (by rw [← base₂.2 f, e, face_inl_first hwF])
  choose pre hpre using hrange
  let base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f} := ⟨fun f => pre (hv.faceEquiv f),
    fun f => hv.faceEquiv.injective (by rw [hv.faceEquiv_face, hpre, base₃.2])⟩
  have hbo : ∀ f, base₃.1 (M₂.face (ι₁ (base₁.1 f))) = ι₁ (base₁.1 f) := fun f => by
    simp only [base₁, hpre, base₃.2]
  let o₁ : Orientation M₁ := ⟨fun y => o₂.1 (ι₁ y), fun y => by
    have hfm : M₂.flip (Sum.inr true) = Sum.inr false := by rw [← hflip, M₂.flip_flip]
    show o₂.1 (ι₁ (M₁.flip y)) = !o₂.1 (ι₁ y)
    by_cases h₁ : ι₁ y = Sum.inr false
    · rw [hv.flip_apply_flip y (h₁.trans hfm.symm), hrt, ← he.flip_apply, h₁]
      exact o.2 u
    by_cases h₂ : ι₁ y = M₂.flip (Sum.inl u)
    · rw [hv.flip_apply_flip_rot y (by rw [hrt, h₂]), hfm, h₂, ← he.flip_apply]
      show o.1 u = !o.1 (M.flip u)
      rw [o.2, Bool.not_not]
    rw [hv.flip_apply y (fun h => h₁ (h.trans hfm)) (fun h => h₂ (h.trans (by rw [hrt])))]
    exact o₂.2 _⟩
  -- the merged edge erased
  have hfy := apply_flip_merged he hflip hv hrt hy₁
  obtain ⟨D', V', E', F', _, M', ι₂, hE⟩ := M₁.exists_isEdgeErasure (d := y₁)
    (fun h => hvne (by rw [← hy₁, ← hfy]; exact (hv.vert_eq_iff _ _).1 h))
    (fun h => (hflip ▸ he.face_ne : M₂.face (Sum.inr false) ≠ M₂.face (Sum.inr true))
      (by
        rw [← face_inl_last hwT, ← hy₁, ← hfy]
        exact (hv.face_eq_iff _ _).1 h))
  have hb₁ : base₁.1 (M₁.face y₁) = y₁ := hv.injective (by
    simp only [base₁, hv.faceEquiv_face, hpre]
    rw [hy₁, hbF])
  have hb₁' : base₁.1 (M₁.face (M₁.flip y₁)) = M₁.flip y₁ := hv.injective (by
    simp only [base₁, hv.faceEquiv_face, hpre]
    rw [hfy, face_inl_last hwT, hbT])
  obtain ⟨b', hc⟩ := exists_eraseCompatible hE o₁ base₁.2 hb₁ hb₁'
  let Y₁ : F₁ → Option (Center C) := fun f => Y (he.faceMap (M₂.face (ι₁ (base₁.1 f))))
  let Y' : F' → Option (Center C) := fun f => Y₁ (M₁.face (ι₂ (b' f)))
  have hn₁ : ∀ f, (f = M₁.face y₁ ∨ f = M₁.face (M₁.flip y₁)) → Y₁ f = none := by
    rintro f (rfl | rfl)
    · simp only [Y₁, hb₁, hy₁, hd₂]
    · simp only [Y₁, hb₁', hfy, face_inl_last hwT, hnT]
  have hY₁ : ∀ f, Y₁ f = Y' (hc.1.faceMap f) := fun f => by
    rcases (hc.1.faceMap_eq_iff _ _).1 (hc.faceMap_face_base' (hc.1.faceMap f))
      with h | ⟨h₁, h₂⟩
    · exact congrArg Y₁ h.symm
    · exact (hn₁ f h₂).trans (hn₁ _ h₁).symm
  have hd₁ : Y' (hc.1.faceMap (M₁.face y₁)) = none := (hY₁ _).symm.trans (hn₁ _ (Or.inl rfl))
  -- the spines
  let Γ₂ : Set E₂ := he.edgeMap '' Γ
  let Γ₁ : Set E₁ := {e | ∃ y, M₁.edge y = e ∧ M₂.edge (ι₁ y) ∈ Γ₂}
  have hdΓ : M₂.edge (Sum.inr false) ∉ Γ₂ := by
    rintro ⟨e, -, he'⟩
    exact (he.range_edgeMap ▸ (⟨e, rfl⟩ : he.edgeMap e ∈ Set.range he.edgeMap) :
      he.edgeMap e ∈ ({M₂.edge (Sum.inr false)}ᶜ : Set E₂)) he'
  have hdΓ' : M₂.edge (Sum.inr true) ∉ Γ₂ := by rwa [← hflip, M₂.edge_flip_eq]
  have huΓ : M₂.edge (M₂.rot (Sum.inr true)) ∉ Γ₂ := by
    rw [hrt, ← he.edgeMap_edge]
    exact fun h => hu (he.edgeMap_injective.mem_set_image.1 h)
  have hΓ₁ : ∀ y, M₁.edge y ∈ Γ₁ ↔ M₂.edge (ι₁ y) ∈ Γ₂ := fun y => by
    refine ⟨fun ⟨y', e, hy'⟩ => ?_, fun h => ⟨y, rfl, h⟩⟩
    rcases (hv.edge_eq_iff _ _).1 e with e | ⟨e | e, -⟩
    · exact e ▸ hy'
    · exact absurd (e ▸ hy') hdΓ'
    · exact absurd (e ▸ hy') huΓ
  have hy₁Γ : M₁.edge y₁ ∉ Γ₁ := fun h => hdΓ (by have := (hΓ₁ y₁).1 h; rwa [hy₁] at this)
  -- the maps
  have PE := passesBands_eraseEdge_symm (k := k) (base := base₂) (base' := base) hc₂ hd₂
    (Γ' := Γ) (r := Sum.elim id fun _ => u) (fun _ => rfl) hu (by rw [hflip]; exact hu)
  have PB := BandMoves.rebase (k := k) (base := base₂) (base₂ := base₃)
    (Y := fun f => Y (he.faceMap f)) o₂ Γ₂ hbY
  have PV := BandMoves.eraseVertex (k := k) (o := o₂) (o' := o₁) (base := base₃) (base' := base₁)
    (Y := fun f => Y (he.faceMap f)) (Y' := Y₁) (Γ' := Γ₁) hv (fun _ => rfl) hbo (fun _ => rfl)
    hdΓ' huΓ hΓ₁
  have PG := BandMoves.eraseEdge (k := k) (base := base₁) (base' := ⟨b', hc.2.2.2.2.1⟩)
    (Γ' := hc.1.edgeMap ⁻¹' Γ₁) hc hY₁ hd₁ hy₁Γ fun _ => Iff.rfl
  have P := PE.trans (Γ' := Γ₂) (fun y => ?_) ((PB.trans (PV.trans PG)).passesBands hdim)
  swap
  · by_cases hy : y ∈ Set.range (Sum.inl : D → D ⊕ Bool)
    · obtain ⟨z, rfl⟩ := hy
      rw [← he.edgeMap_edge]
      exact he.edgeMap_injective.mem_set_image
    · rcases he.mem_of_notMem_range hy with rfl | rfl
      · exact iff_of_false hdΓ hu
      · rw [M₂.edge_flip_eq, hflip]
        exact iff_of_false hdΓ hu
  have hd₂' := leftDualColours_faceMap_face hc₂ Y hd₂
  have hg : leftDualColours Y' (hc.1.faceMap (M₁.face y₁)) = none :=
    leftDualColours_faceMap_face hc Y' hd₁
  have hM := hasMergedCell_pendant he hflip hwF hwT hv hrt hy₁ hc hb₃ hbo fun _ => rfl
  have hold := fun (f : F') (hf : f ≠ hc.1.faceMap (M₁.face y₁)) =>
    pendant_old he hflip hwF hwT hv hrt hy₁ hc hb₃ hbo
      fun e => hf (hc.eq_faceMap_of_new f e)
  have hY' : ∀ f, f ≠ hc.1.faceMap (M₁.face y₁) →
      Y (M.face (pendantDart ι₁ ι₂ u (b' f))) = Y' f := fun f hf => by
    show _ = Y (he.faceMap (M₂.face (ι₁ (base₁.1 (M₁.face (ι₂ (b' f)))))))
    rw [(hold f hf).1, apply_pendantDart (u := u) hv hy₁ hc, he.faceMap_face]
  refine ⟨D', V', E', F', inferInstance, M', _, ⟨b', hc.2.2.2.2.1⟩, Y',
    pendantDart ι₁ ι₂ u, _, _, hM, hg,
    fun f hf => congrArg (fun y => (y : Option (DrinfeldCenter C)).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY' f hf),
    _, range_pendantDart he hflip hv hrt hy₁ hc, fun f hf => (hold f hf).2.1,
    fun X ψ p => ?_, P⟩
  -- the graph with the chord
  obtain ⟨X₂, rfl, c, m, hmc, -⟩ := exists_section hc₂ X
  obtain ⟨ψ₂, rfl⟩ : ∃ ψ₂, extendedEraseVertex hc₂ hd₂' (fun b e => signed b (X₂ e))
      (legPairing o₂ X₂ (Sum.inr false)) ψ₂ = ψ :=
    ⟨_, eq_of_heq (Sigma.mk.inj_iff.1
      (extendedEraseEdgeGraph_addVertex hc₂ hd₂' X₂ c m hmc ψ)).2⟩
  have hback : (eraseEdgeNetEquiv k hc₂ hd₂').symm (extendedMk k M o base.1 (leftDualColours Y)
      (fun e => X₂ (he.edgeMap e)) (extendedEraseVertex hc₂ hd₂' (fun b e => signed b (X₂ e))
        (legPairing o₂ X₂ (Sum.inr false)) ψ₂)) =
      extendedMk k M₂ o₂ base₂.1 (fun f => leftDualColours Y (he.faceMap f)) X₂ ψ₂ :=
    (LinearEquiv.symm_apply_eq (eraseEdgeNetEquiv k hc₂ hd₂')).2
      (extendedEraseEdgeNet_mk k hc₂ hd₂' X₂ ψ₂).symm
  refine (LinearMap.comp_apply _ _ _).trans ((congrArg _ hback).trans ?_)
  exact extendedNets_pendantRemoval k he hflip hwF hwT hv hrt hy₁ hc hb₃ hbT hbo base₁.2
    (fun _ => rfl) hd₂' (Z₁ := leftDualColours Y₁) (fun _ => rfl)
    (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY₁ f))
    (leftDualColours_faceMap_face hc Y' hd₁) (fun f => (base₂.2 f).trans (base₃.2 f).symm)
    (base_eq_of_leftDualColours_ne_none _ hbY) hc₂ hM hg
    (fun f hf => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY' f hf)) X₂ ψ₂ p

end ShortProofs.TuraevViroExtended
