/-
The vertices of a band with one more step of its plan carried out.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandVertices

/-!
# The merged vertices, step by step

A turn of a plan turns the vertex of the merged 2-cell, and merging one more 2-cell contracts that
vertex with the one of the 2-cell, as the erasure of an edge does.  This holds for any colours of
the edges.

* `TuraevViro.Excision.MergePlan.mergedVertices_turn`: a turn.
* `TuraevViro.Excision.MergePlan.mergedVertices_merge`: one more 2-cell.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

universe v u t s

noncomputable section

namespace TuraevViro.Excision.MergePlan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [RigidCategory C]
  [PivotalCategoryB C]
  {α : Type t} {J : Type s} {word : J → List α} {L : List α}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D} {emb : α → D} {cell : J → F}
  {Y : F → Option (Center C)}

section Turn

variable {L₁ L₂ : List α} {P : MergePlan word (L₁ ++ L₂)}
  (hQ : (P.turn L₁ L₂).IsBand M base emb cell)
  {M' : CombinatorialMapB D' V' E' F'} {b b' : F' → D'} {ι : D' → D} {f₀ : F'}
  {keep : F' → F} {em : E' → E} (h' : P.IsMerged M base emb cell M' b ι f₀ keep em)
  (h : (P.turn L₁ L₂).IsMerged M base emb cell M' b' ι f₀ keep em)
  {o' : Orientation M'} (ho : ∀ x, o'.1 x = o.1 (ι x)) {Y' : F' → Option (Center C)}
  (hY₀ : Y' f₀ = none) (hYk : ∀ f, f ≠ f₀ → Y' f = Y (keep f))

/-- A turn of the plan turns the merged vertex. -/
theorem mergedVertices_turn (hY' : ∀ f, Y' f ≠ none → b f = b' f)
    (hb : ∀ f, f ≠ f₀ → b f = b' f) (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f)) (f : F') :
    discWordTurn (leg M' o' fun e => X (em e)) ((h'.face_base f).trans (h.face_base f).symm)
        (Y' f) (hY' f) (mergedVertices ho hQ.of_turn h' Y hY₀ hYk X ψ f) =
      mergedVertices ho hQ h Y hY₀ hYk X ψ f := by
  by_cases hf : f = f₀
  · subst hf
    rw [discWordTurn_of_eq_none _ _ hY₀]
    simp only [mergedVertices, dite_true, Category.assoc, eqToHom_trans]
    rw [turnWalk_of_map (B := leg M o X) h.injective
      (A := fun x => signed (o.1 (emb x)) (X (M.edge (emb x)))) (fun _ => rfl)
      (h'.leg_eq ho X) _ (L₁ := L₁) (L₂ := L₂) rfl rfl h'.walk_merged
      h.walk_merged _ _ (h.word_merged ho X), Category.assoc, eqToHom_trans]
    rfl
  · rw [discWordTurn_of_side_eq _ (hb f hf)]
    simp only [mergedVertices, dif_neg hf, Category.assoc, eqToHom_trans]

end Turn

section Merge

variable {a : α} {j : J} {R₁ R₂ : List α} {b : α} {hw : word j = R₁ ++ b :: R₂}
  {P : MergePlan word (a :: L)} (hP : (MergePlan.merge j R₁ b R₂ hw P).IsBand M base emb cell)
  (hbase : ∀ f, M.face (base f) = f)
  {D₁ V₁ E₁ F₁ : Type t} [Finite D₁] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {base₁ base₂ : F₁ → D₁} {ι₁ : D₁ → D} {f₁ : F₁} {keep₁ : F₁ → F} {em₁ : E₁ → E}
  (h₁ : P.IsMerged M base emb cell M₁ base₁ ι₁ f₁ keep₁ em₁)
  (hv₁ : ∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (ι₁ x) = M.vert (ι₁ y))
  {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'} {ι : D' → D} {f₀ : F'}
  {keep : F' → F} {ι₂ : D' → D₁} {o₁ : Orientation M₁} {o' : Orientation M'}
  (ho₁ : ∀ x, o₁.1 x = o.1 (ι₁ x)) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hc : EraseCompatible M₁ M' ι₂ (base₁ f₁) o₁ o' base₂ base')
  (h : (MergePlan.merge j R₁ b R₂ hw P).IsMerged M base emb cell M' base' ι f₀ keep
    (fun e => em₁ (hc.1.edgeMap e)))
  (hY : ∀ i ∈ (MergePlan.merge j R₁ b R₂ hw P).faces, Y (cell i) = none)
  {Y' : F' → Option (Center C)} (hY₀ : Y' f₀ = none) (hYk : ∀ f, f ≠ f₀ → Y' f = Y (keep f))

include hbase hv₁ hY

/-- **Merging one more 2-cell contracts the merged vertex with that of the 2-cell.** -/
theorem mergedVertices_merge
    (hb₂ : ∀ g, g ≠ M₁.face (M₁.flip (base₁ f₁)) → base₂ g = base₁ g)
    (hnew : ι₂ (base' f₀) = (M₁.rot⁻¹ * M₁.flip) (base₁ f₁))
    (hold : ∀ f, f ≠ f₀ → keep₁ (M₁.face (ι₂ (base' f))) = keep f ∧
      M₁.face (ι₂ (base' f)) ≠ f₁ ∧ M₁.face (ι₂ (base' f)) ≠ M₁.face (M₁.flip (base₁ f₁)))
    (hY' : Y' (hc.1.faceMap (M₁.face (base₁ f₁))) = none)
    (hY₁₀ : Y' (hc.1.faceMap f₁) = none)
    (hY₁k : ∀ g, g ≠ f₁ → Y' (hc.1.faceMap g) = Y (keep₁ g))
    (hY₁r : ∀ g, Y' (hc.1.faceMap g) ≠ none → base₁ g = base₂ g) (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f)) (f : F') :
    discEraseVertex hc hY' (fun b e => signed b (X (em₁ e)))
        (legPairing o₁ (fun e => X (em₁ e)) (base₁ f₁))
        (fun g => discWordTurn (leg M₁ o₁ fun e => X (em₁ e))
          ((h₁.face_base g).trans (hc.face_base g).symm) (Y' (hc.1.faceMap g)) (hY₁r g)
          (mergedVertices ho₁ hP.of_merge h₁ Y (Y' := fun g => Y' (hc.1.faceMap g)) hY₁₀ hY₁k X ψ g))
        f =
      mergedVertices ho hP h Y hY₀ hYk X ψ f := by
  obtain ⟨ha, hbb, hne, hk, -, htA, htB, -⟩ := h₁.next_spoke hbase hP hv₁
  let Y₁ := fun g => Y' (hc.1.faceMap g)
  have hf₁ : M₁.face (base₁ f₁) = f₁ := h₁.face_base f₁
  have hF : hc.1.faceMap (M₁.face (base₁ f₁)) = f₀ := (hc.eq_faceMap_of_new f₀ hnew).symm
  have hY₁b : Y₁ (M₁.face (M₁.flip (base₁ f₁))) = none := by
    show Y' _ = none
    rw [hc.faceMap_face_flip]
    exact hY'
  by_cases hf : f = f₀
  · subst hf
    simp only [discEraseVertex, dif_pos hnew, eraseVertex, mergedVertices, dite_true,
      MergePlan.vertex]
    simp only [← Category.assoc]
    simp only [Category.assoc, eqToHom_trans]
    have hbv : bandVertices hP.of_merge Y X ψ =
        bandVertices hP Y X ψ := rfl
    generalize hφ₁ : P.vertex (fun x => o.1 (emb x)) (fun x => X (M.edge (emb x)))
      (bandVertices hP Y X ψ) = φ₁
    have hev : legPairing o₁ (fun e => X (em₁ e)) (base₁ f₁) =
        eqToHom (by
          simp only [leg, ho₁, h₁.edge_apply, ha, hbb]) ≫
          spokePairing (fun x => o.1 (emb x)) (fun x => X (M.edge (emb x))) a b := by
      have key : ∀ {s s' : Bool} {Z Z' : C} (hs : s = s') (hZ : Z = Z'),
          signedPairing s Z = eqToHom (by rw [hs, hZ]) ≫ signedPairing s' Z' := by
        intro s s' Z Z' hs hZ
        subst hs hZ
        simp
      have e₁ : emb b = M.flip (emb a) := (hP.flip_eq (a, b) List.mem_cons_self).symm
      have hab : o.1 (emb b) = !o.1 (emb a) ∧
          X (M.edge (emb b)) = X (M.edge (emb a)) := by
        exact ⟨by rw [e₁, o.2], by rw [e₁, M.edge_flip_eq]⟩
      rw [spokePairing, dif_pos hab]
      simp only [legPairing]
      rw [key (show o₁.1 (base₁ f₁) = o.1 (emb a) from
          (ho₁ _).trans (congrArg o.1 ha))
        (show X (em₁ (M₁.edge (base₁ f₁))) = X (M.edge (emb a)) by
          rw [h₁.edge_apply, ha])]
      simp
    have hψ₁ : discHollow Y₁ (fun g => discWordTurn (leg M₁ o₁ fun e => X (em₁ e))
          ((h₁.face_base g).trans (hc.face_base g).symm) (Y₁ g) (hY₁r g)
          (mergedVertices ho₁ hP.of_merge h₁ Y hY₁₀ hY₁k
            X ψ g))
        (M₁.face (base₁ f₁)) ≫
          (castIso (leg M₁ o₁ fun e => X (em₁ e)) hc.walk_face).hom =
        φ₁ ≫ eqToHom ((h₁.word_merged ho₁ X).trans
          (congrArg (listObj (leg M₁ o₁ fun e => X (em₁ e)))
            ((congrArg (walk M₁) (hc.2.2.1.symm)).trans hc.walk_face))) := by
      rw [discHollow, dif_pos (hY' : Y₁ (M₁.face (base₁ f₁)) = none),
        discWordTurn_of_side_eq _ (by rw [hc.2.2.1, hf₁] :
          (⟨base₁, h₁.face_base⟩ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}).1
            (M₁.face (base₁ f₁)) = base₂ (M₁.face (base₁ f₁)))]
      simp only [mergedVertices, dif_pos hf₁, hbv, hφ₁, castIso, eqToIso.hom, Category.assoc,
        eqToHom_trans]
    have hwg : (walk M₁ (base₁ (M₁.face (M₁.flip (base₁ f₁))))).map ι₁ = (word j).map emb :=
      (h₁.walk_kept _ hne).trans ((congrArg (fun f => walk M (base f)) hk).trans
        (hP.walk_eq j).symm)
    have hwg' : (walk M₁ (base₂ (M₁.face (M₁.flip (base₁ f₁))))).map ι₁ =
        (b :: (R₂ ++ R₁)).map emb := by
      rw [hc.walk_face_flip, List.map_cons, hbb, htB, List.map_cons]
    have hA₁ : ∀ x, leg M₁ o₁ (fun e => X (em₁ e)) x =
        leg M o X (ι₁ x) :=
      h₁.leg_eq ho₁ X
    have hW : listObj (fun x => signed (o.1 (emb x)) (X (M.edge (emb x))))
          (b :: (R₂ ++ R₁)) =
        listObj (leg M₁ o₁ fun e => X (em₁ e))
          (walk M₁ (base₂ (M₁.face (M₁.flip (base₁ f₁))))) :=
      (listObj_eq_of_map (P := leg M o X) (fun _ => rfl) hwg'.symm).trans
        (listObj_eq_of_map hA₁ rfl).symm
    have hψ₂ : discHollow Y₁ (fun g => discWordTurn (leg M₁ o₁ fun e => X (em₁ e))
          ((h₁.face_base g).trans (hc.face_base g).symm) (Y₁ g) (hY₁r g)
          (mergedVertices ho₁ hP.of_merge h₁ Y hY₁₀ hY₁k
            X ψ g))
        (M₁.face (M₁.flip (base₁ f₁))) ≫
          (castIso (leg M₁ o₁ fun e => X (em₁ e)) hc.walk_face_flip).hom =
        turnList (fun x => signed (o.1 (emb x)) (X (M.edge (emb x)))) R₁ (b :: R₂) hw
            (rfl : b :: (R₂ ++ R₁) = (b :: R₂) ++ R₁)
            (bandVertices hP Y X ψ j) ≫
          eqToHom (hW.trans (congrArg (listObj _) hc.walk_face_flip)) := by
      rw [discHollow, dif_pos hY₁b, discWordTurn_of_eq_none _ _ hY₁b]
      have hA : listObj (fun x => signed (o.1 (emb x)) (X (M.edge (emb x)))) (word j) =
          listObj (leg M₁ o₁ fun e => X (em₁ e))
            (walk M₁ (base₁ (M₁.face (M₁.flip (base₁ f₁))))) :=
        (listObj_eq_of_map (P := leg M o X) (fun _ => rfl) hwg.symm).trans
          (listObj_eq_of_map hA₁ rfl).symm
      have hjY : Y (cell j) = none := hY j List.mem_cons_self
      have hin : mergedVertices ho₁ hP.of_merge h₁ Y hY₁₀ hY₁k
            X ψ (M₁.face (M₁.flip (base₁ f₁))) ≫
              eqToHom (discWord_of_eq_none hY₁b _) =
          bandVertices hP Y X ψ j ≫ eqToHom hA := by
        simp only [mergedVertices, dif_neg hne, bandVertices, discHollow, dif_pos hjY,
          Category.assoc, eqToHom_trans]
        exact eqToHom_congr_family ψ hk _ _
      rw [hin, turnWalk_of_map (B := leg M o X) h₁.injective
        (A := fun x => signed (o.1 (emb x)) (X (M.edge (emb x)))) (fun _ => rfl)
        hA₁ _ hw (rfl : b :: (R₂ ++ R₁) = (b :: R₂) ++ R₁) hwg hwg' _ hA hW]
      simp only [castIso, eqToIso.hom, Category.assoc, eqToHom_trans]
    have key := contract_eq (B := leg M o X)
      (A := fun x => signed (o.1 (emb x)) (X (M.edge (emb x))))
      (fun _ => rfl) hA₁ ha hbb htA htB hev φ₁ _ hψ₁ hψ₂
      ((hc.listObj_new (fun b e => signed b (X (em₁ e))) f hnew).symm.trans
        (discWord_of_eq_none hY₀ _).symm)
      ((h.word_merged ho X).trans (discWord_of_eq_none hY₀ _).symm)
    simp only [Category.assoc] at key ⊢
    exact key
  · have hnf : ι₂ (base' f) ≠ (M₁.rot⁻¹ * M₁.flip) (base₁ f₁) := fun e => hf (by
      rw [hc.eq_faceMap_of_new f e, hF])
    obtain ⟨hkf, hn₁, hn₂⟩ := hold f hf
    simp only [discEraseVertex, dif_neg hnf, mergedVertices, dif_neg hf]
    rw [discWordTurn_of_side_eq _ (hb₂ _ hn₂).symm]
    simp only [dif_neg hn₁, Category.assoc, eqToHom_trans]
    exact eqToHom_congr_family ψ hkf _ _

end Merge

end TuraevViro.Excision.MergePlan
