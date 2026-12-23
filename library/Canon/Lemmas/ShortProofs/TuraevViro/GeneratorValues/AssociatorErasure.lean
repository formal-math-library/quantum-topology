/-
The evaluation of a tree sphere that arises by erasing an edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorEvaluation
import Canon.Lemmas.StringNet.EdgeAddErase
import Canon.Lemmas.StringNet.ExtendedEdgeErase
import Canon.Lemmas.StringNet.ExtendedRebase
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# A tree sphere with an edge erased

When erasing an edge leaves a tree sphere, its discs and their vertices are those of the
decomposition with the edge, so the evaluation is the vertex of the merged 2-cell followed by a
value computed on the darts of the decomposition with the edge.

## Main results

* `discTurn_of_side_eq`, `leafMate_congr_side`: the same first sides.
* `evalGraph_erase`: the evaluation.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- A vertex read from the same side is kept. -/
theorem discTurn_of_side_eq (A : D → C) {d d' : D} (e : d = d') (h : M.face d = M.face d')
    (y : Option (Center C)) (hy : y ≠ none → d = d') (ψ : discSource y ⟶ listObj A (walk M d)) :
    discTurn M A h y hy ψ = ψ ≫ eqToHom (by rw [e]) := by
  subst e
  cases y with
  | none => exact (turnWalk_self A h ψ).trans (Category.comp_id _).symm
  | some y => rfl

/-- The vertex of an ordinary 2-cell read from another side is turned. -/
theorem discTurn_of_eq_none (A : D → C) {d d' : D} (h : M.face d = M.face d')
    {y : Option (Center C)} (hy₀ : y = none) (hy : y ≠ none → d = d')
    (ψ : discSource y ⟶ listObj A (walk M d)) :
    discTurn M A h y hy ψ = eqToHom (discSource_eq_unit hy₀) ≫
      turnWalk M A h (eqToHom (discSource_eq_unit hy₀).symm ≫ ψ) := by
  subst hy₀
  exact ((Category.id_comp _).trans (congrArg (turnWalk M A h) (Category.id_comp ψ))).symm

variable [Preadditive C] {o : Orientation M}

/-- A bent vertex only depends on the first side of its disc. -/
theorem leafMate_congr_side {base base₂ : F → D} {Y : F → Option (Center C)} {X : E → C}
    {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f}
    {ψ₂ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base₂ X f} (j : D)
    (e : base (M.face (M.flip j)) = base₂ (M.face (M.flip j)))
    (hψ : ψ₂ (M.face (M.flip j)) = ψ (M.face (M.flip j)) ≫
      eqToHom (congrArg (fun d => listObj (leg M o X) (walk M d)) e)) :
    leafMate M o base₂ Y X ψ₂ j = leafMate M o base Y X ψ j := by
  have key : ∀ (d d₂ : D) (e : d = d₂) (φ : discSource (Y (M.face (M.flip j))) ⟶
      listObj (leg M o X) (walk M d)),
      mateThrough (yd := (discSource (Y (M.face (M.flip j))))ᘁ) (pairTo o X j (M.flip j))
          ((φ ≫ eqToHom (congrArg (fun d => listObj (leg M o X) (walk M d)) e)) ≫
            sideTo (leg M o X) (M.flip j) (walk M d₂)) =
        mateThrough (yd := (discSource (Y (M.face (M.flip j))))ᘁ) (pairTo o X j (M.flip j))
          (φ ≫ sideTo (leg M o X) (M.flip j) (walk M d)) := by
    intro d d₂ e φ
    subst e
    simp
  unfold leafMate
  rw [hψ]
  exact key _ _ e _

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  {d : D} {o' : Orientation M'} {base : F → D} {base' base'' : F' → D'}
  {Y' : F' → Option (Center C)} {f₀ : F'} {T : TreeShape}

/-- **The evaluation after an erasure.** The tree sphere `M'` is read from `base''`, which may
differ from the first sides `base'` of the erasure in the merged 2-cell, and its vertices `ψ'`
are those of the erasure in the discs.  Outside the two 2-cells at the edge, the vertices `ψ` of
the erasure are those of `ψU`, read from the first sides `baseU`. -/
theorem evalGraph_erase (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (h : IsTreeSphere M' base'' Y' f₀ T)
    (hf₀ : hc.1.faceMap (M.face d) = f₀) (X : E → C)
    (ψ : ∀ f, discSource (Y' (hc.1.faceMap f)) ⟶ boundaryWord M o base X f)
    (ψ' : ∀ f, discSource (Y' f) ⟶ boundaryWord M' o' base'' (fun e => X (hc.1.edgeMap e)) f)
    (hψ : ∀ f, ∀ (_ : f ≠ f₀) (e : base' f = base'' f),
      ψ' f = extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d) ψ f ≫
        eqToHom (congrArg
          (fun x => listObj (leg M' o' fun e => X (hc.1.edgeMap e)) (walk M' x)) e))
    {baseU : F → D} (Y : F → Option (Center C)) (hY' : ∀ f, Y' (hc.1.faceMap f) = Y f)
    (ψU : ∀ f, discSource (Y f) ⟶ boundaryWord M o baseU X f)
    (hψU : ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → ∃ e : baseU f = base f,
      ψ f = eqToHom (congrArg discSource (hY' f)) ≫ ψU f ≫
        eqToHom (congrArg (fun x => listObj (leg M o X) (walk M x)) e))
    (σ : D → D) (hσ : ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x)) :
    ∃ (hl : boundaryWord M' o' base'' (fun e => X (hc.1.edgeMap e)) f₀ =
        listObj (leg M o X) (List.iterate σ (ι (base'' f₀)) (T.len 0)))
      (hb : T.block σ (fun i => treeColour (Y (M.face (M.flip i)))) (ι (base'' f₀)) =
        treeBlock M' base'' Y' f₀ T),
      evalGraph o' h (fun e => X (hc.1.edgeMap e)) ψ' =
        eqToHom (congrArg discSource h.ordinary).symm ≫ ψ' f₀ ≫ eqToHom hl ≫
          (T.value σ (fun i => treeColour (Y (M.face (M.flip i))))
            (leafMate M o baseU Y X ψU) (pairTo o X) 0 (ι (base'' f₀))
            (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫ eqToHom (congrArg (·.1) hb) := by
  have hface : ∀ x, hc.1.faceMap (M.face (M.flip (ι x))) = M'.face (M'.flip x) := fun x => by
    rw [← hc.1.flip_apply, hc.1.faceMap_face]
  refine evalGraph_map (M := M) (o := o) (base := baseU) (Y := Y)
    (X := X) h σ hσ hc.1.injective hc.1.flip_apply hc.2.1
    (fun x => congrArg X (hc.1.edgeMap_edge x))
    (fun x => (congrArg Y' (hface x).symm).trans (hY' _)) ?_
  intro i hi
  set f' := M'.face (M'.flip i)
  have hne : f' ≠ f₀ := h.face_flip_ne hi
  have hd : walk M' (base'' f') = [M'.flip i] := h.disc i hi
  have hb'' : base'' f' = M'.flip i := by
    have hm : base'' f' ∈ walk M' (base'' f') := (mem_walk_iff M' _ _).2 rfl
    rwa [hd, List.mem_singleton] at hm
  have e : base' f' = base'' f' := by
    have hm : base' f' ∈ walk M' (base'' f') :=
      (mem_walk_iff M' _ _).2 ((hc.2.2.2.2.1 f').trans (h.face_base f').symm)
    rw [hd, List.mem_singleton] at hm
    rw [hm, hb'']
  have hx : ι (base' f') ≠ (M.rot⁻¹ * M.flip) d := fun hx =>
    hne ((hc.eq_faceMap_of_new f' hx).trans hf₀)
  have hM : M.face (ι (base' f')) = M.face (M.flip (ι i)) := by
    rw [e, hb'', hc.1.flip_apply]
  have hoff : ∀ g, g = M.face d ∨ g = M.face (M.flip d) → M.face (M.flip (ι i)) ≠ g := by
    rintro g hg rfl
    refine hne (((hface i).symm.trans ?_).trans hf₀)
    exact (hc.1.faceMap_eq_iff _ _).2 (Or.inr ⟨hg, Or.inl rfl⟩)
  obtain ⟨eU, hU⟩ := hψU _ (hoff _ (Or.inl rfl)) (hoff _ (Or.inr rfl))
  have hw : (walk M' (base'' f')).map ι = walk M (baseU (M.face (M.flip (ι i)))) := by
    rw [← e, hc.map_walk_old f' hx, hM, eU]
  refine leafMate_map (Y := Y) hc.1.injective hc.1.flip_apply hc.2.1
    (fun x => congrArg X (hc.1.edgeMap_edge x)) i ((congrArg Y' (hface i).symm).trans (hY' _))
    hd hw ?_
  rw [hψ f' hne e]
  simp only [extendedEraseVertex, dif_neg hx, Category.assoc, eqToHom_trans]
  have key : ∀ (g g' : F) (he : g = g') {S Z : C}
      (p : S = discSource (Y' (hc.1.faceMap g))) (p' : S = discSource (Y' (hc.1.faceMap g')))
      (q : boundaryWord M o base X g = Z) (q' : boundaryWord M o base X g' = Z),
      eqToHom p ≫ ψ g ≫ eqToHom q = eqToHom p' ≫ ψ g' ≫ eqToHom q' := by
    intro g g' he S Z p p' q q'
    subst he
    rfl
  refine (key _ _ hM _ (congrArg discSource (congrArg Y' (hface i).symm)) _
    (listObj_eq_of_map (leg_map hc.2.1 fun x => congrArg X (hc.1.edgeMap_edge x))
      (hw.trans (by rw [eU]))).symm).trans ?_
  rw [hU]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end ShortProofs.TuraevViroExtended
