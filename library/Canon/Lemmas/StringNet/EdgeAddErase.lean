import Canon.Lemmas.StringNet.EdgeAdd

/-!
# Adding an edge under a coloured graph and erasing it again

Let `M'` be the combinatorial map `M` with the edge of the dart `d` erased. A coloured graph
dual to `M'` gives a coloured graph dual to `M` for every cap and every morphism from the legs
of the cap to the new strand (`StringNet.addVertex`), and erasing the edge under this graph
(`StringNet.eraseVertex`) changes the vertex in the new face of `M'` by the composite of the
morphism and the mate of the cap, and keeps the other vertices. In particular the given graph
is recovered when this composite is the identity, as it is for the caps made from a pair of
inverse isomorphisms.

## Main results

* `StringNet.eraseVertex_addVertex_of_new`, `StringNet.eraseVertex_addVertex_of_old`: the
  vertices of the graph with an edge added and erased.
* `StringNet.eraseVertex_addVertex`: the given vertices are recovered when the morphism
  followed by the mate of the cap is the identity.
* `StringNet.capMap_comp_contractLeg_capVertex_false`,
  `StringNet.capMap_comp_contractLeg_capVertex_true`: the morphism followed by the mate of the
  cap, for the cap and the morphism made from a pair of morphisms.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The new face of `M'` is the face that the face of `d` becomes. -/
theorem EraseCompatible.eq_faceMap_of_new (hc : EraseCompatible M M' ι d o o' base base')
    (f' : F') (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d) : f' = hc.1.faceMap (M.face d) := by
  have h1 : base' f' = base' (hc.1.faceMap (M.face d)) :=
    hc.1.injective (hx.trans hc.new_faceMap.symm)
  rw [← hc.2.2.2.2.1 f', h1, hc.2.2.2.2.1]

/-- A face of `M'` is the face that the face in `M` of its first side becomes. -/
theorem EraseCompatible.faceMap_face_base' (hc : EraseCompatible M M' ι d o o' base base')
    (f' : F') : hc.1.faceMap (M.face (ι (base' f'))) = f' := by
  rw [hc.1.faceMap_face, hc.2.2.2.2.1]

/-- Erasing the edge under the graph with an edge added, in the new face of `M'`: the legs of
the given vertex in the face of `d` pass through the morphism to the new strand followed by
the mate of the cap. -/
theorem eraseVertex_addVertex_of_new (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    (ψ : ∀ f' : F',
      𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')))
    (f' : F') (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d) :
    eraseVertex hc Q ev (addVertex hc Q c m ψ) f' =
      ψ f' ≫ eqToHom (hc.listObj_new Q f' hx) ≫
        (appIso (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail (walk M (M.flip d)).tail).hom ≫
        ((m ≫ eqToHom (obj_flip_eq M o Q d)) ≫ contractLeg ev c) ▷
          listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (M.flip d)).tail ≫
        (appIso (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail (walk M (M.flip d)).tail).inv ≫
        eqToHom (hc.listObj_new Q f' hx).symm := by
  obtain rfl := hc.eq_faceMap_of_new f' hx
  simp only [eraseVertex, dif_pos hx, addVertex, dif_neg hc.1.face_ne.symm, dite_true,
    castIso, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    comp_whiskerRight]

/-- Erasing the edge under the graph with an edge added, in a face of `M'` other than the new
face: the given vertex. -/
theorem eraseVertex_addVertex_of_old (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    (ψ : ∀ f' : F',
      𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')))
    (f' : F') (hx : ι (base' f') ≠ (M.rot⁻¹ * M.flip) d) :
    eraseVertex hc Q ev (addVertex hc Q c m ψ) f' = ψ f' := by
  have hf := not_or.1 ((hc.new_iff f').not.2 hx)
  have key : ∀ (f₁ f₂ : F') (h : f₁ = f₂)
      (hh : listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f₁)) =
        listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f₂))),
      ψ f₁ ≫ eqToHom hh = ψ f₂ := by
    intro f₁ f₂ h hh
    subst h
    rw [eqToHom_refl, Category.comp_id]
  simp only [eraseVertex, dif_neg hx, addVertex, dif_neg hf.1, dif_neg hf.2, Category.assoc,
    eqToHom_trans]
  exact key _ _ (hc.faceMap_face_base' f') _

/-- Erasing the edge under the graph with an edge added gives the graph back, when the morphism
from the legs of the cap to the new strand followed by the mate of the cap is the identity. -/
theorem eraseVertex_addVertex (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    (hm : (m ≫ eqToHom (obj_flip_eq M o Q d)) ≫ contractLeg ev c = 𝟙 _)
    (ψ : ∀ f' : F',
      𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))) :
    eraseVertex hc Q ev (addVertex hc Q c m ψ) = ψ := by
  funext f'
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · rw [eraseVertex_addVertex_of_new hc Q ev c m ψ f' hx, hm, id_whiskerRight,
      Category.id_comp, Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · exact eraseVertex_addVertex_of_old hc Q ev c m ψ f' hx

end Vertex

section Cap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The mate of the cap of a pair of morphisms under the pairing of a strand against its
direction with the strand in its direction: the second morphism of the pair. -/
theorem contractLeg_signedPairing_capVertex_false {W x : C} (β : capSource false W ⟶ x)
    (β' : x ⟶ capSource false W) :
    contractLeg (signedPairing false x) (capVertex false β β') = β' := by
  change contractLeg (pivotalEvaluation x) (pivotalCoevaluation x ≫ (xᘁ : C) ◁ β') = β'
  rw [contractLeg_comp_whiskerLeft, contractLeg_pivotalEvaluation_pivotalCoevaluation,
    Category.id_comp]

/-- The mate of the cap of a pair of morphisms under the pairing of a strand in its direction
with the strand against its direction: the dual of the first morphism of the pair, followed
by the inverse of the pivotal isomorphism. -/
theorem contractLeg_signedPairing_capVertex_true {W x : C} (β : (Wᘁ : C) ⟶ x)
    (β' : x ⟶ (Wᘁ : C)) :
    contractLeg (signedPairing true x) (capVertex true (W := W) β β') =
      βᘁ ≫ (PivotalCategoryB.pivotalIso W).inv := by
  change contractLeg (ε_ x (xᘁ : C)) (pivotalCoevaluation W ≫ β ▷ W) = _
  rw [contractLeg_comp_whiskerRight, ← rightAdjointMate_comp_evaluation,
    contractLeg_whiskerRight_comp]
  dsimp only [pivotalCoevaluation]
  rw [contractLeg_comp_whiskerLeft, contractLeg_evaluation_coevaluation, Category.id_comp]

/-- The morphism made from a pair of morphisms followed by the mate of their cap, for a
strand against its direction: the composite of the pair. -/
theorem capMap_comp_contractLeg_capVertex_false {W x : C} (β : capSource false W ⟶ x)
    (β' : x ⟶ capSource false W) :
    capMap false β β' ≫ contractLeg (signedPairing false x) (capVertex false β β') =
      β ≫ β' := by
  rw [contractLeg_signedPairing_capVertex_false]
  rfl

/-- The morphism made from a pair of morphisms followed by the mate of their cap, for a
strand in its direction: the dual of the composite of the pair, conjugated by the pivotal
isomorphism. -/
theorem capMap_comp_contractLeg_capVertex_true {W x : C} (β : (Wᘁ : C) ⟶ x)
    (β' : x ⟶ (Wᘁ : C)) :
    capMap true (W := W) β β' ≫
        contractLeg (signedPairing true x) (capVertex true (W := W) β β') =
      (PivotalCategoryB.pivotalIso W).hom ≫ (β ≫ β')ᘁ ≫
        (PivotalCategoryB.pivotalIso W).inv := by
  rw [contractLeg_signedPairing_capVertex_true, comp_rightAdjointMate]
  change ((PivotalCategoryB.pivotalIso W).hom ≫ β'ᘁ) ≫ _ = _
  simp only [Category.assoc]

/-- The morphism made from a pair of inverse isomorphisms followed by the mate of their cap is
the identity of the legs of the cap. -/
theorem capMap_comp_contractLeg_capVertex (b : Bool) {W x : C} (β : capSource b W ⟶ x)
    (β' : x ⟶ capSource b W) (hβ : β ≫ β' = 𝟙 _) :
    capMap b β β' ≫ contractLeg (signedPairing b x) (capVertex b β β') = 𝟙 W := by
  cases b
  · rw [capMap_comp_contractLeg_capVertex_false, hβ]
    rfl
  · have key : ∀ (β₀ : (Wᘁ : C) ⟶ x) (β₀' : x ⟶ (Wᘁ : C)), β₀ ≫ β₀' = 𝟙 _ →
        capMap true (W := W) β₀ β₀' ≫
          contractLeg (signedPairing true x) (capVertex true (W := W) β₀ β₀') = 𝟙 W := by
      intro β₀ β₀' h
      rw [capMap_comp_contractLeg_capVertex_true, h, rightAdjointMate_id, Category.id_comp,
        Iso.hom_inv_id]
    exact key β β' hβ

/-- The mate of the cap of a pair of inverse isomorphisms followed by the morphism made from
the pair is the identity of the new strand. -/
theorem contractLeg_capVertex_comp_capMap (b : Bool) {W x : C} (β : capSource b W ⟶ x)
    (β' : x ⟶ capSource b W) (hβ : β' ≫ β = 𝟙 _) :
    contractLeg (signedPairing b x) (capVertex b β β') ≫ capMap b β β' = 𝟙 _ := by
  cases b
  · rw [contractLeg_signedPairing_capVertex_false]
    exact hβ
  · have key : ∀ (β₀ : (Wᘁ : C) ⟶ x) (β₀' : x ⟶ (Wᘁ : C)), β₀' ≫ β₀ = 𝟙 _ →
        contractLeg (signedPairing true x) (capVertex true (W := W) β₀ β₀') ≫
          capMap true (W := W) β₀ β₀' = 𝟙 _ := by
      intro β₀ β₀' h
      rw [contractLeg_signedPairing_capVertex_true]
      change (β₀ᘁ ≫ (PivotalCategoryB.pivotalIso W).inv) ≫
        (PivotalCategoryB.pivotalIso W).hom ≫ β₀'ᘁ = 𝟙 _
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, h,
        rightAdjointMate_id]
    exact key β β' hβ

end Cap

end StringNet
