/-
The erasure of an edge and the auxiliary choices.
-/
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.StringNet.EdgeMoveStateSum
import Canon.Lemmas.StringNet.StateTransport

/-!
# The erasure of an edge does not depend on the auxiliary choices

Orientations and first sides of the two maps that match are not unique. This file shows that the
map of string-net spaces of the erasure of an edge commutes with the isomorphisms between the
spaces for two matching choices.

## Main results

* `StringNet.eraseEdgeVertex_natural`: morphisms between the legs pass through the erasure of an
  edge.
* `StringNet.reorient_eraseEdgeNet`, `StringNet.rebase_eraseEdgeNet`: the map commutes with
  the changes of orientation and of first sides.
* `StringNet.stateReorientRebase_eraseEdgeStateSum`,
  `StringNet.stateReorientRebase_addEdgeStateSum`: so do the two state sums of the cylinders.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function

section Transfer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Turning legs that are those of a second family along the images of the lists. -/
theorem turnList_map {L L' : Type t} {A : L' → C} {B : L → C} {ι : L' → L}
    (hA : ∀ x, A x = B (ι x)) {K₁ K₂ : List L} {K₁' K₂' : List L'} (P Q : List L')
    (h₁ : K₁'.map ι = K₁) (h₂ : K₂'.map ι = K₂)
    (e₁ : K₁ = P.map ι ++ Q.map ι) (e₂ : K₂ = Q.map ι ++ P.map ι)
    (f₁ : K₁' = P ++ Q) (f₂ : K₂' = Q ++ P) (ψ : 𝟙_ C ⟶ listObj A K₁') :
    turnList B (P.map ι) (Q.map ι) e₁ e₂ (ψ ≫ eqToHom (listObj_eq_of_map hA h₁)) =
      turnList A P Q f₁ f₂ ψ ≫ eqToHom (listObj_eq_of_map hA h₂) := by
  subst f₁ f₂ h₁ h₂
  have hP : listObj A P = listObj B (P.map ι) := listObj_eq_of_map hA rfl
  have hQ : listObj A Q = listObj B (Q.map ι) := listObj_eq_of_map hA rfl
  have e : listObj A (P ++ Q) = listObj B (P.map ι ++ Q.map ι) := by
    rw [← List.map_append, listObj_eq_of_map hA rfl]
  have e' : listObj A (Q ++ P) = listObj B (Q.map ι ++ P.map ι) := by
    rw [← List.map_append, listObj_eq_of_map hA rfl]
  rw [turnList_apply, turnList_apply, appIso_hom_map ι hA P Q e (by rw [hP, hQ]),
    appIso_inv_eq_of_map ι hA (l := Q) (l' := P) rfl rfl (by rw [hP, hQ]) e'.symm]
  simp only [castIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  have key : ∀ {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') (φ : 𝟙_ C ⟶ X ⊗ Y),
      turnEquiv X' Y' (φ ≫ eqToHom (by rw [hX, hY])) =
        turnEquiv X Y φ ≫ eqToHom (by rw [hX, hY]) := by
    intro X X' Y Y' hX hY φ
    subst hX hY
    simp
  simp only [← Category.assoc]
  rw [key hP.symm hQ.symm]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}

/-- The vertex of a face of one map whose boundary walk is carried to a boundary walk of another
map turns like the vertex of that face. -/
theorem turnWalk_map {A : D' → C} {B : D → C} (hA : ∀ x, A x = B (ι x))
    {a a' : D'} (hf : M'.face a = M'.face a') (hf' : M.face (ι a) = M.face (ι a'))
    (h₁ : (walk M' a).map ι = walk M (ι a)) (h₂ : (walk M' a').map ι = walk M (ι a'))
    (ψ : 𝟙_ C ⟶ listObj A (walk M' a)) :
    turnWalk M B hf' (ψ ≫ eqToHom (listObj_eq_of_map hA h₁)) =
      turnWalk M' A hf ψ ≫ eqToHom (listObj_eq_of_map hA h₂) := by
  have hn : minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (ι a) =
      minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) a := by
    simpa using (congrArg List.length h₁).symm
  have hm := walkIndex_lt hf
  have hd : (⇑(M.rot⁻¹ * M.flip))^[walkIndex M' a a'] (ι a) = ι a' := by
    have key : ((walk M' a).map ι)[walkIndex M' a a']? =
        (walk M (ι a))[walkIndex M' a a']? := by rw [h₁]
    rw [List.getElem?_map, List.getElem?_iterate _ _ _ _ hm,
      List.getElem?_iterate _ _ _ _ (hn ▸ hm), iterate_walkIndex hf] at key
    exact (Option.some.inj key).symm
  have p₁ := walk_eq_append hf
  have p₂ := walk_eq_append' hf
  obtain ⟨P, hP⟩ : ∃ P, List.iterate (⇑(M'.rot⁻¹ * M'.flip)) a (walkIndex M' a a') = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, List.iterate (⇑(M'.rot⁻¹ * M'.flip)) a'
      (minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) a - walkIndex M' a a') = Q := ⟨_, rfl⟩
  rw [hP, hQ] at p₁ p₂
  have q₁ : walk M (ι a) = P.map ι ++ Q.map ι := by rw [← h₁, p₁, List.map_append]
  have q₂ : walk M (ι a') = Q.map ι ++ P.map ι := by rw [← h₂, p₂, List.map_append]
  have hw := walkIndex_eq hf' (hn ▸ hm) hd
  have r₁ : List.iterate (⇑(M.rot⁻¹ * M.flip)) (ι a) (walkIndex M (ι a) (ι a')) = P.map ι ∧
      List.iterate (⇑(M.rot⁻¹ * M.flip)) (ι a')
        (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (ι a) - walkIndex M (ι a) (ι a')) = Q.map ι := by
    refine List.append_inj ((walk_eq_append hf').symm.trans q₁) ?_
    rw [List.length_iterate, List.length_map, ← hP, List.length_iterate, hw]
  rw [turnWalk, turnWalk, turnList_congr B r₁.1 r₁.2 _ _ q₁ q₂,
    turnList_congr A hP hQ _ _ p₁ p₂]
  exact turnList_map hA P Q h₁ h₂ q₁ q₂ p₁ p₂ ψ

end Transfer

section Natural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o p : Orientation M} {o' p' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- Morphisms on the legs of the vertices that respect the pairing of the two legs across the
erased edge pass through the erasure of that edge. -/
theorem eraseEdgeVertex_natural (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hp : ∀ x, p'.1 x = p.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f)
    (X Y : E → C) (g : ∀ y, leg M o X y ⟶ leg M p Y y)
    (g' : ∀ x, leg M' o' (fun e => X (h.edgeMap e)) x ⟶ leg M' p' (fun e => Y (h.edgeMap e)) x)
    (hg : ∀ x, g' x ≫ eqToHom (leg_eraseEdge h hp Y x) =
      eqToHom (leg_eraseEdge h ho X x) ≫ g (ι x))
    (hev : (g (M.flip d) ⊗ₘ g d) ≫ legPairing p Y d = legPairing o X d)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) (f' : F') :
    eraseEdgeVertex h hp hd hd' hbase Y (fun f => ψ f ≫ listMap g (walk M (base f))) f' =
      eraseEdgeVertex h ho hd hd' hbase X ψ f' ≫ listMap g' (walk M' (base' f')) := by
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  have hrel : ∀ {W' : List D'} {W : List D} (hW : W'.map ι = W),
      listMap g W ≫ eqToHom (listObj_eq_of_map (leg_eraseEdge h hp Y) hW).symm =
        eqToHom (listObj_eq_of_map (leg_eraseEdge h ho X) hW).symm ≫ listMap g' W' := by
    intro W' W hW
    have key := listMap_comp_eqToHom (leg_eraseEdge h ho X) (leg_eraseEdge h hp Y) g' g hg hW
    rw [← cancel_epi (eqToHom (listObj_eq_of_map (leg_eraseEdge h ho X) hW)), ← Category.assoc,
      ← key, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · simp only [eraseEdgeVertex, dif_pos hx]
    have happ : (listMap g (walk M d).tail ⊗ₘ listMap g (walk M (M.flip d)).tail) ≫
        (appIso (leg M p Y) (walk M d).tail (walk M (M.flip d)).tail).inv =
        (appIso (leg M o X) (walk M d).tail (walk M (M.flip d)).tail).inv ≫
          listMap g ((walk M d).tail ++ (walk M (M.flip d)).tail) := by
      rw [Iso.comp_inv_eq, Category.assoc, listMap_append, Iso.inv_hom_id_assoc]
    have h1 : (ψ (M.face d) ≫ listMap g (walk M (base (M.face d)))) ≫
          (castIso (leg M p Y) hc.walk_face).hom =
        (ψ (M.face d) ≫ (castIso (leg M o X) hc.walk_face).hom) ≫
          (g d ⊗ₘ listMap g (walk M d).tail) := by
      rw [Category.assoc, Category.assoc, ← castIso_hom_listMap, listMap_cons]
    have h2 : (ψ (M.face (M.flip d)) ≫ listMap g (walk M (base (M.face (M.flip d))))) ≫
          (castIso (leg M p Y) hc.walk_face_flip).hom =
        (ψ (M.face (M.flip d)) ≫ (castIso (leg M o X) hc.walk_face_flip).hom) ≫
          (g (M.flip d) ⊗ₘ listMap g (walk M (M.flip d)).tail) := by
      rw [Category.assoc, Category.assoc, ← castIso_hom_listMap, listMap_cons]
    refine (congrArg₂ (fun a b => a ≫ contractLeg (legPairing p Y d) b ▷
      listObj (leg M p Y) (walk M (M.flip d)).tail ≫ _) h2 h1).trans ?_
    rw [← Category.assoc, comp_contractLeg_whiskerRight_natural, hev, Category.assoc,
      reassoc_of% happ, hrel (hc.map_walk_new f' hx)]
    simp only [Category.assoc]
    rfl
  · simp only [eraseEdgeVertex, dif_neg hx]
    rw [Category.assoc, Category.assoc, ← hrel (hc.map_walk_old f' hx)]

end Natural

section Reorient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pairing of a strand read for another sign is the pairing of the strand. -/
theorem reverseLeg_tensor_comp_signedPairing :
    ∀ (b b' t : Bool) (h : (b == b') = t) (h₂ : ((!b) == (!b')) = t) (Z : C),
      ((reverseLeg (!b) (!b') t h₂ Z).hom ⊗ₘ (reverseLeg b b' t h Z).hom) ≫
        signedPairing b' (cond t Z (Zᘁ : C)) = signedPairing b Z
  | true, true, true, _, _, Z => by
    change (𝟙 (Zᘁ : C) ⊗ₘ 𝟙 Z) ≫ ε_ Z (Zᘁ : C) = ε_ Z (Zᘁ : C)
    rw [id_tensorHom_id, Category.id_comp]
  | false, false, true, _, _, Z => by
    change (𝟙 Z ⊗ₘ 𝟙 (Zᘁ : C)) ≫ pivotalEvaluation Z = pivotalEvaluation Z
    rw [id_tensorHom_id, Category.id_comp]
  | true, false, false, _, _, Z => by
    change (𝟙 (Zᘁ : C) ⊗ₘ (PivotalCategoryB.pivotalIso Z).hom) ≫
        (PivotalCategoryB.pivotalIso (Zᘁ : C)).hom ▷ ((Zᘁ : C)ᘁ : C) ≫
          ε_ ((Zᘁ : C)ᘁ : C) (((Zᘁ : C)ᘁ : C)ᘁ : C) = ε_ Z (Zᘁ : C)
    rw [id_tensorHom, ← Category.assoc, whisker_exchange, Category.assoc,
      ← rightAdjointMate_comp_evaluation, ← Category.assoc, ← comp_whiskerRight,
      PivotalCategoryB.pivotalIso_rightDual_hom_comp, id_whiskerRight, Category.id_comp]
  | false, true, false, _, _, Z => by
    change ((PivotalCategoryB.pivotalIso Z).hom ⊗ₘ 𝟙 (Zᘁ : C)) ≫
        ε_ (Zᘁ : C) ((Zᘁ : C)ᘁ : C) = pivotalEvaluation Z
    rw [tensorHom_id]
    rfl
  | true, true, false, h, _, _ => absurd h (by decide)
  | false, false, false, h, _, _ => absurd h (by decide)
  | true, false, true, h, _, _ => absurd h (by decide)
  | false, true, true, h, _, _ => absurd h (by decide)

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o p : Orientation M)

/-- The pairing of the two legs across an edge does not change when the graph is read for another
orientation. -/
theorem reverseLegIso_tensor_comp_legPairing (X : E → C) (d : D) :
    ((reverseLegIso M o p X (M.flip d)).hom ⊗ₘ (reverseLegIso M o p X d).hom) ≫
        legPairing p (reverseColour M o p X) d = legPairing o X d := by
  have key : ∀ (b b' c c' : Bool) (e e' : E) (hb : b = !c) (hb' : b' = !c') (he : e' = e)
      (h₁ : (b == b') = agree M o p e') (h₂ : (c == c') = agree M o p e),
      ((reverseLeg b b' _ h₁ (X e')).hom ⊗ₘ (reverseLeg c c' _ h₂ (X e)).hom) ≫
          eqToHom (congrArg₂ (fun s Z => signed s Z ⊗ signed c' (reverseColour M o p X e)) hb'
            (congrArg (reverseColour M o p X) he)) ≫
          signedPairing c' (reverseColour M o p X e) =
        eqToHom (congrArg₂ (fun s Z => signed s Z ⊗ signed c (X e)) hb (congrArg X he)) ≫
          signedPairing c (X e) := by
    intro b b' c c' e e' hb hb' he h₁ h₂
    subst hb hb' he
    refine (congrArg _ (Category.id_comp _)).trans ?_
    exact (reverseLeg_tensor_comp_signedPairing c c' _ h₂ h₁ (X e')).trans
      (Category.id_comp _).symm
  exact key _ _ _ _ _ _ (o.2 d) (p.2 d) (M.edge_flip_eq d) (beq_eq_agree M o p (M.flip d))
    (beq_eq_agree M o p d)

end Reorient

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  (o p : Orientation M) (o' p' : Orientation M') {base : F → D} {base' : F' → D'}

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The graph with an edge erased agrees on an edge for two orientations exactly when the old
graph does. -/
theorem agree_edgeMap (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hp : ∀ x, p'.1 x = p.1 (ι x)) (e : E') :
    agree M' o' p' e = agree M o p (h.edgeMap e) := by
  obtain ⟨x, rfl⟩ := M'.edge_surjective e
  rw [h.edgeMap_edge, ← beq_eq_agree, ← beq_eq_agree, ho, hp]

/-- **The map of string-net spaces of the erasure of an edge commutes with the change of
orientation.** -/
theorem reorient_eraseEdgeNet (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hp : ∀ x, p'.1 x = p.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    (reorient k (C := C) M' o' p' base').toLinearMap ∘ₗ
        eraseEdgeNet k C h ho hd hd' hbase hbase' =
      eraseEdgeNet k C h hp hd hd' hbase hbase' ∘ₗ (reorient k M o p base).toLinearMap := by
  refine hom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [eraseEdgeNet_mk, reorient_mk, reorient_mk, eraseEdgeNet_mk]
  have hY : reverseColour M' o' p' (fun e => X (h.edgeMap e)) =
      fun e => reverseColour M o p X (h.edgeMap e) := by
    funext e
    rw [reverseColour, reverseColour, agree_edgeMap o p o' p' h ho hp]
  refine mk_eq_mk_of_eqToHom k hY _ _ fun f e => ?_
  rw [eraseEdgeVertex_natural h ho hp hd hd' hbase hbase' X _ _
    (fun x => (reverseLegIso M' o' p' (fun e => X (h.edgeMap e)) x).hom ≫
      eqToHom (congrArg (fun Y => leg M' p' Y x) hY)) ?_
    (reverseLegIso_tensor_comp_legPairing M o p X d) ψ f, listMap_comp]
  · simp only [Category.assoc]
    congr 2
    obtain ⟨e', he'⟩ := exists_listMap_eq_eqToHom
      (fun x => eqToHom (congrArg (fun Y => leg M' p' Y x) hY)) (walk M' (base' f))
      fun x _ => ⟨_, rfl⟩
    exact he'.symm
  · intro x
    have key : ∀ (b b' c c' : Bool) (e e' : E) (t : Bool) (hb : b = c) (hb' : b' = c')
        (he : e = e') (h₁ : (b == b') = t) (h₂ : (c == c') = agree M o p e')
        (ht : t = agree M o p e),
        (reverseLeg b b' t h₁ (X e)).hom ≫ eqToHom (by rw [hb', ht, he]) =
          eqToHom (by rw [hb, he]) ≫ (reverseLeg c c' _ h₂ (X e')).hom := by
      intro b b' c c' e e' t hb hb' he h₁ h₂ ht
      subst hb hb' he ht
      simp
    rw [Category.assoc, eqToHom_trans]
    exact key _ _ _ _ _ _ _ (ho x) (hp x) (h.edgeMap_edge x) (beq_eq_agree M' o' p' x)
      (beq_eq_agree M o p (ι x)) (agree_edgeMap o p o' p' h ho hp _)

variable {c : F → D} {c' : F' → D'}

/-- **The map of string-net spaces of the erasure of an edge commutes with the changes of first
sides.** -/
theorem rebase_eraseEdgeNet (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (hc : c (M.face d) = d)
    (hc' : c (M.face (M.flip d)) = M.flip d)
    (hcb : ∀ f, ι (c' f) = (M.rot⁻¹ * M.flip) d ∨ c (M.face (ι (c' f))) = ι (c' f))
    (hcb' : ∀ f, M'.face (c' f) = f) (hM : ∀ f, M.face (base f) = M.face (c f))
    (hM' : ∀ f, M'.face (base' f) = M'.face (c' f)) :
    (rebase k (C := C) o' hM').toLinearMap ∘ₗ eraseEdgeNet k C h ho hd hd' hbase hbase' =
      eraseEdgeNet k C h ho hc hc' hcb hcb' ∘ₗ (rebase k o hM).toLinearMap := by
  have H : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  have H' : EraseCompatible M M' ι d o o' c c' := ⟨h, ho, hc, hc', hcb', hcb⟩
  refine hom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eraseEdgeNet_mk, rebase_mk]
  congr 1
  funext f
  have hself : ∀ (a : D) (b : D) (ha : a = b) (hab : M.face a = M.face b)
      (χ : 𝟙_ C ⟶ listObj (leg M o X) (walk M a)),
      turnWalk M (leg M o X) hab χ = χ ≫ eqToHom (by rw [ha]) := by
    intro a b ha hab χ
    subst ha
    rw [turnWalk_self, eqToHom_refl, Category.comp_id]
  have hself' : ∀ (a : D') (b : D') (ha : a = b) (hab : M'.face a = M'.face b)
      (χ : 𝟙_ C ⟶ listObj (leg M' o' fun e => X (h.edgeMap e)) (walk M' a)),
      turnWalk M' (leg M' o' fun e => X (h.edgeMap e)) hab χ = χ ≫ eqToHom (by rw [ha]) := by
    intro a b ha hab χ
    subst ha
    rw [turnWalk_self, eqToHom_refl, Category.comp_id]
  by_cases hx : ι (base' f) = (M.rot⁻¹ * M.flip) d
  · have hb' : base' f = c' f := by
      have h1 : f = h.faceMap (M.face d) := by
        rw [← hbase' f]
        exact (h.faceMap_face _).symm.trans (congrArg h.faceMap
          ((congrArg M.face hx).trans ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm))
      refine h.injective (hx.trans ?_)
      rw [h1]
      exact H'.new_faceMap.symm
    have hx' : ι (c' f) = (M.rot⁻¹ * M.flip) d := hb' ▸ hx
    rw [hself' _ _ hb' (hM' f)]
    simp only [eraseEdgeVertex, dif_pos hx, dif_pos hx']
    rw [hself _ _ (hd.trans hc.symm) (hM _), hself _ _ (hd'.trans hc'.symm) (hM _)]
    simp only [Category.assoc, eqToHom_trans]
  · have hne := (H.new_iff f).not.2 hx
    have hx' : ι (c' f) ≠ (M.rot⁻¹ * M.flip) d := fun h1 => hne (by
      rcases (h.face_eq_iff (c' f) (base' f)).1 (hM' f).symm with h2 | ⟨-, h2⟩
      · exact h2 ▸ Or.inl ((congrArg M.face h1).trans
          ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm)
      · exact h2.imp Eq.symm Eq.symm)
    have hne' := (H'.new_iff f).not.2 hx'
    have hff : M.face (ι (base' f)) = M.face (ι (c' f)) := by
      rcases (h.face_eq_iff (base' f) (c' f)).1 (hM' f) with h2 | ⟨h2, -⟩
      · exact h2
      · exact absurd (h2.imp Eq.symm Eq.symm) hne
    simp only [eraseEdgeVertex, dif_neg hx, dif_neg hx']
    have key : ∀ (g₁ g₂ : F) (hg : g₁ = g₂) (χ : ∀ g, 𝟙_ C ⟶ boundaryWord M o c X g),
        χ g₂ = χ g₁ ≫ eqToHom (by rw [hg]) := by
      intro g₁ g₂ hg χ
      subst hg
      simp
    rw [key _ _ hff fun g => turnWalk M (leg M o X) (hM g) (ψ g)]
    have h₁ : (walk M' (base' f)).map ι = walk M (ι (base' f)) := by
      rw [← H.base_old f hx]
      exact H.map_walk_old f hx
    have h₂ : (walk M' (c' f)).map ι = walk M (ι (c' f)) := by
      rw [← H'.base_old f hx']
      exact H'.map_walk_old f hx'
    rw [← cancel_mono (eqToHom (listObj_eq_of_map (leg_eraseEdge h ho X) h₂)),
      ← turnWalk_map (leg_eraseEdge h ho X) (hM' f) hff h₁ h₂]
    simp only [Category.assoc, eqToHom_trans]
    have key₂ : ∀ (a b a₂ b₂ : D) (ha : a = a₂) (hb : b = b₂) (hab : M.face a = M.face b)
        (hab₂ : M.face a₂ = M.face b₂) (χ : 𝟙_ C ⟶ listObj (leg M o X) (walk M a)),
        turnWalk M (leg M o X) hab₂ (χ ≫ eqToHom (by rw [ha])) =
          turnWalk M (leg M o X) hab χ ≫ eqToHom (by rw [hb]) := by
      intro a b a₂ b₂ ha hb hab hab₂ χ
      subst ha hb
      simp
    exact key₂ _ _ _ _ (H.base_old f hx)
      ((congrArg c hff).trans (H'.base_old f hx')) (hM _) hff (ψ (M.face (ι (base' f))))

end Net

section Choices

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o p : Orientation M} {o' p' : Orientation M'} {base c : F → D} {base' c' : F' → D'}
  (H : EraseCompatible M M' ι d o o' base base') (H' : EraseCompatible M M' ι d p p' c c')
  (hM : ∀ f, M.face (base f) = M.face (c f)) (hM' : ∀ f, M'.face (base' f) = M'.face (c' f))

/-- **The map of string-net spaces of the erasure of an edge does not depend on the auxiliary
choices**: the maps for two matching choices correspond under the changes of choices. -/
theorem reorientRebase_eraseEdgeNet :
    (reorientRebase k (C := C) o' p' hM').toLinearMap ∘ₗ
        eraseEdgeNet k C H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 =
      eraseEdgeNet k C H'.1 H'.2.1 H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 ∘ₗ
        (reorientRebase k o p hM).toLinearMap := by
  have h1 := reorient_eraseEdgeNet k (C := C) o p o' p' H.1 H.2.1 H'.2.1 H.2.2.1 H.2.2.2.1
    H.2.2.2.2.2 H.2.2.2.2.1
  have h2 := rebase_eraseEdgeNet k (C := C) p p' H.1 H'.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2
    H.2.2.2.2.1 H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 hM hM'
  refine LinearMap.ext fun x => ?_
  have e1 := LinearMap.congr_fun h1 x
  have e2 := LinearMap.congr_fun h2 (reorient k M o p base x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 e2 ⊢
  rw [reorientRebase, reorientRebase, LinearEquiv.trans_apply, LinearEquiv.trans_apply, e1, e2]

end Choices

section StateSum

open TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o p : Orientation M} {o' p' : Orientation M'} {base c : F → D} {base' c' : F' → D'}
  (H : EraseCompatible M M' ι d o o' base base') (H' : EraseCompatible M M' ι d p p' c c')
  (hM : ∀ f, M.face (base f) = M.face (c f)) (hM' : ∀ f, M'.face (base' f) = M'.face (c' f))
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})

omit [CharZero k] [IsSpherical C] in
/-- The operators of the 3-cell of the erasure of an edge for two matching choices correspond
under the changes of choices. -/
theorem stateReorientRebase_weightedEraseEdge (x : labelSumSpace k C M o base) :
    stateReorientRebase k o' p' hM'
        (weightedEraseEdge k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r.1 x) =
      weightedEraseEdge k H'.1 H'.2.1 H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 r.1
        (stateReorientRebase k o p hM x) := by
  refine (bijective_weightedDualGraphMap k M' p' c' H'.2.2.2.2.1 r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)).1 ?_
  have h1 := LinearMap.congr_fun (weightedDualGraphMap_comp_stateReorientRebase k o' p' hM' r.1
    r.2.2) (weightedEraseEdge k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r.1 x)
  have h2 := LinearMap.congr_fun (weightedDualGraphMap_comp_weightedEraseEdge k H.1 H.2.1 H.2.2.1
    H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r.1) x
  have h3 := LinearMap.congr_fun (reorientRebase_eraseEdgeNet k (C := C) H H' hM hM')
    (weightedDualGraphMap k M o base r.1 x)
  have h4 := LinearMap.congr_fun (weightedDualGraphMap_comp_stateReorientRebase k o p hM r.1
    r.2.2) x
  have h5 := LinearMap.congr_fun (weightedDualGraphMap_comp_weightedEraseEdge k H'.1 H'.2.1
    H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 r.1) (stateReorientRebase k o p hM x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h5, h4]

/-- **The state sum of the cylinder to the decomposition without an edge does not depend on the
auxiliary choices.** -/
theorem stateReorientRebase_eraseEdgeStateSum :
    (stateReorientRebase k o' p' hM').toLinearMap ∘ₗ
        eraseEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r =
      eraseEdgeStateSum k H'.1 H'.2.1 H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 r ∘ₗ
        (stateReorientRebase k o p hM).toLinearMap := by
  have hA := weightedCylinderSum_comp_stateReorientRebase k o p H.face_base H'.face_base hM r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) r.2.2
  refine LinearMap.ext fun x => ?_
  have e1 := LinearMap.congr_fun hA x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 ⊢
  unfold eraseEdgeStateSum cylinderStateSum
  simp only [LinearMap.comp_apply]
  rw [stateReorientRebase_weightedEraseEdge k H H' hM hM' r, e1]

/-- **The state sum of the cylinder to the decomposition with the edge does not depend on the
auxiliary choices.** -/
theorem stateReorientRebase_addEdgeStateSum :
    (stateReorientRebase k o p hM).toLinearMap ∘ₗ
        addEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r =
      addEdgeStateSum k H'.1 H'.2.1 H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 r ∘ₗ
        (stateReorientRebase k o' p' hM').toLinearMap := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hA := weightedCylinderSum_comp_stateReorientRebase k o' p' H.2.2.2.2.1 H'.2.2.2.2.1 hM'
    r.1 hr r.2.2
  refine LinearMap.ext fun y => ?_
  have e1 := LinearMap.congr_fun hA y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 ⊢
  unfold addEdgeStateSum cylinderStateSum
  simp only [LinearMap.comp_apply]
  rw [e1]
  set z := weightedCylinderSum k M' o' base' r.1 y
  have hleft := weightedAddEdge_comp_weightedEraseEdge k H'.1 H'.2.1 H'.face_base H'.2.2.1
    H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 r.1 hr
  have hright := weightedEraseEdge_comp_weightedAddEdge k H.1 H.2.1 H.2.2.1 H.2.2.2.1
    H.2.2.2.2.2 H.2.2.2.2.1 r.1 hr
  have e2 := stateReorientRebase_weightedEraseEdge k H H' hM hM' r
    (weightedAddEdge k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r.1 z)
  have e3 := LinearMap.congr_fun hright z
  have e4 := LinearMap.congr_fun hleft (stateReorientRebase k o p hM
    (weightedAddEdge k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r.1 z))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at e3 e4
  rw [e3] at e2
  rw [e2, e4]

end StateSum

end StringNet
