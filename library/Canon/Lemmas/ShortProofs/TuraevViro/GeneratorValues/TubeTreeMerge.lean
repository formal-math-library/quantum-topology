/-
The evaluation of a tree sphere left by merging three 2-cells along two edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.WalkTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorInsert
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergedCell

/-!
# A tree sphere left by merging twice

Three 2-cells with vertices become one when two are merged along one edge and the merged one with
the third along another.  The vertex of the last 2-cell, on the darts of the first decomposition,
is the double contraction.  When its word is that of a tree sphere, read from a side of the third
2-cell, the evaluation is the vertex of that 2-cell read from there, with the mate of the other
two inserted, followed by the value of the word.

## Main results

* `vertices_mergeTwice`: the vertex.
* `disc_mergeTwice`: the 2-cells with one side are kept.
* `evalGraph_mergeTwice`: the evaluation.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (contract_map)

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {ι : D' → D} {ι' : D'' → D'} {d' : D'}
  {o : Orientation M} {o' : Orientation M'} {o'' : Orientation M''} {base : F → D}
  {base' baseB : F' → D'} {base'' base₂ : F'' → D''} {Y : F → Option (Center C)}
  {Y' : F' → Option (Center C)} {Y'' : F'' → Option (Center C)} {X : E → C}
  {em : E' → E} {em' : E'' → E'} {g : F'} {g' : F''}

omit [Preadditive C] [PivotalCategoryB C] in
/-- A contraction along an edge, on the darts of another decomposition. -/
theorem eqToHom_contract_map {D₀ : Type t} {B : D₀ → C} {κ : D → D₀}
    (hA : ∀ x, leg M o X x = B (κ x)) {u w : D₀} {x y : D} {H₁ H₂ : List D} {K₁ K₂ : List D₀}
    (hu : κ x = u) (hw : κ y = w) (h₁ : H₁.map κ = K₁) (h₂ : H₂.map κ = K₂)
    {e₀ : leg M o X y ⊗ leg M o X x ⟶ 𝟙_ C} {ev : B w ⊗ B u ⟶ 𝟙_ C}
    (hev : e₀ = eqToHom (by rw [hA, hA, hu, hw]) ≫ ev)
    {φ₁ : 𝟙_ C ⟶ listObj (leg M o X) (x :: H₁)} {φ₂ : 𝟙_ C ⟶ listObj (leg M o X) (y :: H₂)}
    {χ₁ : 𝟙_ C ⟶ listObj B (u :: K₁)} {χ₂ : 𝟙_ C ⟶ listObj B (w :: K₂)}
    {p₁ : listObj (leg M o X) (x :: H₁) = listObj B (u :: K₁)} (hχ₁ : φ₁ ≫ eqToHom p₁ = χ₁)
    {p₂ : listObj (leg M o X) (y :: H₂) = listObj B (w :: K₂)} (hχ₂ : φ₂ ≫ eqToHom p₂ = χ₂) :
    (φ₂ ≫ contractLeg e₀ φ₁ ▷ listObj (leg M o X) H₂ ≫ (appIso (leg M o X) H₁ H₂).inv) ≫
        eqToHom (listObj_eq_of_map hA (by rw [List.map_append, h₁, h₂])) =
      χ₂ ≫ contractLeg ev χ₁ ▷ listObj B K₂ ≫ (appIso B K₁ K₂).inv := by
  have k := contract_map hA hu hw h₁ h₂ hev φ₁ φ₂ p₁ p₂
    (listObj_eq_of_map hA (by rw [List.map_append, h₁, h₂]) :
      listObj (leg M o X) (H₁ ++ H₂) = listObj B (K₁ ++ K₂))
  rw [Category.assoc, Category.assoc, ← hχ₁, ← hχ₂]
  simp only [Category.assoc] at k ⊢
  exact k

variable {W : List D} {L₁ L₂ K₁ K₂ : List D} {a a' : D} {H₁ H₂ : List D'}
  (hM : HasMergedCell M M' ι o o' base base' em g (K₁ ++ K₂)) (hg : Y' g = none)
  (hY : ∀ f, f ≠ g → Y (M.face (ι (base' f))) = Y' f)
  (hB : ∀ f, M'.face (base' f) = M'.face (baseB f))
  (hBY : ∀ f, Y' f ≠ none → base' f = baseB f)
  (hM' : HasMergedCell M' M'' ι' o' o'' baseB base'' em' g' (H₁ ++ H₂)) (hg' : Y'' g' = none)
  (hY' : ∀ f, f ≠ g' → Y' (M'.face (ι' (base'' f))) = Y'' f)

/-- **The vertex left by merging twice.**  The vertex `χ` of the first two, merged,
is read from `d'`, where it meets the third. -/
theorem vertices_mergeTwice (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f)
    (hnew : M'.face d' = g) (hold : M'.face (M'.flip d') ≠ g)
    (hd' : baseB (M'.face d') = d') (hf' : baseB (M'.face (M'.flip d')) = M'.flip d')
    (hoff : baseB (M'.face (M'.flip d')) = base' (M'.face (M'.flip d')))
    (hwd' : walk M' d' = d' :: H₁) (hwf' : walk M' (M'.flip d') = M'.flip d' :: H₂)
    (ha : ι d' = a') (ha' : ι (M'.flip d') = a) (hS : K₁ ++ K₂ = L₁ ++ a' :: L₂)
    (hQ : walk M a = a :: W) (hQn : Y (M.face a) = none)
    {ev' : leg M o X a ⊗ leg M o X a' ⟶ 𝟙_ C} {p' : _ = leg M o X a ⊗ leg M o X a'}
    (hev' : legPairing o' (fun e => X (em e)) d' = eqToHom p' ≫ ev')
    {φ₃ : 𝟙_ C ⟶ listObj (leg M o X) (a :: W)}
    {p₃ : boundaryWord M o base X (M.face a) = _}
    (hφ₃ : hollowVertex Y ψ (M.face a) ≫ eqToHom p₃ = φ₃)
    {χ : 𝟙_ C ⟶ listObj (leg M o X) (K₁ ++ K₂)} :
    ∃ (pT : boundaryWord M' o' baseB (fun e => X (em e)) (M'.face d') =
          listObj (leg M' o' fun e => X (em e)) (d' :: H₁))
      (pQ : boundaryWord M' o' baseB (fun e => X (em e)) (M'.face (M'.flip d')) =
          listObj (leg M' o' fun e => X (em e)) (M'.flip d' :: H₂))
      (q : boundaryWord M'' o'' base'' (fun e => X (em (em' e))) g' =
        listObj (leg M o X) ((L₂ ++ L₁) ++ W)),
      hollowVertex Y'' (hM'.vertices hg' hY' (fun e => X (em e))
          ((hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f) (Y' f)
              (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face (M'.flip d')) ≫ eqToHom pQ) ≫
            contractLeg (legPairing o' (fun e => X (em e)) d')
                (hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f) (Y' f)
                  (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face d') ≫ eqToHom pT) ▷
              listObj (leg M' o' fun e => X (em e)) H₂ ≫
            (appIso (leg M' o' fun e => X (em e)) H₁ H₂).inv)
          fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f) (Y' f) (hBY f)
            (hM.vertices hg hY X χ ψ f)) g' ≫ eqToHom q =
        φ₃ ≫ contractLeg ev' (turnList (leg M o X) L₁ (a' :: L₂) hS rfl χ) ▷
            listObj (leg M o X) W ≫ (appIso (leg M o X) (L₂ ++ L₁) W).inv := by
  classical
  have hA : ∀ x, leg M' o' (fun e => X (em e)) x = leg M o X (ι x) := hM.leg_eq X
  -- the merged 2-cell, read from `d'`
  have hw₀ : (walk M' (base' g)).map ι = L₁ ++ a' :: L₂ := hM.walk_new.trans hS
  have hdg : baseB g = d' := (congrArg baseB hnew.symm).trans hd'
  have hw₁ : (walk M' d').map ι = a' :: (L₂ ++ L₁) := by
    obtain ⟨P₁, P₂', hw, hP₁, hP₂⟩ := List.map_eq_append_iff.1 hw₀
    obtain ⟨y, P₂, rfl, hy, hP₂⟩ := List.map_eq_cons_iff.1 hP₂
    obtain rfl : y = d' := hM.injective (hy.trans ha.symm)
    rw [(TuraevViro.Excision.walk_eq_cons_of_split hw).2, List.map_cons, List.map_append,
      hP₁, hP₂, ha]
  have hH₁ : H₁.map ι = L₂ ++ L₁ := by
    rw [hwd', List.map_cons] at hw₁
    exact (List.cons.inj hw₁).2
  have hb : base' (M'.face (M'.flip d')) = M'.flip d' := hoff.symm.trans hf'
  have hbf : base (M.face a) = a := by
    have := hM.base_old _ hold
    rwa [hb, ha'] at this
  have hw₂ : (walk M' (M'.flip d')).map ι = a :: W := by
    have := hM.walk_old _ hold
    rwa [hb, ha', hbf, hQ] at this
  have hH₂ : H₂.map ι = W := by
    rw [hwf', List.map_cons] at hw₂
    exact (List.cons.inj hw₂).2
  -- the two vertices
  have pT : boundaryWord M' o' baseB (fun e => X (em e)) (M'.face d') =
      listObj (leg M' o' fun e => X (em e)) (d' :: H₁) := by
    unfold boundaryWord
    rw [hd', hwd']
  have pQ : boundaryWord M' o' baseB (fun e => X (em e)) (M'.face (M'.flip d')) =
      listObj (leg M' o' fun e => X (em e)) (M'.flip d' :: H₂) := by
    unfold boundaryWord
    rw [hf', hwf']
  have hT : ∃ p, (hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f)
      (Y' f) (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face d') ≫ eqToHom pT) ≫ eqToHom p =
        turnList (leg M o X) L₁ (a' :: L₂) hS rfl χ := by
    have hn : Y' (M'.face d') = none := hnew ▸ hg
    refine ⟨listObj_eq_of_map hA (by rw [List.map_cons, ha, hH₁]; rfl), ?_⟩
    rw [Category.assoc, eqToHom_trans]
    have main : ∀ (f : F') (hf : f = g) (p : boundaryWord M' o' baseB (fun e => X (em e)) f =
        listObj (leg M o X) (a' :: (L₂ ++ L₁))),
        hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f) (Y' f) (hBY f)
            (hM.vertices hg hY X χ ψ f)) f ≫ eqToHom p =
          turnList (leg M o X) L₁ (a' :: L₂) hS rfl χ := by
      intro f hf p
      subst hf
      rw [hollowVertex_of_eq _ hg, discTurn_of_eq_none _ _ hg, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      have hvg : eqToHom (discSource_eq_unit hg).symm ≫ hM.vertices hg hY X χ ψ f =
          χ ≫ eqToHom (hM.boundaryWord_new X).symm := by
        rw [← hollowVertex_of_eq _ hg, ← cancel_mono (eqToHom (hM.boundaryWord_new X)),
          hM.hollowVertex_vertices, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [hvg, TuraevViro.Excision.turnWalk_of_map (α := D) (emb := id) (A := leg M o X)
        (B := leg M o X) (ι₁ := ι) hM.injective (fun _ => rfl) hA (hB f) hS rfl
        (by rw [hw₀, List.map_id, hS]) (by rw [hdg, hw₁, List.map_id, List.cons_append]) χ
        (hM.boundaryWord_new X).symm p.symm, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    exact main _ hnew _
  have hR : ∃ p, (hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f)
      (Y' f) (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face (M'.flip d')) ≫ eqToHom pQ) ≫
        eqToHom p = φ₃ := by
    have hf : M.face (ι (base' (M'.face (M'.flip d')))) = M.face a := by rw [hb, ha']
    have hn : Y' (M'.face (M'.flip d')) = none := by rw [← hY _ hold, hf, hQn]
    refine ⟨listObj_eq_of_map hA (by rw [List.map_cons, ha', hH₂]), ?_⟩
    rw [← hφ₃, Category.assoc, eqToHom_trans, hollowVertex_of_eq _ hn,
      discTurn_of_side_eq _ hoff.symm, hollowVertex_of_eq _ hQn, hM.vertices_of_ne hg hY X χ ψ hold]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    have key : ∀ (g g' : F) (_ : g = g') {S Z : C} (p : S = discSource (Y g))
        (p' : S = discSource (Y g')) (q : boundaryWord M o base X g = Z)
        (q' : boundaryWord M o base X g' = Z),
        eqToHom p ≫ ψ g ≫ eqToHom q = eqToHom p' ≫ ψ g' ≫ eqToHom q' := by
      intro g g' he S Z p p' q q'
      subst he
      rfl
    exact key _ _ hf _ _ _ _
  obtain ⟨_, hT⟩ := hT
  obtain ⟨_, hR⟩ := hR
  refine ⟨pT, pQ, (hM'.boundaryWord_new _).trans
    (listObj_eq_of_map hA (by rw [List.map_append, hH₁, hH₂])), ?_⟩
  have key : ∀ {S A B Z : C} (p : A = B) (q : B = Z) (f : S ⟶ A),
      f ≫ eqToHom (p.trans q) = (f ≫ eqToHom p) ≫ eqToHom q := fun p q f => by simp
  refine (key (hM'.boundaryWord_new (fun e => X (em e)))
    (listObj_eq_of_map hA (by rw [List.map_append, hH₁, hH₂])) _).trans ?_
  rw [hM'.hollowVertex_vertices]
  exact eqToHom_contract_map hA ha ha' hH₁ hH₂ hev' hT hR

include hM hM' hB in
omit [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- A 2-cell with one side other than the merged ones is kept by merging twice. -/
theorem disc_mergeTwice (hb : ∀ f, M''.face (base'' f) = M''.face (base₂ f))
    (hold' : ∀ f, f ≠ g' → M'.face (ι' (base'' f)) ≠ g) {f : F''} {x : D''}
    (hne : f ≠ g') (hd : walk M'' (base₂ f) = [x]) :
    base'' f = base₂ f ∧
      base' (M'.face (ι' (base'' f))) = baseB (M'.face (ι' (base'' f))) ∧
      ι (base' (M'.face (ι' (base'' f)))) = ι (ι' x) ∧
      (walk M'' (base₂ f)).map (fun y => ι (ι' y)) = walk M (base (M.face (ι (ι' x)))) := by
  have hone : ∀ y, M''.face y = M''.face (base₂ f) → y = x := fun y hy => by
    have hm := (mem_walk_iff M'' (base₂ f) y).2 hy
    rwa [hd, List.mem_singleton] at hm
  have hbx : base'' f = x := hone _ (hb f)
  have e : base'' f = base₂ f := hbx.trans (hone _ rfl).symm
  set c := M'.face (ι' (base'' f))
  have e' : baseB c = ι' (base'' f) := hM'.base_old f hne
  have hwB : (walk M'' (base'' f)).map ι' = walk M' (baseB c) := hM'.walk_old f hne
  have hg : walk M' (baseB c) = [ι' x] := by rw [← hwB, e, hd, List.map_singleton]
  have e₁ : base' c = baseB c := by
    have hm : base' c ∈ walk M' (baseB c) := (mem_walk_iff M' _ _).2 (hB c)
    rw [hg, List.mem_singleton] at hm
    rw [hm, e', hbx]
  have hgx : ι (base' c) = ι (ι' x) := by rw [e₁, e', hbx]
  refine ⟨e, e₁, hgx, ?_⟩
  show (walk M'' _).map (ι ∘ ι') = _
  rw [← List.map_map, ← e, hwB, ← e₁, hM.walk_old c (hold' f hne), hgx]

include hM hM' in
/-- **The evaluation after merging twice.** -/
theorem evalGraph_mergeTwice (hb : ∀ f, M''.face (base'' f) = M''.face (base₂ f))
    (hbY : ∀ f, Y'' f ≠ none → base'' f = base₂ f) {T : TreeShape}
    (h : IsTreeSphere M'' base₂ Y'' g' T) (hold' : ∀ f, f ≠ g' → M'.face (ι' (base'' f)) ≠ g)
    (σ : D → D) (hσ : ∀ x, σ (ι (ι' x)) = ι (ι' ((M''.rot⁻¹ * M''.flip) x)))
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f)
    (hnew : M'.face d' = g) (hold : M'.face (M'.flip d') ≠ g)
    (hd' : baseB (M'.face d') = d') (hf' : baseB (M'.face (M'.flip d')) = M'.flip d')
    (hoff : baseB (M'.face (M'.flip d')) = base' (M'.face (M'.flip d')))
    (hwd' : walk M' d' = d' :: H₁) (hwf' : walk M' (M'.flip d') = M'.flip d' :: H₂)
    (ha : ι d' = a') (ha' : ι (M'.flip d') = a) (hS : K₁ ++ K₂ = L₁ ++ a' :: L₂) {P₁ P₂ : List D}
    (hQ : walk M a = a :: (P₂ ++ P₁)) (hQn : Y (M.face a) = none)
    (hK : ∀ y ∈ K₁ ++ K₂, Y (M.face y) = none)
    (hw : List.iterate σ (ι (ι' (base₂ g'))) (T.len 0) = P₁ ++ ((L₂ ++ L₁) ++ P₂))
    {ev' : leg M o X a ⊗ leg M o X a' ⟶ 𝟙_ C} {p' : _ = leg M o X a ⊗ leg M o X a'}
    (hev' : legPairing o' (fun e => X (em e)) d' = eqToHom p' ≫ ev')
    {φ : 𝟙_ C ⟶ listObj (leg M o X) (P₁ ++ a :: P₂)} {p₃ : boundaryWord M o base X (M.face a) = _}
    (hφ : hollowVertex Y ψ (M.face a) ≫ eqToHom p₃ =
      turnList (leg M o X) P₁ (a :: P₂) rfl rfl φ)
    {χ : 𝟙_ C ⟶ listObj (leg M o X) (K₁ ++ K₂)} :
    ∃ (pT : boundaryWord M' o' baseB (fun e => X (em e)) (M'.face d') =
          listObj (leg M' o' fun e => X (em e)) (d' :: H₁))
      (pQ : boundaryWord M' o' baseB (fun e => X (em e)) (M'.face (M'.flip d')) =
          listObj (leg M' o' fun e => X (em e)) (M'.flip d' :: H₂))
      (hb₀ : T.block σ (fun i => treeColour (Y (M.face (M.flip i)))) (ι (ι' (base₂ g'))) =
        treeBlock M'' base₂ Y'' g' T),
      evalGraph o'' h (fun e => X (em (em' e)))
          (fun f => discTurn M'' (leg M'' o'' fun e => X (em (em' e))) (hb f) (Y'' f) (hbY f)
            (hM'.vertices hg' hY' (fun e => X (em e))
              ((hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f) (Y' f)
                  (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face (M'.flip d')) ≫ eqToHom pQ) ≫
                contractLeg (legPairing o' (fun e => X (em e)) d')
                    (hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f)
                      (Y' f) (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face d') ≫ eqToHom pT) ▷
                  listObj (leg M' o' fun e => X (em e)) H₂ ≫
                (appIso (leg M' o' fun e => X (em e)) H₁ H₂).inv)
              (fun c => discTurn M' (leg M' o' fun e => X (em e)) (hB c) (Y' c) (hBY c)
                (hM.vertices hg hY X χ ψ c)) f)) =
        φ ≫ (appIso (leg M o X) P₁ (a :: P₂)).hom ≫
          listObj (leg M o X) P₁ ◁
            (contractLeg ev' (turnList (leg M o X) L₁ (a' :: L₂) hS rfl χ) ▷
                listObj (leg M o X) P₂ ≫
              (appIso (leg M o X) (L₂ ++ L₁) P₂).inv) ≫
          (appIso (leg M o X) P₁ ((L₂ ++ L₁) ++ P₂)).inv ≫ (castIso (leg M o X) hw.symm).hom ≫
          (T.value σ (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ)
              (pairTo o X) 0 (ι (ι' (base₂ g'))) (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
            eqToHom (congrArg (·.1) hb₀) := by
  classical
  set κ := fun x => ι (ι' x) with hκ
  have hA : ∀ x, leg M'' o'' (fun e => X (em (em' e))) x = leg M o X (κ x) := fun x =>
    (hM'.leg_eq (fun e => X (em e)) x).trans (hM.leg_eq X (ι' x))
  have hflip : ∀ x, κ (M''.flip x) = M.flip (κ x) := fun x =>
    (congrArg ι (hM'.flip_apply x)).trans (hM.flip_apply _)
  obtain ⟨pT, pQ, q, hq⟩ := vertices_mergeTwice hM hg hY hB hBY hM' hg' hY' ψ hnew hold hd' hf'
    hoff hwd' hwf' ha ha' hS (W := P₂ ++ P₁) hQ hQn hev'
    (φ₃ := turnList (leg M o X) P₁ (a :: P₂) rfl rfl φ) hφ (χ := χ)
  refine ⟨pT, pQ, ?_⟩
  have hdiscs : ∀ i ∈ T.leaves (⇑(M''.rot⁻¹ * M''.flip)) (base₂ g'),
      base'' (M''.face (M''.flip i)) = base₂ (M''.face (M''.flip i)) ∧
        base' (M'.face (ι' (base'' (M''.face (M''.flip i))))) =
          baseB (M'.face (ι' (base'' (M''.face (M''.flip i))))) ∧
        ι (base' (M'.face (ι' (base'' (M''.face (M''.flip i)))))) = M.flip (κ i) ∧
        (walk M'' (base₂ (M''.face (M''.flip i)))).map κ =
          walk M (base (M.face (M.flip (κ i)))) ∧
        Y'' (M''.face (M''.flip i)) = Y (M.face (M.flip (κ i))) := fun i hi => by
    have hne : M''.face (M''.flip i) ≠ g' := h.face_flip_ne hi
    obtain ⟨e, e₁, hgx, hwM⟩ := disc_mergeTwice hM hB hM' hb hold' hne (h.disc i hi)
    have hi' : ι (ι' (M''.flip i)) = M.flip (κ i) := hflip i
    rw [hi'] at hgx hwM
    refine ⟨e, e₁, hgx, hwM, ?_⟩
    rw [← hY' _ hne, ← hY _ (hold' _ hne), hgx]
  have hcol : ∀ z : D'', Y'' (M''.face z) = Y (M.face (κ z)) := fun z => by
    rw [hM'.colour_face hg' hY' (fun y hy => ?_) z, hM.colour_face hg hY hK (ι' z)]
    rcases List.mem_append.1 hy with hy | hy
    · rw [(mem_walk_iff M' d' y).1 (hwd' ▸ List.mem_cons_of_mem _ hy), hnew, hg]
    · rw [(mem_walk_iff M' _ y).1 (hwf' ▸ List.mem_cons_of_mem _ hy), ← hY _ hold]
      have hb : base' (M'.face (M'.flip d')) = M'.flip d' := hoff.symm.trans hf'
      rw [hb, ha', hQn]
  obtain ⟨hl, hb₀, heval⟩ := evalGraph_map (M := M) (o := o) (base := base) (Y := Y) (X := X) h σ
    hσ (hM.injective.comp hM'.injective) hflip
    (fun x => (hM'.orientation_eq x).trans (hM.orientation_eq _))
    (fun x => (congrArg (fun e => X (em e)) (hM'.edge_eq x)).trans (congrArg X (hM.edge_eq _)))
    (fun x => (hcol _).trans (congrArg (fun y => Y (M.face y)) (hflip x))) (ψ := ψ) (ψ' := fun f =>
      discTurn M'' (leg M'' o'' fun e => X (em (em' e))) (hb f) (Y'' f) (hbY f)
        (hM'.vertices hg' hY' (fun e => X (em e))
          ((hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f) (Y' f)
              (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face (M'.flip d')) ≫ eqToHom pQ) ≫
            contractLeg (legPairing o' (fun e => X (em e)) d')
                (hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f)
                  (Y' f) (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face d') ≫ eqToHom pT) ▷
              listObj (leg M' o' fun e => X (em e)) H₂ ≫
            (appIso (leg M' o' fun e => X (em e)) H₁ H₂).inv)
          (fun c => discTurn M' (leg M' o' fun e => X (em e)) (hB c) (Y' c) (hBY c)
            (hM.vertices hg hY X χ ψ c)) f)) (by
    intro i hi
    obtain ⟨e, e₁, hgx, hwM, hc⟩ := hdiscs i hi
    have hne : M''.face (M''.flip i) ≠ g' := h.face_flip_ne hi
    refine leafMate_map (hM.injective.comp hM'.injective) hflip
      (fun x => (hM'.orientation_eq x).trans (hM.orientation_eq _))
      (fun x => (congrArg (fun e => X (em e)) (hM'.edge_eq x)).trans
        (congrArg X (hM.edge_eq _))) i hc (h.disc i hi) hwM ?_
    show discTurn M'' _ (hb (M''.face (M''.flip i))) (Y'' (M''.face (M''.flip i)))
      (hbY (M''.face (M''.flip i))) _ = _
    rw [discTurn_of_side_eq _ e, hM'.vertices_of_ne hg' hY' _ _ _ hne]
    simp only [Category.assoc]
    rw [discTurn_of_side_eq _ e₁, hM.vertices_of_ne hg hY X χ ψ (hold' _ hne)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    have key : ∀ (c c' : F) (_ : c = c') {S Z : C} (p : S = discSource (Y c))
        (p' : S = discSource (Y c')) (q : boundaryWord M o base X c = Z)
        (q' : boundaryWord M o base X c' = Z),
        eqToHom p ≫ ψ c ≫ eqToHom q = eqToHom p' ≫ ψ c' ≫ eqToHom q' := by
      intro c c' he S Z p p' q q'
      subst he
      rfl
    exact key _ _ (congrArg M.face hgx) _ _ _ _)
  refine ⟨hb₀, heval.trans ?_⟩
  -- the vertex of the 2-cell
  set θ := contractLeg ev' (turnList (leg M o X) L₁ (a' :: L₂) hS rfl χ) with hθ
  set χ' := turnList (leg M o X) P₁ (a :: P₂) rfl rfl φ ≫ (appIso (leg M o X) (a :: P₂) P₁).hom ≫
    (θ ▷ listObj (leg M o X) P₂ ≫ (appIso (leg M o X) (L₂ ++ L₁) P₂).inv) ▷ listObj (leg M o X) P₁ ≫
      (appIso (leg M o X) ((L₂ ++ L₁) ++ P₂) P₁).inv with hχ'
  rw [discTurn_of_eq_none _ _ hg', Category.assoc, eqToHom_trans_assoc]
  erw [eqToHom_refl, Category.id_comp]
  rw [← hollowVertex_of_eq _ hg']
  have hH₁ : H₁.map ι = L₂ ++ L₁ := by
    have hw₀ : (walk M' (base' g)).map ι = L₁ ++ a' :: L₂ := hM.walk_new.trans hS
    obtain ⟨P, P', hp, hP, hP'⟩ := List.map_eq_append_iff.1 hw₀
    obtain ⟨y, P', rfl, hy, hP'⟩ := List.map_eq_cons_iff.1 hP'
    obtain rfl : y = d' := hM.injective (hy.trans ha.symm)
    have := (TuraevViro.Excision.walk_eq_cons_of_split hp).2
    rw [hwd'] at this
    rw [(List.cons.inj this).2, List.map_append, hP, hP']
  have hH₂ : H₂.map ι = P₂ ++ P₁ := by
    have hb' : base' (M'.face (M'.flip d')) = M'.flip d' := hoff.symm.trans hf'
    have hbf := hM.base_old _ hold
    have hwo := hM.walk_old _ hold
    rw [hb', ha'] at hbf hwo
    rw [hwf', List.map_cons, hbf, hQ] at hwo
    exact (List.cons.inj hwo).2
  have hwalk₁ : (walk M'' (base'' g')).map κ = ((L₂ ++ L₁) ++ P₂) ++ P₁ := by
    rw [show κ = ι ∘ ι' from rfl, ← List.map_map, hM'.walk_new, List.map_append, hH₁, hH₂,
      List.append_assoc, List.append_assoc, List.append_assoc]
  have hwalk₂ : (walk M'' (base₂ g')).map κ = P₁ ++ ((L₂ ++ L₁) ++ P₂) := by
    rw [h.word_eq, TreeShape.map_iterate _ σ κ (i := base₂ g') (i' := κ (base₂ g')) fun m _ =>
      Function.Semiconj.iterate_right (fun y => (hσ y).symm) m _, hw]
  have hv : hollowVertex Y'' (hM'.vertices hg' hY' (fun e => X (em e))
      ((hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f) (Y' f)
          (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face (M'.flip d')) ≫ eqToHom pQ) ≫
        contractLeg (legPairing o' (fun e => X (em e)) d')
            (hollowVertex Y' (fun f => discTurn M' (leg M' o' fun e => X (em e)) (hB f) (Y' f)
              (hBY f) (hM.vertices hg hY X χ ψ f)) (M'.face d') ≫ eqToHom pT) ▷
          listObj (leg M' o' fun e => X (em e)) H₂ ≫
        (appIso (leg M' o' fun e => X (em e)) H₁ H₂).inv)
      (fun c => discTurn M' (leg M' o' fun e => X (em e)) (hB c) (Y' c) (hBY c)
        (hM.vertices hg hY X χ ψ c))) g' =
      χ' ≫ eqToHom ((congrArg (listObj (leg M o X))
        (List.append_assoc (L₂ ++ L₁) P₂ P₁)).trans q.symm) := by
    rw [← cancel_mono (eqToHom q), hq, Category.assoc, eqToHom_trans,
      appIso_inv_whiskerRight (leg M o X) a (L₂ ++ L₁) P₂ P₁ θ, hχ']
    simp only [Category.assoc, castIso, eqToIso.hom]
  rw [hv,
    TuraevViro.Excision.turnWalk_of_map (α := D) (emb := id) (A := leg M o X) (B := leg M o X)
      (ι₁ := κ)
      (hM.injective.comp hM'.injective) (fun _ => rfl) hA (hb g')
      (L₁ := (L₂ ++ L₁) ++ P₂) (L₂ := P₁) (e := rfl) (e' := rfl)
      (by rw [hwalk₁, List.map_id]) (by rw [hwalk₂, List.map_id]) χ' _
      (listObj_eq_of_map hA hwalk₂).symm, hχ', turnList_comp_turnList]
  simp only [Category.assoc, castIso, eqToIso.hom, eqToHom_trans_assoc]

end ShortProofs.TuraevViroExtended
