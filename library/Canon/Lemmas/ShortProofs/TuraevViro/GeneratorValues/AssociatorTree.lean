/-
The two trees of a triangle and the evaluation of string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandVertices
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorErasure
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorSteps
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorWords
import Canon.Lemmas.StringNet.EdgeMoveFlip
import Canon.Lemmas.CategoryTheory.Monoidal.CenterEqToHom

/-!
# The two trees of a triangle

A decomposition has an ordinary triangle with the sides `L'`, `P`, `Q` and an ordinary 2-cell that
runs from `L` through the branches `a`, `r` and `c`.  Erasing the edge of `L` leaves a tree sphere
in which `a` is nested in the edge of `P`, erasing the edge of `Q` one in which it is beside it.
The evaluations on the two trees differ by the associator of the Drinfeld centre.

## Main results

* `evalGraph_nested`, `evalGraph_beside`: the two evaluations.
* `evalGraph_associator`: they differ by the associator.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M}

/-- The pairing across an edge bent to the other side is the pairing from the other dart. -/
theorem legPairing_eq_bentPairing (X : E → C) (Q : D) :
    legPairing o X Q = bentPairing (pairTo o X Q (M.flip Q)) := by
  have h := bend_legPairing o X (M.flip Q)
  have key : ∀ (Q₂ : D) (hQ₂ : Q₂ = Q) (h₁ : leg M o X (M.flip Q) ⊗ leg M o X Q₂ =
      leg M o X (M.flip Q₂) ⊗ leg M o X Q₂) (h₂ : leg M o X Q ⊗ leg M o X (M.flip Q) =
        leg M o X Q₂ ⊗ leg M o X (M.flip Q)) (ev : leg M o X Q₂ ⊗ leg M o X (M.flip Q) ⟶ 𝟙_ C),
      bentPairing ev = eqToHom h₁ ≫ legPairing o X Q₂ →
        legPairing o X Q = bentPairing (eqToHom h₂ ≫ ev) := by
    intro Q₂ hQ₂ h₁ h₂ ev he
    subst hQ₂
    simpa using he.symm
  have hp : pairTo o X Q (M.flip Q) = eqToHom (by rw [M.flip_flip]) ≫
      legPairing o X (M.flip Q) := by
    rw [pairTo, dif_pos (M.flip_flip Q).symm]
  rw [hp]
  exact key _ (M.flip_flip Q) _ _ _ h

omit [RigidCategory C] [PivotalCategoryB C] in
/-- Hollow vertices only depend on the colours up to equality. -/
theorem hollowVertex_eqToHom_comp {W : F → C} {Y Y₂ : F → Option (Center C)}
    (h : ∀ f, Y₂ f = Y f) (ψ : ∀ f, discSource (Y f) ⟶ W f) (f : F) :
    hollowVertex Y₂ (fun f => eqToHom (congrArg discSource (h f)) ≫ ψ f) f =
      hollowVertex Y ψ f := by
  obtain rfl : Y₂ = Y := funext h
  exact hollowVertex_congr _ (Category.id_comp _)

/-- The vertex in the merged 2-cell, as the contraction of two vertices. -/
theorem extendedEraseVertex_eq_contract {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o' : Orientation M'} {base : F → D}
    {base' : F' → D'} {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {X : E → C}
    (hc : EraseCompatible M M' ι d o o' base base') (hY : Y' (hc.1.faceMap (M.face d)) = none)
    (hY' : ∀ f, Y' (hc.1.faceMap f) = Y f)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) {f' : F'}
    (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d) {u v : D} {K₁ K₂ : List D} (hu : d = u)
    (hv : M.flip d = v) (h₁ : (walk M d).tail = K₁) (h₂ : (walk M (M.flip d)).tail = K₂)
    {ev : leg M o X v ⊗ leg M o X u ⟶ 𝟙_ C}
    {p : leg M o X (M.flip d) ⊗ leg M o X d = leg M o X v ⊗ leg M o X u}
    (hev : legPairing o X d = eqToHom p ≫ ev)
    {φ₁ : 𝟙_ C ⟶ listObj (leg M o X) (u :: K₁)} {φ₂ : 𝟙_ C ⟶ listObj (leg M o X) (v :: K₂)}
    {p₁ : boundaryWord M o base X (M.face d) = _}
    (hφ₁ : hollowVertex Y ψ (M.face d) ≫ eqToHom p₁ = φ₁)
    {p₂ : boundaryWord M o base X (M.face (M.flip d)) = _}
    (hφ₂ : hollowVertex Y ψ (M.face (M.flip d)) ≫ eqToHom p₂ = φ₂) :
    extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d)
        (fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f) f' =
      eqToHom (discSource_eq_unit (by rw [hc.eq_faceMap_of_new f' hx, hY])) ≫
        (φ₂ ≫ contractLeg ev φ₁ ▷ listObj (leg M o X) K₂ ≫
            (appIso (leg M o X) K₁ K₂).inv) ≫
          eqToHom (((congrArg (listObj (leg M o X)) (congrArg₂ (· ++ ·) h₁ h₂)).symm).trans
            (hc.listObj_new (fun b e => signed b (X e)) f' hx).symm) := by
  subst hu hv h₁ h₂
  simp only [extendedEraseVertex, dif_pos hx, eraseVertex]
  rw [← hφ₁, ← hφ₂, hev, ← hollowVertex_eqToHom_comp hY' ψ, ← hollowVertex_eqToHom_comp hY' ψ]
  simp only [castIso, eqToIso.hom, eqToHom_refl, Category.id_comp, Category.assoc]

variable {X : E → C} {a r c : TreeShape} {L P Q : D}

/-- The list of the sides of the triangle gives the steps around it. -/
theorem steps_triangle (hΔ : walk M (M.flip L) = [M.flip L, P, Q]) :
    (M.rot⁻¹ * M.flip) (M.flip L) = P ∧ (M.rot⁻¹ * M.flip) P = Q ∧
      (M.rot⁻¹ * M.flip) Q = M.flip L ∧ (walk M (M.flip L)).tail = [P, Q] := by
  have hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip L) = 3 := by
    simpa using congrArg List.length hΔ
  have h := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := M.flip L)
  rw [hn] at h
  have hl := hΔ
  rw [walk, hn] at hl
  have h1 : (M.rot⁻¹ * M.flip) (M.flip L) = P :=
    (List.cons.inj (List.cons.inj hl).2).1
  have h2 : (M.rot⁻¹ * M.flip) P = Q := by
    rw [← h1]
    exact (List.cons.inj (List.cons.inj (List.cons.inj hl).2).2).1
  refine ⟨h1, h2, ?_, by rw [hΔ]; rfl⟩
  rw [← h2, ← h1]
  exact h

/-- The sides after `L`, branch by branch. -/
theorem tail_branches (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L =
      a.len (r.len (c.len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P) :
    List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) (a.len (r.len (c.len 0 + 1) + 1)) =
      List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) (a.len 0) ++ M.flip Q ::
        (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) (r.len 0) ++
          M.flip P :: List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip P))
            (c.len 0)) ∧
    (walk M L).tail = List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L)
      (a.len (r.len (c.len 0 + 1) + 1)) ∧
    (⇑(M.rot⁻¹ * M.flip))^[r.len (c.len 0 + 1)] ((M.rot⁻¹ * M.flip) (M.flip Q)) = L := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a.iterate_branch, hQ, r.iterate_branch, hP]
  · rw [walk, hn]
    rfl
  · have h := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := L)
    rw [hn, Function.iterate_succ_apply, a.iterate_len, Function.iterate_succ_apply, hQ] at h
    exact h

variable {base : F → D} {Y : F → Option (Center C)}
  {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f}

/-- **The tree with the nested branch.** -/
theorem evalGraph_nested {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {ι : D' → D} {o' : Orientation M'} {base' : F' → D'} {Y' : F' → Option (Center C)} {f₁ : F'}
    (hc : EraseCompatible M M' ι (M.flip L) o o' base base')
    (hY : Y' (hc.1.faceMap (M.face (M.flip L))) = none) (hY' : ∀ f, Y' (hc.1.faceMap f) = Y f)
    (h : IsTreeSphere M' base' Y' f₁ (spike (spike a r) c))
    (hf : hc.1.faceMap (M.face (M.flip L)) = f₁)
    (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (r.len (c.len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P)
    (δ : 𝟙_ C ⟶ listObj (leg M o X) [M.flip L, P, Q])
    {pδ : boundaryWord M o base X (M.face (M.flip L)) = listObj (leg M o X) [M.flip L, P, Q]}
    (hδ : hollowVertex Y ψ (M.face (M.flip L)) ≫ eqToHom pδ = δ)
    (φ : 𝟙_ C ⟶ listObj (leg M o X)
      (L :: (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) (a.len 0) ++ M.flip Q ::
        (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) (r.len 0) ++
          M.flip P :: List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip P))
            (c.len 0)))))
    {pφ : boundaryWord M o base X (M.face L) = _}
    (hφ : hollowVertex Y ψ (M.face L) ≫ eqToHom pφ = φ) :
    ∃ hb : (a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) L) ⊗
        r.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) (M.flip Q))) ⊗
        c.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) (M.flip P)) = treeBlock M' base' Y' f₁ (spike (spike a r) c),
      evalGraph o' h (fun e => X (hc.1.edgeMap e))
          (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X (M.flip L))
            fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f) =
        (φ ≫ contractLeg (pairTo o X L (M.flip L)) δ ▷ _ ≫
            (appIso (leg M o X) [P, Q] _).inv) ≫
          leg M o X P ◁ leg M o X Q ◁ (branchesIso (leg M o X) _ _ _ _ _).hom ≫
          nestedValue (leg M o X) (⇑(M.rot⁻¹ * M.flip))
            (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X)
            a r c P Q ((M.rot⁻¹ * M.flip) L) (M.flip Q) ((M.rot⁻¹ * M.flip) (M.flip Q))
            (M.flip P) ((M.rot⁻¹ * M.flip) (M.flip P)) ≫ eqToHom (congrArg (·.1) hb) := by
  revert φ pφ hφ
  set s := ⇑(M.rot⁻¹ * M.flip)
  intro φ pφ hφ
  obtain ⟨hP₁, hQ₁, -, hT₁⟩ := steps_triangle hΔ
  obtain ⟨hW, hT₂, -⟩ := tail_branches hn hQ hP
  have hx : ι (base' f₁) = (M.rot⁻¹ * M.flip) (M.flip L) := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hN : ((walk M (M.flip L)).tail ++ (walk M (M.flip (M.flip L))).tail).length =
      a.len (r.len (c.len 0 + 1) + 1) + 2 := by
    rw [hT₁, M.flip_flip, hT₂]
    simp
  obtain ⟨hl₁, -⟩ := EraseCompatible.iterate_new_eq hc f₁ hx hσ hN
  rw [hT₁, M.flip_flip, hT₂, hP₁] at hl₁
  change P :: σ P :: List.iterate σ (σ (σ P)) _ = P :: Q :: _ at hl₁
  obtain ⟨-, hl₁⟩ := List.cons.inj hl₁
  obtain ⟨hσP, hl₁⟩ := List.cons.inj hl₁
  rw [hσP] at hl₁
  have hseg : ∀ m < a.len (r.len (c.len 0 + 1) + 1), σ^[m] (σ Q) = s^[m] (s L) :=
    fun m hm => iterate_eq_of_list_eq hl₁ hm
  have hσQ : σ Q = s L := hseg 0 (by rw [a.len_eq_add]; omega)
  rw [hσQ] at hseg
  obtain ⟨hsa, hq, hrest⟩ := a.branch_steps hseg
  rw [hQ] at hq hrest
  rw [hq] at hrest
  have hy : σ (M.flip Q) = s (M.flip Q) := hrest 0 (by rw [r.len_eq_add]; omega)
  rw [hy] at hrest
  obtain ⟨hsr, hp, hsc⟩ := r.branch_steps hrest
  rw [hP] at hp hsc
  rw [hp] at hsc
  obtain ⟨hl, hb, hval⟩ := TreeShape.value_nested (A := leg M o X) σ s
    (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X) a r c
    hσP hσQ hq hy hp hsa hsr hsc
  have hb₁ := hx.trans hP₁
  obtain ⟨hl₀, hb₀, heval⟩ := evalGraph_erase hc hY h hf X
    (fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f)
    (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X (M.flip L))
      fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f)
    (fun f _ e => by rw [eqToHom_refl, Category.comp_id])
    Y hY' ψ (fun f _ _ => ⟨rfl, by rw [eqToHom_refl, Category.comp_id]⟩) σ hσ
  have hb' : (spike (spike a r) c).block σ (fun i => treeColour (Y (M.face (M.flip i)))) (ι (base' f₁)) =
      (spike (spike a r) c).block σ (fun i => treeColour (Y (M.face (M.flip i)))) P :=
    congrArg _ hb₁
  refine ⟨hb.trans (hb'.symm.trans hb₀), heval.trans ?_⟩
  have hval' : ∀ (i : D) (hi : i = P) {W : C}
      (q : W = listObj (leg M o X) (List.iterate σ i ((spike (spike a r) c).len 0)))
      {Z : C} (q' : ((spike (spike a r) c).block σ (fun i => treeColour (Y (M.face (M.flip i))))
        i).1 = Z) (q'' : ((spike (spike a r) c).block σ
          (fun i => treeColour (Y (M.face (M.flip i)))) P).1 = Z),
      eqToHom q ≫ ((spike (spike a r) c).value σ (fun i => treeColour (Y (M.face (M.flip i))))
          (leafMate M o base Y X ψ) (pairTo o X) 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q' =
        eqToHom (q.trans (by rw [hi])) ≫
          ((spike (spike a r) c).value σ (fun i => treeColour (Y (M.face (M.flip i))))
            (leafMate M o base Y X ψ) (pairTo o X) 0 P (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q'' := by
    intro i hi W q Z q' q''
    subst hi
    rfl
  refine (congrArg (fun m => _ ≫ _ ≫ m) (hval' _ hb₁ hl₀ _
    (congrArg (·.1) (hb'.symm.trans hb₀)))).trans ?_
  rw [hval]
  rw [extendedEraseVertex_eq_contract hc hY hY' ψ hx (u := M.flip L) (v := L) rfl (M.flip_flip L)
    hT₁ ((congrArg (fun d => (walk M d).tail) (M.flip_flip L)).trans (hT₂.trans hW))
    (ev := pairTo o X L (M.flip L))
    (p := congrArg (fun d => leg M o X d ⊗ leg M o X (M.flip L)) (M.flip_flip L))
    (by rw [pairTo, dif_pos (M.flip_flip L).symm, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp])
    hδ (p₂ := (congrArg (boundaryWord M o base X)
      (congrArg M.face (M.flip_flip L))).trans pφ)
    (φ₂ := φ) ?_]
  · simp only [castIso, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)
  · have key : ∀ (g g' : F) (he : g = g') {Z : C} (q : boundaryWord M o base X g = Z)
        (q' : boundaryWord M o base X g' = Z),
        hollowVertex Y ψ g ≫ eqToHom q = hollowVertex Y ψ g' ≫ eqToHom q' := by
      intro g g' he Z q q'
      subst he
      rfl
    rw [← hφ]
    exact key _ _ (congrArg M.face (M.flip_flip L)) _ _

/-- A turned ordinary vertex, on a list of the sides. -/
theorem hollowVertex_discTurn {baseB : F → D} (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f) {g : F} (hg : Y g = none) {L₁ L₂ : List D}
    (hw : walk M (base g) = L₁ ++ L₂) (hw' : walk M (baseB g) = L₂ ++ L₁)
    (χ : 𝟙_ C ⟶ listObj (leg M o X) (L₁ ++ L₂))
    {p : boundaryWord M o base X g = listObj (leg M o X) (L₁ ++ L₂)}
    (hχ : hollowVertex Y ψ g ≫ eqToHom p = χ) :
    hollowVertex Y (fun f => discTurn M (leg M o X) (hB f) (Y f) (hBY f) (ψ f)) g ≫
        eqToHom (congrArg (listObj (leg M o X)) hw') =
      turnList (leg M o X) L₁ L₂ rfl rfl χ := by
  have h : hollowVertex Y ψ g = χ ≫ eqToHom p.symm := by
    rw [← hχ, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hollowVertex_of_eq _ hg, discTurn_of_eq_none _ _ hg, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← hollowVertex_of_eq _ hg, h,
    TuraevViro.Excision.turnWalk_of_map (α := D) (emb := id) (A := leg M o X) (B := leg M o X)
      (ι₁ := id) (A₁ := leg M o X) Function.injective_id (fun _ => rfl) (fun _ => rfl) (hB g)
      (e := rfl)
      (e' := rfl) (by simpa using hw) (by simpa using hw') χ p.symm
      (congrArg (listObj (leg M o X)) hw').symm,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **The tree with the branch beside the others.** -/
theorem evalGraph_beside {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {ι : D' → D} {o' : Orientation M'} {baseB : F → D} {base' base'' : F' → D'}
    {Y' : F' → Option (Center C)} {f₂ : F'}
    (hc : EraseCompatible M M' ι Q o o' baseB base')
    (hY : Y' (hc.1.faceMap (M.face Q)) = none) (hY' : ∀ f, Y' (hc.1.faceMap f) = Y f)
    (h : IsTreeSphere M' base'' Y' f₂ (spike a (spike r c)))
    (hf : hc.1.faceMap (M.face Q) = f₂) (hL : ι (base'' f₂) = L)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face Q → f ≠ M.face (M.flip Q) → base f = baseB f)
    (hb' : ∀ f, M'.face (base' f) = M'.face (base'' f))
    (hbY' : ∀ f, Y' f ≠ none → base' f = base'' f)
    (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (r.len (c.len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P)
    (hbl : base (M.face (M.flip L)) = M.flip L) (hbL : base (M.face L) = L)
    (δ : 𝟙_ C ⟶ listObj (leg M o X) [M.flip L, P, Q])
    {pδ : boundaryWord M o base X (M.face (M.flip L)) = listObj (leg M o X) [M.flip L, P, Q]}
    (hδ : hollowVertex Y ψ (M.face (M.flip L)) ≫ eqToHom pδ = δ)
    (φ : 𝟙_ C ⟶ listObj (leg M o X)
      (L :: (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) (a.len 0) ++ M.flip Q ::
        (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) (r.len 0) ++
          M.flip P :: List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip P))
            (c.len 0)))))
    {pφ : boundaryWord M o base X (M.face L) = _}
    (hφ : hollowVertex Y ψ (M.face L) ≫ eqToHom pφ = φ) :
    ∃ hb : a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) L) ⊗
        (r.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) (M.flip Q)) ⊗
        c.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) (M.flip P))) = treeBlock M' base'' Y' f₂ (spike a (spike r c)),
      evalGraph o' h (fun e => X (hc.1.edgeMap e))
          (fun f => discTurn M' (leg M' o' fun e => X (hc.1.edgeMap e)) (hb' f) (Y' f) (hbY' f)
            (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X Q)
              (fun f => eqToHom (congrArg discSource (hY' f)) ≫
                discTurn M (leg M o X) (hB f) (Y f) (hBY f) (ψ f)) f)) =
        (φ ≫ (appIso (leg M o X) (L :: _) _).hom ≫
            listObj (leg M o X) (L :: List.iterate (⇑(M.rot⁻¹ * M.flip))
              ((M.rot⁻¹ * M.flip) L) (a.len 0)) ◁
              (contractLeg (bentPairing (pairTo o X Q (M.flip Q)))
                  (turnList (leg M o X) [M.flip L, P] [Q] rfl rfl δ) ▷ _ ≫
                (appIso (leg M o X) [M.flip L, P] _).inv) ≫
            (appIso (leg M o X) (L :: _) _).inv) ≫
          leg M o X L ◁ ((appIso (leg M o X) _ _).hom ≫
              listObj (leg M o X) (List.iterate (⇑(M.rot⁻¹ * M.flip))
                ((M.rot⁻¹ * M.flip) L) (a.len 0)) ◁ leg M o X (M.flip L) ◁ leg M o X P ◁
              (appIso (leg M o X)
                (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) (r.len 0))
                (M.flip P :: List.iterate (⇑(M.rot⁻¹ * M.flip))
                  ((M.rot⁻¹ * M.flip) (M.flip P)) (c.len 0))).hom) ≫
          besideValue (leg M o X) (⇑(M.rot⁻¹ * M.flip))
            (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X)
            a r c L ((M.rot⁻¹ * M.flip) L) (M.flip L) P ((M.rot⁻¹ * M.flip) (M.flip Q))
            (M.flip P) ((M.rot⁻¹ * M.flip) (M.flip P)) ≫ eqToHom (congrArg (·.1) hb) := by
  revert δ pδ hδ φ pφ hφ
  set s := ⇑(M.rot⁻¹ * M.flip)
  set A := leg M o X
  set La := List.iterate s (s L) (a.len 0) with hLa
  set Mr := List.iterate s (s (M.flip Q)) (r.len 0) ++
    M.flip P :: List.iterate s (s (M.flip P)) (c.len 0) with hMr
  intro δ pδ hδ φ pφ hφ
  obtain ⟨hlP, hPQ, hQl, -⟩ := steps_triangle hΔ
  replace hlP : s (M.flip L) = P := hlP
  replace hPQ : s P = Q := hPQ
  replace hQl : s Q = M.flip L := hQl
  obtain ⟨hW, -, hR⟩ := tail_branches hn hQ hP
  replace hR : s^[r.len (c.len 0 + 1)] (s (M.flip Q)) = L := hR
  have hper : ∀ (m : ℕ) (x : D), Function.minimalPeriod s (s^[m] x) = Function.minimalPeriod s x :=
    fun m x => Function.minimalPeriod_apply_iterate
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts x) m
  have hsQ : s^[2] (M.flip L) = Q := (congrArg s hlP).trans hPQ
  have hsq : s^[a.len 0 + 1] L = M.flip Q :=
    (Function.iterate_succ_apply s _ L).trans ((a.iterate_len s 0 (s L)).trans hQ)
  have hwQ : walk M Q = [Q, M.flip L, P] := by
    have h3 : Function.minimalPeriod s (M.flip L) = 3 := by
      have := congrArg List.length hΔ
      rwa [List.length_iterate] at this
    rw [walk, ← hsQ, hper, h3, hsQ]
    change [Q, s Q, s (s Q)] = _
    rw [hQl, hlP]
  have hMr' : List.iterate s (s (M.flip Q)) (r.len (c.len 0 + 1)) = Mr := by
    rw [r.iterate_branch, hP]
  have hwq : walk M (M.flip Q) = M.flip Q :: (Mr ++ L :: La) := by
    rw [walk, ← hsq, hper, hn, hsq]
    change M.flip Q :: List.iterate s (s (M.flip Q)) _ = _
    rw [show a.len (r.len (c.len 0 + 1) + 1) = r.len (c.len 0 + 1) + (a.len 0 + 1) by
      rw [a.len_eq_add]; omega, List.iterate_add, hR, hMr']
    rfl
  have hx : ι (base' f₂) = (M.rot⁻¹ * M.flip) Q := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hT : (walk M Q).tail ++ (walk M (M.flip Q)).tail =
      [M.flip L, P] ++ (Mr ++ L :: La) := by
    rw [hwQ, hwq]
    rfl
  have hN : ((walk M Q).tail ++ (walk M (M.flip Q)).tail).length =
      a.len (r.len (c.len 0 + 1) + 1) + 2 := by
    rw [hT, a.len_eq_add, ← hMr', hLa]
    simp
    omega
  obtain ⟨hl₂, hwrap⟩ := EraseCompatible.iterate_new_eq hc f₂ hx hσ hN
  rw [hT, show (M.rot⁻¹ * M.flip) Q = M.flip L from hQl] at hl₂
  rw [show (M.rot⁻¹ * M.flip) Q = M.flip L from hQl] at hwrap
  change M.flip L :: σ (M.flip L) :: List.iterate σ (σ (σ (M.flip L))) _ =
    M.flip L :: P :: (Mr ++ L :: La) at hl₂
  obtain ⟨-, hl₂⟩ := List.cons.inj hl₂
  obtain ⟨hσl, hl₂⟩ := List.cons.inj hl₂
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hσl] at hwrap
  rw [hσl] at hl₂
  have hN' : a.len (r.len (c.len 0 + 1) + 1) = r.len (c.len 0 + 1) + (a.len 0 + 1) := by
    rw [a.len_eq_add]; omega
  have hlist : List.iterate σ (σ P) (a.len (r.len (c.len 0 + 1) + 1)) =
      List.iterate s (s (M.flip Q)) (a.len (r.len (c.len 0 + 1) + 1)) := by
    rw [hl₂, hN', List.iterate_add, hR, hMr']
    rfl
  have hseg : ∀ m < a.len (r.len (c.len 0 + 1) + 1), σ^[m] (σ P) = s^[m] (s (M.flip Q)) :=
    fun m hm => iterate_eq_of_list_eq hlist hm
  have hσP : σ P = s (M.flip Q) := hseg 0 (by rw [hN']; omega)
  rw [hσP] at hseg hwrap
  have hσR : σ^[r.len (c.len 0 + 1)] (s (M.flip Q)) = L := (hseg _ (by omega)).trans hR
  have hsa : ∀ m < a.len 0, σ^[m] (σ L) = s^[m] (s L) := fun m hm => by
    have := hseg (m + 1 + r.len (c.len 0 + 1)) (by omega)
    rwa [Function.iterate_add_apply σ, hσR, Function.iterate_succ_apply σ,
      Function.iterate_add_apply s, hR, Function.iterate_succ_apply s] at this
  have hl : a.last σ (σ L) = M.flip L := by
    refine (a.iterate_len σ 0 (σ L)).symm.trans ?_
    rw [← Function.iterate_succ_apply]
    conv_lhs => rw [← hσR, ← Function.iterate_add_apply]
    rw [show a.len 0 + 1 + r.len (c.len 0 + 1) = a.len (r.len (c.len 0 + 1) + 1) by omega]
    exact hwrap
  have hrest : ∀ m < r.len (c.len 0 + 1), σ^[m] (s (M.flip Q)) = s^[m] (s (M.flip Q)) :=
    fun m hm => hseg m (by omega)
  obtain ⟨hsr, hp, hsc⟩ := r.branch_steps hrest
  rw [hP] at hp hsc
  rw [hp] at hsc
  obtain ⟨hlw, hb, hval⟩ := TreeShape.value_beside (A := A) σ s
    (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X) a r c
    hl hσl hσP hp hsa hsr hsc
  obtain ⟨hl₀, hb₀, heval⟩ := evalGraph_erase hc hY h hf X
    (fun f => eqToHom (congrArg discSource (hY' f)) ≫
      discTurn M A (hB f) (Y f) (hBY f) (ψ f))
    (fun f => discTurn M' (leg M' o' fun e => X (hc.1.edgeMap e)) (hb' f) (Y' f) (hbY' f)
      (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X Q)
        (fun f => eqToHom (congrArg discSource (hY' f)) ≫
          discTurn M A (hB f) (Y f) (hBY f) (ψ f)) f))
    (fun f _ e => discTurn_of_side_eq _ e _ _ _ _)
    Y hY' ψ (fun f h₁ h₂ => ⟨hoff f h₁ h₂, congrArg (_ ≫ ·)
      (discTurn_of_side_eq _ (hoff f h₁ h₂) _ _ _ _)⟩) σ hσ
  have hb₂ : (spike a (spike r c)).block σ (fun i => treeColour (Y (M.face (M.flip i))))
      (ι (base'' f₂)) =
    (spike a (spike r c)).block σ (fun i => treeColour (Y (M.face (M.flip i)))) L :=
    congrArg _ hL
  refine ⟨hb.trans (hb₂.symm.trans hb₀), heval.trans ?_⟩
  have hval' : ∀ (i : D) (hi : i = L) {W : C}
      (q : W = listObj A (List.iterate σ i ((spike a (spike r c)).len 0)))
      {Z : C} (q' : ((spike a (spike r c)).block σ (fun i => treeColour (Y (M.face (M.flip i))))
        i).1 = Z) (q'' : ((spike a (spike r c)).block σ
          (fun i => treeColour (Y (M.face (M.flip i)))) L).1 = Z),
      eqToHom q ≫ ((spike a (spike r c)).value σ (fun i => treeColour (Y (M.face (M.flip i))))
          (leafMate M o base Y X ψ) (pairTo o X) 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q' =
        eqToHom (q.trans (by rw [hi])) ≫
          ((spike a (spike r c)).value σ (fun i => treeColour (Y (M.face (M.flip i))))
            (leafMate M o base Y X ψ) (pairTo o X) 0 L (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q'' := by
    intro i hi W q Z q' q''
    subst hi
    rfl
  refine (congrArg (fun m => _ ≫ _ ≫ m) (hval' _ hL hl₀ _
    (congrArg (·.1) (hb₂.symm.trans hb₀)))).trans ?_
  rw [hval]
  have hwL : walk M L = (L :: La) ++ (M.flip Q :: Mr) := by
    rw [walk, hn]
    exact congrArg (L :: ·) hW
  have hgQ : M.face (M.flip Q) = M.face L := (mem_walk_iff M _ _).1 (by rw [hwL]; simp)
  have hgl : M.face Q = M.face (M.flip L) := (mem_walk_iff M _ _).1 (by rw [hΔ]; simp)
  have hQnone : Y (M.face Q) = none := by rw [← hY', hY]
  have hqnone : Y (M.face (M.flip Q)) = none := by rw [← hY', hc.faceMap_face_flip, hY]
  have key : ∀ (g g' : F) (_ : g = g') {Z : C} (q : boundaryWord M o base X g = Z)
      (q' : boundaryWord M o base X g' = Z),
      hollowVertex Y ψ g ≫ eqToHom q = hollowVertex Y ψ g' ≫ eqToHom q' := by
    intro g g' he Z q q'
    subst he
    rfl
  have hφ₂ := hollowVertex_discTurn (o := o) (X := X) (ψ := ψ) hB hBY hqnone
    (show walk M (base (M.face (M.flip Q))) = (L :: La) ++ (M.flip Q :: Mr) by rw [hgQ, hbL, hwL])
    (show walk M (baseB (M.face (M.flip Q))) = (M.flip Q :: Mr) ++ (L :: La) by
      rw [hc.2.2.2.1, hwq]; rfl)
    φ (p := (congrArg (boundaryWord M o base X) hgQ).trans pφ)
    ((key _ _ hgQ _ pφ).trans hφ)
  have hχ₂ := hollowVertex_discTurn (o := o) (X := X) (ψ := ψ) hB hBY hQnone
    (show walk M (base (M.face Q)) = [M.flip L, P] ++ [Q] by rw [hgl, hbl, hΔ]; rfl)
    (show walk M (baseB (M.face Q)) = [Q] ++ [M.flip L, P] by rw [hc.2.2.1, hwQ]; rfl)
    δ (p := (congrArg (boundaryWord M o base X) hgl).trans pδ)
    ((key _ _ hgl _ pδ).trans hδ)
  rw [discTurn_of_eq_none _ _ h.ordinary,
    extendedEraseVertex_eq_contract hc hY hY' (fun f => discTurn M A (hB f) (Y f) (hBY f) (ψ f))
      hx (u := Q) (v := M.flip Q) rfl rfl (K₁ := [M.flip L, P]) (K₂ := Mr ++ L :: La)
      (by rw [hwQ]; rfl) (by rw [hwq]; rfl) (ev := bentPairing (pairTo o X Q (M.flip Q))) (p := rfl)
      (by rw [eqToHom_refl, Category.id_comp]; exact legPairing_eq_bentPairing X Q)
      hχ₂ hφ₂, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  set θ := contractLeg (bentPairing (pairTo o X Q (M.flip Q)))
    (turnList A [M.flip L, P] [Q] rfl rfl δ)
  have hins : turnList A (L :: La) (M.flip Q :: Mr) rfl rfl φ ≫ θ ▷ listObj A (Mr ++ L :: La) ≫
      (appIso A [M.flip L, P] (Mr ++ L :: La)).inv =
      turnList A (L :: La) (M.flip Q :: Mr) rfl rfl φ ≫
        (appIso A (M.flip Q :: Mr) (L :: La)).hom ≫
          (θ ▷ listObj A Mr ≫ (appIso A [M.flip L, P] Mr).inv) ▷ listObj A (L :: La) ≫
            (appIso A ([M.flip L, P] ++ Mr) (L :: La)).inv := by
    refine congrArg (_ ≫ ·) ((appIso_inv_whiskerRight A (M.flip Q) [M.flip L, P] Mr (L :: La)
      θ).trans ?_)
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))
  rw [hins]
  have hwalk' : (walk M' (base'' f₂)).map ι = (L :: La) ++ ([M.flip L, P] ++ Mr) := by
    rw [h.word_eq, TreeShape.map_iterate _ σ ι (i := base'' f₂) (i' := L) fun m _ =>
      (Function.Semiconj.iterate_right (fun y => (hσ y).symm) m _).trans
        (congrArg σ^[m] hL), hlw]
    rfl
  have hwalk : (walk M' (base' f₂)).map ι = ([M.flip L, P] ++ Mr) ++ (L :: La) := by
    rw [hc.map_walk_new f₂ hx, hT]
    rfl
  have hturn : ∀ {W : C} (χ'' : 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => X (hc.1.edgeMap e)) f₂)
      (χ' : 𝟙_ C ⟶ listObj A (([M.flip L, P] ++ Mr) ++ (L :: La))) (p q)
      (g : listObj A ((L :: La) ++ ([M.flip L, P] ++ Mr)) ⟶ W) (_ : χ'' = χ' ≫ eqToHom p),
      turnWalk M' (leg M' o' fun e => X (hc.1.edgeMap e)) (hb' f₂) χ'' ≫ eqToHom q ≫ g =
        turnList A ([M.flip L, P] ++ Mr) (L :: La) rfl rfl χ' ≫ g := fun χ'' χ' p q g hχ => by
    rw [hχ, TuraevViro.Excision.turnWalk_of_map (α := D) (emb := id) (A := A) (B := A) (ι₁ := ι)
      hc.1.injective (fun _ => rfl)
      (fun x => leg_map hc.2.1 (fun y => congrArg X (hc.1.edgeMap_edge y)) x) (hb' f₂)
      (e := rfl) (e' := rfl) (by rw [hwalk, List.map_id]) (by rw [hwalk', List.map_id])
      χ' p q.symm, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simp only [Category.assoc, castIso, eqToIso.hom, eqToHom_trans, eqToHom_trans_assoc]
  refine (congrArg (eqToHom _ ≫ ·) (hturn _
    (turnList A (L :: La) (M.flip Q :: Mr) rfl rfl φ ≫ (appIso A (M.flip Q :: Mr) (L :: La)).hom ≫
      (θ ▷ listObj A Mr ≫ (appIso A [M.flip L, P] Mr).inv) ▷ listObj A (L :: La) ≫
        (appIso A ([M.flip L, P] ++ Mr) (L :: La)).inv) ?_ _ _ ?_)).trans ?_
  · exact ((congrArg (listObj A) (List.append_assoc [M.flip L, P] Mr (L :: La))).trans
      (congrArg (listObj A) hT).symm).trans
        (hc.listObj_new (fun b e => signed b (X e)) f₂ hx).symm
  · simp only [Category.assoc]
  · rw [turnList_comp_turnList]
    simp only [Category.assoc]
    exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)

/-- **The evaluations on the two trees differ by the associator.** -/
theorem evalGraph_associator {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁} {base₁ : F₁ → D₁}
    {Y₁ : F₁ → Option (Center C)} {f₁ : F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D}
    {o₂ : Orientation M₂} {baseB : F → D} {base₂ base₂' : F₂ → D₂}
    {Y₂ : F₂ → Option (Center C)} {f₂ : F₂}
    (hc₁ : EraseCompatible M M₁ ι₁ (M.flip L) o o₁ base base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face (M.flip L))) = none)
    (hY₁ : ∀ f, Y₁ (hc₁.1.faceMap f) = Y f)
    (h₁ : IsTreeSphere M₁ base₁ Y₁ f₁ (spike (spike a r) c))
    (hf₁ : hc₁.1.faceMap (M.face (M.flip L)) = f₁)
    (hc₂ : EraseCompatible M M₂ ι₂ Q o o₂ baseB base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face Q)) = none) (hY₂ : ∀ f, Y₂ (hc₂.1.faceMap f) = Y f)
    (h₂ : IsTreeSphere M₂ base₂' Y₂ f₂ (spike a (spike r c)))
    (hf₂ : hc₂.1.faceMap (M.face Q) = f₂) (hL : ι₂ (base₂' f₂) = L)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face Q → f ≠ M.face (M.flip Q) → base f = baseB f)
    (hb' : ∀ f, M₂.face (base₂ f) = M₂.face (base₂' f))
    (hbY' : ∀ f, Y₂ f ≠ none → base₂ f = base₂' f)
    (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (r.len (c.len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P) :
    ∃ (e₁ : treeBlock M₁ base₁ Y₁ f₁ (spike (spike a r) c) =
        (a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) L) ⊗
          r.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) (M.flip Q))) ⊗
          c.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) (M.flip P)))
      (e₂ : a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) L) ⊗
          (r.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) (M.flip Q)) ⊗
          c.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
            ((M.rot⁻¹ * M.flip) (M.flip P))) =
        treeBlock M₂ base₂' Y₂ f₂ (spike a (spike r c))),
      evalGraph o₂ h₂ (fun e => X (hc₂.1.edgeMap e))
          (fun f => discTurn M₂ (leg M₂ o₂ fun e => X (hc₂.1.edgeMap e)) (hb' f) (Y₂ f) (hbY' f)
            (extendedEraseVertex hc₂ hn₂ (fun b e => signed b (X e)) (legPairing o X Q)
              (fun f => eqToHom (congrArg discSource (hY₂ f)) ≫
                discTurn M (leg M o X) (hB f) (Y f) (hBY f) (ψ f)) f)) =
        evalGraph o₁ h₁ (fun e => X (hc₁.1.edgeMap e))
            (extendedEraseVertex hc₁ hn₁ (fun b e => signed b (X e))
              (legPairing o X (M.flip L)) fun f => eqToHom (congrArg discSource (hY₁ f)) ≫ ψ f) ≫
          (eqToHom e₁ ≫ (α_ _ _ _).hom ≫ eqToHom e₂).f := by
  have hbl : base (M.face (M.flip L)) = M.flip L := hc₁.2.2.1
  have hbL : base (M.face L) = L := by
    have := hc₁.2.2.2.1
    rwa [M.flip_flip] at this
  obtain ⟨hW, -, -⟩ := tail_branches hn hQ hP
  have hwL : walk M (base (M.face L)) = L :: (List.iterate (⇑(M.rot⁻¹ * M.flip))
      ((M.rot⁻¹ * M.flip) L) (a.len 0) ++ M.flip Q :: (List.iterate (⇑(M.rot⁻¹ * M.flip))
        ((M.rot⁻¹ * M.flip) (M.flip Q)) (r.len 0) ++ M.flip P :: List.iterate
          (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip P)) (c.len 0))) := by
    rw [hbL, walk, hn]
    exact congrArg (L :: ·) hW
  set φ := hollowVertex Y ψ (M.face L) ≫ eqToHom (congrArg (listObj (leg M o X)) hwL) with hφ
  set δ := hollowVertex Y ψ (M.face (M.flip L)) ≫ eqToHom (congrArg (listObj (leg M o X))
    ((congrArg (walk M) hbl).trans hΔ)) with hδ
  obtain ⟨e₁, he₁⟩ := evalGraph_nested hc₁ hn₁ hY₁ h₁ hf₁ hΔ hn hQ hP δ hδ.symm φ hφ.symm
  obtain ⟨e₂, he₂⟩ := evalGraph_beside hc₂ hn₂ hY₂ h₂ hf₂ hL hB hBY hoff hb' hbY' hΔ hn hQ hP
    hbl hbL δ hδ.symm φ hφ.symm
  refine ⟨e₁.symm, e₂, ?_⟩
  have key := merged_comp_associator (leg M o X) (⇑(M.rot⁻¹ * M.flip))
    (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X) a r c
    P Q ((M.rot⁻¹ * M.flip) L) (M.flip Q) L (M.flip L) ((M.rot⁻¹ * M.flip) (M.flip Q))
    (M.flip P) ((M.rot⁻¹ * M.flip) (M.flip P))
    (turnList (leg M o X) [M.flip L, P] [Q] rfl rfl δ) φ
  rw [turnList_turnList] at key
  rw [he₁, he₂]
  simp only [Center.comp_f, Center.eqToHom_f, Category.assoc] at key ⊢
  refine ((reassoc_of% key) _).symm.trans ?_
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end ShortProofs.TuraevViroExtended
