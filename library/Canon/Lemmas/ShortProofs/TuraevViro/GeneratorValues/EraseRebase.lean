/-
Other first sides pass through the erasure of a vertex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseWords
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.ExtendedRebase

/-!
# First sides and the erasure of a vertex

Bundling the strands at a vertex of valency two acts side by side on the word of a 2-cell.  So it
commutes with turning the vertex of the graph in the 2-cell to another first side.

## Main results

* `turnList_comp_blockMap`: turning a word and taking products over blocks.
* `extendedEraseVertexNet_extendedRebase`: other first sides commute with the erasure.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Turning a word of blocks and taking the products over the blocks. -/
theorem turnList_comp_blockMap {L L' : Type t} {A : L → C} {B : L' → C} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ⟶ B x) {K K' : List L} {W W' : List L'} (P Q : List L')
    (f₁ : W = P ++ Q) (f₂ : W' = Q ++ P) (hK : K = W.flatMap s) (hK' : K' = W'.flatMap s)
    (e₁ : K = P.flatMap s ++ Q.flatMap s) (e₂ : K' = Q.flatMap s ++ P.flatMap s)
    (ψ : 𝟙_ C ⟶ listObj A K) :
    turnList B P Q f₁ f₂ (ψ ≫ (castIso A hK).hom ≫ Autonomous.blockMap s g W) =
      turnList A (P.flatMap s) (Q.flatMap s) e₁ e₂ ψ ≫ (castIso A hK').hom ≫
        Autonomous.blockMap s g W' := by
  subst f₁ f₂ hK hK'
  rw [turnList_apply, turnList_apply]
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
    Category.assoc]
  rw [← blockMap_append s g P Q]
  have hswap : (Autonomous.blockMap s g Q ⊗ₘ Autonomous.blockMap s g P) ≫ (appIso B Q P).inv =
      (appIso A (Q.flatMap s) (P.flatMap s)).inv ≫ (castIso A e₂).inv ≫
        Autonomous.blockMap s g (Q ++ P) := by
    rw [← cancel_epi (appIso A (Q.flatMap s) (P.flatMap s)).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi (castIso A e₂).hom, Iso.hom_inv_id_assoc, reassoc_of% blockMap_append s g Q P,
      Iso.hom_inv_id, Category.comp_id]
  have h := turnEquiv_comp_tensorHom
    (ψ ≫ (castIso A e₁).hom ≫ (appIso A (P.flatMap s) (Q.flatMap s)).hom)
    (Autonomous.blockMap s g P) (Autonomous.blockMap s g Q)
  simp only [Category.assoc] at h
  rw [h, Category.assoc, hswap]

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} (h : M.IsVertexErasure M' ι d)
  (ho : ∀ x, o'.1 x = o.1 (ι x))

/-- Turning the bundled word of a 2-cell is bundling the turned word. -/
theorem turnWalk_comp_bundle (X : E → C) {a a' : D'} (hf' : M'.face a = M'.face a')
    (hf : M.face (ι a) = M.face (ι a')) (ψ : 𝟙_ C ⟶ listObj (leg M o X) (walk M (ι a))) :
    turnWalk M' (leg M' o' (eraseVertexColour M ι d o' X)) hf'
        (ψ ≫ (castIso (leg M o X) (walk_eq_flatMap_sides h a)).hom ≫
          Autonomous.blockMap _ (fun y => (legIso h ho X y).hom) (walk M' a)) =
      turnWalk M (leg M o X) hf ψ ≫ (castIso (leg M o X) (walk_eq_flatMap_sides h a')).hom ≫
        Autonomous.blockMap _ (fun y => (legIso h ho X y).hom) (walk M' a') := by
  obtain ⟨s, hs⟩ : ∃ s : D' → List D, s = fun y => sides M (isMerged M ι d y) (ι y) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) a = n := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, walkIndex M' a a' = j := ⟨_, rfl⟩
  have hjn : j < n := hn ▸ hj ▸ walkIndex_lt hf'
  obtain ⟨P, hP⟩ : ∃ P, List.iterate (⇑(M'.rot⁻¹ * M'.flip)) a j = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, List.iterate (⇑(M'.rot⁻¹ * M'.flip)) a' (n - j) = Q := ⟨_, rfl⟩
  have p₁ : walk M' a = P ++ Q := by
    rw [← hP, ← hQ, ← hj, ← hn]
    exact walk_eq_append hf'
  have p₂ : walk M' a' = Q ++ P := by
    rw [← hP, ← hQ, ← hj, ← hn]
    exact walk_eq_append' hf'
  have e₁ : walk M (ι a) = P.flatMap s ++ Q.flatMap s := by
    rw [walk_eq_flatMap_sides h, p₁, hs, List.flatMap_append]
  have e₂ : walk M (ι a') = Q.flatMap s ++ P.flatMap s := by
    rw [walk_eq_flatMap_sides h, p₂, hs, List.flatMap_append]
  have hQhead : Q.flatMap s = ι a' :: (Q.flatMap s).tail := by
    rw [← hQ, show n - j = (n - j - 1) + 1 by omega]
    have key : ∀ l : List D', (a' :: l).flatMap s = ι a' :: ((a' :: l).flatMap s).tail := by
      intro l
      rw [hs, List.flatMap_cons]
      cases isMerged M ι d a' <;> rfl
    exact key _
  have hlen : (walk M (ι a)).length = (P.flatMap s).length + (Q.flatMap s).length := by
    rw [e₁, List.length_append]
  rw [walk, List.length_iterate] at hlen
  have hpos : 0 < (Q.flatMap s).length := by rw [hQhead]; exact Nat.succ_pos _
  have hlt : (P.flatMap s).length < Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (ι a) := by
    omega
  have hreach : (⇑(M.rot⁻¹ * M.flip))^[(P.flatMap s).length] (ι a) = ι a' := by
    have key : (walk M (ι a))[(P.flatMap s).length]? = some (ι a') := by
      rw [e₁, List.getElem?_append_right le_rfl, Nat.sub_self, hQhead]
      rfl
    rw [walk, List.getElem?_iterate _ _ _ _ hlt] at key
    exact Option.some.inj key
  have h₁ : List.iterate (⇑(M.rot⁻¹ * M.flip)) (ι a) (P.flatMap s).length = P.flatMap s ∧
      List.iterate (⇑(M.rot⁻¹ * M.flip)) (ι a')
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (ι a) - (P.flatMap s).length) =
          Q.flatMap s := by
    refine List.append_inj (Eq.trans ?_ e₁) (List.length_iterate _ _ _)
    rw [← hreach, ← List.iterate_add, walk]
    exact congrArg _ (Nat.add_sub_cancel' hlt.le)
  rw [turnWalk_eq _ hf' hn hjn (hj ▸ iterate_walkIndex hf') hP hQ p₁ p₂,
    turnWalk_eq _ hf rfl hlt hreach h₁.1 h₁.2 e₁ e₂]
  subst hs
  exact turnList_comp_blockMap _ _ P Q p₁ p₂ _ _ e₁ e₂ ψ

section Net

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {base base₂ : F → D} {base' base₂' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}

/-- **Other first sides commute with the erasure of a vertex.** -/
theorem extendedEraseVertexNet_extendedRebase
    (hb : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hb' : ∀ f, M'.face (base' f) = f)
    (hb₂ : ∀ f, base₂ (M.face (ι (base₂' f))) = ι (base₂' f))
    (hb₂' : ∀ f, M'.face (base₂' f) = f) (hY : ∀ f, Y (M.face (ι (base' f))) = Y' f)
    (hY₂ : ∀ f, Y (M.face (ι (base₂' f))) = Y' f)
    (hB : ∀ f, M.face (base f) = M.face (base₂ f)) (hBY : ∀ f, Y f ≠ none → base f = base₂ f)
    (hB' : ∀ f, M'.face (base' f) = M'.face (base₂' f))
    (hBY' : ∀ f, Y' f ≠ none → base' f = base₂' f) (x : extendedSpace k C M o base Y) :
    extendedEraseVertexNet k h ho hb₂ hb₂' hY₂ (extendedRebase k o hB hBY x) =
      extendedRebase k o' hB' hBY' (extendedEraseVertexNet k h ho hb hb' hY x) := by
  suffices key : extendedEraseVertexNet k h ho hb₂ hb₂' hY₂ ∘ₗ
      (extendedRebase k o hB hBY).toLinearMap =
      (extendedRebase k o' hB' hBY').toLinearMap ∘ₗ extendedEraseVertexNet k h ho hb hb' hY from
    LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedRebase_mk,
    extendedEraseVertexNet_mk]
  refine congrArg _ (funext fun f => ?_)
  have hff : M.face (ι (base' f)) = M.face (ι (base₂' f)) := (h.face_eq_iff _ _).1 (hB' f)
  have key : ∀ (g₂ g₁ : F) (hg : g₂ = g₁) (b₂ b₁ : D) (q₁ : base g₁ = b₁) (q₂ : base₂ g₂ = b₂)
      (hf : M.face b₁ = M.face b₂) (y : Option (Center C)) (hy : Y g₁ = y) (hy₂ : Y g₂ = y)
      (hn : y ≠ none → b₁ = b₂),
      eqToHom (congrArg discSource hy₂).symm ≫ discTurn M (leg M o X) (hB g₂) (Y g₂) (hBY g₂)
          (ψ g₂) ≫ eqToHom (congrArg (fun z => listObj (leg M o X) (walk M z)) q₂) =
        discTurn M (leg M o X) hf y hn (eqToHom (congrArg discSource hy).symm ≫ ψ g₁ ≫
          eqToHom (congrArg (fun z => listObj (leg M o X) (walk M z)) q₁)) := by
    rintro g _ rfl _ _ rfl rfl hf _ rfl hy₂ hn
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hn : Y' f ≠ none → ι (base' f) = ι (base₂' f) := fun e => congrArg ι (hBY' f e)
  have hk := key _ _ hff.symm _ _ (hb f) (hb₂ f) hff (Y' f) (hY f) (hY₂ f) hn
  simp only [restrictVertices, wordIso, Iso.trans_hom, blockIso_hom, Category.assoc]
  rw [← castIso_hom_trans_assoc (leg M o X) (congrArg (walk M) (hb₂ f))
    (walk_eq_flatMap_sides h (base₂' f))]
  simp only [castIso, eqToIso.hom] at hk ⊢
  rw [reassoc_of% hk]
  have hc : ∀ (a a' : D') (hf' : M'.face a = M'.face a') (hf : M.face (ι a) = M.face (ι a'))
      (y : Option (Center C)) (hn : y ≠ none → ι a = ι a') (hn' : y ≠ none → a = a')
      (φ : discSource y ⟶ listObj (leg M o X) (walk M (ι a))),
      discTurn M (leg M o X) hf y hn φ ≫
          eqToHom (congrArg (listObj (leg M o X)) (walk_eq_flatMap_sides h a')) ≫
            Autonomous.blockMap _ (fun z => (legIso h ho X z).hom) (walk M' a') =
        discTurn M' (leg M' o' (eraseVertexColour M ι d o' X)) hf' y hn'
          (φ ≫ eqToHom (congrArg (listObj (leg M o X)) (walk_eq_flatMap_sides h a)) ≫
            Autonomous.blockMap _ (fun z => (legIso h ho X z).hom) (walk M' a)) := by
    intro a a' hf' hf y hn hn' φ
    cases y with
    | none => exact (turnWalk_comp_bundle h ho X hf' hf φ).symm
    | some y =>
      obtain rfl := hn' (Option.some_ne_none y)
      change (φ ≫ eqToHom _) ≫ eqToHom _ ≫ _ = (φ ≫ eqToHom _ ≫ _) ≫ eqToHom _
      simp
  rw [hc _ _ (hB' f) hff (Y' f) hn (hBY' f)]
  simp only [Category.assoc, eqToHom_trans_assoc]

end Net

end ShortProofs.TuraevViroExtended
