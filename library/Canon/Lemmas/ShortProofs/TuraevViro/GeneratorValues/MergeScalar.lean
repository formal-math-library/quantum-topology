/-
A graph with a vertex of valency two and then the merged edge erased.
-/
import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PlainNetVertex
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereChoices
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.NegBlock
import Canon.Lemmas.StringNet.NegConvRotation
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelState
import Canon.Lemmas.StringNet.BlockMapIdentity

/-!
# Two edges in succession erased

When the two edges at a vertex of valency two lie between the same two 2-cells, the vertex and
then the merged edge can be erased: the two vertices of the graph are contracted along both
strands, the inner one first.  The orientation is arbitrary: on the two edges it need not follow
the merged edge.

## Main definitions

* `nestContract`: two vertices contracted along two strands.

## Main results

* `nestContract_comp`: morphisms on the legs.
* `nestContract_congr`: the contraction seen through a map of the sides.
* `sphereValue_mk_mergeVertex`: the value of the graph.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The vertex `χ` contracted with the vertex `φ` along their first two legs, from the inside to
the outside. -/
def nestContract {P₂ P₁ Q₁ Q₂ A B : C} (ev₂ : P₂ ⊗ Q₂ ⟶ 𝟙_ C) (ev₁ : P₁ ⊗ Q₁ ⟶ 𝟙_ C)
    (φ : 𝟙_ C ⟶ Q₁ ⊗ (Q₂ ⊗ A)) (χ : 𝟙_ C ⟶ P₂ ⊗ (P₁ ⊗ B)) : 𝟙_ C ⟶ A ⊗ B :=
  (χ ≫ (α_ _ _ _).inv) ≫ contractLeg (nestEval ev₂ ev₁) (φ ≫ (α_ _ _ _).inv) ▷ B

/-- Morphisms into the right factors of a nested evaluation may be absorbed in the two
evaluations. -/
theorem whiskerLeft_tensorHom_comp_nestEval {P₂ P₁ Q₁ Q₂ S₁ S₂ : C} (g₁ : S₁ ⟶ Q₁)
    (g₂ : S₂ ⟶ Q₂) (ev₂ : P₂ ⊗ Q₂ ⟶ 𝟙_ C) (ev₁ : P₁ ⊗ Q₁ ⟶ 𝟙_ C) :
    (P₂ ⊗ P₁) ◁ (g₁ ⊗ₘ g₂) ≫ nestEval ev₂ ev₁ = nestEval (P₂ ◁ g₂ ≫ ev₂) (P₁ ◁ g₁ ≫ ev₁) := by
  calc
    _ = 𝟙 _ ⊗≫ P₂ ◁ ((P₁ ◁ g₁) ▷ S₂ ≫ (P₁ ⊗ Q₁) ◁ g₂ ≫ ev₁ ▷ Q₂) ⊗≫ ev₂ := by
      rw [tensorHom_def]
      dsimp only [nestEval]
      monoidal
    _ = 𝟙 _ ⊗≫ P₂ ◁ ((P₁ ◁ g₁ ≫ ev₁) ▷ S₂ ⊗≫ g₂) ⊗≫ ev₂ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      dsimp only [nestEval]
      monoidal

/-- Morphisms on the four legs of a nested evaluation. -/
theorem tensorHom_comp_nestEval {R₂ R₁ S₁ S₂ P₂ P₁ Q₁ Q₂ : C} (f₂ : R₂ ⟶ P₂) (f₁ : R₁ ⟶ P₁)
    (g₁ : S₁ ⟶ Q₁) (g₂ : S₂ ⟶ Q₂) (ev₂ : P₂ ⊗ Q₂ ⟶ 𝟙_ C) (ev₁ : P₁ ⊗ Q₁ ⟶ 𝟙_ C) :
    ((f₂ ⊗ₘ f₁) ⊗ₘ (g₁ ⊗ₘ g₂)) ≫ nestEval ev₂ ev₁ =
      nestEval ((f₂ ⊗ₘ g₂) ≫ ev₂) ((f₁ ⊗ₘ g₁) ≫ ev₁) := by
  rw [tensorHom_def (f₂ ⊗ₘ f₁), Category.assoc, whiskerLeft_tensorHom_comp_nestEval,
    tensorHom_whiskerRight_comp_nestEval, tensorHom_def, tensorHom_def, Category.assoc,
    Category.assoc]

/-- **The pairing of a merged strand** is the nested pairing of its two strands. -/
theorem mergedPairing [RightRigidCategory C] {A B U V S T W W' Z : C} (p : U ⊗ V = (Bᘁ : C) ⊗ (Aᘁ : C))
    (q : ((A ⊗ B)ᘁ : C) = W') (r : S ⊗ T = W) (hZ : Z = A ⊗ B) (hU : U = (Bᘁ : C))
    (hV : V = (Aᘁ : C)) (hS : S = A) (hT : T = B) (s : W' ⊗ W = (Zᘁ : C) ⊗ Z) :
    ((eqToHom p ≫ (rightDualTensorIso A B).inv ≫ eqToHom q) ⊗ₘ eqToHom r) ≫ eqToHom s ≫
        ε_ Z (Zᘁ : C) =
      nestEval (eqToHom (by rw [hU, hT]) ≫ ε_ B (Bᘁ : C))
        (eqToHom (by rw [hV, hS]) ≫ ε_ A (Aᘁ : C)) := by
  subst q hU hV hS hT hZ r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, tensorHom_id]
  exact rightDualTensorIso_inv_comp_evaluation _ _

/-- Morphisms on the legs pass into the two pairings and to the legs of the result. -/
theorem nestContract_comp {P₂ P₁ Q₁ Q₂ A B T U A' B' : C} (ev : U ⊗ T ⟶ 𝟙_ C)
    (ev₂ : P₂ ⊗ Q₂ ⟶ 𝟙_ C) (ev₁ : P₁ ⊗ Q₁ ⟶ 𝟙_ C) (t : Q₁ ⊗ Q₂ ⟶ T) (u : P₂ ⊗ P₁ ⟶ U)
    (hev : (u ⊗ₘ t) ≫ ev = nestEval ev₂ ev₁) (a : A ⟶ A') (b : B ⟶ B')
    (φ : 𝟙_ C ⟶ Q₁ ⊗ (Q₂ ⊗ A)) (χ : 𝟙_ C ⟶ P₂ ⊗ (P₁ ⊗ B)) :
    ((χ ≫ (α_ _ _ _).inv) ≫ (u ⊗ₘ b)) ≫
        contractLeg ev ((φ ≫ (α_ _ _ _).inv) ≫ (t ⊗ₘ a)) ▷ B' =
      nestContract ev₂ ev₁ φ χ ≫ (a ⊗ₘ b) := by
  rw [comp_contractLeg_whiskerRight_natural, hev]
  rfl

variable {L L' : Type t}

/-- The comparison isomorphisms of corresponding lists. -/
theorem eqToHom_tensorHom_comp_appIso_inv {A : L → C} {A₁ : L' → C} {l₁ l₂ : List L}
    {m₁ m₂ : List L'} (h₁ : l₁.map A = m₁.map A₁) (h₂ : l₂.map A = m₂.map A₁)
    (e₁ : listObj A l₁ = listObj A₁ m₁) (e₂ : listObj A l₂ = listObj A₁ m₂)
    (e : listObj A (l₁ ++ l₂) = listObj A₁ (m₁ ++ m₂)) :
    (eqToHom e₁ ⊗ₘ eqToHom e₂) ≫ (appIso A₁ m₁ m₂).inv =
      (appIso A l₁ l₂).inv ≫ eqToHom e := by
  have key : ∀ {X Y W X' Y' W' : C} (i : X ⊗ Y ⟶ W) (i' : X' ⊗ Y' ⟶ W') (hX : X = X')
      (hY : Y = Y') (hW : W = W'), HEq i i' →
      (eqToHom hX ⊗ₘ eqToHom hY) ≫ i' = i ≫ eqToHom hW := by
    intro X Y W X' Y' W' i i' hX hY hW hi
    subst hX hY hW
    rw [eq_of_heq hi, eqToHom_refl, eqToHom_refl, eqToHom_refl, id_tensorHom_id,
      Category.id_comp, Category.comp_id]
  exact key _ _ e₁ e₂ e (appIso_inv_heq h₁ h₂)

/-- **A contraction along two strands seen through corresponding sides.** -/
theorem nestContract_congr {A : L → C} {A₁ : L' → C} {a b c d : L} {a₁ b₁ c₁ d₁ : L'}
    {l₁ l₂ : List L} {m₁ m₂ : List L'} (ha : A₁ a₁ = A a) (hb : A₁ b₁ = A b) (hc : A₁ c₁ = A c)
    (hd : A₁ d₁ = A d) (h₁ : l₁.map A = m₁.map A₁) (h₂ : l₂.map A = m₂.map A₁)
    {ev₂ : A c ⊗ A b ⟶ 𝟙_ C} {ev₁ : A d ⊗ A a ⟶ 𝟙_ C} {ev₂' : A₁ c₁ ⊗ A₁ b₁ ⟶ 𝟙_ C}
    {ev₁' : A₁ d₁ ⊗ A₁ a₁ ⟶ 𝟙_ C} (hev₂ : ev₂' = eqToHom (by rw [hc, hb]) ≫ ev₂)
    (hev₁ : ev₁' = eqToHom (by rw [hd, ha]) ≫ ev₁) (φ : 𝟙_ C ⟶ listObj A (a :: b :: l₁))
    (χ : 𝟙_ C ⟶ listObj A (c :: d :: l₂)) {φ' : 𝟙_ C ⟶ listObj A₁ (a₁ :: b₁ :: m₁)}
    {χ' : 𝟙_ C ⟶ listObj A₁ (c₁ :: d₁ :: m₂)}
    {p : listObj A (a :: b :: l₁) = listObj A₁ (a₁ :: b₁ :: m₁)}
    {q : listObj A (c :: d :: l₂) = listObj A₁ (c₁ :: d₁ :: m₂)}
    (hφ : φ' = φ ≫ eqToHom p) (hχ : χ' = χ ≫ eqToHom q)
    (e : listObj A (l₁ ++ l₂) = listObj A₁ (m₁ ++ m₂)) :
    nestContract ev₂' ev₁' φ' χ' ≫ (appIso A₁ m₁ m₂).inv =
      (nestContract ev₂ ev₁ φ χ ≫ (appIso A l₁ l₂).inv) ≫ eqToHom e := by
  have e₁ : listObj A l₁ = listObj A₁ m₁ := listObj_eq_of_map_eq h₁
  have e₂ : listObj A l₂ = listObj A₁ m₂ := listObj_eq_of_map_eq h₂
  rw [Category.assoc, ← eqToHom_tensorHom_comp_appIso_inv h₁ h₂ e₁ e₂ e, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  have key : ∀ {P P' Q Q' R R' S S' X X' Y Y' : C} (hP : P' = P) (hQ : Q' = Q) (hR : R' = R)
      (hS : S' = S) (hX : X = X') (hY : Y = Y') (f₂ : R ⊗ Q ⟶ 𝟙_ C) (f₁ : S ⊗ P ⟶ 𝟙_ C)
      (g₂ : R' ⊗ Q' ⟶ 𝟙_ C) (g₁ : S' ⊗ P' ⟶ 𝟙_ C) (hg₂ : g₂ = eqToHom (by rw [hR, hQ]) ≫ f₂)
      (hg₁ : g₁ = eqToHom (by rw [hS, hP]) ≫ f₁) (u : 𝟙_ C ⟶ P ⊗ (Q ⊗ X))
      (w : 𝟙_ C ⟶ R ⊗ (S ⊗ Y)) (p : P ⊗ (Q ⊗ X) = P' ⊗ (Q' ⊗ X'))
      (q : R ⊗ (S ⊗ Y) = R' ⊗ (S' ⊗ Y')),
      nestContract g₂ g₁ (u ≫ eqToHom p) (w ≫ eqToHom q) =
        nestContract f₂ f₁ u w ≫ (eqToHom hX ⊗ₘ eqToHom hY) := by
    intro P P' Q Q' R R' S S' X X' Y Y' hP hQ hR hS hX hY f₂ f₁ g₂ g₁ hg₂ hg₁ u w p q
    subst hP hQ hR hS hX hY hg₂ hg₁
    simp
  rw [hφ, hχ]
  exact key ha hb hc hd e₁ e₂ ev₂ ev₁ ev₂' ev₁' hev₂ hev₁ φ χ p q

/-- The right unitor on the second of two legs cancels its inverse. -/
theorem whiskerLeft_rightUnitor_cancel {Z : C} (A B : C) (f : A ⊗ B ⟶ Z) :
    A ◁ (ρ_ B).inv ≫ 𝟙 _ ≫ A ◁ (ρ_ B).hom ≫ f = f := by
  simp

end Category

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type t}

/-- Morphisms on a list followed by the merging of its first two entries. -/
theorem comp_blockHead {A A₁ : L → C} (r : ∀ y, A y ⟶ A₁ y) {W : List L} {a b : L}
    {l l' S : List L} {B R : C} (φ : 𝟙_ C ⟶ listObj A W) (hW : W = a :: b :: l) (hS : S = [a, b])
    (hl : l' = l) (p : W = S ++ l') (g : listObj A₁ S ⟶ B) (m : listObj A₁ l' ⟶ R)
    (hR : listObj A₁ l' = R) (hm : m = eqToHom hR) (hr : ∀ y ∈ l, ∃ H, r y = eqToHom H) :
    ∃ e e', (φ ≫ listMap r W) ≫ (castIso A₁ p).hom ≫ (appIso A₁ S l').hom ≫ (g ⊗ₘ m) =
      ((φ ≫ eqToHom e) ≫ (α_ (A a) (A b) (listObj A l)).inv) ≫
        (((r a ⊗ₘ r b) ≫ A₁ a ◁ (ρ_ _).inv ≫ eqToHom (congrArg (listObj A₁) hS.symm) ≫ g) ⊗ₘ
          eqToHom e') := by
  subst hW hS hl hR hm
  obtain ⟨H, hH⟩ := TuraevViro.Excision.listMap_eq_eqToHom r hr
  refine ⟨rfl, H, ?_⟩
  have main : ∀ {U U' V V' X Y Z : C} (f : 𝟙_ C ⟶ U ⊗ (V ⊗ X)) (u : U ⟶ U') (w : V ⟶ V')
      (h : X ⟶ Y) (g : U' ⊗ (V' ⊗ 𝟙_ C) ⟶ Z),
      (f ≫ (u ⊗ₘ w ⊗ₘ h)) ≫ U' ◁ (V' ◁ (λ_ Y).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
          (g ⊗ₘ 𝟙 Y) =
        (f ≫ (α_ U V X).inv) ≫ (((u ⊗ₘ w) ≫ U' ◁ (ρ_ V').inv ≫ g) ⊗ₘ h) := by
    intro U U' V V' X Y Z f u w h g
    simp only [Category.assoc, tensorHom_def]
    refine congrArg (f ≫ ·) ?_
    calc
      _ = 𝟙 _ ⊗≫ u ▷ V ▷ X ⊗≫ U' ◁ w ▷ X ⊗≫ ((U' ⊗ (V' ⊗ 𝟙_ C)) ◁ h ≫ g ▷ Y) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  simp only [listMap_cons, castIso_refl, Iso.refl_hom, Category.id_comp, appIso_cons_hom,
    appIso_nil_hom, eqToHom_refl, Category.comp_id, Category.assoc, hH]
  have h := main φ (r a) (r b) (eqToHom H) g
  simp only [Category.assoc] at h
  exact h

end Blocks

section Lens

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {ι : D' → D} {d : D} {κ : D'' → D'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Where two orientations agree, reading for the other one is an identification. -/
theorem reverseLegIso_hom_of_eq (o₁ : Orientation M) (X : E → C) {y : D} (h : o₁.1 y = o.1 y) :
    ∃ H, (reverseLegIso M o o₁ X y).hom = eqToHom H := by
  have key : ∀ (b b' t : Bool) (ht : (b == b') = t) (Z : C), b' = b →
      ∃ H, (reverseLeg b b' t ht Z).hom = eqToHom H := by
    rintro b b' t ht Z rfl
    cases b' <;> cases t <;> first | exact absurd ht (by decide) | exact ⟨rfl, rfl⟩
  exact key _ _ _ _ _ h

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The pairing at a positive dart. -/
theorem legPairing_of_pos (o : Orientation M) (X : E → C) {y : D} (h : o.1 y = true) :
    ∃ e, legPairing o X y = eqToHom e ≫ ε_ (X (M.edge y)) ((X (M.edge y))ᘁ : C) := by
  have key : ∀ (b : Bool) (Z : C) {W : C} (p : W = signed (!b) Z ⊗ signed b Z), b = true →
      ∃ e, eqToHom p ≫ signedPairing b Z = eqToHom e ≫ ε_ Z (Zᘁ : C) := by
    rintro b Z W p rfl
    exact ⟨p, rfl⟩
  exact key _ _ _ h

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- The merged leg at the positive end. -/
theorem legIso_hom_of_pos (he : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (X : E → C) {x : D'} (hm : isMerged M ι d x = true) (hb : o'.1 x = true) :
    ∃ e, leg M o X (ι x) ◁ (ρ_ (leg M o X ((M.rot⁻¹ * M.flip) (ι x)))).inv ≫
        eqToHom (show listObj (leg M o X) [ι x, (M.rot⁻¹ * M.flip) (ι x)] =
          listObj (leg M o X) (sides M (isMerged M ι d x) (ι x)) by rw [hm]; rfl) ≫
          (legIso he ho X x).hom = eqToHom e := by
  have key : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b) (pa : a = true),
      b = true → ∃ e, leg M o X (ι x) ◁ (ρ_ (leg M o X ((M.rot⁻¹ * M.flip) (ι x)))).inv ≫
        eqToHom (show listObj (leg M o X) [ι x, (M.rot⁻¹ * M.flip) (ι x)] =
          listObj (leg M o X) (sides M a (ι x)) by rw [pa]; rfl) ≫
          (legIsoAux he ho X x a b ha hb).hom = eqToHom e := by
    intro a b ha hb pa pb
    subst pa pb
    exact ⟨by rw [eraseVertexColour_edge_of_pos X ha hb, leg, leg,
        apply_faceStep_of_isMerged he ho ha, ← ho, hb]; rfl,
      whiskerLeft_rightUnitor_cancel _ _ _⟩
  exact key _ _ rfl rfl hm hb

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- The merged leg at the negative end. -/
theorem legIso_hom_of_neg (he : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (X : E → C) {x : D'} (hm : isMerged M ι d x = true) (hb : o'.1 x = false) :
    ∃ p q, leg M o X (ι x) ◁ (ρ_ (leg M o X ((M.rot⁻¹ * M.flip) (ι x)))).inv ≫
        eqToHom (show listObj (leg M o X) [ι x, (M.rot⁻¹ * M.flip) (ι x)] =
          listObj (leg M o X) (sides M (isMerged M ι d x) (ι x)) by rw [hm]; rfl) ≫
          (legIso he ho X x).hom =
      eqToHom p ≫ (rightDualTensorIso (X (M.edge ((M.rot⁻¹ * M.flip) (ι x))))
        (X (M.edge (ι x)))).inv ≫ eqToHom q := by
  have key : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b) (pa : a = true),
      b = false → ∃ p q, leg M o X (ι x) ◁ (ρ_ (leg M o X ((M.rot⁻¹ * M.flip) (ι x)))).inv ≫
        eqToHom (show listObj (leg M o X) [ι x, (M.rot⁻¹ * M.flip) (ι x)] =
          listObj (leg M o X) (sides M a (ι x)) by rw [pa]; rfl) ≫
          (legIsoAux he ho X x a b ha hb).hom =
        eqToHom p ≫ (rightDualTensorIso (X (M.edge ((M.rot⁻¹ * M.flip) (ι x))))
          (X (M.edge (ι x)))).inv ≫ eqToHom q := by
    intro a b ha hb pa pb
    subst pa pb
    exact ⟨by rw [leg, leg, apply_faceStep_of_isMerged he ho ha, ← ho, hb]; rfl,
      by rw [eraseVertexColour_edge_of_neg he X ha hb]; rfl,
      whiskerLeft_rightUnitor_cancel _ _ _⟩
  exact key _ _ rfl rfl hm hb

variable (he : M.IsVertexErasure M' ι d)

include he

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [RigidCategory C] [Finite D''] in
/-- Away from the merged edge a leg keeps its one side. -/
theorem walk_eq_map_of_not_isMerged {z : D'}
    (h : ∀ y ∈ walk M' z, isMerged M ι d y = false) : walk M (ι z) = (walk M' z).map ι := by
  rw [walk_eq_flatMap_sides he, List.map_eq_flatMap]
  exact List.flatMap_congr fun y hy => by rw [h y hy]; rfl

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [RigidCategory C] [Finite D''] in
/-- A walk through the merged edge has the other side of the vertex second. -/
theorem walk_merged {z : D'} (hm : isMerged M ι d z = true)
    (h : ∀ y ∈ (walk M' z).tail, isMerged M ι d y = false) :
    walk M (ι z) = ι z :: (M.rot⁻¹ * M.flip) (ι z) :: (walk M' z).tail.map ι := by
  rw [walk_eq_flatMap_sides he]
  have hc : walk M' z = z :: (walk M' z).tail := CombinatorialMapB.iterate_eq_cons_tail _ _
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M'.rot⁻¹ * M'.flip).injective.mem_periodicPts z))
  conv_lhs => rw [hc, List.flatMap_cons, hm]
  rw [List.map_eq_flatMap]
  exact congrArg (fun l => [ι z, (M.rot⁻¹ * M.flip) (ι z)] ++ l)
    (List.flatMap_congr fun y hy => by rw [h y hy]; rfl)

variable {o₁ : Orientation M} (ho : ∀ x, o'.1 x = o₁.1 (ι x))
  (hbo : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
  (hoo : ∀ y, isMerged M ι d y = false → o'.1 y = o.1 (ι y))

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [Finite D''] in
include hoo in
/-- A 2-cell away from the merged edge keeps its vertex. -/
theorem reverse_wordIso_of_not_isMerged (X : E → C) (f : F')
    (hns : ∀ y ∈ walk M' (base' f), isMerged M ι d y = false)
    (φ : 𝟙_ C ⟶ boundaryWord M o base X (M.face (ι (base' f)))) :
    ∃ e, (φ ≫ listMap (fun y => (reverseLegIso M o o₁ X y).hom)
        (walk M (base (M.face (ι (base' f)))))) ≫
      (wordIso he ho hbo (reverseColour M o o₁ X) f).hom = φ ≫ eqToHom e := by
  have hw : walk M (base (M.face (ι (base' f)))) = (walk M' (base' f)).map ι := by
    rw [hbo, walk_eq_map_of_not_isMerged he hns]
  obtain ⟨H, hH⟩ := TuraevViro.Excision.listMap_eq_eqToHom (A := leg M o X)
    (B := leg M o₁ (reverseColour M o o₁ X)) (fun y => (reverseLegIso M o o₁ X y).hom)
    (W := walk M (base (M.face (ι (base' f))))) fun y hy => by
      rw [hw, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact reverseLegIso_hom_of_eq o₁ X (by rw [← ho, hoo z (hns z hz)])
  rw [hH, wordIso, Iso.trans_hom, blockIso_hom, castIso, eqToIso.hom]
  have hleg : ∀ z ∈ walk M' (base' f), ∃ (y : D) (hs : sides M (isMerged M ι d z) (ι z) = [y])
      (e : leg M o₁ (reverseColour M o o₁ X) y =
        leg M' o' (eraseVertexColour M ι d o' (reverseColour M o o₁ X)) z),
      (legIso he ho (reverseColour M o o₁ X) z).hom =
        eqToHom (congrArg (listObj _) hs) ≫ (ρ_ _).hom ≫ eqToHom e := fun z hz => by
    have key : ∀ (a b : Bool) (ha : isMerged M ι d z = a) (hb : o'.1 z = b), a = false →
        ∃ (y : D) (hs : sides M a (ι z) = [y]) (e : leg M o₁ (reverseColour M o o₁ X) y =
          signed b (eraseVertexColour M ι d o' (reverseColour M o o₁ X) (M'.edge z))),
        (legIsoAux he ho (reverseColour M o o₁ X) z a b ha hb).hom =
          eqToHom (congrArg (listObj _) hs) ≫ (ρ_ _).hom ≫ eqToHom e := by
      rintro a b ha hb rfl
      exact ⟨_, rfl, by rw [eraseVertexColour_edge_of_isMerged_eq_false he _ ha, ← hb, ho],
        (Category.id_comp _).symm⟩
    exact key _ _ rfl rfl (hns z hz)
  have hobj : ∀ l : List D', (∀ z ∈ l, ∃ (y : D)
      (_ : sides M (isMerged M ι d z) (ι z) = [y]), leg M o₁ (reverseColour M o o₁ X) y =
        leg M' o' (eraseVertexColour M ι d o' (reverseColour M o o₁ X)) z) →
      listObj (leg M o₁ (reverseColour M o o₁ X))
          (l.flatMap fun y => sides M (isMerged M ι d y) (ι y)) =
        listObj (leg M' o' (eraseVertexColour M ι d o' (reverseColour M o o₁ X))) l := by
    intro l hl
    refine listObj_eq_of_map_eq ?_
    rw [List.map_flatMap, List.map_eq_flatMap]
    refine List.flatMap_congr fun z hz => ?_
    obtain ⟨y, hs, e⟩ := hl z hz
    rw [hs, List.map_singleton, e]
  rw [blockMap_eq_eqToHom _ _ _ hleg (hobj _ fun z hz => by
    obtain ⟨y, hs, e, -⟩ := hleg z hz
    exact ⟨y, hs, e⟩)]
  exact ⟨_, (Category.assoc _ _ _).trans (congrArg (φ ≫ ·)
    ((congrArg (eqToHom H ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)))⟩

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [Finite D''] in
include hoo in
/-- The vertex at an end of the merged edge. -/
theorem reverse_wordIso_of_isMerged (X : E → C) (f : F') {z : D'} (hz : base' f = z)
    (hm : isMerged M ι d z = true) (hns : ∀ y ∈ (walk M' z).tail, isMerged M ι d y = false)
    (hwz : walk M' (base' f) = z :: (walk M' z).tail) {a b : D} {l : List D} (ha : a = ι z)
    (hb : b = (M.rot⁻¹ * M.flip) (ι z)) (hl : l = (walk M' z).tail.map ι)
    (hs : sides M (isMerged M ι d z) (ι z) = [a, b])
    (φ : 𝟙_ C ⟶ boundaryWord M o base X (M.face (ι (base' f)))) :
    ∃ e e', ((φ ≫ listMap (fun y => (reverseLegIso M o o₁ X y).hom)
          (walk M (base (M.face (ι (base' f)))))) ≫
        (wordIso he ho hbo (reverseColour M o o₁ X) f).hom) ≫ (castIso _ hwz).hom =
      ((φ ≫ eqToHom e) ≫ (α_ (leg M o X a) (leg M o X b) (listObj (leg M o X) l)).inv) ≫
        ((((reverseLegIso M o o₁ X a).hom ⊗ₘ (reverseLegIso M o o₁ X b).hom) ≫
          leg M o₁ (reverseColour M o o₁ X) a ◁ (ρ_ _).inv ≫
          eqToHom (congrArg (listObj (leg M o₁ (reverseColour M o o₁ X))) hs.symm) ≫
            (legIso he ho (reverseColour M o o₁ X) z).hom) ⊗ₘ eqToHom e') := by
  subst hz ha hb hl
  have htail : ∀ y ∈ (walk M' (base' f)).tail, ∃ (y' : D)
      (hs : sides M (isMerged M ι d y) (ι y) = [y'])
      (e : leg M o₁ (reverseColour M o o₁ X) y' =
        leg M' o' (eraseVertexColour M ι d o' (reverseColour M o o₁ X)) y),
      (legIso he ho (reverseColour M o o₁ X) y).hom =
        eqToHom (congrArg (listObj _) hs) ≫ (ρ_ _).hom ≫ eqToHom e := fun z hz => by
    have key : ∀ (a b : Bool) (ha : isMerged M ι d z = a) (hb : o'.1 z = b), a = false →
        ∃ (y : D) (hs : sides M a (ι z) = [y]) (e : leg M o₁ (reverseColour M o o₁ X) y =
          signed b (eraseVertexColour M ι d o' (reverseColour M o o₁ X) (M'.edge z))),
        (legIsoAux he ho (reverseColour M o o₁ X) z a b ha hb).hom =
          eqToHom (congrArg (listObj _) hs) ≫ (ρ_ _).hom ≫ eqToHom e := by
      rintro a b ha hb rfl
      exact ⟨_, rfl, by rw [eraseVertexColour_edge_of_isMerged_eq_false he _ ha, ← hb, ho],
        (Category.id_comp _).symm⟩
    exact key _ _ rfl rfl (hns z hz)
  have hflat : (walk M' (base' f)).tail.flatMap (fun y => sides M (isMerged M ι d y) (ι y)) =
      (walk M' (base' f)).tail.map ι := by
    rw [List.map_eq_flatMap]
    exact List.flatMap_congr fun y hy => by rw [hns y hy]; rfl
  have hobj : listObj (leg M o₁ (reverseColour M o o₁ X))
        ((walk M' (base' f)).tail.flatMap fun y => sides M (isMerged M ι d y) (ι y)) =
      listObj (leg M' o' (eraseVertexColour M ι d o' (reverseColour M o o₁ X)))
        (walk M' (base' f)).tail := by
    refine listObj_eq_of_map_eq ?_
    rw [List.map_flatMap, List.map_eq_flatMap]
    refine List.flatMap_congr fun z hz => ?_
    obtain ⟨y, hy, e, -⟩ := htail z hz
    rw [hy, List.map_singleton, e]
  have hW : walk M (base (M.face (ι (base' f)))) =
      ι (base' f) :: (M.rot⁻¹ * M.flip) (ι (base' f)) :: (walk M' (base' f)).tail.map ι := by
    rw [hbo]
    exact walk_merged he hm hns
  have p : walk M (base (M.face (ι (base' f)))) =
      sides M (isMerged M ι d (base' f)) (ι (base' f)) ++
        (walk M' (base' f)).tail.flatMap fun y => sides M (isMerged M ι d y) (ι y) := by
    rw [hW, hs, hflat]
    rfl
  obtain ⟨e, e', h⟩ := comp_blockHead (fun y => (reverseLegIso M o o₁ X y).hom) φ hW hs hflat p
    (legIso he ho (reverseColour M o o₁ X) (base' f)).hom
    (blockMap (fun y => sides M (isMerged M ι d y) (ι y))
      (fun y => (legIso he ho (reverseColour M o o₁ X) y).hom) (walk M' (base' f)).tail)
    hobj (blockMap_eq_eqToHom _ _ _ htail hobj) fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact reverseLegIso_hom_of_eq o₁ X (by rw [← ho, hoo z (hns z hz)])
  refine ⟨e, e', Eq.trans ?_ h⟩
  rw [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [wordIso, Iso.trans_hom, blockIso_hom]
  have key : ∀ {W : List D} {T₁ T₂ : List D'} (hT : T₁ = T₂)
      (q : W = T₁.flatMap fun y => sides M (isMerged M ι d y) (ι y))
      (q' : W = T₂.flatMap fun y => sides M (isMerged M ι d y) (ι y)),
      ((castIso (leg M o₁ (reverseColour M o o₁ X)) q).hom ≫
          blockMap (fun y => sides M (isMerged M ι d y) (ι y))
            (fun y => (legIso he ho (reverseColour M o o₁ X) y).hom) T₁) ≫
        (castIso (leg M' o' (eraseVertexColour M ι d o' (reverseColour M o o₁ X))) hT).hom =
      (castIso (leg M o₁ (reverseColour M o o₁ X)) q').hom ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y))
          (fun y => (legIso he ho (reverseColour M o o₁ X) y).hom) T₂ := by
    intro W T₁ T₂ hT q q'
    subst hT
    simp
  exact key hwz _ _

end Lens

section Value

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {ι : D' → D} {d : D} {κ : D'' → D'}
  (he : M.IsVertexErasure M' ι d) {x : D'} (hE : M'.IsEdgeErasure M'' κ x)
  (hm : isMerged M ι d x = true) {o : Orientation M} {o'' : Orientation M''}
  (ho'' : ∀ y, o''.1 y = o.1 (ι (κ y))) {base : F → D} (hbase : ∀ g, M.face (base g) = g)
  {base'' : F'' → D''} (hbase'' : ∀ f, M''.face (base'' f) = f)
  (hy : base (M.face (ι x)) = ι x) (hz : base (M.face (ι (M'.flip x))) = ι (M'.flip x))
  (hb : ∀ f, κ (base'' f) ≠ (M'.rot⁻¹ * M'.flip) x →
    base (M.face (ι (κ (base'' f)))) = ι (κ (base'' f)))

omit [Finite D''] in
include he hm in
/-- The merged edge is the edge of `x`. -/
theorem isMerged_eq_true_iff_edge_eq (y : D') :
    isMerged M ι d y = true ↔ M'.edge y = M'.edge x := by
  have hx := (isMerged_eq_true_iff x).1 hm
  rw [isMerged_eq_true_iff, M'.edge_eq_iff]
  constructor
  · intro hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (he.injective (hx.trans hy.symm))
    · refine Or.inr (he.injective ?_)
      rw [hx, he.flip_apply_flip_rot y hy]
    · refine Or.inr (he.injective ?_)
      rw [hx, he.flip_apply_flip y hy]
    · exact Or.inl (he.injective (hx.trans hy.symm))
  · rintro (rfl | rfl)
    · exact hx
    · have := he.flip_eq_or (M'.flip y) hx
      rwa [M'.flip_flip] at this

include he hm hbase hy hz in
/-- The first sides after the erasure of the vertex. -/
theorem exists_mergeBase :
    ∃ base' : F' → D', (∀ f, M'.face (base' f) = f) ∧
      (∀ f, base (M.face (ι (base' f))) = ι (base' f)) ∧
      ∀ y, base (M.face (ι y)) = ι y → base' (M'.face y) = y := by
  have hx := (isMerged_eq_true_iff x).1 hm
  have hd : M.face (M.flip (M.rot d)) = M.face d := by
    rw [M.face_flip_eq, M.rot.symm_apply_apply]
  have hrd : M.face (M.flip d) = M.face (M.rot d) := by
    rw [M.face_flip_eq, show M.rot.symm d = M.rot d from by rw [Equiv.symm_apply_eq, he.rot_rot]]
  -- the first sides on the two sides of the erased vertex
  have hfix : base (M.face (M.flip d)) = M.flip d ∧
      base (M.face (M.flip (M.rot d))) = M.flip (M.rot d) := by
    rcases hx with h | h
    · exact ⟨h ▸ hy, he.flip_apply_flip x h ▸ hz⟩
    · exact ⟨he.flip_apply_flip_rot x h ▸ hz, h ▸ hy⟩
  have hrange : ∀ g, ∃ y, ι y = base g := fun g => by
    by_contra hg
    rcases he.mem_of_notMem_range (y := base g) hg with e | e
    · have e' := hbase g
      rw [e, ← hd] at e'
      rw [← e', hfix.2] at e
      exact he.rot_ne_flip (by rw [← M.flip_flip (M.rot d), e])
    · have e' := hbase g
      rw [e, ← hrd] at e'
      rw [← e', hfix.1] at e
      exact he.rot_ne_flip e.symm
  choose pre hpre using hrange
  refine ⟨fun f => pre (he.faceEquiv f), fun f => ?_, fun f => ?_, fun y hy' => he.injective ?_⟩
  · refine he.faceEquiv.injective ?_
    rw [he.faceEquiv_face, hpre, hbase]
  · dsimp only
    rw [hpre, hbase]
  · dsimp only
    rw [he.faceEquiv_face, hpre, hy']

include he hE hm ho'' hbase hbase'' hy hz hb

/-- The choices for the two erasures. -/
theorem exists_mergeChoices :
    ∃ (o₁ : Orientation M) (o' : Orientation M') (base' : F' → D'),
      (∀ y, o'.1 y = o₁.1 (ι y)) ∧ o'.1 x = true ∧
      (∀ y, isMerged M ι d y = false → o'.1 y = o.1 (ι y)) ∧
      (∀ f, M'.face (base' f) = f) ∧ (∀ f, base (M.face (ι (base' f))) = ι (base' f)) ∧
      EraseCompatible M' M'' κ x o' o'' base' base'' := by
  classical
  obtain ⟨base', hbase', hbo, hb'⟩ := exists_mergeBase he hm hbase hy hz
  let o' : Orientation M' := ⟨fun y => if M'.edge y = M'.edge x then decide (y = x) else o.1 (ι y),
    fun y => by
      dsimp only
      rw [M'.edge_flip_eq]
      by_cases h : M'.edge y = M'.edge x
      · rw [if_pos h, if_pos h]
        rcases (M'.edge_eq_iff _ _).1 h with rfl | rfl
        · simp [M'.flip_ne]
        · simp [(M'.flip_ne y).symm]
      · rw [if_neg h, if_neg h]
        have hn : ¬(ι y = M.flip d ∨ ι y = M.flip (M.rot d)) := fun hh =>
          h ((isMerged_eq_true_iff_edge_eq he hm y).1 ((isMerged_eq_true_iff y).2 hh))
        rw [he.flip_apply y (fun hh => hn (Or.inl hh)) fun hh => hn (Or.inr hh)]
        exact o.2 (ι y)⟩
  have hoo : ∀ y, isMerged M ι d y = false → o'.1 y = o.1 (ι y) := fun y h => if_neg fun he' =>
    Bool.false_ne_true (h.symm.trans ((isMerged_eq_true_iff_edge_eq he hm y).2 he'))
  refine ⟨liftOrientation he o', o', base', liftOrientation_apply he o',
    (if_pos rfl).trans (decide_eq_true rfl), hoo, hbase', hbo, hE, fun y => ?_, hb' x hy,
    hb' (M'.flip x) hz, hbase'', fun f => ?_⟩
  · refine (ho'' y).trans (if_neg fun h => ?_).symm
    rcases (M'.edge_eq_iff _ _).1 h with h | h
    · exact hE.ne_left y h.symm
    · exact hE.ne_right y (by rw [h, M'.flip_flip])
  · by_cases hf : κ (base'' f) = (M'.rot⁻¹ * M'.flip) x
    exacts [Or.inl hf, Or.inr (hb' _ (hb f hf))]

/-- Having a sphere value passes through both erasures. -/
theorem hasSphereValue_mergeVertex_iff
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    HasSphereValue k C M o base ↔ HasSphereValue k C M'' o'' base'' := by
  obtain ⟨o₁, o', base', ho, -, -, hbase', hbo, hc⟩ :=
    exists_mergeChoices he hE hm ho'' hbase hbase'' hy hz hb
  exact (hasSphereValue_choices_iff k o₁ fun _ => rfl).trans
    ((hasSphereValue_eraseVertex_iff he ho hbo hbase' hdim IsFusion.unit_end).trans
      (hasSphereValue_eraseEdge_iff hc))

/-- **The value of a graph with a vertex of valency two** between two 2-cells is that of the graph
with both edges at it erased: the vertices in these cells contracted along the two strands. -/
theorem sphereValue_mk_mergeVertex
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : HasSphereValue k C M o base) (h'' : HasSphereValue k C M'' o'' base'') (X : E → C)
    (ψ : ∀ g, 𝟙_ C ⟶ boundaryWord M o base X g) {X'' : E'' → C}
    (hX : ∀ y, X'' (M''.edge y) = X (M.edge (ι (κ y)))) {a b c d' : D} {l₁ l₂ : List D}
    (hwy : walk M (ι x) = a :: b :: l₁) (hwz : walk M (ι (M'.flip x)) = c :: d' :: l₂)
    (ψ'' : ∀ f, 𝟙_ C ⟶ boundaryWord M'' o'' base'' X'' f)
    (hoff : ∀ f, κ (base'' f) ≠ (M'.rot⁻¹ * M'.flip) x →
      ∃ e, ψ'' f = ψ (M.face (ι (κ (base'' f)))) ≫ eqToHom e)
    (hat : ∀ f, κ (base'' f) = (M'.rot⁻¹ * M'.flip) x → ∃ e₂ e₁ p q e, ψ'' f =
      (nestContract (eqToHom e₂ ≫ legPairing o X b : leg M o X c ⊗ leg M o X b ⟶ 𝟙_ C)
          (eqToHom e₁ ≫ legPairing o X a : leg M o X d' ⊗ leg M o X a ⟶ 𝟙_ C)
          (ψ (M.face (ι x)) ≫ eqToHom p : 𝟙_ C ⟶ listObj (leg M o X) (a :: b :: l₁))
          (ψ (M.face (ι (M'.flip x))) ≫ eqToHom q :
            𝟙_ C ⟶ listObj (leg M o X) (c :: d' :: l₂)) ≫
        (appIso (leg M o X) l₁ l₂).inv) ≫ eqToHom e) :
    sphereValue h (extendedMk k M o base (fun _ => none) X ψ) =
      sphereValue h'' (extendedMk k M'' o'' base'' (fun _ => none) X'' ψ'') := by
  classical
  obtain ⟨o₁, o', base', ho, hox, hoo, hbase', hbo, hc⟩ :=
    exists_mergeChoices he hE hm ho'' hbase hbase'' hy hz hb
  have h₁ : HasSphereValue k C M o₁ base := (hasSphereValue_choices_iff k o₁ fun _ => rfl).1 h
  have h' : HasSphereValue k C M' o' base' :=
    (hasSphereValue_eraseVertex_iff he ho hbo hbase' hdim IsFusion.unit_end).1 h₁
  -- the three steps
  refine ((LinearMap.congr_fun (sphereValue_comp_of_transfer h h₁
    (τ := (extendedReorient k M o o₁ base fun _ => none).toLinearMap)
    (extendedReorient_plainNet k o o₁ base) fun φ hφ p Z => by
      rw [LinearMap.comp_assoc, extendedReorient_comp_extendedLoops, ← LinearMap.comp_assoc,
        hφ p Z, LinearMap.smul_comp]) _).symm.trans
    (congrArg (sphereValue h₁) (extendedReorient_mk k M o o₁ base (fun _ => none) X ψ))).trans ?_
  refine ((LinearMap.congr_fun (sphereValue_comp_extendedEraseVertexNet he ho hbo hbase'
    IsFusion.unit_end h₁ h') _).symm.trans (congrArg (sphereValue h')
      (extendedEraseVertexNet_mk k (Y' := fun _ => none) he ho hbo hbase' (fun _ => rfl) _ _))).trans
    ?_
  refine (sphereValue_mk_eraseEdge hc h' h'' _ _).trans (congrArg (sphereValue h'') ?_)
  have hnm : ∀ y, y ≠ x → y ≠ M'.flip x → isMerged M ι d y = false := fun y h₁ h₂ =>
    Bool.eq_false_iff.2 fun hy' => ((M'.edge_eq_iff _ _).1
      ((isMerged_eq_true_iff_edge_eq he hm y).1 hy')).elim (fun e => h₁ e.symm)
        fun e => h₂ (by rw [e, M'.flip_flip])
  refine extendedMk_eq_extendedMk_of_eqToHom k (fun _ => none) (funext fun e => ?_) _ _
    fun f e => ?_
  · obtain ⟨y, rfl⟩ := M''.edge_surjective e
    have hκ := hnm (κ y) (hE.ne_left y) (hE.ne_right y)
    rw [hc.1.edgeMap_edge, eraseVertexColour_edge_of_isMerged_eq_false he _ hκ, hX, reverseColour,
      ← beq_eq_agree, ← ho, hoo _ hκ]
    simp
  refine (congrArg (· ≫ eqToHom e) (mergedVertex_eq_eraseVertex hc _ _ f)).trans ?_
  unfold eraseVertex
  split
  next hf =>
    -- the merged 2-cell
    have hmf : isMerged M ι d (M'.flip x) = true := (isMerged_flip he x).trans hm
    have htail : ∀ z, isMerged M ι d z = true → ∀ y ∈ (walk M' z).tail,
        isMerged M ι d y = false := by
      intro z hz y hy'
      have hc' : walk M' z = z :: (walk M' z).tail := CombinatorialMapB.iterate_eq_cons_tail _ _
        (Function.minimalPeriod_pos_of_mem_periodicPts
          ((M'.rot⁻¹ * M'.flip).injective.mem_periodicPts z))
      have hne : y ≠ z := fun e => by
        have := nodup_walk M' z
        rw [hc', List.nodup_cons] at this
        exact this.1 (e ▸ hy')
      have hface := (mem_walk_iff M' z y).1 (List.mem_of_mem_tail hy')
      rcases (M'.edge_eq_iff _ _).1 ((isMerged_eq_true_iff_edge_eq he hm z).1 hz) with hxz | hxz
      · subst hxz
        exact hnm y hne fun e => hE.face_ne (e ▸ hface).symm
      · have hzx : z = M'.flip x := by rw [hxz, M'.flip_flip]
        subst hzx
        exact hnm y (fun e => hE.face_ne (e ▸ hface)) hne
    have hey := hwy.symm.trans (walk_merged he hm (htail x hm))
    have hez := hwz.symm.trans (walk_merged he hmf (htail _ hmf))
    simp only [List.cons.injEq] at hey hez
    obtain ⟨rfl, rfl, rfl⟩ := hey
    obtain ⟨rfl, rfl, rfl⟩ := hez
    obtain ⟨e₂, e₁, p, q, er, hr⟩ := hat f hf
    obtain ⟨ey, ey', hvy⟩ := reverse_wordIso_of_isMerged he ho hbo hoo X (M'.face x) hc.2.2.1 hm
      (htail x hm) hc.walk_face rfl rfl rfl (by rw [hm]; rfl)
      (ψ (M.face (ι (base' (M'.face x)))))
    obtain ⟨ez, ez', hvz⟩ := reverse_wordIso_of_isMerged he ho hbo hoo X (M'.face (M'.flip x))
      hc.2.2.2.1 hmf (htail _ hmf) hc.walk_face_flip rfl rfl rfl (by rw [hmf]; rfl)
      (ψ (M.face (ι (base' (M'.face (M'.flip x))))))
    have hψ : ∀ {g g' : F} (hg : g = g') {W : C} (p₁ : boundaryWord M o base X g = W)
        (p₂ : boundaryWord M o base X g' = W), ψ g ≫ eqToHom p₁ = ψ g' ≫ eqToHom p₂ := by
      rintro g g' rfl W p₁ p₂
      rfl
    have hgy : M.face (ι (base' (M'.face x))) = M.face (ι x) := by rw [hc.2.2.1]
    have hgz : M.face (ι (base' (M'.face (M'.flip x)))) = M.face (ι (M'.flip x)) := by
      rw [hc.2.2.2.1]
    have hlist : ∀ z, (∀ y ∈ (walk M' z).tail, isMerged M ι d y = false) →
        ((walk M' z).tail.map ι).map (leg M o X) = (walk M' z).tail.map
          (leg M' o' (eraseVertexColour M ι d o' (reverseColour M o o₁ X))) := by
      intro z hz'
      rw [List.map_map]
      refine List.map_congr_left fun y hy' => ?_
      have hny := hz' y hy'
      show signed (o.1 (ι y)) (X (M.edge (ι y))) = signed (o'.1 y) _
      rw [eraseVertexColour_edge_of_isMerged_eq_false he _ hny, reverseColour, ← beq_eq_agree,
        ← ho, hoo y hny]
      simp
    rw [hψ hgy ey p] at hvy
    rw [hψ hgz ez q] at hvz
    simp only [restrictVertices, eqToHom_refl, Category.id_comp]
    refine Eq.trans (congrArg₂ (fun u w => (u ≫ (contractLeg (legPairing o'
      (eraseVertexColour M ι d o' (reverseColour M o o₁ X)) x) w ▷ _ ≫ _)) ≫ _) hvz hvy) ?_
    obtain ⟨pE, hpE⟩ := legPairing_of_pos o'
      (eraseVertexColour M ι d o' (reverseColour M o o₁ X)) hox
    obtain ⟨py, hpy⟩ := legIso_hom_of_pos he ho (reverseColour M o o₁ X) hm hox
    obtain ⟨pz, qz, hpz⟩ := legIso_hom_of_neg he ho (reverseColour M o o₁ X) hmf
      (by rw [o'.2, hox]; rfl)
    rw [hpy, hpz]
    have hny := he.faceStep_eq_flip x ((isMerged_eq_true_iff x).1 hm)
    have hnz := he.faceStep_eq_flip (M'.flip x) ((isMerged_eq_true_iff _).1 hmf)
    rw [M'.flip_flip] at hnz
    have s₁ : o₁.1 (ι x) = true := (ho x).symm.trans hox
    have s₂ : o₁.1 ((M.rot⁻¹ * M.flip) (ι x)) = true :=
      (apply_faceStep_of_isMerged he ho hm).trans hox
    have hflip : ∀ (y z : D) (hyz : z = M.flip y) (p : leg M o₁ (reverseColour M o o₁ X) z ⊗
        leg M o₁ (reverseColour M o o₁ X) y = leg M o₁ (reverseColour M o o₁ X) (M.flip y) ⊗
          leg M o₁ (reverseColour M o o₁ X) y)
        (p' : leg M o X z ⊗ leg M o X y = leg M o X (M.flip y) ⊗ leg M o X y),
        ((reverseLegIso M o o₁ X z).hom ⊗ₘ (reverseLegIso M o o₁ X y).hom) ≫ eqToHom p ≫
            legPairing o₁ (reverseColour M o o₁ X) y = eqToHom p' ≫ legPairing o X y := by
      intro y z hyz p p'
      subst hyz
      simp only [eqToHom_refl, Category.id_comp]
      exact reverseLegIso_tensor_comp_legPairing M o o₁ X y
    refine (congrArg (· ≫ eqToHom e) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (nestContract_comp (ev₂ := eqToHom e₂ ≫ legPairing o X ((M.rot⁻¹ * M.flip) (ι x)))
        (ev₁ := eqToHom e₁ ≫ legPairing o X (ι x)) (hev := ?_) ..)))).trans ?_
    rotate_left
    · rw [hr]
      simp only [Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      rw [← Category.assoc, eqToHom_tensorHom_comp_appIso_inv
        (A := leg M o X) (l₁ := (walk M' x).tail.map ι) (l₂ := (walk M' (M'.flip x)).tail.map ι)
        (hlist x (htail x hm)) (hlist _ (htail _ hmf)) ey' ez'
        (listObj_eq_of_map_eq (by
          rw [List.map_append, List.map_append, hlist x (htail x hm), hlist _ (htail _ hmf)]))]
      simp only [Category.assoc, eqToHom_trans]
    · rw [← tensorHom_comp_tensorHom, Category.assoc, hpE]
      obtain ⟨u₁, hu₁⟩ := legPairing_of_pos o₁ (reverseColour M o o₁ X) s₁
      obtain ⟨u₂, hu₂⟩ := legPairing_of_pos o₁ (reverseColour M o o₁ X) s₂
      rw [← hflip _ _ (by rw [hny, M.flip_flip]) (by rw [hny, M.flip_flip]) e₂,
        ← hflip _ _ hnz (by rw [hnz]) e₁, hu₁, hu₂, ← tensorHom_comp_nestEval]
      refine congrArg (_ ≫ ·) ?_
      have hA : M.edge ((M.rot⁻¹ * M.flip) (ι (M'.flip x))) = M.edge (ι x) := by
        rw [hnz, M.edge_flip_eq]
      have hB : M.edge ((M.rot⁻¹ * M.flip) (ι x)) = M.edge (ι (M'.flip x)) := by
        rw [hny, M.edge_flip_eq]
      have s₃ : o₁.1 (ι (M'.flip x)) = false := by rw [← ho, o'.2, hox]; rfl
      have s₄ : o₁.1 ((M.rot⁻¹ * M.flip) (ι (M'.flip x))) = false := by rw [hnz, o₁.2, s₁]; rfl
      simp only [eqToHom_trans_assoc]
      refine (mergedPairing pz qz py ?_ (by rw [leg, s₃]; rfl) (by rw [leg, s₄]; rfl)
        (by rw [leg, s₁, hA]; rfl) (by rw [leg, s₂, hB]; rfl) pE).trans ?_
      · rw [eraseVertexColour_edge_of_pos _ hm hox, ← hA, hB]
      · have key : ∀ {A A' B B' U V S T : C} (hA : A' = A) (hB : B' = B)
            (p₂ : U ⊗ T = (Bᘁ : C) ⊗ B) (p₁ : V ⊗ S = (Aᘁ : C) ⊗ A)
            (q₂ : U ⊗ T = (B'ᘁ : C) ⊗ B') (q₁ : V ⊗ S = (A'ᘁ : C) ⊗ A'),
            nestEval (eqToHom p₂ ≫ ε_ B (Bᘁ : C)) (eqToHom p₁ ≫ ε_ A (Aᘁ : C)) =
              nestEval (eqToHom q₂ ≫ ε_ B' (B'ᘁ : C)) (eqToHom q₁ ≫ ε_ A' (A'ᘁ : C)) := by
          intro A A' B B' U V S T hA hB p₂ p₁ q₂ q₁
          subst hA hB
          rfl
        exact key (congrArg _ hA.symm) (congrArg _ hB) _ _ _ _
  next hf =>
    obtain ⟨ee, hee⟩ := hoff f hf
    have hface := hc.base_old f hf
    have hne := (hc.new_iff f).not.2 hf
    obtain ⟨e', he'⟩ := reverse_wordIso_of_not_isMerged he ho hbo hoo X (M'.face (κ (base'' f)))
      (fun y hy' => by
        rw [hface] at hy'
        have := (mem_walk_iff M' (κ (base'' f)) y).1 hy'
        refine hnm y ?_ ?_ <;> rintro rfl
        exacts [hne (Or.inl this.symm), hne (Or.inr this.symm)])
      (ψ (M.face (ι (base' (M'.face (κ (base'' f)))))))
    simp only [restrictVertices, eqToHom_refl, Category.id_comp]
    refine (congrArg (fun u => (u ≫ _) ≫ _) he').trans ?_
    rw [hee]
    have hψ : ∀ {g g' : F} (hg : g = g') {W : C} (p₁ : boundaryWord M o base X g = W)
        (p₂ : boundaryWord M o base X g' = W), ψ g ≫ eqToHom p₁ = ψ g' ≫ eqToHom p₂ := by
      rintro g g' rfl W p₁ p₂
      rfl
    simp only [Category.assoc, eqToHom_trans]
    exact hψ (by rw [hface]) _ _

end Value

end ShortProofs.TuraevViroExtended
