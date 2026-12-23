/-
Turned and contracted vertices on the darts of a band and of a decomposition with the band merged.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandCombinatorics
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.RebaseState

/-!
# Vertices of merged 2-cells on different darts

Turning a vertex and contracting two vertices give the same whether they are done on the darts of
a band or on those of a decomposition, when both have their images in one set of darts.

* `TuraevViro.Excision.turnWalk_of_map`, `TuraevViro.Excision.contract_eq`.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

universe v u t

namespace TuraevViro.Excision

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α K : Type t}
  {A : α → C} {B : K → C} {emb : α → K}

/-- Morphisms of equalities after equal members of a family. -/
theorem eqToHom_congr_family {ι : Type*} {W : ι → C} (ψ : ∀ i, 𝟙_ C ⟶ W i) {i i' : ι}
    (e : i = i') {Z : C} (p : W i = Z) (q : W i' = Z) :
    ψ i ≫ eqToHom p = ψ i' ≫ eqToHom q := by
  subst e
  rfl

/-- Contractions of two pairs of vertices with the same images agree. -/
theorem contract_eq {K₁ : Type t} {A₁ : K₁ → C} {ι₁ : K₁ → K}
    (hA : ∀ x, A x = B (emb x)) (hA₁ : ∀ x, A₁ x = B (ι₁ x)) {x y : α} {l₁ l₂ : List α}
    {x₁ y₁ : K₁} {m₁ m₂ : List K₁} (hx : ι₁ x₁ = emb x) (hy : ι₁ y₁ = emb y)
    (h₁ : m₁.map ι₁ = l₁.map emb) (h₂ : m₂.map ι₁ = l₂.map emb)
    {ev : A y ⊗ A x ⟶ 𝟙_ C} {ev₁ : A₁ y₁ ⊗ A₁ x₁ ⟶ 𝟙_ C}
    {p₀ : A₁ y₁ ⊗ A₁ x₁ = A y ⊗ A x} (hev : ev₁ = eqToHom p₀ ≫ ev)
    (φ₁ : 𝟙_ C ⟶ listObj A (x :: l₁)) (φ₂ : 𝟙_ C ⟶ listObj A (y :: l₂))
    {ψ₁ : 𝟙_ C ⟶ listObj A₁ (x₁ :: m₁)} {ψ₂ : 𝟙_ C ⟶ listObj A₁ (y₁ :: m₂)}
    {e₁ : listObj A (x :: l₁) = listObj A₁ (x₁ :: m₁)}
    {e₂ : listObj A (y :: l₂) = listObj A₁ (y₁ :: m₂)}
    (hψ₁ : ψ₁ = φ₁ ≫ eqToHom e₁) (hψ₂ : ψ₂ = φ₂ ≫ eqToHom e₂)
    {Z : C} (p : listObj A₁ (m₁ ++ m₂) = Z) (q : listObj A (l₁ ++ l₂) = Z) :
    (ψ₂ ≫ contractLeg ev₁ ψ₁ ▷ listObj A₁ m₂ ≫ (appIso A₁ m₁ m₂).inv) ≫ eqToHom p =
      (φ₂ ≫ contractLeg ev φ₁ ▷ listObj A l₂ ≫ (appIso A l₁ l₂).inv) ≫ eqToHom q := by
  have f₁ : listObj A (x :: l₁) = listObj B (emb x :: l₁.map emb) :=
    listObj_eq_of_map hA (List.map_cons ..)
  have f₂ : listObj A (y :: l₂) = listObj B (emb y :: l₂.map emb) :=
    listObj_eq_of_map hA (List.map_cons ..)
  have f : listObj A (l₁ ++ l₂) = listObj B (l₁.map emb ++ l₂.map emb) :=
    listObj_eq_of_map hA List.map_append
  have ev_eq : ev = eqToHom (show A y ⊗ A x = B (emb y) ⊗ B (emb x) by rw [hA, hA]) ≫
      (eqToHom (show B (emb y) ⊗ B (emb x) = A y ⊗ A x by rw [hA, hA]) ≫ ev) := by simp
  have k := contract_map hA rfl rfl rfl rfl ev_eq φ₁ φ₂ f₁ f₂ f
  have k₁ := contract_map hA₁ hx hy h₁ h₂
    (ev := ev₁) (ev' := eqToHom (show B (emb y) ⊗ B (emb x) = A y ⊗ A x by rw [hA, hA]) ≫ ev)
    (by rw [hev, eqToHom_trans_assoc]) ψ₁ ψ₂ (e₁.symm.trans f₁) (e₂.symm.trans f₂)
    (p.trans (q.symm.trans f))
  have key : eqToHom p = eqToHom (p.trans (q.symm.trans f)) ≫ eqToHom (f.symm.trans q) := by simp
  have key' : eqToHom q = eqToHom f ≫ eqToHom (f.symm.trans q) := by simp
  rw [key, key', ← Category.assoc, k₁, hψ₁, hψ₂, ← Category.assoc _ (eqToHom f), k]
  simp only [Category.assoc, eqToHom_trans]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Turning on the darts of a band and turning to another side of a 2-cell agree. -/
theorem turnWalk_of_map {D V E F : Type t} [Finite D] {M₁ : CombinatorialMapB D V E F}
    {A₁ : D → C} {ι₁ : D → K} (hι : Function.Injective ι₁)
    (hA : ∀ x, A x = B (emb x)) (hA₁ : ∀ x, A₁ x = B (ι₁ x)) {c c' : D}
    (h : M₁.face c = M₁.face c') {W W' L₁ L₂ : List α} (e : W = L₁ ++ L₂) (e' : W' = L₂ ++ L₁)
    (hc : (walk M₁ c).map ι₁ = W.map emb) (hc' : (walk M₁ c').map ι₁ = W'.map emb)
    (χ : 𝟙_ C ⟶ listObj A W) (p : listObj A W = listObj A₁ (walk M₁ c))
    (q : listObj A W' = listObj A₁ (walk M₁ c')) :
    turnWalk M₁ A₁ h (χ ≫ eqToHom p) = turnList A L₁ L₂ e e' χ ≫ eqToHom q := by
  subst e e'
  obtain ⟨P₁, P₂, hw, h₁, h₂⟩ := List.map_eq_append_iff.1 (hc.trans List.map_append)
  have hw' : walk M₁ c' = P₂ ++ P₁ := (List.map_injective_iff.2 hι) (by
    rw [hc', List.map_append, List.map_append, h₁, h₂])
  have g₁ : (P₁ ++ P₂).map ι₁ = L₁.map emb ++ L₂.map emb := by rw [List.map_append, h₁, h₂]
  have g₂ : (P₂ ++ P₁).map ι₁ = L₂.map emb ++ L₁.map emb := by rw [List.map_append, h₁, h₂]
  rw [turnWalk_eq_turnList A₁ h hw hw']
  rw [← cancel_mono (eqToHom (q.symm.trans (listObj_eq_of_map hA
      (List.map_append (f := emb) (l₁ := L₂) (l₂ := L₁)))))]
  have k := turnList_map hA L₁ L₂ (K₁ := L₁.map emb ++ L₂.map emb)
    (K₂ := L₂.map emb ++ L₁.map emb) List.map_append List.map_append rfl rfl rfl rfl χ
  have k₁ := turnList_map hA₁ P₁ P₂ (K₁ := L₁.map emb ++ L₂.map emb)
    (K₂ := L₂.map emb ++ L₁.map emb) (hw ▸ g₁) (hw' ▸ g₂) (by rw [h₁, h₂]) (by rw [h₁, h₂])
    hw hw' (χ ≫ eqToHom p)
  simp only [Category.assoc, eqToHom_trans] at k k₁ ⊢
  rw [← k, ← k₁]
  exact DFunLike.congr_fun (turnList_congr B h₁ h₂ _ _ rfl rfl) _

/-- The vertex of an ordinary 2-cell read from another side is turned. -/
theorem discWordTurn_of_eq_none {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    (A : D → C) {d d' : D} (h : M.face d = M.face d') {y : Option (Center C)} (hy₀ : y = none)
    (hy : y ≠ none → d = d') (ψ : 𝟙_ C ⟶ discWord y (listObj A (walk M d))) :
    discWordTurn A h y hy ψ = turnWalk M A h (ψ ≫ eqToHom (discWord_of_eq_none hy₀ _)) ≫
      eqToHom (discWord_of_eq_none hy₀ _).symm := by
  subst hy₀
  exact ((congrArg (turnWalk M A h) (Category.comp_id ψ)).symm.trans
    (Category.comp_id _).symm)

/-- The vertex of a 2-cell read from the same side is kept. -/
theorem discWordTurn_of_side_eq {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    (A : D → C) {d d' : D} (e : d = d') (h : M.face d = M.face d') (y : Option (Center C))
    (hy : y ≠ none → d = d') (ψ : 𝟙_ C ⟶ discWord y (listObj A (walk M d))) :
    discWordTurn A h y hy ψ = ψ ≫ eqToHom (by rw [e]) := by
  subst e
  rw [discWordTurn_of_eq, eqToHom_refl, Category.comp_id]

end TuraevViro.Excision
