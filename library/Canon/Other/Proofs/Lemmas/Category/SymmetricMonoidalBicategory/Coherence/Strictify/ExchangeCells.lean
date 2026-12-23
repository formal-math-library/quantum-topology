import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Congruence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Moves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Exchanges
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Thin

/-!
# Cells of paths of exchanges

A path of layers without generators names a word of exchanges. The cells of such paths which come
from moves of words form a congruence that contains the elementary moves, and there is at most one
between two paths.

## Main definitions

* `Layers.word`, `Layers.wordIso`: the word of a path without generators.
* `IsExchangeCell`: the cells that come from moves of words.

## Main results

* `isLayerCongruence_isExchangeCell`, `IsExchangeCell.eq`, `isExchangeCell_move`.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o g

/-- No generators. -/
abbrev NoGenerators (O : Type o) : List O → List O → Type g := fun _ _ => PEmpty.{g + 1}

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}
  {hom : ∀ {L L' : List O}, NoGenerators.{o, g} O L L' → (nest obj L ⟶ nest obj L')}

/-- The word of a layer without generators. -/
@[reducible]
def Layer.word : ∀ {L L' : List O}, Layer (NoGenerators.{o, g} O) L L' → SwapWord L L'
  | _, _, .swap x y L => .swap x y L
  | _, _, .of f => nomatch f
  | _, _, .cons x f => .lift x f.word

/-- The word of a path without generators. -/
@[reducible]
def Layers.word : ∀ {L L' : List O}, Layers (NoGenerators.{o, g} O) L L' → SwapWord L L'
  | _, _, .nil L => .id L
  | _, _, .cons f p => .comp f.word p.word

/-- A layer without generators is named by its word. -/
def Layer.wordIso : ∀ {L L' : List O} (f : Layer (NoGenerators.{o, g} O) L L'),
    f.word.eval obj ≅ f.eval obj hom
  | _, _, .swap _ _ _ => Iso.refl _
  | _, _, .of f => nomatch f
  | _, _, .cons _ f => tensorIso (Iso.refl _) f.wordIso

/-- A path without generators is named by its word. -/
def Layers.wordIso : ∀ {L L' : List O} (p : Layers (NoGenerators.{o, g} O) L L'),
    p.word.eval obj ≅ p.eval obj hom
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons f p => whiskerRightIso f.wordIso _ ≪≫ whiskerLeftIso _ p.wordIso

/-- A cell of paths without generators comes from a move of their words. -/
def IsExchangeCell {L L' : List O} {p q : Layers (NoGenerators.{o, g} O) L L'}
    (m : p.eval obj hom ≅ q.eval obj hom) : Prop :=
  ∃ n : SwapMove p.word q.word, m = p.wordIso.symm ≪≫ n.eval obj ≪≫ q.wordIso

/-- A move of words gives at most one cell. -/
theorem IsExchangeCell.eq {L L' : List O} {p q : Layers (NoGenerators.{o, g} O) L L'}
    {m m' : p.eval obj hom ≅ q.eval obj hom} (h : IsExchangeCell m) (h' : IsExchangeCell m') :
    m = m' := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  rw [SwapMove.eval_eq obj n n']

/-- The word of a concatenation is moved to the composite of the words. -/
def Layers.appendMove : ∀ {L L' L'' : List O} (p : Layers (NoGenerators.{o, g} O) L L')
    (q : Layers (NoGenerators.{o, g} O) L' L''),
    SwapMove (p.append q).word (.comp p.word q.word)
  | _, _, _, .nil _, q => .symm (.leftUnit q.word)
  | _, _, _, .cons f p, q =>
      .trans (.whiskerLeft f.word (Layers.appendMove p q)) (.symm (.assoc _ _ _))

/-- The word of a lifted path is moved to the lifted word. -/
def Layers.liftMove (x : O) : ∀ {L L' : List O} (p : Layers (NoGenerators.{o, g} O) L L'),
    SwapMove (p.lift x).word (.lift x p.word)
  | _, _, .nil L => .symm (.liftId x L)
  | _, _, .cons f p => .trans (.whiskerLeft (.lift x f.word) (Layers.liftMove x p))
      (.liftComp x f.word p.word)

/-- The name of a concatenation through the names of its parts. -/
theorem Layers.wordIso_append : ∀ {L L' L'' : List O} (p : Layers (NoGenerators.{o, g} O) L L')
    (q : Layers (NoGenerators.{o, g} O) L' L''),
    (p.append q).wordIso (obj := obj) (hom := hom) = (Layers.appendMove p q).eval obj ≪≫
      whiskerRightIso p.wordIso _ ≪≫ whiskerLeftIso _ q.wordIso ≪≫ (p.evalAppend obj hom q).symm
  | _, _, _, .nil _, q => by
      ext
      simp [Layers.wordIso, Layers.appendMove, Layers.evalAppend, SwapMove.eval]
  | _, _, _, .cons f p, q => by
      have ih := congrArg Iso.hom (Layers.wordIso_append p q)
      ext
      simp only [Layers.wordIso, Layers.appendMove, Layers.evalAppend, SwapMove.eval,
        Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_symm,
        comp_whiskerRight, Category.assoc] at ih ⊢
      rw [ih]
      generalize (Layers.appendMove p q).eval obj = A, f.wordIso (obj := obj) (hom := hom) = ι,
        p.wordIso (obj := obj) (hom := hom) = ι', q.wordIso (obj := obj) (hom := hom) = ι'',
        p.evalAppend obj hom q = E
      simp only [Bicategory.whiskerLeft_comp, whiskerLeftIso_inv]
      dsimp [whiskerLeftIso]
      calc
        _ = f.word.eval obj ◁ A.hom ⊗≫
            (ι.hom ▷ (p.word.eval obj ≫ q.word.eval obj) ≫
              f.eval obj hom ◁ (ι'.hom ▷ q.word.eval obj ≫ p.eval obj hom ◁ ι''.hom)) ⊗≫
            f.eval obj hom ◁ E.inv := by
          rw [← whisker_exchange_assoc]
          bicategory
        _ = _ := by bicategory

/-- The name of a lifted path through the name of the path. -/
theorem Layers.wordIso_lift (x : O) : ∀ {L L' : List O}
    (p : Layers (NoGenerators.{o, g} O) L L'),
    (p.lift x).wordIso (obj := obj) (hom := hom) = (Layers.liftMove x p).eval obj ≪≫
      tensorIso (Iso.refl _) p.wordIso ≪≫ (p.evalLift obj hom x).symm
  | _, _, .nil _ => by
      ext
      simp [Layers.wordIso, Layers.liftMove, Layers.evalLift, SwapMove.eval]
      erw [tensor.map₂_id]
      simp
  | _, _, .cons f p => by
      have ih := congrArg Iso.hom (Layers.wordIso_lift x p)
      ext
      have h₁ := HomFunctor.compTensorLeft_natural_left (obj x)
        (f.wordIso (obj := obj) (hom := hom)).hom (p.word.eval obj)
      have h₂ := HomFunctor.compTensorLeft_natural_right (obj x) (f.eval obj hom)
        (p.wordIso (obj := obj) (hom := hom)).hom
      simp only [Layers.wordIso, Layer.wordIso, Layers.liftMove, Layers.evalLift, SwapMove.eval,
        Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_symm,
        PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc] at ih ⊢
      rw [ih]
      generalize (Layers.liftMove x p).eval obj = A
      have k := tensor_conj (obj x) (Layers.evalLift obj hom x p)
        (f.wordIso (obj := obj) (hom := hom)) (p.wordIso (obj := obj) (hom := hom))
      refine Eq.trans ?_ (congrArg
        (fun z => SwapWord.eval obj (SwapWord.lift x f.word) ◁ A.hom ≫
          (compTensorLeft (obj x) (SwapWord.eval obj f.word) (SwapWord.eval obj p.word)).hom ≫ z)
        k.symm |>.trans ?_)
      · rw [Iso.hom_inv_id_assoc, Bicategory.whiskerLeft_comp]
        exact (whisker_exchange_assoc _ A.hom _).symm
      · simp [Layer.eval]

variable (obj) (hom) in
/-- The cells from moves of words form a congruence. -/
theorem isLayerCongruence_isExchangeCell :
    IsLayerCongruence (obj := obj) (hom := hom) (fun m => IsExchangeCell m) where
  refl p := ⟨.refl _, by simp [SwapMove.eval]⟩
  symm := by
    rintro L L' p q m ⟨n, rfl⟩
    exact ⟨.symm n, by simp [SwapMove.eval, Iso.trans_assoc]⟩
  trans := by
    rintro L L' p q r m m' ⟨n, rfl⟩ ⟨n', rfl⟩
    exact ⟨.trans n n', by simp [SwapMove.eval, Iso.trans_assoc]⟩
  prepend := by
    rintro L L' L'' f p q m ⟨n, rfl⟩
    refine ⟨.whiskerLeft f.word n, ?_⟩
    ext
    simp only [Layers.wordIso, SwapMove.eval, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  append := by
    rintro L L' L'' p q m r ⟨n, rfl⟩
    refine ⟨.trans (Layers.appendMove p r)
      (.trans (.whiskerRight n r.word) (.symm (Layers.appendMove q r))), ?_⟩
    rw [Layers.wordIso_append, Layers.wordIso_append]
    ext
    simp only [SwapMove.eval, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, Iso.trans_symm,
      Iso.symm_symm_eq, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      whiskerLeft_inv_hom_assoc]
  lift := by
    rintro x L L' p q m ⟨n, rfl⟩
    refine ⟨.trans (Layers.liftMove x p) (.trans (.lift x n) (.symm (Layers.liftMove x q))), ?_⟩
    rw [Layers.wordIso_lift, Layers.wordIso_lift]
    ext
    simp only [SwapMove.eval, Iso.trans_hom, Iso.symm_hom, Iso.trans_symm,
      Iso.symm_symm_eq, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
      Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Iso.inv_hom_id_assoc]
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    simp

/-- A square natural along two cells, between paths of two steps, through unitors. -/
theorem rightUnitor_conj_of_isNatural {B : Type u} [Bicategory.{w, v} B] {x₀ x₁ y₀ y₁ : B}
    {σ : x₀ ⟶ y₀} {σ' : x₁ ⟶ y₁} {P P₁ : x₀ ⟶ x₁} {Q Q₁ : y₀ ⟶ y₁} (s : BicatSquare σ σ' P₁ Q₁)
    (t : BicatSquare σ σ' P Q) (p : P₁ ≅ P) (q : Q₁ ≅ Q)
    (h : BicatSquare.IsNatural s t p.hom q.hom) :
    σ ◁ (ρ_ Q).hom ≫ t.inv ≫ P ◁ (ρ_ σ').inv =
      (σ ◁ (Q ◁ 𝟙 (𝟙 y₁) ≫ q.inv ▷ 𝟙 y₁) ≫ 𝟙 σ ▷ (Q₁ ≫ 𝟙 y₁)) ≫
        (σ ◁ (ρ_ Q₁).hom ≫ s.inv ≫ P₁ ◁ (ρ_ σ').inv) ≫ p.hom ▷ (σ' ≫ 𝟙 y₁) ≫
          P ◁ (𝟙 σ' ▷ 𝟙 y₁ ≫ σ' ◁ 𝟙 (𝟙 y₁)) := by
  simp only [BicatSquare.IsNatural] at h
  have h' : t.inv = σ ◁ q.inv ≫ s.inv ≫ p.hom ▷ σ' := by
    rw [← cancel_mono t.hom, Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc,
      whiskerLeft_inv_hom, Iso.inv_hom_id]
  rw [h']
  bicategory

/-- The cells of the moves of paths come from moves of words. -/
theorem isExchangeCell_move : ∀ {L L' : List O} {p q : Layers (NoGenerators.{o, g} O) L L'}
    (m : Move p q), IsExchangeCell (m.eval obj hom) := by
  intro L L' p q m
  have h := isLayerCongruence_isExchangeCell.{w, v, u, o, g} obj hom
  induction m with
  | involution x y L =>
    refine ⟨.trans (.whiskerLeft _ (.rightUnit _)) (.involution x y L), ?_⟩
    ext
    simp [Layers.wordIso, Layer.wordIso, SwapMove.eval, Move.eval]
  | slide x y f =>
    refine ⟨.trans (.whiskerLeft _ (.rightUnit _)) (.trans (.slide x y f.word)
      (.whiskerLeft _ (.symm (.rightUnit _)))), ?_⟩
    ext
    simp only [Layers.wordIso, Layer.wordIso, SwapMove.eval, Move.eval, Iso.trans_hom,
      Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
      Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    have hn := swapHeadNat_natural (𝟙 (𝟙 (obj x))) (𝟙 (𝟙 (obj y)))
      (f.wordIso (obj := obj) (hom := hom)).hom
    exact rightUnitor_conj_of_isNatural _ _
      (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) f.wordIso))
      (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) f.wordIso)) hn
  | braid x y z L =>
    refine ⟨.trans (.whiskerLeft _ (.whiskerLeft _ (.rightUnit _))) (.trans (.braid x y z L)
      (.whiskerLeft _ (.whiskerLeft _ (.symm (.rightUnit _))))), ?_⟩
    ext
    simp only [Layers.wordIso, Layer.wordIso, SwapMove.eval, Move.eval, Iso.trans_hom,
      Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
      Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    erw [tensor.map₂_id, tensor.map₂_id, tensor.map₂_id]
    generalize swapHeadBraid (obj x) (obj y) (obj z) (nest obj L) = β
    bicategory
  | refl p => exact h.refl p
  | symm m ih => exact h.symm ih
  | trans m m' ih ih' => exact h.trans ih ih'
  | prepend f m ih => exact h.prepend f ih
  | append m r ih => exact h.append r ih
  | lift x m ih => exact h.lift x ih

end Canon.SymmetricMonoidalBicategoryData
