import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Robust

/-!
# Paths of exchanges and their moves are compatible

A path made of exchanges alone reduces by appending its word. Hence the cell of a move between two
words, read on their paths, is compatible with reduction under any letters in front.

## Main definitions

* `SwapWord.path`, `SwapWord.pathIso`: a word as a path of layers.

## Main results

* `PairNormal.isRobust_move`: the cell of a move of words is robust.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- The path of a word of exchanges. -/
@[reducible]
def SwapWord.path {G : List O → List O → Type g} :
    ∀ {L L' : List O}, SwapWord L L' → Layers G L L'
  | _, _, .id L => .nil L
  | _, _, .swap x y L => .single (.swap x y L)
  | _, _, .comp e e' => (SwapWord.path e).append (SwapWord.path e')
  | _, _, .lift x e => (SwapWord.path e).lift x

/-- A word names the 1-morphism of its path. -/
def SwapWord.pathIso {G : List O → List O → Type g}
    (hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')) :
    ∀ {L L' : List O} (e : SwapWord L L'), e.eval obj ≅ (e.path (G := G)).eval obj hom
  | _, _, .id _ => Iso.refl _
  | _, _, .swap _ _ _ => (ρ_ _).symm
  | _, _, .comp e e' =>
    whiskerRightIso (SwapWord.pathIso hom e) _ ≪≫ whiskerLeftIso _ (SwapWord.pathIso hom e') ≪≫
      ((SwapWord.path e).evalAppend obj hom (SwapWord.path e')).symm
  | _, _, .lift x e =>
    tensorIso (Iso.refl _) (SwapWord.pathIso hom e) ≪≫
      ((SwapWord.path e).evalLift obj hom x).symm

/-- Tensoring two comparisons on the left, through composition. -/
theorem tensor_conj (xo : M) {p q r : M} {P : tensorObj xo q ⟶ tensorObj xo r} {f : p ⟶ q}
    {h : q ⟶ r} (i : P ≅ tensorHom (𝟙 xo) h) {v : p ⟶ q} {u : q ⟶ r} (ι : v ≅ f) (ι' : u ≅ h) :
    tensorHom₂ (𝟙 (𝟙 xo)) (ι.hom ▷ u ≫ f ◁ ι'.hom) ≫
        (whiskerLeftIso (tensorHom (𝟙 xo) f) i ≪≫ compTensorLeft xo f h).inv =
      (compTensorLeft xo v u).inv ≫ tensorHom₂ (𝟙 (𝟙 xo)) ι.hom ▷ tensorHom (𝟙 xo) u ≫
        tensorHom (𝟙 xo) f ◁ (tensorHom₂ (𝟙 (𝟙 xo)) ι'.hom ≫ i.inv) := by
  have h₁ := HomFunctor.compTensorLeft_natural_left xo ι.hom u
  have h₂ := HomFunctor.compTensorLeft_natural_right xo f ι'.hom
  have hs : tensorHom₂ (𝟙 (𝟙 xo)) (ι.hom ▷ u ≫ f ◁ ι'.hom) =
      tensorHom₂ (𝟙 (𝟙 xo)) (ι.hom ▷ u) ≫ tensorHom₂ (𝟙 (𝟙 xo)) (f ◁ ι'.hom) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  rw [← cancel_mono (whiskerLeftIso (tensorHom (𝟙 xo) f) i ≪≫ compTensorLeft xo f h).hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, hs]
  generalize compTensorLeft xo f h = k at h₂ ⊢
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc]
  rw [h₂, reassoc_of% h₁, Iso.inv_hom_id_assoc]

namespace PairNormal

variable {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)} {L L' L'' : List O}

variable (obj e c) in
/-- A layer is an exchange named by a word. -/
inductive IsExchangeLayer : ∀ {L L' : List O} (f : Layer (ElbowLayer a b) L L')
    (v : SwapWord L L'), (v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)) → Prop
  /-- An exchange of the first two letters. -/
  | swap (x y : O) (L : List O) : IsExchangeLayer (.swap x y L) (.swap x y L) (Iso.refl _)
  /-- An exchange with a letter in front. -/
  | cons (x : O) {L L' : List O} {f : Layer (ElbowLayer a b) L L'} {v : SwapWord L L'}
      {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)} (h : IsExchangeLayer f v ι) :
      IsExchangeLayer (.cons x f) (.lift x v) (tensorIso (Iso.refl _) ι)

variable (obj e c) in
/-- A path of exchanges named by a word, up to moves. -/
inductive IsExchangePath : ∀ {L L' : List O} (p : Layers (ElbowLayer a b) L L')
    (u : SwapWord L L'), (u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)) → Prop
  /-- The empty path. -/
  | nil (L : List O) : IsExchangePath (.nil L) (.id L) (Iso.refl _)
  /-- An exchange and a path. -/
  | cons {L L' L'' : List O} {f : Layer (ElbowLayer a b) L L'} {v : SwapWord L L'}
      {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)} (hf : IsExchangeLayer obj e c f v ι)
      {p : Layers (ElbowLayer a b) L' L''} {u : SwapWord L' L''}
      {ι' : u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)} (hp : IsExchangePath p u ι') :
      IsExchangePath (.cons f p) (.comp v u)
        (whiskerRightIso ι _ ≪≫ whiskerLeftIso _ ι')
  /-- A word changed by a move. -/
  | move {L L' : List O} {p : Layers (ElbowLayer a b) L L'} {u u' : SwapWord L L'}
      {ι : u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)} (hp : IsExchangePath p u ι)
      (m : SwapMove u' u) : IsExchangePath p u' (m.eval obj ≪≫ ι)

/-- Paths of exchanges concatenate. -/
theorem IsExchangePath.append : ∀ {L L' L'' : List O} {p : Layers (ElbowLayer a b) L L'}
    {u : SwapWord L L'} {ι : u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)}
    {q : Layers (ElbowLayer a b) L' L''} {u' : SwapWord L' L''}
    {ι' : u'.eval obj ≅ q.eval obj (ElbowLayer.eval obj e c)},
    IsExchangePath obj e c p u ι → IsExchangePath obj e c q u' ι' →
    IsExchangePath obj e c (p.append q) (.comp u u')
      (whiskerRightIso ι _ ≪≫ whiskerLeftIso _ ι' ≪≫
        (p.evalAppend obj (ElbowLayer.eval obj e c) q).symm) := by
  intro L L' L'' p u ι q u' ι' hp hq
  induction hp with
  | nil L =>
    convert IsExchangePath.move hq (.leftUnit u') using 1
    ext
    simp [Layers.evalAppend, SwapMove.eval]
  | cons hf hp ih =>
    convert IsExchangePath.move (IsExchangePath.cons hf (ih hq)) (.assoc _ _ _) using 1
    ext
    simp only [Layers.evalAppend, SwapMove.eval, Iso.trans_hom, Iso.symm_hom, Iso.trans_symm,
      whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc]
    dsimp [whiskerLeftIso]
    simp
  | move hp m ih =>
    convert IsExchangePath.move (ih hq) (.whiskerRight m u') using 1
    ext
    simp [SwapMove.eval]

/-- Paths of exchanges with a letter in front are paths of exchanges. -/
theorem IsExchangePath.lift (x : O) : ∀ {L L' : List O} {p : Layers (ElbowLayer a b) L L'}
    {u : SwapWord L L'} {ι : u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)},
    IsExchangePath obj e c p u ι →
    IsExchangePath obj e c (p.lift x) (.lift x u)
      (tensorIso (Iso.refl _) ι ≪≫ (p.evalLift obj (ElbowLayer.eval obj e c) x).symm) := by
  intro L L' p u ι hp
  induction hp with
  | nil L =>
    convert IsExchangePath.move (u' := .lift x (.id L))
      (IsExchangePath.nil (obj := obj) (e := e) (c := c) (x :: L)) (.liftId x L) using 1
    ext
    simp only [Layers.evalLift, SwapMove.eval, Iso.trans_hom, Iso.refl_hom, Iso.symm_symm_eq,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.comp_id]
    erw [tensor.map₂_id]
    simp
  | @cons L L' L'' f v ι hf p u ι' hp ih =>
    convert IsExchangePath.move (IsExchangePath.cons (.cons x hf) ih)
      (.symm (.liftComp x v u)) using 1
    ext
    exact tensor_conj (obj x) (p.evalLift obj (ElbowLayer.eval obj e c) x) ι ι'
  | @move L L' p u u' ι hp m ih =>
    convert IsExchangePath.move ih (.lift x m) using 1
    ext
    simp only [SwapMove.eval, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom]
    erw [← tensor.map₂_comp_assoc]
    simp

/-- The path of a word is a path of exchanges named by the word. -/
theorem isExchangePath_path : ∀ {L L' : List O} (u : SwapWord L L'),
    IsExchangePath obj e c u.path u (u.pathIso (ElbowLayer.eval obj e c)) := by
  intro L L' u
  induction u with
  | id L => exact .nil L
  | swap x y L =>
    convert IsExchangePath.move (IsExchangePath.cons (.swap (e := e) (c := c) x y L) (.nil _))
      (.symm (.rightUnit (.swap x y L))) using 1
    ext
    simp [SwapWord.pathIso, SwapMove.eval]
  | comp u u' ih ih' => exact ih.append ih'
  | lift x u ih => exact ih.lift x

/-- An exchange layer has the shifted form of its word. -/
theorem IsExchangeLayer.shifted_eq : ∀ {L L' : List O} {f : Layer (ElbowLayer a b) L L'}
    {v : SwapWord L L'} {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)},
    IsExchangeLayer obj e c f v ι →
    ∃ h : f.shifted = .word v, (f.shiftedIso obj e c).hom ≫
      eqToHom (congrArg (ShiftedLayer.eval obj e c) h) = ι.inv := by
  intro L L' f v ι h
  induction h with
  | swap x y L => exact ⟨rfl, by simp [Layer.shiftedIso]⟩
  | @cons x L L' f v ι h ih =>
    obtain ⟨h', h''⟩ := ih
    refine ⟨congrArg (ShiftedLayer.cons x) h', ?_⟩
    have key : ∀ (s : ShiftedLayer a b L L') (hs : s = .word v)
        (j : f.eval obj (ElbowLayer.eval obj e c) ≅ s.eval obj e c),
        j.hom ≫ eqToHom (congrArg (ShiftedLayer.eval obj e c) hs) = ι.inv →
        (tensorIso (Iso.refl (𝟙 (obj x))) j ≪≫ s.consIso obj e c x).hom ≫
            eqToHom (congrArg (ShiftedLayer.eval obj e c) (congrArg (ShiftedLayer.cons x) hs)) =
          (tensorIso (Iso.refl (𝟙 (obj x))) ι).inv := by
      intro s hs j hj
      subst hs
      simp only [eqToHom_refl, Category.comp_id] at hj ⊢
      simp [ShiftedLayer.consIso, hj]
    exact key _ h' _ h''

/-- An exchange layer steps by appending its word. -/
theorem IsExchangeLayer.steps {f : Layer (ElbowLayer a b) L L'}
    {v : SwapWord L L'} {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)}
    (h : IsExchangeLayer obj e c f v ι) (N : PairNormal a b L) :
    Steps φ N f (N.appendWord v)
      (whiskerLeftIso _ ι.symm ≪≫ N.evalAppendWord obj e c v) := by
  obtain ⟨h', h''⟩ := h.shifted_eq
  have key : ∀ (s : ShiftedLayer a b L L') (hs : s = .word v)
      (j : f.eval obj (ElbowLayer.eval obj e c) ≅ s.eval obj e c),
      j.hom ≫ eqToHom (congrArg (ShiftedLayer.eval obj e c) hs) = ι.inv →
      ∃ θ, Advances φ N s (N.appendWord v) θ ∧
        whiskerLeftIso _ j ≪≫ θ = whiskerLeftIso _ ι.symm ≪≫ N.evalAppendWord obj e c v := by
    intro s hs j hj
    subst hs
    refine ⟨_, .word N v, ?_⟩
    ext
    simp [← hj]
  obtain ⟨θ, hA, hθ⟩ := key _ h' _ h''
  rw [← hθ]
  exact .mk hA

/-- A path of exchanges reduces by appending its word. -/
theorem IsExchangePath.reduces : ∀ {L L' : List O}
    {p : Layers (ElbowLayer a b) L L'} {u : SwapWord L L'}
    {ι : u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)},
    IsExchangePath obj e c p u ι → ∀ N : PairNormal a b L,
    ∃ N' θ, Reduces φ N p N' θ ∧ Related obj e c (N.appendWord u) N'
      ((N.evalAppendWord obj e c u).symm ≪≫ whiskerLeftIso _ ι ≪≫ θ) := by
  intro L L' p u ι hp
  induction hp with
  | nil L =>
    intro N
    refine ⟨N, _, .nil N, ?_⟩
    obtain ⟨n, P, w⟩ := N
    convert Related.mk (e := e) (IsShuffle.refl n) (SwapWord.id P)
      (SwapMove.trans (.leftUnit w) (.symm (.rightUnit w))) using 1
    ext
    simp [gaugeIso, evalAppendWord, SwapMove.eval, pairsGauge]
  | @cons L L' L'' f v ι hf p u ι' hp ih =>
    intro N
    obtain ⟨N', θ, hθ, hr⟩ := ih (N.appendWord v)
    refine ⟨N', _, .cons (hf.steps N) hθ, ?_⟩
    obtain ⟨n, P, w⟩ := N
    convert (Related.mk (e := e) (IsShuffle.refl n) (SwapWord.id P)
      (SwapMove.trans (.leftUnit _) (.assoc w v u))).trans hr using 1
    ext
    simp only [gaugeIso, evalAppendWord, SwapMove.eval, pairsGauge]
    dsimp [whiskerLeftIso, whiskerRightIso]
    rw [← whisker_exchange]
    simp [Layers.eval, SwapWord.eval]
    calc
      _ = endoPow (c ≫ e) n ◁ pairsHom obj c P ◁ w.eval obj ◁ v.eval obj ◁ ι'.hom ⊗≫
            endoPow (c ≫ e) n ◁ pairsHom obj c P ◁ w.eval obj ◁
              ((ι.hom ≫ ι.inv) ▷ p.eval obj (ElbowLayer.eval obj e c)) ⊗≫ θ.hom := by bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  | @move L L' p u u' ι hp m ih =>
    intro N
    obtain ⟨N', θ, hθ, hr⟩ := ih N
    refine ⟨N', θ, hθ, ?_⟩
    obtain ⟨n, P, w⟩ := N
    convert (Related.mk (e := e) (IsShuffle.refl n) (SwapWord.id P)
      (SwapMove.trans (.leftUnit (.comp w u)) (.whiskerLeft w m.symm))).trans hr using 1
    ext
    simp only [gaugeIso, evalAppendWord, SwapMove.eval, pairsGauge]
    dsimp [whiskerLeftIso, whiskerRightIso]
    simp

/-- A cell between paths of exchanges that comes from a move is compatible with reduction. -/
theorem IsExchangePath.compatible (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    {p q : Layers (ElbowLayer a b) L L'} {u u' : SwapWord L L'}
    {ι : u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)}
    {ι' : u'.eval obj ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (hp : IsExchangePath obj e c p u ι) (hq : IsExchangePath obj e c q u' ι')
    (m : SwapMove u u') : Compatible φ (ι.symm ≪≫ m.eval obj ≪≫ ι') := by
  refine compatible_of_exists H hφ fun N => ?_
  obtain ⟨N₁, θ₁, h₁, r₁⟩ := hp.reduces (φ := φ) N
  obtain ⟨N₂, θ₂, h₂, r₂⟩ := (hq.move m).reduces (φ := φ) N
  refine ⟨N, _, N₁, N₂, θ₁, θ₂, Related.refl N, h₁, h₂, ?_⟩
  convert (r₁.symm H).trans r₂ using 1
  ext
  simp

/-- The cell of a move between the paths of two words is robust. -/
theorem isRobust_move (H : GaugeCoherent obj c) (hφ : CancelNatural φ) {L L' : List O}
    {u u' : SwapWord L L'} (m : SwapMove u u') :
    IsRobust φ ((u.pathIso (obj := obj) (ElbowLayer.eval obj e c)).symm ≪≫ m.eval obj ≪≫
      u'.pathIso (obj := obj) (ElbowLayer.eval obj e c)) := by
  intro n
  induction n generalizing L L' u u' m with
  | zero =>
    exact IsExchangePath.compatible H hφ (isExchangePath_path u) (isExchangePath_path u') m
  | succ n ih =>
    intro x
    convert ih (SwapMove.lift x m) using 1
    ext
    simp only [Layers.liftIso, SwapWord.pathIso, SwapMove.eval, Iso.trans_hom, Iso.trans_symm,
      Iso.symm_hom, Iso.symm_symm_eq, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.assoc]
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    simp

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
