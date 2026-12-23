import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Circles
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Closed
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.ShuffleMap

/-!
# Compatible cells between powers of a circle are shuffles

When the path of a closed sentence is the circle, those of its powers reduce from no circles and no
pairs to that many circles. So a 2-cell between two powers that matches a cell compatible with
reduction is a shuffle, and the powers are equal.

## Main definitions

* `SymmetricMonoidalComputad.powSentence`: the powers of a closed sentence.

## Main results

* `SymmetricMonoidalComputad.LayerReading.exists_isShuffle_of_compatible`.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad

universe w v u t

/-- The powers of a closed sentence, the last factor last. -/
@[reducible]
def SymmetricMonoidalComputad.powSentence {O : Type t} {H : Word O → Word O → Type t}
    (C : Sentence H .unit .unit) : ℕ → Sentence H .unit .unit
  | 0 => .id .unit
  | n + 1 => .comp (powSentence C n) C

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type t} {obj : O → M}

/-- The value of a power of a sentence is the power of its value. -/
theorem SymmetricMonoidalComputad.eval_powSentence {H : Word O → Word O → Type t}
    (hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)) (C : Sentence H .unit .unit) :
    ∀ n, (powSentence C n).eval obj hom = endoPow (C.eval obj hom) n
  | 0 => rfl
  | n + 1 => congrArg (· ≫ C.eval obj hom) (eval_powSentence hom C n)

namespace SymmetricMonoidalBicategoryData.PairNormal

variable {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A reduction of a path reduces an equal path. -/
theorem Reduces.of_eq {L L' : List O} {N : PairNormal a b L} {N' : PairNormal a b L'}
    {p q : Layers (ElbowLayer a b) L L'} (h : q = p)
    {θ : N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c}
    (hp : Reduces φ N p N' θ) :
    Reduces φ N q N' (whiskerLeftIso _
      (eqToIso (congrArg (Layers.eval obj (ElbowLayer.eval obj e c)) h)) ≪≫ θ) := by
  subst h
  convert hp using 1
  ext
  simp

end SymmetricMonoidalBicategoryData.PairNormal

/-- One more factor behind a reduced power. -/
theorem reduces_step {B : Type u} [Bicategory.{w, v} B] {x : B}
    {N₀ N N' E K p q q' pq S T : x ⟶ x} (i : pq ≅ p ≫ q) (θ : N₀ ≫ p ≅ N) (j : q ≅ q')
    (η : N ≫ q' ≅ N') (F₀ : N₀ ≅ 𝟙 x) (F : N ≅ E) (F' : N' ≅ E ≫ K) (cc : q' ≅ K) (κ : S ≅ p)
    (κC : T ≅ q) (γ : S ≅ E)
    (e₁ : θ.hom ≫ F.hom = F₀.hom ▷ p ≫ (λ_ p).hom ≫ κ.inv ≫ γ.hom)
    (e₂ : η.hom ≫ F'.hom = F.hom ▷ q' ≫ E ◁ cc.hom) :
    (whiskerLeftIso N₀ i ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso θ q ≪≫ whiskerLeftIso N j ≪≫
        η).hom ≫ F'.hom =
      F₀.hom ▷ pq ≫ (λ_ pq).hom ≫
        (whiskerRightIso κ T ≪≫ whiskerLeftIso p κC ≪≫ i.symm).inv ≫
        (whiskerRightIso γ T ≪≫ whiskerLeftIso E (κC ≪≫ j ≪≫ cc)).hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  rw [e₂]
  calc _ = 𝟙 _ ⊗≫ N₀ ◁ i.hom ⊗≫ θ.hom ▷ q ⊗≫ (N ◁ j.hom ≫ F.hom ▷ q') ⊗≫ E ◁ cc.hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ N₀ ◁ i.hom ⊗≫ (θ.hom ≫ F.hom) ▷ q ⊗≫ E ◁ (j.hom ≫ cc.hom) := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (N₀ ◁ i.hom ≫ F₀.hom ▷ (p ≫ q)) ⊗≫ (κ.inv ≫ γ.hom) ▷ q ⊗≫
          E ◁ (j.hom ≫ cc.hom) := by rw [e₁]; bicategory
    _ = 𝟙 _ ⊗≫ F₀.hom ▷ pq ⊗≫ i.hom ⊗≫ ((κ.inv ≫ γ.hom) ▷ q ≫ E ◁ (κC.inv ≫ κC.hom)) ⊗≫
          E ◁ (j.hom ≫ cc.hom) := by
        rw [whisker_exchange, κC.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ F₀.hom ▷ pq ⊗≫ i.hom ⊗≫ ((κ.inv ≫ γ.hom) ▷ q ≫ E ◁ κC.inv) ⊗≫
          E ◁ (κC.hom ≫ j.hom ≫ cc.hom) := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

namespace SymmetricMonoidalComputad.LayerReading

variable {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)}
  {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}
  (R : LayerReading obj hom (ElbowLayer a b) (ElbowLayer.eval obj e c))
  {C : Sentence H .unit .unit} (hC : R.layers C [] = circleLayers a b [])

/-- A sentence whose path is the circle is the circle. -/
def circleIso : C.eval obj hom ≅ c ≫ e :=
  R.closedCell C ≪≫ eqToIso (congrArg (Layers.eval obj (ElbowLayer.eval obj e c)) hC) ≪≫
    circleCell obj e c

/-- The powers of such a sentence are powers of the circle. -/
def powIso : ∀ n, (powSentence C n).eval obj hom ≅ endoPow (c ≫ e) n
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (powIso n) _ ≪≫ whiskerLeftIso _ (R.circleIso hC)

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- The path of a power reduces to that many circles. -/
theorem exists_reduces_powSentence : ∀ n : ℕ,
    ∃ (w : SwapWord ([] : List O) []) (k : SwapMove w (.id []))
      (θ : (⟨0, [], .id []⟩ : PairNormal a b []).eval obj e c ≫
          (R.layers (powSentence C n) []).eval obj (ElbowLayer.eval obj e c) ≅
        (⟨n, [], w⟩ : PairNormal a b []).eval obj e c),
      PairNormal.Reduces φ ⟨0, [], .id []⟩ (R.layers (powSentence C n) []) ⟨n, [], w⟩ θ ∧
      θ.hom ≫ (PairNormal.closedIso obj e c n k).hom =
        (PairNormal.closedIso obj e c 0 (.refl (.id []))).hom ▷ _ ≫ (λ_ _).hom ≫
          (R.closedCell (powSentence C n)).inv ≫ (R.powIso hC n).hom
  | 0 => by
    refine ⟨.id [], .refl _, _, .nil _, ?_⟩
    simp only [powSentence, powIso, closedCell_id, PairNormal.closedIso, SwapMove.eval,
      Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom, Iso.refl_inv]
    dsimp only [endoPow, Layers.eval, SwapWord.eval, pairsHom, Word.flatten, nest]
    bicategory
  | n + 1 => by
    obtain ⟨w, k, θ, hθ, e₁⟩ := exists_reduces_powSentence n
    obtain ⟨w', k', η, hη, e₂⟩ := PairNormal.exists_reduces_circle (φ := φ) n k
    refine ⟨w', k', _, PairNormal.Reduces.append hθ (hη.of_eq hC), ?_⟩
    rw [powIso, closedCell_comp]
    exact reduces_step _ θ _ η _ _ _ _ _ _ _ e₁ e₂

/-- A cell between powers of the circle that matches a compatible cell is a shuffle. -/
theorem exists_isShuffle_of_compatible (hC : R.layers C [] = circleLayers a b [])
    (H₀ : GaugeCoherent obj c) {n n' : ℕ}
    {η : (powSentence C n).eval obj hom ≅ (powSentence C n').eval obj hom}
    {m : (R.layers (powSentence C n) []).eval obj (ElbowLayer.eval obj e c) ≅
      (R.layers (powSentence C n') []).eval obj (ElbowLayer.eval obj e c)}
    (hm : PairNormal.Compatible φ m) (h : R.Matches η.hom [] m.hom) :
    ∃ (h₀ : n = n') (σ : endoPow (C.eval obj hom) n ≅ endoPow (C.eval obj hom) n),
      IsShuffle (C.eval obj hom) σ ∧ η.hom = eqToHom (eval_powSentence hom C n) ≫ σ.hom ≫
        eqToHom ((congrArg (endoPow (C.eval obj hom)) h₀).trans
          (eval_powSentence hom C n').symm) := by
  obtain ⟨w, k, θ, hθ, e₁⟩ := R.exists_reduces_powSentence hC (φ := φ) n
  obtain ⟨w', k', θ', hθ', e₂⟩ := R.exists_reduces_powSentence hC (φ := φ) n'
  obtain ⟨rfl, σ, hσ, e₃⟩ := (hm hθ hθ').exists_isShuffle_of_closed H₀ k k'
  let δ : ∀ n, endoPow (c ≫ e) n ≅ endoPow (C.eval obj hom) n := fun n =>
    (R.powIso hC n).symm ≪≫ eqToIso (eval_powSentence hom C n)
  have hδ : ∀ n, δ (n + 1) = whiskerRightIso (δ n) (c ≫ e) ≪≫
      whiskerLeftIso (endoPow (C.eval obj hom) n) (R.circleIso hC).symm := fun n => by
    ext
    simp only [δ, powIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      eqToIso.hom]
    change (endoPow (c ≫ e) n ◁ (R.circleIso hC).inv ≫
      (R.powIso hC n).inv ▷ C.eval obj hom) ≫ _ = _
    rw [show eqToHom (eval_powSentence hom C (n + 1)) =
      eqToHom (eval_powSentence hom C n) ▷ C.eval obj hom from
        (eqToHom_whiskerRight (eval_powSentence hom C n) _).symm]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (comp_whiskerRight _ _ _).symm).trans (whisker_exchange _ _))
  refine ⟨rfl, _, hσ.map δ _ hδ, ?_⟩
  have he : η.hom ≫ (R.powIso hC n).hom = (R.powIso hC n).hom ≫ σ.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, e₂,
      Iso.inv_comp_eq, eqToHom_refl, Category.comp_id] at e₃
    rw [reassoc_of% e₁, whisker_exchange_assoc, cancel_epi] at e₃
    dsimp only [endoPow] at e₃
    rw [leftUnitor_naturality_assoc, Category.assoc, cancel_epi,
      ← cancel_epi (R.closedCell (powSentence C n)).hom] at e₃
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at e₃
    rw [← reassoc_of% h.closedCell] at e₃
    simpa using e₃
  simp [δ, ← reassoc_of% he]

end SymmetricMonoidalComputad.LayerReading

end Canon
