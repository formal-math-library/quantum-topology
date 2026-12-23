import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Compatible
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Positions

/-!
# Paths of circles reduce to circles

At the empty list a normal form without pairs is a power of the circle, up to the move of its word
to the empty one. A circle behind it reduces to the next power by one invertible 2-cell, whatever
the power.

## Main definitions

* `PairNormal.closedIso`: a normal form without pairs as a power of the circle.
* `circleCell`: the path of a circle and the circle.

## Main results

* `PairNormal.exists_reduces_circle`.
* `PairNormal.Related.exists_isShuffle_of_closed`.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} (obj : O → M) {a b : O} (e : tensorObj (obj a) (obj b) ⟶ unit)
  (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The path of a circle at the empty list is the circle. -/
def circleCell : (circleLayers a b ([] : List O)).eval obj (ElbowLayer.eval obj e c) ≅ c ≫ e :=
  whiskerLeftIso (coevHead c (nest obj [])) (ρ_ _) ≪≫ (λ_ _).symm ≪≫
    headCircle e c (𝟙 (unit : M)) ≪≫ ρ_ _

/-- A normal form without pairs at the empty list is the power of the circle. -/
def PairNormal.closedIso (n : ℕ) {w : SwapWord ([] : List O) []} (m : SwapMove w (.id [])) :
    (⟨n, [], w⟩ : PairNormal a b []).eval obj e c ≅ endoPow (c ≫ e) n :=
  whiskerLeftIso _ (whiskerLeftIso _ (m.eval obj) ≪≫ λ_ _) ≪≫ ρ_ _

variable {obj e c}

/-- The unitors absorb a circle left by an inserted and removed pair. -/
theorem headCircle_close (u : (unit : M) ⟶ unit) (i : u ≅ 𝟙 unit) :
    (headCircle e c u).hom ≫ (c ≫ e) ◁ i.hom ≫ (ρ_ _).hom =
      i.hom ▷ _ ≫ (headCircle e c (𝟙 (unit : M))).hom ≫ (ρ_ _).hom := by
  rw [reassoc_of% headCircle_natural e c i.hom]

namespace PairNormal

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A circle behind a power of the circle reduces to the next power. -/
theorem exists_reduces_circle (n : ℕ) {w : SwapWord ([] : List O) []}
    (m : SwapMove w (.id [])) :
    ∃ (w' : SwapWord ([] : List O) []) (m' : SwapMove w' (.id []))
      (θ : (⟨n, [], w⟩ : PairNormal a b []).eval obj e c ≫
          (circleLayers a b ([] : List O)).eval obj (ElbowLayer.eval obj e c) ≅
        (⟨n + 1, [], w'⟩ : PairNormal a b []).eval obj e c),
      Reduces φ ⟨n, [], w⟩ (circleLayers a b []) ⟨n + 1, [], w'⟩ θ ∧
      θ.hom ≫ (closedIso obj e c (n + 1) m').hom =
        (closedIso obj e c n m).hom ▷ _ ≫ endoPow (c ≫ e) n ◁ (circleCell obj e c).hom := by
  refine ⟨.comp (.comp w (.id [])) (.id []), .trans (.rightUnit _) (.trans (.rightUnit _) m), _,
    .cons (.mk (.coev _ (.id []) (.id _))) (.cons (.mk (.ev _ (.id _) (.id [])
      (.close (K := ⟨n, [], .comp w (.id [])⟩) (.mk (.refl n) (.id [()])
        (.trans (.leftUnit _) (.trans (.symm (.rightUnit _)) (.symm (.rightUnit _))))))))
      (.nil _)), ?_⟩
  simp only [Layer.shiftedIso, ElbowLayer.shiftedIso, evalAppendWord, evalClosePair, closedIso,
    circleCell, gaugeIso, pairsGauge, SwapMove.eval, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom,
    id_whiskerRight]
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, PairNormal.eval, SwapWord.eval,
    SwapWord.double, pairsHom, pairList, appendWord, addPair, addLoop, nest, endoPow]
  generalize hA : evalAddPair obj e c
    ({ loops := n, pairs := [], word := .comp w (.id []) } : PairNormal a b []) = A
  have key := headCircle_close (e := e) (c := c) (𝟙 (unit : M) ≫ (w.eval obj ≫ 𝟙 (unit : M)))
    (whiskerLeftIso _ (ρ_ _ ≪≫ m.eval obj) ≪≫ λ_ _)
  simp only [Iso.trans_hom, whiskerLeftIso_hom] at key
  generalize headCircle e c (𝟙 (unit : M) ≫ (w.eval obj ≫ 𝟙 (unit : M))) = h₁ at key ⊢
  generalize headCircle e c (𝟙 (unit : M)) = h₀ at key ⊢
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ (A.hom ≫ A.inv) ▷ evHead e (unit : M) ⊗≫
          endoPow (c ≫ e) n ◁ (h₁.hom ≫ (c ≫ e) ◁ ((𝟙 (unit : M) ◁
            ((ρ_ (w.eval obj)).hom ≫ (m.eval obj).hom)) ≫ (λ_ _).hom) ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [key, Iso.hom_inv_id]
      bicategory

/-- Regaugings of no pairs are moves of the words. -/
theorem gaugeIso_closed (H : GaugeCoherent obj c) {w w' : SwapWord ([] : List O) []}
    (g : SwapWord ([] : List Unit) []) (m : SwapMove (.comp (g.double a b) w') w)
    (k : SwapMove w (.id [])) (k' : SwapMove w' (.id [])) :
    gaugeIso obj c g m = whiskerLeftIso _ (k.eval obj ≪≫ (k'.eval obj).symm) := by
  obtain ⟨_, ⟨l⟩⟩ := g.exists_move_id rfl
  rw [gaugeIso_eq H m (g' := .id [])
    (show SwapMove (.comp ((SwapWord.id ([] : List Unit)).double a b) w') w from
      .trans (.leftUnit w') (k'.trans k.symm)) l]
  ext
  simp only [gaugeIso, pairsGauge, SwapMove.eval, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
  simp [SwapWord.eval, pairsHom]

/-- Related powers of the circle are the same power and differ by a shuffle. -/
theorem Related.exists_isShuffle_of_closed (H : GaugeCoherent obj c) {n n' : ℕ}
    {w w' : SwapWord ([] : List O) []} (k : SwapMove w (.id [])) (k' : SwapMove w' (.id []))
    {θ : (⟨n, [], w⟩ : PairNormal a b []).eval obj e c ≅
      (⟨n', [], w'⟩ : PairNormal a b []).eval obj e c}
    (h : Related obj e c ⟨n, [], w⟩ ⟨n', [], w'⟩ θ) :
    ∃ (h₀ : n = n') (σ : endoPow (c ≫ e) n ≅ endoPow (c ≫ e) n),
      IsShuffle (c ≫ e) σ ∧ θ.hom ≫ (closedIso obj e c n' k').hom =
        (closedIso obj e c n k).hom ≫ σ.hom ≫ eqToHom (congrArg (endoPow (c ≫ e)) h₀) := by
  cases h with
  | @mk _ _ _ _ _ σ hσ g m =>
    refine ⟨rfl, σ, hσ, ?_⟩
    rw [gaugeIso_closed H g m k k']
    simp only [closedIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.whiskerLeft_comp, Category.assoc, eqToHom_refl, Category.comp_id]
    rw [← whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc (endoPow (c ≫ e) n)
      (pairsHom obj c [] ◁ (k'.eval obj).inv), ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
      Bicategory.whiskerLeft_id, Bicategory.whiskerLeft_id, Category.id_comp,
      ← whisker_exchange_assoc]
    simp

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
