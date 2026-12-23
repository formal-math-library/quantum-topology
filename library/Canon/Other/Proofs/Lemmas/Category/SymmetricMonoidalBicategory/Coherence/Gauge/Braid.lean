import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Absorb
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.MoveSquares
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitInserted
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitPrism

/-!
# The braid relation respects the gauges

Three inserted pairs absorb the two exchanges of neighbours. The interchange of inserted pairs and
the passage of a pair past the absorption of the two others show that the two sides of the doubled
braid relation have gauges corresponding under a move.

## Main results

* `passExchanges`: two passages of an inserted pair commute with the exchange.
* `coevHeadTwiceBlockSwap_eq_absorb`: the absorption of an exchange by that of a moved pair.
* `exists_respectsGauge_braid`: a move between the doubled sides of the braid relation respects the
  gauges.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare
  SymmetricMonoidalHomomorphism

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The cell of a composite with its last side changed. -/
theorem comp_changeSides_hom {B : Type u} [Bicategory.{w, v} B] {X₀ X₁ X₂ Y₀ Y₁ Y₂ : B}
    {u : X₀ ⟶ Y₀} {v : X₁ ⟶ Y₁} {w : X₂ ⟶ Y₂} {f : X₀ ⟶ X₁} {f' : X₁ ⟶ X₂} {g : Y₀ ⟶ Y₁}
    {g' : Y₁ ⟶ Y₂} {k : Y₀ ⟶ Y₂} (s : BicatSquare u v f g) (t : BicatSquare v w f' g')
    (q : g ≫ g' ≅ k) :
    (BicatSquare.changeSides (Iso.refl _) q (BicatSquare.comp s t)).hom =
      (α_ _ _ _).hom ≫ f ◁ t.hom ≫ (α_ _ _ _).inv ≫ s.hom ▷ g' ≫ (α_ _ _ _).hom ≫ u ◁ q.hom := by
  simp

/-- The braid relation for absorptions, between the composite absorptions. -/
theorem braid_absorb_gauge {B : Type u} [Bicategory.{w, v} B] {X X₀ X₁ X₂ X₃ : B} {P : X ⟶ X₀}
    {e₀ : X₀ ⟶ X₁} {e₁ : X₁ ⟶ X₂} {e₂ : X₂ ⟶ X₃} {B₀ : X₂ ⟶ X₂} {B₁ K : X₃ ⟶ X₃}
    {N : B₀ ≫ e₂ ≅ e₂ ≫ K} {τ₀ : e₀ ≫ e₁ ≫ B₀ ≅ e₀ ≫ e₁}
    {τ₁ : e₁ ≫ e₂ ≫ B₁ ≅ e₁ ≫ e₂} {θ : (B₁ ≫ K) ≫ B₁ ≅ K ≫ B₁ ≫ K}
    (h : 𝟙 (P ≫ e₀ ≫ e₁ ≫ e₂ ≫ B₁ ≫ K ≫ B₁) ⊗≫
        P ◁ e₀ ◁ e₁ ◁ e₂ ◁ ((α_ _ _ _).inv ≫ θ.hom) ⊗≫
        P ◁ e₀ ◁ e₁ ◁ N.inv ▷ (B₁ ≫ K) ⊗≫ P ◁ τ₀.hom ▷ (e₂ ≫ B₁ ≫ K) ⊗≫
        P ◁ e₀ ◁ τ₁.hom ▷ K ⊗≫ P ◁ e₀ ◁ e₁ ◁ N.inv ⊗≫ P ◁ τ₀.hom ▷ e₂ ⊗≫
        𝟙 (P ≫ e₀ ≫ e₁ ≫ e₂) =
      𝟙 _ ⊗≫ P ◁ e₀ ◁ τ₁.hom ▷ (K ≫ B₁) ⊗≫ P ◁ e₀ ◁ e₁ ◁ N.inv ▷ B₁ ⊗≫
        P ◁ τ₀.hom ▷ (e₂ ≫ B₁) ⊗≫ P ◁ e₀ ◁ τ₁.hom ⊗≫ 𝟙 _) :
    let g₀ := α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P τ₀ ≪≫ (α_ _ _ _).symm
    let g₁ := α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (P ≫ e₀) τ₁ ≪≫ (α_ _ _ _).symm
    let gl := α_ _ _ _ ≪≫ whiskerLeftIso ((P ≫ e₀) ≫ e₁) N.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso g₀ e₂
    (((P ≫ e₀) ≫ e₁) ≫ e₂) ◁ ((α_ B₁ K B₁).symm ≪≫ θ).hom ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso gl (B₁ ≫ K) ≪≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso g₁ K ≪≫ gl)).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso g₁ (K ≫ B₁) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso gl B₁ ≪≫ g₁)).hom := by
  intro g₀ g₁ gl
  simp only [g₀, g₁, gl, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (P ≫ e₀ ≫ e₁ ≫ e₂ ≫ B₁ ≫ K ≫ B₁) ⊗≫
          P ◁ e₀ ◁ e₁ ◁ e₂ ◁ ((α_ _ _ _).inv ≫ θ.hom) ⊗≫
          P ◁ e₀ ◁ e₁ ◁ N.inv ▷ (B₁ ≫ K) ⊗≫ P ◁ τ₀.hom ▷ (e₂ ≫ B₁ ≫ K) ⊗≫
          P ◁ e₀ ◁ τ₁.hom ▷ K ⊗≫ P ◁ e₀ ◁ e₁ ◁ N.inv ⊗≫ P ◁ τ₀.hom ▷ e₂ ⊗≫
          𝟙 (P ≫ e₀ ≫ e₁ ≫ e₂)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

/-- An absorption of an exchange rearranged as that of a moved pair: abstract form. -/
theorem absorb_rearrange {B : Type u} [Bicategory.{w, v} B] {n₀ n₁ n₂ n₃ n₄ n₅ n₆ : B}
    {C₀ : n₀ ⟶ n₁} {C₁ : n₁ ⟶ n₂} {H : n₁ ⟶ n₂} {A₁ : n₂ ⟶ n₃} {B₃ : n₃ ⟶ n₆}
    {A₂' : n₆ ⟶ n₅} {A₂ : n₃ ⟶ n₄} {A₃ : n₄ ⟶ n₅} {A₄ : n₅ ⟶ n₂} {R G : n₁ ⟶ n₆}
    {AV : n₂ ⟶ n₆} (K : C₀ ≫ C₁ ≅ C₀ ≫ H) (σ : B₃ ≫ A₂' ≅ A₂ ≫ A₃) (g₂ : A₁ ≫ B₃ ≅ AV)
    (g₁ : H ≫ AV ≅ R) (E : R ≅ G) (d : G ≫ A₂' ≫ A₄ ≅ C₁) :
    (α_ C₀ C₁ (A₁ ≫ A₂ ≫ A₃ ≫ A₄)).symm ≪≫
        whiskerRightIso K _ ≪⊗≫
        whiskerLeftIso (C₀ ≫ H ≫ A₁) (whiskerRightIso σ.symm A₄) ≪⊗≫
        whiskerLeftIso C₀ (whiskerRightIso (whiskerLeftIso H g₂ ≪≫ g₁ ≪≫ E) (A₂' ≫ A₄)) ≪⊗≫
        whiskerLeftIso C₀ d =
      whiskerLeftIso C₀ (whiskerLeftIso C₁
        (whiskerRightIso g₂.symm (A₂' ≫ A₄) ≪⊗≫ whiskerLeftIso A₁ (whiskerRightIso σ A₄)
          ≪⊗≫ Iso.refl (A₁ ≫ A₂ ≫ A₃ ≫ A₄)).symm) ≪≫
        (α_ C₀ C₁ (AV ≫ A₂' ≫ A₄)).symm ≪≫ whiskerRightIso K _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso C₀ ((α_ _ _ _).symm ≪≫ whiskerRightIso (g₁ ≪≫ E) _ ≪≫ d) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((C₀ ≫ C₁) ◁ (𝟙 (A₁ ≫ A₂ ≫ A₃ ≫ A₄) ⊗≫ A₁ ◁ σ.inv ▷ A₄ ⊗≫
            g₂.hom ▷ (A₂' ≫ A₄) ⊗≫ 𝟙 (AV ≫ A₂' ≫ A₄)) ≫ K.hom ▷ (AV ≫ A₂' ≫ A₄)) ⊗≫
          C₀ ◁ (g₁.hom ≫ E.hom) ▷ (A₂' ≫ A₄) ⊗≫ C₀ ◁ d.hom := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- One passage after another. -/
theorem comp_passes {B : Type u} [Bicategory.{w, v} B] {X Y Y' Z : B} {u : X ⟶ Y} {m : X ⟶ Y'}
    {e : X ⟶ Z} {t : X ⟶ X} {g : Y ⟶ Y'} {g' : Y' ⟶ Z} (i : t ≅ 𝟙 X) (T : BicatSquare u m t g)
    (η : u ≫ g ≅ m) (A : BicatSquare m e (𝟙 X) g') (ζ : m ≫ g' ≅ e)
    (hT : T.hom = i.hom ▷ m ≫ (λ_ m).hom ≫ η.inv) (hA : A.hom = (λ_ e).hom ≫ ζ.inv) :
    (BicatSquare.comp T A).hom = (whiskerRightIso i (𝟙 X) ≪≫ λ_ _).hom ▷ e ≫ (λ_ e).hom ≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso η g' ≪≫ ζ).inv := by
  simp only [BicatSquare.comp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, hT, hA, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv]
  calc
    _ = 𝟙 _ ⊗≫ (t ◁ ζ.inv ≫ i.hom ▷ (m ≫ g')) ⊗≫ η.inv ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

section

variable {a b : M} (c : unit ⟶ tensorObj a b)

/-- The unit side of a pair passing an inserted pair. -/
abbrev pairPassUnit (a b z : M) :
    tensorHom (𝟙 a) (𝟙 (tensorObj b z)) ≫ 𝟙 (tensorObj a (tensorObj b z)) ≅
      𝟙 (tensorObj a (tensorObj b z)) :=
  whiskerRightIso (tensorId a (tensorObj b z)) _ ≪≫ λ_ _

/-- The cell of a pair passing an inserted pair. -/
theorem pairPassSquare_hom (z : M) :
    (pairPassSquare c z).hom = (pairPassUnit a b z).hom ▷ coevHead c (tensorObj a (tensorObj b z))
      ≫ (λ_ _).hom ≫ (coevPairPass c z).inv := by
  exact comp_passes (tensorId a (tensorObj b z)) _ _ (coevHeadPass c a (tensorObj b z))
    (coevHeadSlide c a (tensorObj b z)) (tensor_coevHeadPass_hom c a b z) (by simp)

/-- The interchange with a further pair is natural along the absorption. -/
theorem coevTwiceAbsorb_natural (z : M) :
    BicatSquare.IsNatural
      (coevHeadNat c (coevHead c z ≫ coevHead c (tensorObj a (tensorObj b z)) ≫
        swapPairTwice a b z))
      (coevHeadNat c (coevHead c z ≫ coevHead c (tensorObj a (tensorObj b z))))
      (coevTwiceAbsorb c z).hom
      (tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ (𝟙 (𝟙 b)) (coevTwiceAbsorb c z).hom)) :=
  coevHeadNat_natural c (coevTwiceAbsorb c z).hom

/-- Two passages of an inserted pair commute with the exchange of the two factors. -/
theorem passExchanges : PassExchanges c := fun x y z =>
  isCompatible_coevHeadSlide_pass c x y z (coevHeadPass_exchange c x y z
    (isNatural_unitInserted x y z (swapUnitSquare_exchange x y z)))

end

variable {O : Type o} (obj : O → M) {a b : O} (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The absorption of an exchange of two pairs is that of a pair moved behind another, rearranged
as the exchange. -/
theorem coevHeadTwiceBlockSwap_eq_absorb (L : List O) :
    coevHeadTwiceBlockSwap obj c L =
      whiskerLeftIso (coevHead c (nest obj L)) (whiskerLeftIso (coevHead c (nest obj (a :: b :: L)))
          (passesBlockSwap (obj a) (obj b) (nest obj L)).symm) ≪≫
        coevTwiceAbsorb c (nest obj L) := by
  simp only [coevTwiceAbsorb, coevPairPass]
  unfold coevHeadTwiceBlockSwap passesBlockSwap
  generalize coevHeadNat c (coevHead c (nest obj L)) = K
  generalize swapHeadNat (𝟙 (obj a)) (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj L)) = σ
  simp only [comp₃TensorLeft]
  refine Eq.trans ?_ ((absorb_rearrange K σ
    (compTensorLeft (obj a) (swapHead (obj b) (obj a) (tensorObj (obj b) (nest obj L)))
      (tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj L))))
    (compTensorLeft (obj a) (tensorHom (𝟙 (obj b)) (coevHead c (nest obj L))) _)
    (tensorIso (Iso.refl _) (coevHeadSlide c (obj b) (nest obj L)))
    (coevHeadSlide c (obj a) (tensorObj (obj b) (nest obj L)))).trans ?_)
  all_goals ext
  all_goals dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  all_goals bicategory

/-- A move between the two sides of a doubled braid relation respects the gauges. -/
theorem exists_respectsGauge_braid (L : List Unit) :
    ∃ n : SwapMove ((SwapWord.comp (.swap () () (() :: L))
          (.comp (.lift () (.swap () () L)) (.swap () () (() :: L)))).double a b)
        ((SwapWord.comp (.lift () (.swap () () L))
          (.comp (.swap () () (() :: L)) (.lift () (.swap () () L)))).double a b),
      RespectsGauge c
        (p := .comp (.swap () () (() :: L))
          (.comp (.lift () (.swap () () L)) (.swap () () (() :: L))))
        (q := .comp (.lift () (.swap () () L))
          (.comp (.swap () () (() :: L)) (.lift () (.swap () () L))))
        (n.eval obj) := by
  let Lp := pairList a b L
  let z := nest obj Lp
  let σ₀ := passesBlockSwap (obj a) (obj b) z
  let σ₁ := passesBlockSwap (obj a) (obj b) (nest obj (a :: b :: Lp))
  let rg := pairPassRegroup (obj a) (obj b) z
  let κA := compTensorLeftTwice (obj a) (obj b)
    (tensorHom (𝟙 (obj a)) (swapPair (obj b) (obj a) (obj b) z))
    (swapPair (obj a) (obj a) (obj b) (tensorObj (obj b) z))
  let κ₀ := tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) σ₀)
  let r := rg ≪≫ whiskerRightIso σ₁ _ ≪≫ whiskerLeftIso _ κ₀
  have hr : ∃ k : SwapMove
      (.comp
        (.lift a (.comp (swapPairWord b a b (a :: b :: Lp))
          (.lift a (.lift b (swapPairWord b a b Lp)))))
        (.comp (swapPairWord a a b (a :: b :: b :: Lp))
          (.lift a (.lift b (swapPairWord a a b (b :: Lp))))))
      (.comp (blockSwap a b (a :: b :: Lp)) (.lift a (.lift b (blockSwap a b Lp)))),
      k.eval obj = r := by
    obtain ⟨k₁, h₁⟩ := exists_eval_pairPassRegroup obj a b Lp
    obtain ⟨k₂, h₂⟩ := exists_eval_passesBlockSwap obj a b (a :: b :: Lp)
    obtain ⟨k₃, h₃⟩ := exists_eval_passesBlockSwap obj a b Lp
    exact ⟨.trans k₁ (.trans (.whiskerRight k₂ _) (.whiskerLeft _ (.lift a (.lift b k₃)))),
      by simp only [SwapMove.eval, h₁, h₂, h₃]; rfl⟩
  have hκ : ∃ k : SwapMove
      (.comp (.lift a (.lift b (.lift a (swapPairWord b a b Lp))))
        (.lift a (.lift b (swapPairWord a a b (b :: Lp)))))
      (.lift a (.lift b (blockSwap a b Lp))),
      k.eval obj = κA ≪≫ κ₀ := by
    obtain ⟨k₁, h₁⟩ := exists_eval_compTensorLeftTwice obj a b
      (.lift a (swapPairWord b a b Lp)) (swapPairWord a a b (b :: Lp))
    obtain ⟨k₃, h₃⟩ := exists_eval_passesBlockSwap obj a b Lp
    exact ⟨.trans k₁ (.lift a (.lift b k₃)), by simp only [SwapMove.eval, h₁, h₃]; rfl⟩
  obtain ⟨m, hm⟩ := ((isMoveSquare_pairPassWords obj a b Lp).changeEdges hκ
    (exists_eval_passesBlockSwap obj a b (a :: b :: Lp))).changeSides hr hr
  refine ⟨.trans (.symm (.assoc _ _ _)) (.symm m), ?_⟩
  let z₁ := tensorObj (obj a) (tensorObj (obj b) z)
  have h₁ := coevHeadNat_comp c (coevHead c z₁) (swapPairTwice (obj a) (obj b) z)
  have h₂ := coevHeadNat_comp c (coevHead c z)
    (coevHead c z₁ ≫ swapPairTwice (obj a) (obj b) z)
  have h₃ := coevHeadNat_comp c (coevHead c z) (coevHead c z₁)
  rw [tensorComp_tensorIso] at h₁ h₂ h₃
  have key := braid_absorb_of_passage (pairsHom obj c L) (coevHeadNat c (coevHead c z))
    (coevPairPass c z) (coevHeadNat c (coevHead c z₁)) (coevPairPass c z₁) σ₀ σ₁ κA κ₀
    (coevHeadNat c (swapPairTwice (obj a) (obj b) z))
    (coevHeadNat c (blockSwapHom (obj a) (obj b) z))
    (coevTwiceAbsorb c z) (coevTwiceAbsorb c z₁) _
    (pairPassUnit (obj a) (obj b) z) (pairPassUnit (obj a) (obj b) z₁) rg
    (pairPassSquare c z) (pairPassSquare c z₁) (pairPassAbove c z)
    (pairPassWords (obj a) (obj b) z) rfl rfl (coevHeadNat_natural c σ₀.hom)
    (pairPassSquare_hom c z) (pairPassSquare_hom c _) (pairPassAbove_eq c z)
    (compTensorLeftTwice (obj a) (obj b) _ _) (compTensorLeftTwice (obj a) (obj b) _ _)
    (compTensorLeftTwice (obj a) (obj b) _ _)
    (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (coevTwiceAbsorb c z)))
    (coevHeadNat c _) (coevHeadNat c _) (coevHeadNat c _)
    (by rw [h₁]; exact comp_changeSides_hom _ _ _) (by rw [h₂]; exact comp_changeSides_hom _ _ _)
    (by rw [h₃]; exact comp_changeSides_hom _ _ _)
    (coevTwiceAbsorb_natural c z) (coevTwiceAbsorb_pair_eq c z)
    (isCompatible_coevTwiceAbsorb_pair c (passExchanges c) z)
  simp only [RespectsGauge, pairsGauge, SwapMove.eval, hm, coevHeadTwiceBlockSwap_eq_absorb,
    Iso.symm_symm_eq]
  exact braid_absorb_gauge key

end Canon.SymmetricMonoidalBicategoryData
