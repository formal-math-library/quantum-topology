import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.BlockOrderPasting
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.ExchangeReadings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairBlock
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PullReadings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.ShiftReadings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairSquare

/-!
# The two orders of splitting an exchange of two pairs

The braiding of two products splits into four exchanges and braidings in two orders: the first
product first, or the second.

## Main definitions

* `pullExchangesIso`: the two orders have the same exchanges.
* `exchangesBlock`, `blockPullShift`: the second splitting after the first, in either order.

## Main results

* `isNatural_blockOrder`: both orders give the same cell; this is the equation (SM4) between
  exchanges.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The exchanges of the two orders agree, the middle two being independent. -/
def pullExchangesIso (a b c d : M) :
    pullPair c a b d ≫ tensorHom (𝟙 c) (tensorHom (𝟙 a) (braiding b d) ≫ swapHead a d b) ≅
      tensorHom (𝟙 a) (swapHead b c d ≫ tensorHom (𝟙 c) (braiding b d)) ≫ swapPair a c d b :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (compTensorLeft c _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (swapHeadNat (𝟙 a) (𝟙 c) (braiding b d)).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _) _

/-- The second product split after the first. -/
abbrev exchangesBlock (a b c d : M) :
    BicatSquare (tensorHom (𝟙 a) (braiding b (tensorObj c d)) ≫ swapHead a (tensorObj c d) b)
      (tensorHom (𝟙 a) (swapHead b c d ≫ tensorHom (𝟙 c) (braiding b d)) ≫ swapPair a c d b)
      (tensorHom (𝟙 a) (𝟙 (tensorObj b (tensorObj c d)))) (associator c d (tensorObj a b)).hom :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (hexagonSquare b c d))
    (swapPairForward a c d b)

/-- The first product split after the second. -/
abbrev blockPullShift (a b c d : M) :
    BicatSquare (swapHead (tensorObj a b) c d ≫ tensorHom (𝟙 c) (braiding (tensorObj a b) d))
      (tensorHom (𝟙 a) (swapHead b c d ≫ tensorHom (𝟙 c) (braiding b d)) ≫ swapPair a c d b)
      (associator a b (tensorObj c d)).hom (tensorHom (𝟙 c) (𝟙 (tensorObj d (tensorObj a b)))) :=
  BicatSquare.changeEnds (Iso.refl _) (pullExchangesIso a b c d)
    (BicatSquare.paste (blockPull c a b d)
      (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (shiftSquare a b d)))

/-- The two orders agree on the bracketings. -/
abbrev blockOrderSides (a b c d : M) :
    𝟙 (tensorObj (tensorObj a b) (tensorObj c d)) ≫ (associator a b (tensorObj c d)).hom ≅
      (associator a b (tensorObj c d)).hom ≫
        tensorHom (𝟙 a) (𝟙 (tensorObj b (tensorObj c d))) :=
  λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (tensorId a _).symm

/-- The two orders agree on the last bracketings. -/
abbrev blockOrderEnds (a b c d : M) :
    (associator c d (tensorObj a b)).hom ≫ tensorHom (𝟙 c) (𝟙 (tensorObj d (tensorObj a b))) ≅
      𝟙 _ ≫ (associator c d (tensorObj a b)).hom :=
  whiskerLeftIso _ (tensorId c _) ≪≫ ρ_ _ ≪≫ (λ_ _).symm

/-- The hexagonator `R` as a square, behind a factor. -/
theorem tensorLeft_hexagonSquare (a b c d : M) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) (hexagonSquare b c d) =
      whiskerRightIso (tensorId a _) _ ≪≫ λ_ _ ≪≫
        tensorIso (Iso.refl (𝟙 a)) (hexagonExchange b c d) ≪≫
          (compTensorLeft a (braiding b (tensorObj c d)) (associator c d b).hom).symm := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring (M := M) a
  rw [tensor_id_eq_mapBicatSquare, ← leftTensoring_mapId]
  simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq, mapBicatSquare]
  ext
  change (F.mapComp _ _).inv ≫ F.map₂ _ ≫ (F.mapComp _ _).hom = _
  simp only [hexagonSquare, Iso.trans_hom, F.map₂_comp, F.map₂_left_unitor, Category.assoc]
  simp [F]
  erw [Iso.inv_hom_id_assoc]
  rfl

/-- An exchange and a braiding behind a factor, as a chain with the hexagonator `R`. -/
theorem tensorLeft_exchange_chain (a b c d : M) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d)).hom ▷
          tensorHom (𝟙 a) (tensorHom (𝟙 c) (braiding b d)) ⊗≫
        tensorHom (𝟙 a) (associator b c d).hom ◁
          ((compTensorLeft a (swapHead b c d) (tensorHom (𝟙 c) (braiding b d))).hom ≫
            (tensorIso (Iso.refl (𝟙 a)) (hexagonExchange b c d) ≪≫
              (compTensorLeft a (braiding b (tensorObj c d)) (associator c d b).hom).symm).hom) =
      𝟙 _ ⊗≫ ((comp₃TensorLeft a (tensorHom (braiding b c) (𝟙 d)) (associator c b d).hom
            (tensorHom (𝟙 c) (braiding b d))).hom ≫
          tensorHom₂ (𝟙 (𝟙 a)) (hexagonatorForward b c d).inv ≫
          (comp₃TensorLeft a (associator b c d).hom (braiding b (tensorObj c d))
            (associator c d b).hom).inv) ⊗≫ 𝟙 _ := by
  refine Eq.trans ?_
    ((congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) (tensorLeft_hexagonExchange a b c d)).trans ?_)
  · dsimp only [exchangeSquare]
    generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) _ = J,
      compTensorLeft a (swapHead b c d) (tensorHom (𝟙 c) (braiding b d)) = k₁,
      tensorIso (Iso.refl (𝟙 a)) (hexagonExchange b c d) = k₂,
      compTensorLeft a (braiding b (tensorObj c d)) (associator c d b).hom = k₃
    dsimp
    bicategory
  · change _ = 𝟙 _ ⊗≫ (_ ≫ (tensorIso (Iso.refl (𝟙 a))
      (hexagonatorForward b c d).symm).hom ≫ _) ⊗≫ 𝟙 _
    generalize comp₃TensorLeft a (tensorHom (braiding b c) (𝟙 d)) (associator c b d).hom
        (tensorHom (𝟙 c) (braiding b d)) = k₁,
      comp₃TensorLeft a (associator b c d).hom (braiding b (tensorObj c d))
        (associator c d b).hom = k₂,
      tensorIso (Iso.refl (𝟙 a)) (hexagonatorForward b c d).symm = k₃
    dsimp
    bicategory

-- The last equation has the twenty cells of (SM4).
set_option maxHeartbeats 800000 in
/-- Splitting the braiding of two products in either order gives the same cell. -/
theorem isNatural_blockOrder (a b c d : M) :
    IsNatural (BicatSquare.comp (hexagonSquare (tensorObj a b) c d) (blockPullShift a b c d))
      (BicatSquare.comp (shiftSquare a b (tensorObj c d)) (exchangesBlock a b c d))
      (blockOrderSides a b c d).hom (blockOrderEnds a b c d).hom := by
  let l₁ := (associator a (tensorObj b c) d).inv
  let l₂ := tensorHom (associator a b c).inv (𝟙 d)
  let l₃ := tensorHom (braiding (tensorObj a b) c) (𝟙 d)
  let l₄ := (associator c (tensorObj a b) d).hom
  let l₅ := tensorHom (𝟙 c) (braiding (tensorObj a b) d)
  let A := tensorHom (𝟙 c) (associator a b d).hom
  let p₁ := tensorHom (𝟙 a) (tensorHom (braiding b c) (𝟙 d))
  let p₂ := tensorHom (𝟙 a) (associator c b d).hom
  let u := swapHead a c (tensorObj b d)
  let r₁ := tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d)
  let r₂ := tensorHom (associator a c b).inv (𝟙 d)
  let r₃ := tensorHom (tensorHom (braiding a c) (𝟙 b)) (𝟙 d)
  let r₄ := tensorHom (associator c a b).hom (𝟙 d)
  let s₁ := tensorHom (𝟙 c) (tensorHom (𝟙 a) (braiding b d))
  let q := tensorHom (𝟙 c) (associator a d b).inv ≫
    tensorHom (𝟙 c) (tensorHom (braiding a d) (𝟙 b)) ≫ tensorHom (𝟙 c) (associator d a b).hom
  let m₃ := (associator a (tensorObj c d) b).inv
  let m₄ := tensorHom (braiding a (tensorObj c d)) (𝟙 b)
  let T₃ := tensorHom (𝟙 a) (tensorHom (𝟙 c) (braiding b d))
  let u' := swapHead a c (tensorObj d b)
  let J := BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d)
  let cTa := compTensorLeft a (swapHead b c d) (tensorHom (𝟙 c) (braiding b d))
  let HX := tensorIso (Iso.refl (𝟙 a)) (hexagonExchange b c d) ≪≫
    (compTensorLeft a (braiding b (tensorObj c d)) (associator c d b).hom).symm
  let c₃ := comp₃TensorLeft c (associator a d b).inv (tensorHom (braiding a d) (𝟙 b))
    (associator d a b).hom
  let spf := swapPairForward a c d b
  let X₂ : l₅ ⟶ A ≫ s₁ ≫ q :=
    (tensorHom₂ (𝟙 (𝟙 c)) (hexagonatorSplit a b d).hom ≫
      (compTensorLeft c (associator a b d).hom _).inv ≫
      A ◁ ((compTensorLeft c (tensorHom (𝟙 a) (braiding b d) ≫ (associator a d b).inv ≫
          tensorHom (braiding a d) (𝟙 b)) (associator d a b).hom).inv ≫
        (comp₃TensorLeft c (tensorHom (𝟙 a) (braiding b d)) (associator a d b).inv
          (tensorHom (braiding a d) (𝟙 b))).inv ▷ tensorHom (𝟙 c) (associator d a b).hom)) ⊗≫
      𝟙 _
  have hX : X₂ ≫ A ◁ (s₁ ◁ c₃.hom ≫
      (compTensorLeft c (tensorHom (𝟙 a) (braiding b d)) (swapHead a d b)).hom) =
      (ρ_ l₅).inv ≫ l₅ ◁ (tensorId c _).inv ≫
        (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (shiftSquare a b d)).inv := by
    refine Eq.trans ?_ (tensorLeft_shiftSquare_inv c a b d)
    dsimp only [X₂, l₅, A, s₁, q, c₃]
    simp [bicategoricalComp]
  have hm := BicatSquare.pasting_cancel_ends
    (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) (l₅ := l₅)
    (associator (tensorObj a b) c d).unit
    (WeakInverse.tensorLeft a (.ofEquivalence (associator b c d))).counit
    (pentagonatorMixed a b c d) (m₂ := tensorHom (𝟙 a) (braiding b (tensorObj c d)))
    (m₃ := m₃) (m₄ := m₄)
    (associator (tensorObj c d) a b).counit (pentagonator c d a b)
    (hexagonatorReverse a b (tensorObj c d))
    (r := r₁ ≫ r₂ ≫ r₃ ≫ r₄)
    (((compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d).hom ≫
        tensorHom₂ (hexagonatorShift a b c).hom (𝟙 (𝟙 d)) ≫
        (compTensorRight (tensorHom (𝟙 a) (braiding b c) ≫ (associator a c b).inv ≫
          tensorHom (braiding a c) (𝟙 b)) (associator c a b).hom d).inv ≫
        (comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
          (tensorHom (braiding a c) (𝟙 b)) d).inv ▷ r₄) ⊗≫ 𝟙 (r₁ ≫ r₂ ≫ r₃ ≫ r₄))
    X₂
    (p := p₁ ≫ p₂) (u := u)
    (𝟙 (l₁ ≫ (r₁ ≫ r₂ ≫ r₃ ≫ r₄) ≫ l₄ ≫ A) ⊗≫
      l₁ ◁ r₁ ◁ r₂ ◁ r₃ ◁ (pentagonator c a b d).hom ⊗≫
      (associatorInvNatSecond a (braiding b c) d).inv ▷
        (r₂ ≫ r₃ ≫ (associator (tensorObj c a) b d).hom ≫
          (associator c a (tensorObj b d)).hom) ⊗≫
      p₁ ◁ (associator a (tensorObj c b) d).inv ◁ r₂ ◁
        (associatorNatFirst (braiding a c) b d).hom ▷ (associator c a (tensorObj b d)).hom ⊗≫
      p₁ ◁ (pentagonatorMixed a c b d).hom ▷
        (tensorHom (braiding a c) (𝟙 (tensorObj b d)) ≫ (associator c a (tensorObj b d)).hom) ⊗≫
      𝟙 ((p₁ ≫ p₂) ≫ u))
    J (pullPairBlock a b c d) (T₃ := T₃) (u' := u')
    (swapHeadNat (𝟙 a) (𝟙 c) (braiding b d)) (cTa.hom ≫ HX.hom)
    (J.hom ▷ T₃ ⊗≫ tensorHom (𝟙 a) (associator b c d).hom ◁ (cTa.hom ≫ HX.hom))
    c₃.hom (𝟙 _ ⊗≫ spf.hom ⊗≫ 𝟙 _)
    (𝟙 (tensorHom (𝟙 a) (associator c d b).hom ≫ u' ≫ q) ⊗≫
      tensorHom (𝟙 a) (associator c d b).hom ◁ u' ◁ c₃.hom ⊗≫ (𝟙 _ ⊗≫ spf.hom ⊗≫ 𝟙 _) ⊗≫
      m₃ ◁ m₄ ◁ (pentagonator c d a b).inv)
    (hexagonatorForward (tensorObj a b) c d).inv (hexagonExchange (tensorObj a b) c d).hom
    ?_ ?_ rfl rfl ?_
  · have k := BicatSquare.isNatural_of_pasting
      (associator a b (tensorObj c d)).unit (associator a b (tensorObj c d)).counit
      (hexagonExchange (tensorObj a b) c d) (swapHeadShift a b (tensorObj c d))
      (TS := tensorHom (𝟙 a) (swapHead b c d)) (u := u) (A := A) (blockPull c a b d)
      (T₃ := T₃) (s₁ := s₁) (u' := u') (swapHeadNat (𝟙 a) (𝟙 c) (braiding b d)) c₃.hom
      (compTensorLeft c (tensorHom (𝟙 a) (braiding b d)) (swapHead a d b)) cTa HX spf
      (tensorId a _) (tensorId c _) (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (shiftSquare a b d))
      X₂ ?_ hX ?_
    · dsimp only [exchangesBlock, blockOrderSides, blockOrderEnds]
      rw [tensorLeft_hexagonSquare]
      exact k
    · let e := associator a b (tensorObj c d)
      have z := e.left_triangle_hom
      simp only [leftZigzag, bicategoricalComp] at z
      simp [BicategoricalCoherence.iso] at z
      have z' : whiskerRightIso e.unit e.hom ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso e.hom e.counit =
          λ_ e.hom ≪≫ (ρ_ e.hom).symm := Iso.ext z
      simpa [e] using congrArg Iso.inv z'
    · refine Eq.trans ?_ ((congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) hm).trans ?_)
      · dsimp only [l₃, l₄, l₅, m₃, m₄, swapHeadShift, hexagonatorShift, bicategoricalIsoComp,
          Iso.trans_inv, Iso.symm_inv]
        generalize hexagonatorReverse a b (tensorObj c d) = S,
          hexagonExchange (tensorObj a b) c d = hx
        dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
        bicategory
      · dsimp only [l₃, l₄, l₅, A, m₃, m₄, u, u', s₁, q, T₃, pullPairBlock]
        generalize swapHeadNat (𝟙 a) (𝟙 c) (braiding b d) = N, blockPull c a b d = bp
        clear_value X₂ cTa HX c₃ spf
        dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
        bicategory
  · have k := associator_hexagonExchange (tensorObj a b) c d
    rw [← cancel_epi (α_ _ _ _).hom, ← k]
    dsimp only [l₃, l₄, l₅]
    bicategory
  · have k := pullPairBlock_reading a b c d
    refine Eq.trans ?_ ((congrArg (fun η => 𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫ η ⊗≫
      𝟙 ((p₁ ≫ p₂) ≫ u)) k).trans ?_)
    · dsimp only [l₁, l₂, l₃, l₄, A, p₁, p₂, r₁, r₂, r₃, r₄, u]
      generalize (compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d).hom = k₁,
        (compTensorRight (tensorHom (𝟙 a) (braiding b c) ≫ (associator a c b).inv ≫
          tensorHom (braiding a c) (𝟙 b)) (associator c a b).hom d).inv = k₂,
        (comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
          (tensorHom (braiding a c) (𝟙 b)) d).inv = k₃,
        tensorHom₂ (hexagonatorShift a b c).hom (𝟙 (𝟙 d)) = σ,
        associatorInvNatSecond a (braiding b c) d = nS,
        associatorNatFirst (braiding a c) b d = nF,
        pentagonatorMixed a c b d = πm
      bicategory
    · dsimp only [l₁, l₂, l₃, l₄, A, p₁, p₂, u, J]
      generalize pentagonatorMixed a b c d = πm,
        BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d) = J'
      bicategory
  · have h := SymmetricMonoidalBicategory.sm4 a b c d
    simp only [SM4] at h
    let m := tensorHom (associator c d a).hom (𝟙 b) ≫ (associator c (tensorObj d a) b).hom ≫
      tensorHom (𝟙 c) (associator d a b).hom
    have kT := (congrArg (fun η =>
      𝟙 (tensorHom (𝟙 a) (associator c d b).hom ≫ u' ≫ q) ⊗≫ η ⊗≫ 𝟙 (m₃ ≫ m₄ ≫ m))
      (swapPairForward_reading a c d b))
    have eT : (𝟙 (tensorHom (𝟙 a) (associator c d b).hom ≫ u' ≫ q) ⊗≫
        tensorHom (𝟙 a) (associator c d b).hom ◁ u' ◁ c₃.hom ⊗≫
        (𝟙 (tensorHom (𝟙 a) (associator c d b).hom ≫ u' ≫
            tensorHom (𝟙 c) (swapHead a d b)) ⊗≫ spf.hom ⊗≫
          𝟙 (m₃ ≫ m₄ ≫ (associator (tensorObj c d) a b).hom ≫
            (associator c d (tensorObj a b)).hom)) ⊗≫
        m₃ ◁ m₄ ◁ (pentagonator c d a b).inv : _ ⟶ m₃ ≫ m₄ ≫ m) =
      𝟙 (tensorHom (𝟙 a) (associator c d b).hom ≫ u' ≫ q) ⊗≫
        (𝟙 (tensorHom (𝟙 a) (associator c d b).hom ≫ (associator a c (tensorObj d b)).inv ≫
            tensorHom (braiding a c) (𝟙 (tensorObj d b)) ≫
            (associator c a (tensorObj d b)).hom ≫ q) ⊗≫
          tensorHom (𝟙 a) (associator c d b).hom ◁ (associator a c (tensorObj d b)).inv ◁
            tensorHom (braiding a c) (𝟙 (tensorObj d b)) ◁
              (associator c a (tensorObj d b)).hom ◁ c₃.hom ⊗≫
          spf.hom ⊗≫ m₃ ◁ m₄ ◁ (pentagonator c d a b).inv ⊗≫ 𝟙 (m₃ ≫ m₄ ≫ m)) ⊗≫
        𝟙 (m₃ ≫ m₄ ≫ m) := by
      dsimp only [u', q, m₃, m₄, m, c₃, spf]
      generalize swapPairForward a c d b = e,
        (comp₃TensorLeft c (associator a d b).inv (tensorHom (braiding a d) (𝟙 b))
          (associator d a b).hom).hom = e'
      bicategory
    rw [eT]
    erw [← kT]
    rw [tensorLeft_exchange_chain, swapHeadNat_third]
    refine Eq.trans ?_ (h.trans ?_)
    · dsimp only [l₁, l₂, l₃, l₄, l₅, m₃, m₄, m, pentagonatorSplit, Iso.trans_hom,
        Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      generalize pentagonatorMixed a b c d = πm
      dsimp [whiskerLeftIso, whiskerRightIso]
    · dsimp only [l₁, l₂, l₃, l₄, l₅, A, p₁, p₂, u, r₁, r₂, r₃, r₄, s₁, q, m₃, m₄, m, T₃, u', X₂]
      generalize @pentagonatorMixed M _ _ = π, @associatorInvNatSecond M _ _ = nS,
        @associatorInvNatThird M _ _ = n₃
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory

end Canon.SymmetricMonoidalBicategoryData
