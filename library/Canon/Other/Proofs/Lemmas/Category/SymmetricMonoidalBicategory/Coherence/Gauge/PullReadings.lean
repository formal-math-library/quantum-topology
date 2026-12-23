import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PullBlock
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PullPasting

/-!
# A factor pulled through a pair, read in structure cells

The passage of a factor from behind a pair to its front, read past the bracketings as the chain of
structure cells which the equation (SM4) contains.

## Main results

* `pullPairBlock_reading`: the passage as the chain of structure cells.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The hexagonator `S`, tensored with an identity, on the factors of its sides. -/
theorem tensor_swapHeadShift_inv (a b c d : M) :
    tensorHom₂ (swapHeadShift a b c).inv (𝟙 (𝟙 d)) ≫
        (compTensorRight (tensorHom (𝟙 a) (braiding b c)) (swapHead a c b) d).inv ≫
        tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d) ◁
          (comp₃TensorRight (associator a c b).inv (tensorHom (braiding a c) (𝟙 b))
            (associator c a b).hom d).inv =
      tensorHom₂ (hexagonatorShift a b c).hom (𝟙 (𝟙 d)) ≫
        (compTensorRight ((tensorHom (𝟙 a) (braiding b c)) ≫ (associator a c b).inv ≫
          (tensorHom (braiding a c) (𝟙 b))) (associator c a b).hom d).inv ≫
        (comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
          (tensorHom (braiding a c) (𝟙 b)) d).inv ▷ tensorHom (associator c a b).hom (𝟙 d) ≫
        (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom := by
  let F := SymmetricMonoidalHomomorphism.rightTensoring (M := M) d
  have e : (swapHeadShift a b c).inv = (hexagonatorShift a b c).hom ≫
      ((α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom) := by
    simp [swapHeadShift]
  change F.map₂ (swapHeadShift a b c).inv ≫ _ = F.map₂ (hexagonatorShift a b c).hom ≫ _
  rw [e, F.map₂_comp]
  refine (Category.assoc _ _ _).trans (congrArg (F.map₂ (hexagonatorShift a b c).hom ≫ ·) ?_)
  simp only [comp₃TensorRight, SymmetricMonoidalHomomorphism.compTensorRight_eq, Iso.symm_inv]
  exact BicatSquare.map₂_regroup F _ _ _ _

/-- Moving a factor in front of a pair, behind the bracketing, as a pasting of structure cells. -/
theorem chartTriple_pullPairBlock_inv (a b c d : M) :
    let l₂ := tensorHom (associator a b c).inv (𝟙 d)
    let l₃ := tensorHom (braiding (tensorObj a b) c) (𝟙 d)
    let l₄ := (associator c (tensorObj a b) d).hom
    let A := tensorHom (𝟙 c) (associator a b d).hom
    let u₁ := (associator a c (tensorObj b d)).inv
    let u₂ := tensorHom (braiding a c) (𝟙 (tensorObj b d))
    let u₃ := (associator c a (tensorObj b d)).hom
    let r₁ := tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d)
    let r₂ := tensorHom (associator a c b).inv (𝟙 d)
    let r₃ := tensorHom (tensorHom (braiding a c) (𝟙 b)) (𝟙 d)
    let v := chartTriple c a b d
    let K := compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d
    chartTriple a b c d ◁ (pullPairBlock a b c d).inv =
      𝟙 _ ⊗≫ (associator a (tensorObj b c) d).hom ◁
              (pentagonatorMixed a b c d).inv ▷
                ((associator (tensorObj a b) c d).inv ≫ l₃ ≫ l₄ ≫ A) ⊗≫
              (associator a (tensorObj b c) d).hom ◁ (associator a (tensorObj b c) d).inv ◁
                l₂ ◁ (associator (tensorObj a b) c d).unit.inv ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
              (associator a (tensorObj b c) d).unit.inv ▷ (l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫
              (K.hom ≫ tensorHom₂ (swapHeadShift a b c).inv (𝟙 (𝟙 d)) ≫
                (compTensorRight (tensorHom (𝟙 a) (braiding b c)) (swapHead a c b) d).inv ≫
                tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d) ◁
                  (comp₃TensorRight (associator a c b).inv (tensorHom (braiding a c) (𝟙 b))
                    (associator c a b).hom d).inv) ▷ v ⊗≫
              r₁ ◁ r₂ ◁ r₃ ◁ (pentagonator c a b d).hom ⊗≫
              r₁ ◁ r₂ ◁ (associatorNatFirst (braiding a c) b d).hom ▷ u₃ ⊗≫
              r₁ ◁ r₂ ◁ (associator (tensorObj a c) b d).hom ◁
                (associator a c (tensorObj b d)).unit.hom ▷ (u₂ ≫ u₃) ⊗≫
              r₁ ◁ r₂ ◁ (pentagonator a c b d).inv ▷ (u₁ ≫ u₂ ≫ u₃) ⊗≫
              r₁ ◁ ((WeakInverse.ofEquivalence (associator a c b)).tensorRight d).counit.hom ▷
                (chartTriple a c b d ≫ u₁ ≫ u₂ ≫ u₃) ⊗≫
              (associatorNatSecond a (braiding b c) d).hom ▷
                (tensorHom (𝟙 a) (associator c b d).hom ≫ u₁ ≫ u₂ ≫ u₃) ⊗≫
              (associator a (tensorObj b c) d).hom ◁
                (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d)).hom ▷
                  (u₁ ≫ u₂ ≫ u₃) ⊗≫ 𝟙 _ := by
  intro l₂ l₃ l₄ A u₁ u₂ u₃ r₁ r₂ r₃ v K
  let P := tensorIso (swapHeadShift a b c) (Iso.refl (𝟙 d))
  have hq : chartTriple a b c d ◁ (pullPairBlock a b c d).inv =
      (chartTriplePullBlock a b c d).inv ≫ P.inv ▷ v ≫ (chartTriplePullTwo a b c d).hom := by
    have h := isNatural_pullPairBlock a b c d
    simp only [BicatSquare.IsNatural] at h
    change P.hom ▷ v ≫ _ = _ ≫ chartTriple a b c d ◁ (pullPairBlock a b c d).hom at h
    rw [← cancel_epi (chartTriplePullBlock a b c d).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi (P.hom ▷ v), hom_inv_whiskerRight_assoc, ← Category.assoc, h, Category.assoc,
      whiskerLeft_hom_inv, Category.comp_id]
  rw [hq]
  rw [show P.inv = tensorHom₂ (swapHeadShift a b c).inv (𝟙 (𝟙 d)) from rfl]
  simp only [chartTriplePullTwo, chartTriplePullBlock, chartTripleTail, chartTripleHead,
    exchangeSquare, K]
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a))
    ((λ_ _).symm ≪≫ whiskerRightIso (associator b c d).unit _ ≪≫ α_ _ _ _ :
      BicatSquare (associator b c d).hom (associator c b d).hom
        (tensorHom (braiding b c) (𝟙 d)) (swapHead b c d)) = J
  generalize comp₃TensorRight (associator a c b).inv (tensorHom (braiding a c) (𝟙 b))
    (associator c a b).hom d = K₃,
    compTensorRight (tensorHom (𝟙 a) (braiding b c)) (swapHead a c b) d = K₂,
    compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d = K₁,
    tensorHom₂ (swapHeadShift a b c).inv (𝟙 (𝟙 d)) = η,
    pentagonatorMixed a b c d = X
  dsimp [v, l₂, l₃, l₄, A, u₁, u₂, u₃, r₁, r₂, r₃, BicatSquare.invert,
    whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

/-- The same with the hexagonator `S` on the factors. -/
theorem chartTriple_pullPairBlock_shift (a b c d : M) :
    let l₂ := tensorHom (associator a b c).inv (𝟙 d)
    let l₃ := tensorHom (braiding (tensorObj a b) c) (𝟙 d)
    let l₄ := (associator c (tensorObj a b) d).hom
    let A := tensorHom (𝟙 c) (associator a b d).hom
    let u₁ := (associator a c (tensorObj b d)).inv
    let u₂ := tensorHom (braiding a c) (𝟙 (tensorObj b d))
    let u₃ := (associator c a (tensorObj b d)).hom
    let r₁ := tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d)
    let r₂ := tensorHom (associator a c b).inv (𝟙 d)
    let r₃ := tensorHom (tensorHom (braiding a c) (𝟙 b)) (𝟙 d)
    let v := chartTriple c a b d
    let K := compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d
    chartTriple a b c d ◁ (pullPairBlock a b c d).inv =
      𝟙 _ ⊗≫ (associator a (tensorObj b c) d).hom ◁
              (pentagonatorMixed a b c d).inv ▷
                ((associator (tensorObj a b) c d).inv ≫ l₃ ≫ l₄ ≫ A) ⊗≫
              (associator a (tensorObj b c) d).hom ◁ (associator a (tensorObj b c) d).inv ◁
                l₂ ◁ (associator (tensorObj a b) c d).unit.inv ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
              (associator a (tensorObj b c) d).unit.inv ▷ (l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫
              (K.hom ≫ tensorHom₂ (hexagonatorShift a b c).hom (𝟙 (𝟙 d)) ≫
        ((compTensorRight ((tensorHom (𝟙 a) (braiding b c)) ≫ (associator a c b).inv ≫
          (tensorHom (braiding a c) (𝟙 b))) (associator c a b).hom d).inv ≫
        (comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
          (tensorHom (braiding a c) (𝟙 b)) d).inv ▷ tensorHom (associator c a b).hom (𝟙 d)) ⊗≫
            𝟙 (r₁ ≫ r₂ ≫ r₃ ≫ tensorHom (associator c a b).hom (𝟙 d))) ▷ v ⊗≫
              r₁ ◁ r₂ ◁ r₃ ◁ (pentagonator c a b d).hom ⊗≫
              r₁ ◁ r₂ ◁ (associatorNatFirst (braiding a c) b d).hom ▷ u₃ ⊗≫
              r₁ ◁ r₂ ◁ (associator (tensorObj a c) b d).hom ◁
                (associator a c (tensorObj b d)).unit.hom ▷ (u₂ ≫ u₃) ⊗≫
              r₁ ◁ r₂ ◁ (pentagonator a c b d).inv ▷ (u₁ ≫ u₂ ≫ u₃) ⊗≫
              r₁ ◁ ((WeakInverse.ofEquivalence (associator a c b)).tensorRight d).counit.hom ▷
                (chartTriple a c b d ≫ u₁ ≫ u₂ ≫ u₃) ⊗≫
              (associatorNatSecond a (braiding b c) d).hom ▷
                (tensorHom (𝟙 a) (associator c b d).hom ≫ u₁ ≫ u₂ ≫ u₃) ⊗≫
              (associator a (tensorObj b c) d).hom ◁
                (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d)).hom ▷
                  (u₁ ≫ u₂ ≫ u₃) ⊗≫ 𝟙 _ := by
  intro l₂ l₃ l₄ A u₁ u₂ u₃ r₁ r₂ r₃ v K
  have hΦ := tensor_swapHeadShift_inv a b c d
  refine (chartTriple_pullPairBlock_inv a b c d).trans ?_
  have e : (K.hom ≫ tensorHom₂ (swapHeadShift a b c).inv (𝟙 (𝟙 d)) ≫
      (compTensorRight (tensorHom (𝟙 a) (braiding b c)) (swapHead a c b) d).inv ≫
      tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d) ◁
        (comp₃TensorRight (associator a c b).inv (tensorHom (braiding a c) (𝟙 b))
          (associator c a b).hom d).inv) =
      (K.hom ≫ tensorHom₂ (hexagonatorShift a b c).hom (𝟙 (𝟙 d)) ≫
        ((compTensorRight ((tensorHom (𝟙 a) (braiding b c)) ≫ (associator a c b).inv ≫
          (tensorHom (braiding a c) (𝟙 b))) (associator c a b).hom d).inv ≫
        (comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
          (tensorHom (braiding a c) (𝟙 b)) d).inv ▷ tensorHom (associator c a b).hom (𝟙 d)) ⊗≫
            𝟙 (r₁ ≫ r₂ ≫ r₃ ≫ tensorHom (associator c a b).hom (𝟙 d))) := by
    rw [hΦ]
    generalize compTensorRight ((tensorHom (𝟙 a) (braiding b c)) ≫ (associator a c b).inv ≫
        (tensorHom (braiding a c) (𝟙 b))) (associator c a b).hom d = K₂,
      comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
        (tensorHom (braiding a c) (𝟙 b)) d = K₃,
      tensorHom₂ (hexagonatorShift a b c).hom (𝟙 (𝟙 d)) = η
    clear_value K
    dsimp [r₁, r₂, r₃]
    bicategory
  rw [e]

/-- Moving a factor in front of a pair, as the cells in the middle of the equation (SM4). -/
theorem pullPairBlock_reading (a b c d : M) :
    let l₁ := (associator a (tensorObj b c) d).inv
    let l₂ := tensorHom (associator a b c).inv (𝟙 d)
    let l₃ := tensorHom (braiding (tensorObj a b) c) (𝟙 d)
    let l₄ := (associator c (tensorObj a b) d).hom
    let A := tensorHom (𝟙 c) (associator a b d).hom
    let m₁ := tensorHom (𝟙 a) (associator b c d).hom
    let p₁ := tensorHom (𝟙 a) (tensorHom (braiding b c) (𝟙 d))
    let p₂ := tensorHom (𝟙 a) (associator c b d).hom
    let u₁ := (associator a c (tensorObj b d)).inv
    let u₂ := tensorHom (braiding a c) (𝟙 (tensorObj b d))
    let u₃ := (associator c a (tensorObj b d)).hom
    let r₁ := tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d)
    let r₂ := tensorHom (associator a c b).inv (𝟙 d)
    let r₃ := tensorHom (tensorHom (braiding a c) (𝟙 b)) (𝟙 d)
    let r₄ := tensorHom (associator c a b).hom (𝟙 d)
    𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫
        l₁ ◁ ((compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d).hom ≫
          (tensorHom₂ (hexagonatorShift a b c).hom (𝟙 (𝟙 d))) ≫
          (compTensorRight ((tensorHom (𝟙 a) (braiding b c)) ≫ (associator a c b).inv ≫
            (tensorHom (braiding a c) (𝟙 b))) (associator c a b).hom d).inv ≫
          (comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
            (tensorHom (braiding a c) (𝟙 b)) d).inv ▷ r₄) ▷ (l₄ ≫ A) ⊗≫
        l₁ ◁ r₁ ◁ r₂ ◁ r₃ ◁ (pentagonator c a b d).hom ⊗≫
        (associatorInvNatSecond a (braiding b c) d).inv ▷
          (r₂ ≫ r₃ ≫ (associator (tensorObj c a) b d).hom ≫ u₃) ⊗≫
        p₁ ◁ (associator a (tensorObj c b) d).inv ◁ r₂ ◁
          (associatorNatFirst (braiding a c) b d).hom ▷ u₃ ⊗≫
        p₁ ◁ (pentagonatorMixed a c b d).hom ▷ (u₂ ≫ u₃) ⊗≫
        𝟙 (p₁ ≫ p₂ ≫ u₁ ≫ u₂ ≫ u₃) =
      𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫
        l₁ ◁ l₂ ◁ (associator (tensorObj a b) c d).unit.hom ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
        (pentagonatorMixed a b c d).hom ▷
          ((associator (tensorObj a b) c d).inv ≫ l₃ ≫ l₄ ≫ A) ⊗≫
        m₁ ◁ (pullPairBlock a b c d).inv ⊗≫
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d)).inv ▷
          (u₁ ≫ u₂ ≫ u₃) ⊗≫
        𝟙 (p₁ ≫ p₂ ≫ u₁ ≫ u₂ ≫ u₃) := by
  intro l₁ l₂ l₃ l₄ A m₁ p₁ p₂ u₁ u₂ u₃ r₁ r₂ r₃ r₄
  let v := chartTriple c a b d
  let Q := pullPairBlock a b c d
  let K := compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d
  have h := BicatSquare.pull_reading (associator a (tensorObj b c) d).unit
    (associator a (tensorObj b c) d).counit (t := m₁) (associator (tensorObj a b) c d).unit
    (pentagonatorMixed a b c d) (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) (l₃ := l₃)
    (l₄ := l₄) (A := A)
    (K.hom ≫ tensorHom₂ (hexagonatorShift a b c).hom (𝟙 (𝟙 d)) ≫
      ((compTensorRight ((tensorHom (𝟙 a) (braiding b c)) ≫ (associator a c b).inv ≫
        (tensorHom (braiding a c) (𝟙 b))) (associator c a b).hom d).inv ≫
      (comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
        (tensorHom (braiding a c) (𝟙 b)) d).inv ▷ r₄) ⊗≫ 𝟙 (r₁ ≫ r₂ ≫ r₃ ≫ r₄))
    (pentagonator c a b d) (associatorNatFirst (braiding a c) b d)
    (associator a c (tensorObj b d)).unit
    ((WeakInverse.ofEquivalence (associator a c b)).tensorRight d).counit
    (associator a (tensorObj c b) d).unit (associator a (tensorObj c b) d).counit
    (pentagonator a c b d) (associatorNatSecond a (braiding b c) d)
    (S := tensorHom (𝟙 a) (swapHead b c d))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare b c d)) Q
    (chartTriple_pullPairBlock_shift a b c d)
    ?_ ?_
  · refine Eq.trans ?_ (h.trans ?_)
    · dsimp only [K, l₁, l₂, l₃, l₄, A, m₁, p₁, p₂, u₁, u₂, u₃, r₁, r₂, r₃, r₄]
      generalize (compTensorRight (associator a b c).inv (braiding (tensorObj a b) c) d).hom = k₁
      generalize (compTensorRight (tensorHom (𝟙 a) (braiding b c) ≫ (associator a c b).inv ≫
        tensorHom (braiding a c) (𝟙 b)) (associator c a b).hom d).inv = k₂
      generalize (comp₃TensorRight (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv
        (tensorHom (braiding a c) (𝟙 b)) d).inv = k₃
      simp only [associatorInvNatSecond, associatorInvNat, pentagonatorMixed,
        associatorNatSecond]
      generalize associatorNatFirst (braiding a c) b d = nf
      generalize associatorNat (𝟙 a) (braiding b c) (𝟙 d) = ns
      generalize ((WeakInverse.ofEquivalence (associator a c b)).tensorRight d).counit = εR
      dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso,
        BicatSquare.mate, WeakInverse.ofEquivalence]
      bicategory
    · rfl
  · have z := (associator a (tensorObj b c) d).right_triangle_hom
    simp only [rightZigzag, bicategoricalComp] at z
    simp [BicategoricalCoherence.iso] at z
    let e := associator a (tensorObj b c) d
    have z' : whiskerLeftIso e.inv e.unit ≪≫ (α_ e.inv e.hom e.inv).symm ≪≫
        whiskerRightIso e.counit e.inv = ρ_ e.inv ≪≫ (λ_ e.inv).symm := Iso.ext z
    simpa [e] using congrArg Iso.inv z'
  · have z := (associator a (tensorObj c b) d).left_triangle_hom
    simp only [leftZigzag, bicategoricalComp] at z
    simpa [BicategoricalCoherence.iso] using z

end Canon.SymmetricMonoidalBicategoryData

