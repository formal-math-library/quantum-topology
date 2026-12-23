import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.BlockLayers

/-!
# Two inserted pairs absorb their exchange by two passages

The absorption of an exchange of two inserted pairs is the interchange of the second insertion
with the first, followed by the passages of the two letters of the second pair past the first.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The exchange of two pairs. -/
abbrev blockSwapHom (a b z : M) :
    tensorObj a (tensorObj b (tensorObj a (tensorObj b z))) ⟶
      tensorObj a (tensorObj b (tensorObj a (tensorObj b z))) :=
  tensorHom (𝟙 a) (swapHead b a (tensorObj b z)) ≫ swapHead a a (tensorObj b (tensorObj b z)) ≫
    tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead b b z)) ≫
    tensorHom (𝟙 a) (swapHead a b (tensorObj b z))

/-- The passages of the letters of a pair past another, rearranged as the exchange of the pairs. -/
def passesBlockSwap (a b z : M) :
    tensorHom (𝟙 a) (swapPair b a b z) ≫ swapPair a a b (tensorObj b z) ≅ blockSwapHom a b z :=
  whiskerRightIso (compTensorLeft a (swapHead b a (tensorObj b z))
      (tensorHom (𝟙 a) (swapHead b b z))).symm _ ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 a) (swapHead b a (tensorObj b z)))
      (whiskerRightIso (swapHeadNat (𝟙 a) (𝟙 a) (swapHead b b z))
        (tensorHom (𝟙 a) (swapHead a b (tensorObj b z)))) ≪⊗≫ Iso.refl _

variable {a b : M}

/-- The passage of a factor past an inserted pair as a square. -/
abbrev slideSquare (c : unit ⟶ tensorObj a b) (x z : M) :
    BicatSquare (𝟙 (tensorObj x z)) (swapPair x a b z) (tensorHom (𝟙 x) (coevHead c z))
      (coevHead c (tensorObj x z)) :=
  coevHeadSlide c x z ≪≫ (λ_ _).symm

/-- The passages of the letters of a pair past an inserted pair. -/
abbrev pairPass (c : unit ⟶ tensorObj a b) (z : M) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (slideSquare c b z))
    (slideSquare c a (tensorObj b z))

/-- An identity tensored on the left, as an identity. -/
abbrev idTensorComp (a : M) (x : M) :
    tensorHom (𝟙 a) (𝟙 x) ≫ 𝟙 (tensorObj a x) ≅ 𝟙 (tensorObj a x) :=
  whiskerRightIso (tensorId a x) _ ≪≫ λ_ _

/-- A square on an identity, tensored with an identity, through the comparison of composites. -/
theorem tensor_id_leftUnitor (y : M) {p q r : M} {T : p ⟶ q} {v : q ⟶ r} {h : p ⟶ r}
    (s : BicatSquare (𝟙 p) v T h) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 y)) s).hom ≫
        (tensorId y p).hom ▷ tensorHom (𝟙 y) h ≫ (λ_ _).hom =
      (compTensorLeft y T v).hom ≫ tensorHom₂ (𝟙 (𝟙 y)) (s.hom ≫ (λ_ h).hom) := by
  have k : tensorHom₂ (λ_ (𝟙 y)).hom (λ_ h).hom =
      (tensorComp (𝟙 y) (𝟙 p) (𝟙 y) h).inv ≫
        (tensorId y p).hom ▷ tensorHom (𝟙 y) h ≫ (λ_ _).hom :=
    tensor.map₂_left_unitor (𝟙 y ×ₘ h : (y, p) ⟶ (y, r))
  change ((tensorComp _ _ _ _).hom ≫
      tensorHom₂ ((ρ_ (𝟙 y)).hom ≫ (λ_ (𝟙 y)).inv) s.hom ≫ (tensorComp _ _ _ _).inv) ≫ _ =
    ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 y)).hom (𝟙 _)) ≫ _
  simp only [Category.assoc]
  rw [← k, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp [unitors_equal]

/-- A composite of three squares beside an identity is a composite of three. -/
theorem tensor_id_comp_comp {x p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : M} {u₀ : p₀ ⟶ q₀} {u₁ : p₁ ⟶ q₁}
    {u₂ : p₂ ⟶ q₂} {u₃ : p₃ ⟶ q₃} {f₁ : p₀ ⟶ p₁} {f₂ : p₁ ⟶ p₂} {f₃ : p₂ ⟶ p₃} {g₁ : q₀ ⟶ q₁}
    {g₂ : q₁ ⟶ q₂} {g₃ : q₂ ⟶ q₃} (s : BicatSquare u₀ u₁ f₁ g₁) (t : BicatSquare u₁ u₂ f₂ g₂)
    (r : BicatSquare u₂ u₃ f₃ g₃) :
    BicatSquare.tensor (BicatSquare.id (𝟙 x)) (BicatSquare.comp s (BicatSquare.comp t r)) =
      BicatSquare.changeSides (comp₃TensorLeft x f₁ f₂ f₃) (comp₃TensorLeft x g₁ g₂ g₃)
        (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 x)) s)
          (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 x)) t)
            (BicatSquare.tensor (BicatSquare.id (𝟙 x)) r))) := by
  have h₂ : BicatSquare.id (𝟙 x) = BicatSquare.changeSides (λ_ (𝟙 x)) (λ_ (𝟙 x))
      (BicatSquare.comp (BicatSquare.id (𝟙 x)) (BicatSquare.id (𝟙 x))) := by
    rw [BicatSquare.id_comp]
    exact ((BicatSquare.isNatural_id (λ_ (𝟙 x)).hom).changeSides_eq).symm
  conv_lhs =>
    rw [h₂, ← BicatSquare.changeSides_refl (BicatSquare.comp s (BicatSquare.comp t r)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
      BicatSquare.changeSides_changeSides]
    rw [h₂, ← BicatSquare.changeSides_refl (BicatSquare.comp t r),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
      BicatSquare.changeSides_changeSides, BicatSquare.comp_changeSides_right,
      BicatSquare.changeSides_changeSides]
  congr 1
  all_goals
    ext
    simp

/-- An inserted unit passes both letters of a pair. -/
abbrev unitPass (a b z : M) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (unitInsertSquare b z))
    (unitInsertSquare a (tensorObj b z))

/-- The exchanges of both letters of a pair with a product split. -/
abbrev pairSplit (a b z : M) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairInsertSquare b a b z))
    (pairInsertSquare a a b (tensorObj b z))

/-- The exchange of two products of a pair split into the exchanges of letters. -/
abbrev pairExchange (a b z : M) :
    BicatSquare (swapHead (tensorObj a b) (tensorObj a b) z) (blockSwapHom a b z)
      (tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
        (associator a b (tensorObj a (tensorObj b z))).hom)
      (tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
        (associator a b (tensorObj a (tensorObj b z))).hom) :=
  whiskerLeftIso _ (passesBlockSwap a b z).symm ≪≫
    BicatSquare.changeSides (associatorNatThird a b _).symm (Iso.refl _)
      (BicatSquare.comp (blockPull (tensorObj a b) a b z) (pairSplit a b z))

/-- The comparison of an insertion tensored twice on the left with its layers. -/
abbrev coevHeadTensorTwice (c : unit ⟶ tensorObj a b) (z : M) :
    tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).inv) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom c (𝟙 z))) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom) ≅
      tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c z)) :=
  comp₃TensorLeft a _ _ _ ≪≫ tensorIso (Iso.refl _) (comp₃TensorLeft b _ _ _)

/-- The passages of a pair in three layers. -/
theorem pairPass_eq (c : unit ⟶ tensorObj a b) (z : M) :
    pairPass c z = BicatSquare.changeSides (coevHeadTensorTwice c z) (Iso.refl _)
      (BicatSquare.comp (unitPass a b z)
        (BicatSquare.comp (coevPullSquare c a b z) (pairSplit a b z))) := by
  have h : ∀ x y : M, slideSquare c x y =
      BicatSquare.changeSides (comp₃TensorLeft x (leftUnitor y).inv (tensorHom c (𝟙 y))
        (associator a b y).hom) (Iso.refl _) (slideLayers c x y) := by
    intro x y
    ext
    simp [coevHeadSlide_eq]
  simp only [pairPass, h, coevPullSquare, slideLayers]
  rw [← BicatSquare.changeSides_refl (BicatSquare.id (𝟙 a)), BicatSquare.tensor_changeSides,
    tensor_id_comp_comp, BicatSquare.changeSides_changeSides, BicatSquare.changeSides_refl,
    tensorIso_refl, Iso.trans_refl, BicatSquare.paste_changeSides, BicatSquare.comp_paste,
    BicatSquare.comp_paste]

/-- The passages of the letters of a pair, after their rearrangement, behind an insertion. -/
abbrev twoPairsPass (c : unit ⟶ tensorObj a b) (z : M) :
    BicatSquare (𝟙 z) (blockSwapHom a b z)
      (coevHead c z ≫ coevHead c (tensorObj a (tensorObj b z)))
      (coevHead c z ≫ coevHead c (tensorObj a (tensorObj b z))) :=
  BicatSquare.changeSides (coevHeadNat c (coevHead c z)).symm (Iso.refl _)
    (BicatSquare.comp (BicatSquare.id (coevHead c z))
      (whiskerLeftIso _ (passesBlockSwap a b z).symm ≪≫
        BicatSquare.changeEdge (pairPass c z) (idTensorComp a (tensorObj b z))))

/-- An absorption of an exchange rearranged: abstract form. -/
theorem absorb_eq_pass {B : Type u} [Bicategory.{w, v} B] {n₀ n₁ n₂ n₃ n₄ n₅ n₆ : B}
    {C₀ : n₀ ⟶ n₁} {C₁ : n₁ ⟶ n₂} {H : n₁ ⟶ n₂} {A₁ : n₂ ⟶ n₃} {B₃ : n₃ ⟶ n₆}
    {A₂' : n₆ ⟶ n₅} {A₂ : n₃ ⟶ n₄} {A₃ : n₄ ⟶ n₅} {A₄ : n₅ ⟶ n₂} {R G : n₁ ⟶ n₆}
    {AV : n₂ ⟶ n₆} {U : n₁ ⟶ n₁}
    (K : C₀ ≫ C₁ ≅ C₀ ≫ H) (σ : B₃ ≫ A₂' ≅ A₂ ≫ A₃) (g₂ : A₁ ≫ B₃ ≅ AV) (g₁ : H ≫ AV ≅ R)
    (E : R ≅ G) (d : G ≫ A₂' ≫ A₄ ≅ C₁) (iU : U ≅ 𝟙 n₁) (s : H ≫ AV ≅ U ≫ G)
    (hs : s.hom ≫ iU.hom ▷ G ≫ (λ_ G).hom = g₁.hom ≫ E.hom) :
    (α_ C₀ C₁ (A₁ ≫ A₂ ≫ A₃ ≫ A₄)).symm ≪≫
        whiskerRightIso K _ ≪⊗≫
        whiskerLeftIso (C₀ ≫ H ≫ A₁) (whiskerRightIso σ.symm A₄) ≪⊗≫
        whiskerLeftIso C₀ (whiskerRightIso (whiskerLeftIso H g₂ ≪≫ g₁ ≪≫ E) (A₂' ≫ A₄)) ≪⊗≫
        whiskerLeftIso C₀ d =
      (α_ C₀ C₁ _).symm ≪≫
        BicatSquare.changeSides K.symm (Iso.refl _)
          (BicatSquare.comp (BicatSquare.id C₀)
            (whiskerLeftIso H
              (whiskerRightIso g₂.symm (A₂' ≫ A₄) ≪⊗≫ whiskerLeftIso A₁ (whiskerRightIso σ A₄)
                ≪⊗≫ Iso.refl (A₁ ≫ A₂ ≫ A₃ ≫ A₄)).symm ≪≫
              BicatSquare.changeEdge (u₁ := 𝟙 n₁)
                (BicatSquare.paste (u := U) (v := AV) (f := H) (g := G) s (d ≪≫ (λ_ C₁).symm))
                (whiskerRightIso iU _ ≪≫ λ_ _) :
              BicatSquare (𝟙 n₁) (A₁ ≫ A₂ ≫ A₃ ≫ A₄) H C₁)) ≪≫
        λ_ _ := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  calc
    _ = 𝟙 _ ⊗≫ K.hom ▷ (A₁ ≫ A₂ ≫ A₃ ≫ A₄) ⊗≫ C₀ ◁ H ◁ A₁ ◁ σ.inv ▷ A₄ ⊗≫
          C₀ ◁ H ◁ g₂.hom ▷ (A₂' ≫ A₄) ⊗≫ C₀ ◁ (g₁.hom ≫ E.hom) ▷ (A₂' ≫ A₄) ⊗≫ C₀ ◁ d.hom := by
      bicategory
    _ = 𝟙 _ ⊗≫ K.hom ▷ (A₁ ≫ A₂ ≫ A₃ ≫ A₄) ⊗≫ C₀ ◁ H ◁ A₁ ◁ σ.inv ▷ A₄ ⊗≫
          C₀ ◁ H ◁ g₂.hom ▷ (A₂' ≫ A₄) ⊗≫ C₀ ◁ s.hom ▷ (A₂' ≫ A₄) ⊗≫
          C₀ ◁ (iU.hom ▷ (G ≫ A₂' ≫ A₄) ≫ 𝟙 n₁ ◁ d.hom) ⊗≫ 𝟙 _ := by
      rw [← hs]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {O : Type o} {obj : O → M} {a b : O}

/-- The absorption of an exchange of two inserted pairs in squares. -/
theorem coevHeadTwiceBlockSwap_eq (c : unit ⟶ tensorObj (obj a) (obj b)) (L : List O) :
    coevHeadTwiceBlockSwap obj c (a := a) (b := b) L =
      (α_ _ _ _).symm ≪≫ twoPairsPass c (nest obj L) ≪≫ λ_ _ := by
  have hs := tensor_id_leftUnitor (obj a) (slideSquare c (obj b) (nest obj L))
  rw [show (slideSquare c (obj b) (nest obj L)).hom ≫ (λ_ _).hom =
    (coevHeadSlide c (obj b) (nest obj L)).hom by simp [slideSquare]] at hs
  simp only [twoPairsPass, pairPass]
  unfold coevHeadTwiceBlockSwap passesBlockSwap
  generalize coevHeadNat c (coevHead c (nest obj L)) = K
  generalize swapHeadNat (𝟙 (obj a)) (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj L)) = σ
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) _ = s at hs ⊢
  simp only [slideSquare, idTensorComp, comp₃TensorLeft]
  refine Eq.trans ?_ ((absorb_eq_pass K σ
    (compTensorLeft (obj a) (swapHead (obj b) (obj a) (tensorObj (obj b) (nest obj L)))
      (tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj L))))
    (compTensorLeft (obj a) (tensorHom (𝟙 (obj b)) (coevHead c (nest obj L))) _)
    (tensorIso (Iso.refl _) (coevHeadSlide c (obj b) (nest obj L)))
    (coevHeadSlide c (obj a) (tensorObj (obj b) (nest obj L)))
    (tensorId (obj a) (tensorObj (obj b) (nest obj L))) s ?_).trans ?_)
  on_goal 2 =>
    convert hs using 1
    all_goals simp
  all_goals ext
  all_goals dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  all_goals bicategory

end Canon.SymmetricMonoidalBicategoryData
