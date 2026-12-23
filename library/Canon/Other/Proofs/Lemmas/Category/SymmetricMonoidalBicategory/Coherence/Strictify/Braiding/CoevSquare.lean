import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.LetterSquares

/-!
# The braiding at a coevaluation matches a slide

Read in front of a list, a coevaluation beside a letter followed by the braiding with the pair is
the insertion of the pair behind the letter followed by the two exchanges. The naturality of the
braiding at the coevaluation carries it to the insertion in front of the letter, and the matching
2-cell between the paths is the slide of the letter past the inserted pair.

## Main results

* `SymmetricMonoidalComputad.PathReading.exists_matches_braidingNat_coev`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u t

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two composites of squares natural along 2-cells are natural after the lower sides of the
factors and the sides of the composites are changed. -/
theorem IsNatural.comp_changeSides_left {a₀ a₁ a₁' a₂ b₀ b₁ b₁' b₂ : B} {u : a₀ ⟶ b₀} {m : a₁ ⟶ b₁}
    {m' : a₁' ⟶ b₁'} {v : a₂ ⟶ b₂} {f₁ : a₀ ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₁' : a₀ ⟶ a₁'}
    {f₂' : a₁' ⟶ a₂} {g₁ G₁ : b₀ ⟶ b₁} {g₂ G₂ : b₁ ⟶ b₂} {g₁' G₁' : b₀ ⟶ b₁'}
    {g₂' G₂' : b₁' ⟶ b₂} {F F' : a₀ ⟶ a₂} {G G' : b₀ ⟶ b₂} {s : BicatSquare u m f₁ g₁}
    {t : BicatSquare m v f₂ g₂} {s' : BicatSquare u m' f₁' g₁'} {t' : BicatSquare m' v f₂' g₂'}
    {p : f₁ ≫ f₂ ⟶ f₁' ≫ f₂'} {q : g₁ ≫ g₂ ⟶ g₁' ≫ g₂'}
    (h : IsNatural (BicatSquare.comp s t) (BicatSquare.comp s' t') p q) {e₁ : g₁ ≅ G₁}
    {e₂ : g₂ ≅ G₂} {e₁' : g₁' ≅ G₁'} {e₂' : g₂' ≅ G₂'} {C : f₁ ≫ f₂ ≅ F}
    {C' : f₁' ≫ f₂' ≅ F'} {E : G₁ ≫ G₂ ≅ G} {E' : G₁' ≫ G₂' ≅ G'} {p' : F ⟶ F'} {q' : G ⟶ G'}
    (hp : C.hom ≫ p' = p ≫ C'.hom)
    (hq : (whiskerRightIso e₁ g₂ ≪≫ whiskerLeftIso G₁ e₂ ≪≫ E).hom ≫ q' =
      q ≫ (whiskerRightIso e₁' g₂' ≪≫ whiskerLeftIso G₁' e₂' ≪≫ E').hom) :
    IsNatural
      (BicatSquare.changeSides C E (BicatSquare.comp
        (BicatSquare.changeSides (Iso.refl f₁) e₁ s) (BicatSquare.changeSides (Iso.refl f₂) e₂ t)))
      (BicatSquare.changeSides C' E' (BicatSquare.comp
        (BicatSquare.changeSides (Iso.refl f₁') e₁' s')
        (BicatSquare.changeSides (Iso.refl f₂') e₂' t'))) p' q' := by
  rw [BicatSquare.comp_changeSides, BicatSquare.comp_changeSides,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides]
  refine h.changeSides ?_ ?_
  · simpa using hp
  · simpa using hq

/-- An inserted equivalence slides past a factor: the two readings are natural along the slide of
its three layers. -/
theorem isNatural_insertion_slide {n₀ n₁ n₂ n₃ m₁ m₂ m₃ : B} {l : n₁ ⟶ n₀} {l' : n₀ ⟶ n₁}
    (η : 𝟙 n₁ ≅ l ≫ l') {g : n₁ ⟶ n₂} {k : n₂ ⟶ n₃} {G : n₀ ⟶ n₃} (γ : l' ≫ g ≫ k ≅ G)
    {S : n₁ ⟶ m₁} {S' : n₂ ⟶ m₂} {g₁ : m₁ ⟶ m₂} {A : m₂ ⟶ m₃} {P : n₃ ⟶ m₃}
    (C : g ≫ S' ≅ S ≫ g₁) (K : k ≫ P ≅ S' ≫ A) (e : m₁ ≌ n₀) (μ : l' ≫ S ≅ e.inv)
    {E₁ : BicatSquare l k g G}
    (hE : E₁.hom = 𝟙 _ ⊗≫ η.hom ▷ (g ≫ k) ⊗≫ l ◁ γ.hom) :
    IsNatural (BicatSquare.comp E₁ (K.symm : BicatSquare k A S' P))
      (BicatSquare.comp
        ((λ_ (S ≫ e.hom)).symm ≪≫ whiskerRightIso η (S ≫ e.hom) ≪⊗≫
            whiskerLeftIso l (whiskerRightIso μ e.hom) ≪⊗≫ whiskerLeftIso l e.counit ≪⊗≫
            Iso.refl (l ≫ 𝟙 n₀) : BicatSquare l e.hom S (𝟙 n₀))
        (equivalenceSquare e g₁ A))
      C.hom
      ((whiskerRightIso γ.symm P ≪≫
        BicatSquare.comp (u := 𝟙 n₀) (v := S) (f := l') (g := e.inv) (μ ≪≫ (λ_ e.inv).symm)
          (BicatSquare.comp (u := S) (v := S') (w := P) (f := g) (g := g₁) (f' := k) (g' := A)
            C K)).hom) := by
  have hz := e.right_triangle_hom
  simp only [rightZigzag] at hz
  simp only [IsNatural]
  dsimp [equivalenceSquare, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  rw [hE]
  symm
  calc
    _ = 𝟙 _ ⊗≫ g ◁ K.inv ⊗≫ η.hom ▷ (g ≫ k ≫ P) ⊗≫ l ◁ (γ.hom ≫ γ.inv) ▷ P ⊗≫
          l ◁ l' ◁ g ◁ K.hom ⊗≫ l ◁ l' ◁ C.hom ▷ A ⊗≫ l ◁ μ.hom ▷ (g₁ ≫ A) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (g ◁ K.inv) ⊗≫ (η.hom ▷ (g ≫ k ≫ P) ≫
          (l ≫ l') ◁ (g ◁ K.hom ⊗≫ C.hom ▷ A)) ⊗≫ l ◁ μ.hom ▷ (g₁ ≫ A) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (K.inv ≫ K.hom) ⊗≫ C.hom ▷ A ⊗≫ η.hom ▷ (S ≫ g₁ ≫ A) ⊗≫
          l ◁ μ.hom ▷ (g₁ ≫ A) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ C.hom ▷ A ⊗≫ η.hom ▷ (S ≫ g₁ ≫ A) ⊗≫ l ◁ μ.hom ▷ (g₁ ≫ A) ⊗≫
          l ◁ (e.inv ◁ e.unit.hom ⊗≫ e.counit.hom ▷ e.inv) ▷ (g₁ ≫ A) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, hz]; bicategory
    _ = 𝟙 _ ⊗≫ C.hom ▷ A ⊗≫ (η.hom ▷ (S ≫ 𝟙 m₁ ≫ g₁ ≫ A) ≫
          (l ≫ l') ◁ S ◁ e.unit.hom ▷ (g₁ ≫ A)) ⊗≫
          l ◁ μ.hom ▷ ((e.hom ≫ e.inv) ≫ g₁ ≫ A) ⊗≫ l ◁ e.counit.hom ▷ (e.inv ≫ g₁ ≫ A) ⊗≫
          𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ C.hom ▷ A ⊗≫ η.hom ▷ (S ≫ g₁ ≫ A) ⊗≫
              l ◁ (μ.hom ▷ 𝟙 m₁ ≫ e.inv ◁ e.unit.hom) ▷ (g₁ ≫ A) ⊗≫
              l ◁ e.counit.hom ▷ (e.inv ≫ g₁ ≫ A) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end BicatSquare

namespace SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- A 1-morphism passes the exchange with a factor behind the bracketings. -/
theorem isNatural_swapElbowSquare {q p : M} (c : q ⟶ p) (x z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (associatorNatSecond x c z) (swapHeadSquare x p z))
      (BicatSquare.comp (swapHeadSquare x q z) (associatorNatFirst c x z))
      (BicatSquare.tensor (braidingNat (𝟙 x) c) (BicatSquare.id (𝟙 z))).hom
      (swapElbowSquare c x z).inv := by
  have h := BicatSquare.isNatural_equivalenceSquare
    (associatorNat (𝟙 x) c (𝟙 z)) (BicatSquare.tensor (braidingNat (𝟙 x) c) (BicatSquare.id (𝟙 z)))
    (associatorNat c (𝟙 x) (𝟙 z))
  have h₁ := BicatSquare.IsNatural.inv_cells
    (p := Iso.symm (BicatSquare.tensor (braidingNat (𝟙 x) c) (BicatSquare.id (𝟙 z))))
    (q := Iso.symm (swapHeadNat (𝟙 x) c (𝟙 z))) h
  have e : associatorNatFirst c x z = BicatSquare.changeSides (Iso.refl _)
      (tensorIso (Iso.refl c) (tensorId x z)) (associatorNat c (𝟙 x) (𝟙 z)) := by
    ext
    simp
  rw [e, BicatSquare.comp_changeSides_right]
  refine BicatSquare.IsNatural.changeSides_right h₁ ?_ ?_
  · simp
  · simp [swapElbowSquare]

/-- A slide past an inserted pair, read behind the bracketings, is the naturality of the braiding
at the coevaluation. -/
theorem isNatural_coevHeadSlide (c : unit ⟶ tensorObj a b) (x z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.paste (associatorNatSecond x c z)
          (BicatSquare.tensor (BicatSquare.id (𝟙 x))
            (BicatSquare.equivalenceSquare (leftUnitor z) (tensorHom c (𝟙 z))
              (associator a b z).hom)))
        (BicatSquare.paste (swapHeadSquare x (tensorObj a b) z) (pairInsertSquare x a b z).symm))
      (BicatSquare.comp
        (BicatSquare.paste (swapHeadSquare x unit z) (swapUnitSquare x z))
        (BicatSquare.paste (associatorNatFirst c x z)
          (BicatSquare.equivalenceSquare (leftUnitor (tensorObj x z))
            (tensorHom c (𝟙 (tensorObj x z))) (associator a b (tensorObj x z)).hom)))
      (BicatSquare.tensor (braidingNat (𝟙 x) c) (BicatSquare.id (𝟙 z))).hom
      ((coevHeadSlide c x z).hom ≫ (λ_ _).inv) := by
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste]
  refine (isNatural_swapElbowSquare c x z).paste ?_
  have h := BicatSquare.isNatural_insertion_slide
    (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).unit
    (comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z)) (associator a b z).hom)
    (coevPassSquare c x z) (pairInsertSquare x a b z) (leftUnitor (tensorObj x z))
    (leftUnitorInvSwapHead x z)
    (tensor_id_equivalenceSquare x (leftUnitor z) (tensorHom c (𝟙 z)) (associator a b z).hom)
  have e : swapUnitSquare x z =
      ((λ_ _).symm ≪≫
        whiskerRightIso (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).unit
          (swapHead x unit z ≫ (leftUnitor (tensorObj x z)).hom) ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 x) (leftUnitor z).hom)
          (whiskerRightIso (leftUnitorInvSwapHead x z) (leftUnitor (tensorObj x z)).hom) ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 x) (leftUnitor z).hom)
          (leftUnitor (tensorObj x z)).counit ≪⊗≫
        Iso.refl (tensorHom (𝟙 x) (leftUnitor z).hom ≫ 𝟙 (tensorObj x z))) := by
    ext
    dsimp [swapUnitSquare, swapHeadLeftUnitor, whiskerLeftIso, whiskerRightIso,
      bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory
  rw [e]
  convert h using 1
  · rfl
  rw [coevHeadSlide_eq]
  simp only [slideLayers, unitInsertSquare]
  generalize comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z)) (associator a b z).hom = γ
  simp

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.PathReading

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- A coevaluation behind a letter reads as its insertion tensored on the left. -/
theorem isCompatible_id_tensor_coev (x : O) (l : List O) :
    BicatSquare.IsCompatible
      (((id (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of x)).tensor
        (coev obj e c)).square l)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatSecond (obj x) c (nest obj l))
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
            (BicatSquare.equivalenceSquare
              (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
              (tensorHom c (𝟙 (nest obj l))) (associator (obj a) (obj b) (nest obj l)).hom))))
      (readingAfterIso (obj x) unit (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom)
      (chartReadingIso (obj x) (obj a) (obj b) (nest obj l)) := by
  let E := BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
    (tensorHom c (𝟙 (nest obj l))) (associator (obj a) (obj b) (nest obj l)).hom
  have h₁ := ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 (obj x)))).tensor
    (BicatSquare.isCompatible_changeEnds (Iso.refl _)
      (associatorReadingIso (obj a) (obj b) (nest obj l)).symm
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm E)).symm).changeSides (Iso.refl _)
    (Layers.evalLift obj (ElbowLayer.eval obj e c) x (Layers.single (.of (.coev l)))).symm
  rw [BicatSquare.tensor_id_changeSides, tensorIso_refl, BicatSquare.changeSides_changeSides] at h₁
  have hq : tensorIso (Iso.refl (𝟙 (obj x))) (ρ_ (coevHead c (nest obj l))).symm ≪≫
        (Layers.evalLift obj (ElbowLayer.eval obj e c) x (Layers.single (.of (.coev l)))).symm =
      (ρ_ _).symm :=
    tensorIso_rightUnitor_trans_compTensorLeft (obj x) _
  erw [hq, Iso.refl_trans] at h₁
  have h := (isCompatible_id_tensor (coev obj e c) x l).trans
    (h₁.pasteLeft (associatorNatSecond (obj x) c (nest obj l)))
  have e' : BicatSquare.paste (associatorNatSecond (obj x) c (nest obj l))
        (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) E)) =
      BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatSecond (obj x) c (nest obj l))
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) E)) := by
    rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]
  erw [e'] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h <;>
    ext <;> simp [readingAfterIso, chartReadingIso, whiskerLeftIso, tensorIso_refl]

/-- A coevaluation in front of a letter reads as the insertion in front of it. -/
theorem isCompatible_coev_tensor_id (x : O) (l : List O) :
    BicatSquare.IsCompatible
      (((coev obj e c).tensor
        (id (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of x))).square l)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatFirst c (obj x) (nest obj l))
          (BicatSquare.equivalenceSquare
            (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (x :: l)))
            (tensorHom c (𝟙 (nest obj (x :: l))))
            (associator (obj a) (obj b) (nest obj (x :: l))).hom)))
      (readingBesideIso unit (obj x) (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (x :: l))).hom)
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj (obj a) (obj b)) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso (obj a) (obj b) (nest obj (x :: l)))) := by
  let E := BicatSquare.equivalenceSquare
    (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (x :: l)))
    (tensorHom c (𝟙 (nest obj (x :: l)))) (associator (obj a) (obj b) (nest obj (x :: l))).hom
  have h := (isCompatible_tensor_id (coev obj e c) x l).trans
    ((BicatSquare.isCompatible_changeEnds (Iso.refl _)
      (associatorReadingIso (obj a) (obj b) (nest obj (x :: l))).symm
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm E)).symm.pasteLeft
      (associatorNatFirst c (obj x) (nest obj l)))
  have ht := LayerReading.isNatural_tensorPathSquare_nil ((coev obj e c).square (x :: l))
  change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
  rw [← ht.eq_of_id] at h
  have e' : BicatSquare.paste (associatorNatFirst c (obj x) (nest obj l))
        (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm E) =
      BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatFirst c (obj x) (nest obj l)) E) := by
    rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]
  rw [e'] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h <;>
    ext <;> simp [readingBesideIso, whiskerLeftIso]

variable {P : ∀ {L L' : List O} {p q : Layers (ElbowLayer a b) L L'},
    (p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) → Prop}

/-- The naturality of the braiding of a letter at a coevaluation matches the slide of the letter
past the inserted pair. -/
theorem exists_matches_braidingNat_coev
    (hsl : ∀ (x : O) (L : List O),
      P (p := Layers.cons (.cons x (.of (.coev L)))
            (.cons (.swap x a (b :: L)) (.single (.cons a (.swap x b L)))))
        (q := Layers.single (.of (.coev (x :: L))))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ coevHeadSlide c (obj x) (nest obj L) ≪≫
          (ρ_ _).symm))
    (x : O) (l : List O) :
    ∃ m : ((((id (.of x)).tensor (coev obj e c)).comp
          (braidReading (.of x) (.tensor (.of a) (.of b)))).path l).eval obj
            (ElbowLayer.eval obj e c) ≅
        (((braidReading (.of x) .unit).comp ((coev obj e c).tensor (id (.of x)))).path l).eval obj
          (ElbowLayer.eval obj e c),
      P m ∧ BicatSquare.IsNatural
        ((((id (.of x)).tensor (coev obj e c)).comp
          (braidReading (.of x) (.tensor (.of a) (.of b)))).square l)
        (((braidReading (.of x) .unit).comp ((coev obj e c).tensor (id (.of x)))).square l)
        (tensorHom₂ (braidingNat (𝟙 (obj x)) c).hom (𝟙 (𝟙 (nest obj l)))) m.hom := by
  refine ⟨_, hsl x l, ?_⟩
  have hS := ((isCompatible_id_tensor_coev (e := e) (c := c) x l).comp
    (isCompatible_braidReading_pair (G := ElbowLayer a b)
      (layerHom := ElbowLayer.eval obj e c) x a b l)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend obj (ElbowLayer.eval obj e c)
      (Layers.single (.cons x (.of (.coev l))))
      (.cons (.swap x a (b :: l)) (.single (.cons a (.swap x b l))))).symm
  have hT := ((isCompatible_braidReading_unit (G := ElbowLayer a b)
      (layerHom := ElbowLayer.eval obj e c) x l).comp
    (isCompatible_coev_tensor_id (e := e) (c := c) x l)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend obj (ElbowLayer.eval obj e c) (.nil _)
      (Layers.single (.of (.coev (x :: l))))).symm
  refine BicatSquare.IsNatural.congr hS.symm hT.symm ?_
  have k := BicatSquare.IsNatural.comp_changeSides_left
    (isNatural_coevHeadSlide c (obj x) (nest obj l))
    (e₁ := (ρ_ (tensorHom (𝟙 (obj x)) (coevHead c (nest obj l)))).symm)
    (e₂ := whiskerLeftIso _ (ρ_ _).symm)
    (e₁' := Iso.refl _) (e₂' := (ρ_ (coevHead c (nest obj (x :: l)))).symm)
    (C := compTensorRight _ _ (nest obj l)) (C' := compTensorRight _ _ (nest obj l))
    (E := (Layers.evalAppend obj (ElbowLayer.eval obj e c)
      (Layers.single (.cons x (.of (.coev l))))
      (.cons (.swap x a (b :: l)) (.single (.cons a (.swap x b l))))).symm)
    (E' := (Layers.evalAppend obj (ElbowLayer.eval obj e c) (.nil (x :: l))
      (Layers.single (.of (.coev (x :: l))))).symm)
    (p' := tensorHom₂ (braidingNat (𝟙 (obj x)) c).hom (𝟙 (𝟙 (nest obj l))))
    (q' := (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
      coevHeadSlide c (obj x) (nest obj l) ≪≫ (ρ_ _).symm).hom) ?_ ?_
  · rw [BicatSquare.changeSides_refl] at k
    exact k
  · change (_ ≫ tensorHom₂ _ _) = (_ ≫ _ ≫ _) ≫ _
    simp [compTensorRight, tensorHom₂, ← PrelaxFunctor.map₂_comp, unitors_equal]
  · dsimp [Layers.evalAppend, Layers.eval, Layers.single, Layer.eval, ElbowLayer.eval, nest,
      whiskerLeftIso, whiskerRightIso]
    generalize coevHeadSlide c (obj x) (nest obj l) = σ
    bicategory

end SymmetricMonoidalComputad.PathReading

end Canon
