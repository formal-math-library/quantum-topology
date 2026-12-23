import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairBlock
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairPrism
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Slide

/-!
# Exchanges with a pair, natural in what follows them

The two splittings of an exchange with a product of two factors are natural in what follows the
exchanged factors, read as composites of squares, and so are they beside a further factor. The
associator square in the third variable at a composite may be read at an isomorphic 1-morphism.

## Main results

* `isNatural_blockPull_last`, `isNatural_pairInsertSquare_last`: naturality in the last factor.
* `isNatural_tensor_id_composites`: naturality of composites beside a further factor.
* `associatorNatThird_replace`: the associator square at a replaced composite.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Naturality cancels a common invertible pair of 2-cells at the end. -/
theorem _root_.Canon.BicatSquare.IsNatural.cancel_right {B : Type u} [Bicategory.{w, v} B]
    {a a' b b' : B}
    {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ f₂ : a ⟶ a'} {g g₁ g₂ : b ⟶ b'} {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {r : BicatSquare u v f₂ g₂} {p : f ⟶ f₁} {q : g ⟶ g₁}
    {p' : f₁ ⟶ f₂} {q' : g₁ ⟶ g₂} [IsIso q'] (h : BicatSquare.IsNatural s r (p ≫ p') (q ≫ q'))
    (h' : BicatSquare.IsNatural t r p' q') : BicatSquare.IsNatural s t p q := by
  simp only [BicatSquare.IsNatural] at h h' ⊢
  rw [← cancel_mono (u ◁ q'), Category.assoc, ← h', ← comp_whiskerRight_assoc, h]
  simp

/-- Naturality beside an identity, on composites. -/
theorem isNatural_tensor_id_composites (x : M) {p p' p'' q q' q'' t' s' : M} {u : p ⟶ q}
    {v : p' ⟶ q'} {v₁ : t' ⟶ s'} {w₀ : p'' ⟶ q''} {f : p ⟶ p'} {g : q ⟶ q'} {f' : p' ⟶ p''}
    {g' : q' ⟶ q''} {f₁ : p ⟶ t'} {g₁ : q ⟶ s'} {f₁' : t' ⟶ p''} {g₁' : s' ⟶ q''}
    {s : BicatSquare u v f g} {t : BicatSquare v w₀ f' g'} {s₁ : BicatSquare u v₁ f₁ g₁}
    {t₁ : BicatSquare v₁ w₀ f₁' g₁'} {η : f ≫ f' ≅ f₁ ≫ f₁'} {θ : g ≫ g' ≅ g₁ ≫ g₁'}
    (h : BicatSquare.IsNatural (BicatSquare.comp s t) (BicatSquare.comp s₁ t₁) η.hom θ.hom) :
    BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 x)) s)
        (BicatSquare.tensor (BicatSquare.id (𝟙 x)) t))
      (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 x)) s₁)
        (BicatSquare.tensor (BicatSquare.id (𝟙 x)) t₁))
      (compTensorLeft x f f' ≪≫ tensorIso (Iso.refl _) η ≪≫ (compTensorLeft x f₁ f₁').symm).hom
      (compTensorLeft x g g' ≪≫ tensorIso (Iso.refl _) θ ≪≫
        (compTensorLeft x g₁ g₁').symm).hom := by
  have k := (BicatSquare.isNatural_id (𝟙 (𝟙 x))).tensor h
  rw [BicatSquare.tensor_id_comp, BicatSquare.tensor_id_comp] at k
  have c₁ := fun {a a' a'' b b' b'' : M} {u : a ⟶ b} {v : a' ⟶ b'} {w : a'' ⟶ b''}
    {f : a ⟶ a'} {g : b ⟶ b'} {f' : a' ⟶ a''} {g' : b' ⟶ b''}
    (s : BicatSquare u v f g) (t : BicatSquare v w f' g') =>
    BicatSquare.isNatural_changeSides
      (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 x)) s)
        (BicatSquare.tensor (BicatSquare.id (𝟙 x)) t))
      (compTensorLeft x f f') (compTensorLeft x g g')
  convert ((c₁ s t).trans k).trans (c₁ s₁ t₁).inv_cells using 1
  all_goals simp

/-- The associator square in the third variable at a composite replaced by another 1-morphism,
with identities in between. -/
theorem associatorNatThird_replace (a b : M) {p q r : M} (h : p ⟶ q) (h' : q ⟶ r) {g : p ⟶ r}
    (e : h ≫ h' ≅ g) :
    𝟙 (tensorHom (𝟙 (tensorObj a b)) h ≫ tensorHom (𝟙 (tensorObj a b)) h' ≫
        (associator a b r).hom) ⊗≫
        (compTensorLeft (tensorObj a b) h h' ≪≫ tensorIso (Iso.refl _) e).hom ▷
          (associator a b r).hom ⊗≫ (associatorNatThird a b g).hom ⊗≫
        (associator a b p).hom ◁ (tensorId a (tensorObj b p)).inv ▷
          tensorHom (𝟙 a) (tensorHom (𝟙 b) g) ⊗≫
        𝟙 ((associator a b p).hom ≫ tensorHom (𝟙 a) (𝟙 (tensorObj b p)) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) g)) =
      𝟙 (tensorHom (𝟙 (tensorObj a b)) h ≫ tensorHom (𝟙 (tensorObj a b)) h' ≫
        (associator a b r).hom) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) h ◁ (associatorNatThird a b h').hom ⊗≫
        (associatorNatThird a b h).hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) h') ⊗≫
        (associator a b p).hom ◁ (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _)
            (compTensorLeft b _ _ ≪≫ tensorIso (Iso.refl _) e ≪≫ (λ_ _).symm) ≪≫
          (compTensorLeft a _ _).symm).hom ⊗≫ 𝟙 _ := by
  have k := (isCompatible_associatorNatThird_paste a b h h').trans
    (isCompatible_associatorNatThird_symm a b e)
  have i := compTensorLeft_id_comp a (tensorHom (𝟙 b) g)
  simp only [BicatSquare.IsCompatible] at k
  have i' : tensorHom₂ (𝟙 (𝟙 a)) (λ_ (tensorHom (𝟙 b) g)).inv ≫
      (compTensorLeft a (𝟙 _) (tensorHom (𝟙 b) g)).inv =
      (λ_ _).inv ≫ (tensorId a (tensorObj b p)).inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) g) := by
    rw [← cancel_mono (compTensorLeft a (𝟙 _) (tensorHom (𝟙 b) g) ≪≫
      tensorIso (Iso.refl (𝟙 a)) (λ_ (tensorHom (𝟙 b) g))).hom]
    rw [Iso.trans_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [i]
    rw [Iso.inv_hom_id]
    erw [← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id]
    simp [HomFunctor.tensorHom₂_id]
  have e₂ : (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl (𝟙 a))
      (compTensorLeft b h h' ≪≫ tensorIso (Iso.refl _) e ≪≫ (λ_ _).symm) ≪≫
        (compTensorLeft a _ _).symm).hom =
      (compTensorLeftTwice a b h h' ≪≫ tensorIso (Iso.refl (𝟙 a))
        (tensorIso (Iso.refl (𝟙 b)) e)).hom ≫ (λ_ _).inv ≫
          (tensorId a (tensorObj b p)).inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) g) := by
    rw [← i']
    simp only [compTensorLeftTwice, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    congr 1
    simp only [← Category.assoc]
    congr 1
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  rw [e₂]
  generalize (compTensorLeft (tensorObj a b) h h' ≪≫
    tensorIso (Iso.refl (𝟙 (tensorObj a b))) e).hom = C₁ at k ⊢
  generalize (compTensorLeftTwice a b h h' ≪≫ tensorIso (Iso.refl (𝟙 a))
    (tensorIso (Iso.refl (𝟙 b)) e)).hom = C₂ at k ⊢
  generalize associatorNatThird a b g = N, associatorNatThird a b h = N₁,
    associatorNatThird a b h' = N₂ at k ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at k
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 (tensorObj a b)) h ◁ N₂.hom ⊗≫
          N₁.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) h') ⊗≫
          (((α_ _ _ _).inv ≫ N₁.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) h') ≫ (α_ _ _ _).hom ≫
            tensorHom (𝟙 (tensorObj a b)) h ◁ N₂.inv ≫ (α_ _ _ _).inv) ≫
              C₁ ▷ (associator a b r).hom) ⊗≫ N.hom ⊗≫
          (associator a b p).hom ◁ (tensorId a (tensorObj b p)).inv ▷
            tensorHom (𝟙 a) (tensorHom (𝟙 b) g) ⊗≫ 𝟙 _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ tensorHom (𝟙 (tensorObj a b)) h ◁ N₂.hom ⊗≫
              (N₁.hom ≫ N₁.inv) ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) h') ⊗≫
              tensorHom (𝟙 (tensorObj a b)) h ◁ N₂.inv ⊗≫ C₁ ▷ (associator a b r).hom ⊗≫
              N.hom ⊗≫ (associator a b p).hom ◁ (tensorId a (tensorObj b p)).inv ▷
                tensorHom (𝟙 a) (tensorHom (𝟙 b) g) ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ tensorHom (𝟙 (tensorObj a b)) h ◁ (N₂.hom ≫ N₂.inv) ⊗≫
              C₁ ▷ (associator a b r).hom ⊗≫
              N.hom ⊗≫ (associator a b p).hom ◁ (tensorId a (tensorObj b p)).inv ▷
                tensorHom (𝟙 a) (tensorHom (𝟙 b) g) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 (tensorObj a b)) h ◁ N₂.hom ⊗≫
          N₁.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) h') ⊗≫
          (associator a b p).hom ◁ C₂ ⊗≫ (N.inv ≫ N.hom) ⊗≫
          (associator a b p).hom ◁ (tensorId a (tensorObj b p)).inv ▷
            tensorHom (𝟙 a) (tensorHom (𝟙 b) g) ⊗≫ 𝟙 _ := by
      simp only [Category.assoc] at k ⊢
      rw [← k]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Changing an identity of a product into two identities inside the square beside an identity. -/
theorem tensor_id_associatorNatThird (x a b : M) {z z' : M} (k : z ⟶ z') :
    (compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (associatorNatThird a b k) ≪≫
        (compTensorLeft x _ _).symm).hom =
      tensorHom₂ (𝟙 (𝟙 x)) (tensorHom₂ (tensorId a b).inv (𝟙 k)) ▷
          tensorHom (𝟙 x) (associator a b z').hom ≫
        (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (associatorNat (𝟙 a) (𝟙 b) k)).hom := by
  have n := HomFunctor.tensorComp_natural (𝟙 (𝟙 x))
    (tensorHom₂ (tensorId a b).inv (𝟙 k)) (𝟙 (𝟙 x)) (𝟙 (associator a b z').hom)
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
    Bicategory.whiskerLeft_id] at n
  simp
  erw [reassoc_of% n, ← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc,
    ← tensor.map₂_comp_assoc]
  congr 2
  simp

/-- A factor moved in front of a pair is natural in what follows it. -/
theorem isNatural_blockPull_last (x a b : M) {z z' : M} (k : z ⟶ z') :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapHeadNat (𝟙 (tensorObj a b)) (𝟙 x) k) (blockPull x a b z'))
      (BicatSquare.comp (blockPull x a b z) (pullPairNat (𝟙 x) k a b))
      (associatorNatThird a b (tensorHom (𝟙 x) k)).hom
      (compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (associatorNatThird a b k) ≪≫
        (compTensorLeft x _ _).symm).hom := by
  have h := (blockPull_natural (𝟙 x) k (a := a) (b := b)).rotate
  have h := BicatSquare.IsNatural.inv_cells
    (p := (associatorNat (𝟙 a) (𝟙 b) (tensorHom (𝟙 x) k)).symm)
    (q := ((BicatSquare.id (𝟙 x)).tensor (associatorNat (𝟙 a) (𝟙 b) k)).symm) h
  have h₀ := (swapHeadNat_natural (tensorId a b).inv (𝟙 (𝟙 x)) (𝟙 k)).comp
    (BicatSquare.isNatural_refl (blockPull x a b z'))
  convert h₀.trans h using 1
  all_goals
    first
      | simp [HomFunctor.tensorHom₂_id]; done
      | rw [tensor_id_associatorNatThird]; simp

/-- The splitting of an exchange with a product is natural in what follows it. -/
theorem isNatural_pairInsertSquare_last (x a b : M) {z z' : M} (k : z ⟶ z') :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapHeadNat (𝟙 x) (𝟙 (tensorObj a b)) k) (pairInsertSquare x a b z'))
      (BicatSquare.comp (pairInsertSquare x a b z) (swapPairNat (𝟙 x) k a b))
      (compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (associatorNatThird a b k) ≪≫
        (compTensorLeft x _ _).symm).hom
      (associatorNatThird a b (tensorHom (𝟙 x) k)).hom := by
  have h := (pairInsertSquare_natural (𝟙 x) k (a := a) (b := b)).rotate
  have h := BicatSquare.IsNatural.inv_cells
    (p := ((BicatSquare.id (𝟙 x)).tensor (associatorNat (𝟙 a) (𝟙 b) k)).symm)
    (q := (associatorNat (𝟙 a) (𝟙 b) (tensorHom (𝟙 x) k)).symm) h
  have h₀ := (swapHeadNat_natural (𝟙 (𝟙 x)) (tensorId a b).inv (𝟙 k)).comp
    (BicatSquare.isNatural_refl (pairInsertSquare x a b z'))
  convert h₀.trans h using 1
  all_goals
    first
      | simp [HomFunctor.tensorHom₂_id]; done
      | rw [tensor_id_associatorNatThird]; simp

end Canon.SymmetricMonoidalBicategoryData
