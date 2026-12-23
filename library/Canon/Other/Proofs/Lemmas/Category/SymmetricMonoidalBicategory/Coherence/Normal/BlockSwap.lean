import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Slide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Regauge
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Shifted
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.IdentityHomomorphism

/-!
# The exchange of two inserted pairs and the slide of a pair

Two inserted pairs absorb the exchange of their blocks. Carrying the second pair to the head by two
slides and interchanging it with the first is a second such absorption: the two, one after the
other, cancel the exchange against its slide by a move of words.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory SymmetricMonoidalComputad

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O}

/-- A letter slid behind a pair and back again stays. -/
@[reducible]
def slideBackMove (a b x : O) (L : List O) :
    SwapMove (.comp (.comp (.swap x a (b :: L)) (.lift a (.swap x b L)))
      (.comp (.lift a (.swap b x L)) (.swap a x (b :: L)))) (.id _) :=
  .trans (.assoc _ _ _) (.trans (.whiskerLeft _ (.trans (.symm (.assoc _ _ _))
    (.trans (.whiskerRight (.trans (.liftComp a _ _) (.trans (.lift a (.involution x b L))
      (.liftId a _))) _) (.leftUnit _)))) (.involution x a (b :: L)))

/-- Sliding a letter back from an inserted pair, as the slide undone and a move. -/
theorem coevHeadShift_symm (c : unit ⟶ tensorObj (obj a) (obj b)) (x : O) (L : List O) :
    (coevHeadShift c (obj x) (nest obj L)).symm =
      whiskerRightIso (coevHeadSlide c (obj x) (nest obj L)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((slideBackMove a b x L).eval obj) ≪≫ ρ_ _ := by
  ext
  simp only [coevHeadShift, SwapMove.eval]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, bicategoricalIso]
  bicategory

/-- An undone slide in the image of a pseudofunctor. -/
theorem map_slide_back {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C) {p q r : B}
    {T : p ⟶ q} {A : q ⟶ r} {U : p ⟶ r} {R : r ⟶ q} (s : T ≫ A ≅ U) (J : A ≫ R ≅ 𝟙 q) :
    (F.mapComp U R).symm ≪≫
        F.map₂Iso (whiskerRightIso s.symm R ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso T J ≪≫ ρ_ T) =
      whiskerRightIso ((F.mapComp T A).symm ≪≫ F.map₂Iso s).symm (F.map R) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (F.map T) ((F.mapComp A R).symm ≪≫ F.map₂Iso J ≪≫ F.mapId q) ≪≫ ρ_ _ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_right_unitor]
  simp

/-- An absorbed exchange followed by its slide undone leaves a move. -/
theorem absorb_back {B : Type u} [Bicategory.{w, v} B] {z p q r r' t t' : B} {C₀ : z ⟶ p}
    {C T : p ⟶ q} {A : q ⟶ r} {S' : r ⟶ r'} {B' : r' ⟶ t'} {D : t' ⟶ q} {B₁ : r ⟶ t}
    {S : t ⟶ t'} {K : q ⟶ t} {U : p ⟶ t} {Ra : q ⟶ t} {Rb : t ⟶ q} (N : C₀ ≫ C ≅ C₀ ≫ T)
    (ν : S' ≫ B' ≅ B₁ ≫ S) (k : A ≫ B₁ ≅ K) (sb : T ≫ K ≅ U) (sa : U ≫ S ≫ D ≅ C)
    (Ja : (S ≫ D) ≫ Ra ≅ 𝟙 t) (Jb : K ≫ Rb ≅ 𝟙 q) :
    N.hom ▷ ((A ≫ S' ≫ B' ≫ D) ≫ Ra ≫ Rb) ⊗≫ C₀ ◁ T ◁ A ◁ ν.hom ▷ D ▷ (Ra ≫ Rb) ⊗≫
        C₀ ◁ T ◁ k.hom ▷ (S ≫ D) ▷ (Ra ≫ Rb) ⊗≫ C₀ ◁ sb.hom ▷ (S ≫ D) ▷ (Ra ≫ Rb) ⊗≫
        C₀ ◁ sa.hom ▷ (Ra ≫ Rb) ⊗≫
        C₀ ◁ (sa.inv ▷ Ra ⊗≫ U ◁ Ja.hom ⊗≫ 𝟙 U) ▷ Rb ⊗≫
        C₀ ◁ (sb.inv ▷ Rb ⊗≫ T ◁ Jb.hom ⊗≫ 𝟙 T) ⊗≫ N.inv =
      𝟙 _ ⊗≫ (C₀ ≫ C) ◁ (𝟙 ((A ≫ S' ≫ B' ≫ D) ≫ Ra ≫ Rb) ⊗≫ A ◁ ν.hom ▷ D ▷ (Ra ≫ Rb) ⊗≫
          k.hom ▷ (S ≫ D) ▷ (Ra ≫ Rb) ⊗≫ K ◁ Ja.hom ▷ Rb ⊗≫ Jb.hom) ⊗≫ 𝟙 _ := by
  calc
    _ = N.hom ▷ ((A ≫ S' ≫ B' ≫ D) ≫ Ra ≫ Rb) ⊗≫ C₀ ◁ T ◁ A ◁ ν.hom ▷ D ▷ (Ra ≫ Rb) ⊗≫
        C₀ ◁ T ◁ k.hom ▷ (S ≫ D) ▷ (Ra ≫ Rb) ⊗≫ C₀ ◁ sb.hom ▷ ((S ≫ D) ≫ Ra) ▷ Rb ⊗≫
        C₀ ◁ (sa.hom ≫ sa.inv) ▷ Ra ▷ Rb ⊗≫ C₀ ◁ U ◁ Ja.hom ▷ Rb ⊗≫
        C₀ ◁ sb.inv ▷ Rb ⊗≫ C₀ ◁ T ◁ Jb.hom ⊗≫ N.inv := by bicategory
    _ = N.hom ▷ ((A ≫ S' ≫ B' ≫ D) ≫ Ra ≫ Rb) ⊗≫ C₀ ◁ T ◁ A ◁ ν.hom ▷ D ▷ (Ra ≫ Rb) ⊗≫
        C₀ ◁ T ◁ k.hom ▷ (S ≫ D) ▷ (Ra ≫ Rb) ⊗≫
        C₀ ◁ (sb.hom ▷ ((S ≫ D) ≫ Ra) ≫ U ◁ Ja.hom) ▷ Rb ⊗≫
        C₀ ◁ sb.inv ▷ Rb ⊗≫ C₀ ◁ T ◁ Jb.hom ⊗≫ N.inv := by
      rw [Iso.hom_inv_id]; bicategory
    _ = N.hom ▷ ((A ≫ S' ≫ B' ≫ D) ≫ Ra ≫ Rb) ⊗≫ C₀ ◁ T ◁ A ◁ ν.hom ▷ D ▷ (Ra ≫ Rb) ⊗≫
        C₀ ◁ T ◁ k.hom ▷ (S ≫ D) ▷ (Ra ≫ Rb) ⊗≫ C₀ ◁ T ◁ K ◁ Ja.hom ▷ Rb ⊗≫
        C₀ ◁ (sb.hom ≫ sb.inv) ▷ Rb ⊗≫ C₀ ◁ T ◁ Jb.hom ⊗≫ N.inv := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (N.hom ▷ ((A ≫ S' ≫ B' ≫ D) ≫ Ra ≫ Rb) ≫ (C₀ ≫ T) ◁
          (𝟙 ((A ≫ S' ≫ B' ≫ D) ≫ Ra ≫ Rb) ⊗≫ A ◁ ν.hom ▷ D ▷ (Ra ≫ Rb) ⊗≫
            k.hom ▷ (S ≫ D) ▷ (Ra ≫ Rb) ⊗≫ K ◁ Ja.hom ▷ Rb ⊗≫ Jb.hom)) ⊗≫ N.inv := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (C₀ ≫ C) ◁ (𝟙 ((A ≫ S' ≫ B' ≫ D) ≫ Ra ≫ Rb) ⊗≫ A ◁ ν.hom ▷ D ▷ (Ra ≫ Rb) ⊗≫
          k.hom ▷ (S ≫ D) ▷ (Ra ≫ Rb) ⊗≫ K ◁ Ja.hom ▷ Rb ⊗≫ Jb.hom) ⊗≫
          (N.hom ≫ N.inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A letter in front of a slide undone. -/
theorem compTensorLeft_slide_back (x : M) {p q r : M} {T : p ⟶ q} {A : q ⟶ r} {U : p ⟶ r}
    {R : r ⟶ q} (s : T ≫ A ≅ U) (J : A ≫ R ≅ 𝟙 q) :
    compTensorLeft x U R ≪≫
        tensorIso (Iso.refl _)
          (whiskerRightIso s.symm R ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso T J ≪≫ ρ_ T) =
      whiskerRightIso (compTensorLeft x T A ≪≫ tensorIso (Iso.refl _) s).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (compTensorLeft x A R ≪≫ tensorIso (Iso.refl _) J ≪≫ tensorId x q) ≪≫
        ρ_ _ := by
  simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  rw [← leftTensoring_mapId]
  exact map_slide_back (SymmetricMonoidalHomomorphism.leftTensoring x) s J

/-- The absorbed exchange of two inserted pairs, followed by the slide of the second pair back to
its place, is a move behind the pairs. -/
theorem exists_blockSwap_absorb_back (c : unit ⟶ tensorObj (obj a) (obj b)) (L : List O) :
    ∃ k : SwapMove (.comp (blockSwap a b L) (slideTwiceBackWord a b a b L)) (.id _),
      whiskerRightIso (coevHeadTwiceBlockSwap obj c L) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (coevHead c (nest obj L)) (coevHeadSlideTwice obj c a b L) ≪≫
          (coevHeadNat c (coevHead c (nest obj L))).symm =
        whiskerRightIso (α_ _ _ _).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (k.eval obj) ≪≫ ρ_ _ := by
  refine ⟨.trans (.whiskerRight
      (.trans (.whiskerLeft _ (.trans (.symm (.assoc _ _ _))
        (.trans (.whiskerRight (.slide a a (.swap b b L)) _) (.assoc _ _ _))))
        (.trans (.symm (.assoc _ _ _)) (.whiskerRight (.liftComp a _ _) _))) _)
    (.trans (.assoc _ _ _) (.trans (.whiskerLeft _ (.trans (.symm (.assoc _ _ _))
      (.trans (.whiskerRight (slideBackMove a b a (b :: L)) _) (.leftUnit _))))
      (.trans (.liftComp a _ _) (.trans (.lift a (slideBackMove a b b L)) (.liftId a _))))), ?_⟩
  have hb := compTensorLeft_slide_back (obj a) (coevHeadSlide c (obj b) (nest obj L))
    ((slideBackMove a b b L).eval obj)
  rw [← coevHeadShift_symm] at hb
  simp only [coevHeadSlideTwice]
  rw [coevHeadShift_symm, hb]
  clear hb
  ext
  simp only [coevHeadTwiceBlockSwap, comp₃TensorLeft, SwapMove.eval, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
  refine Eq.trans ?_ ((congrArg (fun i => 𝟙 _ ⊗≫ i ⊗≫ 𝟙 _) (absorb_back
    (N := coevHeadNat c (coevHead c (nest obj L)))
    (ν := (swapHeadNat (𝟙 (obj a)) (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj L))).symm)
    (k := compTensorLeft (obj a) (swapHead (obj b) (obj a) (tensorObj (obj b) (nest obj L)))
      (tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj L))))
    (sb := compTensorLeft (obj a) (tensorHom (𝟙 (obj b)) (coevHead c (nest obj L))) _ ≪≫
      tensorIso (Iso.refl _) (coevHeadSlide c (obj b) (nest obj L)))
    (sa := coevHeadSlide c (obj a) (tensorObj (obj b) (nest obj L)))
    (Ja := (slideBackMove a b a (b :: L)).eval obj)
    (Jb := compTensorLeft (obj a) _ _ ≪≫
      tensorIso (Iso.refl _) ((slideBackMove a b b L).eval obj) ≪≫ tensorId (obj a) _))).trans ?_)
  · dsimp [bicategoricalComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso,
      BicategoricalCoherence.iso, SwapWord.eval, SwapMove.eval, slideBackMove, nest]
    bicategory
  · dsimp [bicategoricalComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso,
      BicategoricalCoherence.iso, SwapWord.eval, SwapMove.eval, slideBackMove, nest]
    bicategory

/-- An absorption natural along squares, behind a common 1-morphism. -/
theorem absorb_square {B : Type u} [Bicategory.{w, v} B] {o y y' m m' n n' : B} {E : o ⟶ o}
    {P : o ⟶ y} {u₁ : y ⟶ m} {u₁' : y' ⟶ m'} {u₂ : m ⟶ n} {u₂' : m' ⟶ n'} {F : n ⟶ n}
    {F' : n' ⟶ n'} {h : y ⟶ y'} {hm : m ⟶ m'} {hn : n ⟶ n'} {τ : u₁ ≫ u₂ ≫ F ≅ u₁ ≫ u₂}
    {τ' : u₁' ≫ u₂' ≫ F' ≅ u₁' ≫ u₂'} (s₁ : BicatSquare u₁ u₁' h hm)
    (s₂ : BicatSquare u₂ u₂' hm hn) (S : BicatSquare F F' hn hn)
    (H : BicatSquare.IsCompatible (BicatSquare.paste s₁ (BicatSquare.paste s₂ S))
      (BicatSquare.paste s₁ s₂) τ τ') :
    𝟙 (E ≫ ((P ≫ u₁) ≫ u₂) ≫ hn ≫ F') ⊗≫ E ◁ ((P ≫ u₁) ≫ u₂) ◁ S.hom ⊗≫ E ◁ P ◁ τ.hom ▷ hn ⊗≫
        𝟙 (E ≫ ((P ≫ u₁) ≫ u₂) ≫ hn) =
      𝟙 (E ≫ ((P ≫ u₁) ≫ u₂) ≫ hn ≫ F') ⊗≫ E ◁ (P ≫ u₁) ◁ s₂.inv ▷ F' ⊗≫
        E ◁ P ◁ s₁.inv ▷ (u₂' ≫ F') ⊗≫ E ◁ P ◁ h ◁ τ'.hom ⊗≫
        E ◁ P ◁ s₁.hom ▷ u₂' ⊗≫ E ◁ (P ≫ u₁) ◁ s₂.hom ⊗≫
        𝟙 (E ≫ ((P ≫ u₁) ≫ u₂) ≫ hn) := by
  simp only [BicatSquare.IsCompatible] at H
  have H' : τ.hom ▷ hn = (BicatSquare.paste s₁ (BicatSquare.paste s₂ S)).inv ≫ h ◁ τ'.hom ≫
      (BicatSquare.paste s₁ s₂).hom := by
    rw [H, Iso.inv_hom_id_assoc]
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso] at H'
  rw [H']
  calc
    _ = 𝟙 _ ⊗≫ E ◁ ((P ≫ u₁) ≫ u₂) ◁ (S.hom ≫ S.inv) ⊗≫ E ◁ (P ≫ u₁) ◁ s₂.inv ▷ F' ⊗≫
          E ◁ P ◁ s₁.inv ▷ (u₂' ≫ F') ⊗≫ E ◁ P ◁ h ◁ τ'.hom ⊗≫ E ◁ P ◁ s₁.hom ▷ u₂' ⊗≫
          E ◁ (P ≫ u₁) ◁ s₂.hom ⊗≫ 𝟙 (E ≫ ((P ≫ u₁) ≫ u₂) ≫ hn) := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An absorption natural along squares, between two insertions behind a normal form. -/
theorem absorb_square_conj {B : Type u} [Bicategory.{w, v} B] {o y y' m m' n n' : B} {E : o ⟶ o}
    {P : o ⟶ y} {u₁ : y ⟶ m} {u₁' : y' ⟶ m'} {u₂ : m ⟶ n} {u₂' : m' ⟶ n'} {F : n ⟶ n}
    {F' : n' ⟶ n'} {h : y ⟶ y'} {hm : m ⟶ m'} {hn : n ⟶ n'} {τ : u₁ ≫ u₂ ≫ F ≅ u₁ ≫ u₂}
    {τ' : u₁' ≫ u₂' ≫ F' ≅ u₁' ≫ u₂'} (s₁ : BicatSquare u₁ u₁' h hm)
    (s₂ : BicatSquare u₂ u₂' hm hn) (S : BicatSquare F F' hn hn)
    (H : BicatSquare.IsCompatible (BicatSquare.paste s₁ (BicatSquare.paste s₂ S))
      (BicatSquare.paste s₁ s₂) τ τ')
    (twice : (E ≫ P ≫ h) ≫ u₁' ≫ u₂' ≅ E ≫ ((P ≫ u₁) ≫ u₂) ≫ hn :=
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso E
          (α_ _ _ _ ≪≫ whiskerLeftIso P s₁ ≪≫ (α_ _ _ _).symm)) u₂' ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso E
          (α_ _ _ _ ≪≫ whiskerLeftIso (P ≫ u₁) s₂ ≪≫ (α_ _ _ _).symm)))
    (ht : twice = (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso E
          (α_ _ _ _ ≪≫ whiskerLeftIso P s₁ ≪≫ (α_ _ _ _).symm)) u₂' ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso E
          (α_ _ _ _ ≪≫ whiskerLeftIso (P ≫ u₁) s₂ ≪≫ (α_ _ _ _).symm)) := by rfl) :
    (α_ E (((P ≫ u₁) ≫ u₂) ≫ hn) F' ≪≫ whiskerLeftIso E (α_ _ hn F')).symm ≪≫
        whiskerRightIso twice.symm F' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _ ≪≫ τ') ≪≫ twice =
      whiskerRightIso (Iso.refl E) _ ≪≫ whiskerLeftIso E
        (whiskerLeftIso _ S ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P τ ≪≫ (α_ _ _ _).symm) hn) := by
  subst ht
  have key := absorb_square (E := E) (P := P) s₁ s₂ S H
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, id_whiskerRight]
  refine Eq.trans ?_ ((congrArg (fun i => 𝟙 _ ⊗≫ i ⊗≫ 𝟙 _) key.symm).trans ?_)
  · simp only [bicategoricalComp]
    bicategory
  · simp only [bicategoricalComp]
    bicategory

namespace PairNormal

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}
  {L : List O}

/-- Two pairs inserted behind a normal form name the two insertions. -/
def evalAddPairTwice (N : PairNormal a b L) :
    N.eval obj e c ≫ coevHead c (nest obj L) ≫ coevHead c (nest obj (a :: b :: L)) ≅
      N.addPair.addPair.eval obj e c :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (N.evalAddPair obj e c) _ ≪≫ N.addPair.evalAddPair obj e c

/-- Two pairs inserted behind a normal form absorb the exchange of their blocks. -/
theorem Related.blockSwap (N : PairNormal a b L) :
    Related obj e c (N.addPair.addPair.appendWord (blockSwap a b L)) N.addPair.addPair
      ((N.addPair.addPair.evalAppendWord obj e c _).symm ≪≫
        whiskerRightIso N.evalAddPairTwice.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _ ≪≫ coevHeadTwiceBlockSwap obj c L) ≪≫ N.evalAddPairTwice) := by
  obtain ⟨n, P, w⟩ := N
  obtain ⟨m, hm⟩ := isMoveSquare_blockSwap obj a b w
  convert Related.mk (e := e) (c := c) (IsShuffle.refl n) (SwapWord.swap () () P) m using 1
  simp only [gaugeIso, hm, Iso.symm_symm_eq]
  exact absorb_square_conj (coevHeadNat c (w.eval obj))
    (coevHeadNat c (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (w.eval obj))))
    (blockSwapNat obj a b (w.eval obj)) (coevHeadTwiceBlockSwap_natural obj c (w.eval obj))

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
