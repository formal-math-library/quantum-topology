import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ShiftedLift
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Exchange

/-!
# Two letters in front of a shifted elbow

Two letters put in front of an elbow between words slide past its pair one after the other. The
comparison with the shifted layer is the move that regroups the words, followed by the two slides
between the tensor products of the three factors.

## Main results

* `consTwiceEv`, `consTwiceCoev`: the comparison for a removed and for an inserted pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory SymmetricMonoidalHomomorphism

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A factor in front of the middle one joins it under a factor on the left. -/
theorem comp₃TensorLeft_middle_left (x : M) {a b c d m : M} (f : a ⟶ b) (W : b ⟶ m) (G : m ⟶ c)
    {g : b ⟶ c} (T : W ≫ G ≅ g) (h : c ⟶ d) :
    comp₃TensorLeft x (f ≫ W) G h ≪≫
        tensorIso (Iso.refl _) (α_ f W (G ≫ h) ≪≫
          whiskerLeftIso f ((α_ W G h).symm ≪≫ whiskerRightIso T h)) =
      whiskerRightIso (compTensorLeft x f W).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (compTensorLeft x W G ≪≫ tensorIso (Iso.refl _) T) _) ≪≫
        comp₃TensorLeft x f g h := by
  simp only [comp₃TensorLeft_eq_map₃Iso, SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  exact map₃Iso_middle_left (leftTensoring x) f W G T h

/-- A factor behind the middle one joins it under a factor on the left. -/
theorem comp₃TensorLeft_middle_right (x : M) {a b c d m : M} (f : a ⟶ b) (G : b ⟶ m) (W : m ⟶ c)
    {g : b ⟶ c} (T : G ≫ W ≅ g) (h : c ⟶ d) :
    comp₃TensorLeft x f G (W ≫ h) ≪≫
        tensorIso (Iso.refl _) (whiskerLeftIso f ((α_ G W h).symm ≪≫ whiskerRightIso T h)) =
      whiskerLeftIso _ (whiskerLeftIso _ (compTensorLeft x W h).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (compTensorLeft x G W ≪≫ tensorIso (Iso.refl _) T) _) ≪≫
        comp₃TensorLeft x f g h := by
  simp only [comp₃TensorLeft_eq_map₃Iso, SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  exact map₃Iso_middle_right (leftTensoring x) f G W T h

/-- A factor on the left of a composite of invertible 2-cells. -/
theorem tensorIso_refl_trans (x : M) {p q : M} {f g h : p ⟶ q} (i : f ≅ g) (j : g ≅ h) :
    tensorIso (Iso.refl (𝟙 x)) (i ≪≫ j) =
      tensorIso (Iso.refl (𝟙 x)) i ≪≫ tensorIso (Iso.refl (𝟙 x)) j := by
  ext
  change tensorHom₂ _ _ = tensorHom₂ _ _ ≫ tensorHom₂ _ _
  rw [← HomFunctor.tensorHom₂_comp]
  simp

/-- A general middle step of two slides with the first word regrouped. -/
theorem twice_middle_left {B : Type u} [Bicategory.{w, v} B] {p q q' q'' r t : B}
    {P : p ⟶ q'} {A : p ⟶ q} {W : q ⟶ q'} {W' : q' ⟶ q''} {G : q'' ⟶ r} {G₁ : q' ⟶ r}
    {E : q ⟶ r} {D : r ⟶ t} {K₁ K₂ K : p ⟶ t} (γ : P ≅ A ≫ W) (Ty : W' ≫ G ≅ G₁)
    (T : W ≫ G₁ ≅ E) (j : P ≫ G₁ ≫ D ≅ K₁) (τ : K₁ ≅ K₂) (τ' : K₂ ≅ K)
    (j' : A ≫ E ≫ D ≅ K₂)
    (h : j ≪≫ τ = whiskerRightIso γ _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso T _) ≪≫ j') :
    ((α_ P W' (G ≫ D) ≪≫ whiskerLeftIso P ((α_ _ _ _).symm ≪≫ whiskerRightIso Ty D)) ≪≫ j) ≪≫
        (τ ≪≫ τ') =
      whiskerRightIso (whiskerRightIso γ W' ≪≫ α_ _ _ _) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso A ((α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso W Ty ≪≫ T) D) ≪≫ (j' ≪≫ τ') := by
  have h' := congrArg Iso.hom h
  ext
  simp only [Iso.trans_hom, Category.assoc] at h' ⊢
  rw [reassoc_of% h']
  simp
  calc _ = 𝟙 _ ⊗≫ (P ◁ Ty.hom ≫ γ.hom ▷ G₁) ▷ D ⊗≫ A ◁ T.hom ▷ D ⊗≫ j'.hom ≫ τ'.hom := by
        bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A general middle step of two slides with the last word regrouped. -/
theorem twice_middle_right {B : Type u} [Bicategory.{w, v} B] {p q r' r'' r t : B}
    {A : p ⟶ q} {C : q ⟶ r''} {W' : r'' ⟶ r'} {C₁ : q ⟶ r'} {W : r' ⟶ r} {E : q ⟶ r}
    {D : r ⟶ t} {R : r' ⟶ t} {K₁ K₂ K : p ⟶ t} (γ : R ≅ W ≫ D) (Ty : C ≫ W' ≅ C₁)
    (T : C₁ ≫ W ≅ E) (j : A ≫ C₁ ≫ R ≅ K₁) (τ : K₁ ≅ K₂) (τ' : K₂ ≅ K)
    (j' : A ≫ E ≫ D ≅ K₂)
    (h : j ≪≫ τ = whiskerLeftIso A (whiskerLeftIso _ γ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso T _) ≪≫ j') :
    (whiskerLeftIso A ((α_ _ _ _).symm ≪≫ whiskerRightIso Ty R) ≪≫ j) ≪≫ (τ ≪≫ τ') =
      whiskerLeftIso A (whiskerLeftIso C (whiskerLeftIso W' γ ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso Ty W ≪≫ T) D) ≪≫
        (j' ≪≫ τ') := by
  have h' := congrArg Iso.hom h
  ext
  simp only [Iso.trans_hom, Category.assoc] at h' ⊢
  rw [reassoc_of% h']
  simp
  calc _ = 𝟙 _ ⊗≫ A ◁ (Ty.hom ▷ R ≫ C₁ ◁ γ.hom) ⊗≫ A ◁ T.hom ▷ D ⊗≫ j'.hom ≫ τ'.hom := by
        bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L L' : List O}

/-- A letter in front of a removed pair slides past it. -/
theorem consIso_ev_symm (x : O) {K : List O} (pre : SwapWord L (a :: b :: K))
    (post : SwapWord K L') :
    ((ShiftedLayer.ev pre post).consIso obj e c x).symm =
      (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ evHeadSlide e (obj x) (nest obj K)) _)) ≪≫
        comp₃TensorLeft (obj x) (pre.eval obj) (evHead e (nest obj K)) (post.eval obj) := by
  ext
  simp [ShiftedLayer.consIso, bicategoricalIsoComp]
  bicategory

/-- A letter in front of an inserted pair slides past it. -/
theorem consIso_coev_symm (x : O) {K : List O} (pre : SwapWord L K)
    (post : SwapWord (a :: b :: K) L') :
    ((ShiftedLayer.coev pre post).consIso obj e c x).symm =
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (coevHeadShift c (obj x) (nest obj K)).symm _) ≪≫
        comp₃TensorLeft (obj x) (pre.eval obj) (coevHead c (nest obj K)) (post.eval obj) := by
  ext
  simp [ShiftedLayer.consIso, bicategoricalIsoComp]

/-- The words in front of a removed pair after two letters are put in front, regrouped. -/
abbrev consTwiceMoveEv (y x : O) {K : List O} (pre : SwapWord L (a :: b :: K)) :
    SwapMove
      (.comp (.lift y (.comp (.lift x pre) (.comp (.swap x a (b :: K)) (.lift a (.swap x b K)))))
        (.comp (.swap y a (b :: x :: K)) (.lift a (.swap y b (x :: K)))))
      (.comp (.lift y (.lift x pre)) (slideTwiceWord a b y x K)) :=
  .trans (.whiskerRight (.symm (.liftComp y _ _)) _) (.assoc _ _ _)

/-- Two letters in front of a removed pair slide past it one after the other. -/
theorem consTwiceEv (y x : O) {K : List O} (pre : SwapWord L (a :: b :: K))
    (post : SwapWord K L') :
    (ShiftedLayer.consIso obj e c y ((ShiftedLayer.ev pre post).cons x)).symm ≪≫
        tensorIso (Iso.refl _) ((ShiftedLayer.ev pre post).consIso obj e c x).symm =
      whiskerRightIso ((consTwiceMoveEv y x pre).eval obj) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (evHeadSlideTwice obj e y x K) _) ≪≫
        comp₃TensorLeftTwice (obj y) (obj x) (pre.eval obj) (evHead e (nest obj K))
          (post.eval obj) := by
  rw [consIso_ev_symm, consIso_ev_symm, tensorIso_refl_trans]
  exact twice_middle_left (compTensorLeft (obj y) _ _).symm _ _ _ _ _ _
    (comp₃TensorLeft_middle_left (obj y) ((SwapWord.lift x pre).eval obj)
      ((SwapWord.comp (.swap x a (b :: K)) (.lift a (.swap x b K))).eval obj)
      (evHead e (nest obj (x :: K))) (α_ _ _ _ ≪≫ evHeadSlide e (obj x) (nest obj K))
      ((SwapWord.lift x post).eval obj))

/-- The words behind an inserted pair after two letters are put in front, regrouped. -/
abbrev consTwiceMoveCoev (y x : O) {K : List O} (post : SwapWord (a :: b :: K) L') :
    SwapMove
      (.comp (.comp (.lift a (.swap b y (x :: K))) (.swap a y (b :: x :: K)))
        (.lift y (.comp (.comp (.lift a (.swap b x K)) (.swap a x (b :: K))) (.lift x post))))
      (.comp (slideTwiceBackWord a b y x K) (.lift y (.lift x post))) :=
  .trans (.whiskerLeft _ (.symm (.liftComp y _ _))) (.symm (.assoc _ _ _))

/-- Two letters in front of an inserted pair slide past it one after the other. -/
theorem consTwiceCoev (y x : O) {K : List O} (pre : SwapWord L K)
    (post : SwapWord (a :: b :: K) L') :
    (ShiftedLayer.consIso obj e c y ((ShiftedLayer.coev pre post).cons x)).symm ≪≫
        tensorIso (Iso.refl _) ((ShiftedLayer.coev pre post).consIso obj e c x).symm =
      whiskerLeftIso _ (whiskerLeftIso _ ((consTwiceMoveCoev y x post).eval obj) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadSlideTwice obj c y x K) _) ≪≫
        comp₃TensorLeftTwice (obj y) (obj x) (pre.eval obj) (coevHead c (nest obj K))
          (post.eval obj) := by
  rw [consIso_coev_symm, consIso_coev_symm, tensorIso_refl_trans]
  exact twice_middle_right (compTensorLeft (obj y) _ _).symm _ _ _ _ _ _
    (comp₃TensorLeft_middle_right (obj y) ((SwapWord.lift x pre).eval obj)
      (coevHead c (nest obj (x :: K)))
      ((SwapWord.comp (.lift a (.swap b x K)) (.swap a x (b :: K))).eval obj)
      (coevHeadShift c (obj x) (nest obj K)).symm
      ((SwapWord.lift x post).eval obj))

end Canon.SymmetricMonoidalBicategoryData
