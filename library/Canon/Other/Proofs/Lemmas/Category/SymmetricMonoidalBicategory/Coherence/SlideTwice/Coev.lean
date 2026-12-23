import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.BlockSwap
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairMove
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.WordReverse

/-!
# The slide of an exchange past an inserted pair

Two letters slide back from an inserted pair by undoing their slides. So the slide of their exchange
past the pair is computed by sliding both, as soon as this holds for the slides forward.

## Main definitions

* `coevSlideTwice`: two factors slide past an inserted pair.

## Main results

* `slideTwiceCoev_of_forward`: the agreement backwards from that forwards.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

/-- Undone slides of both members agree with an exchange when the slides do. -/
theorem exchange_undone {B : Type u} [Bicategory.{w, v} B] {A A' P P' Q Q' : B} {σ : A ⟶ A'}
    {T : A ⟶ P} {T' : A' ⟶ P'} {U : P ⟶ P'} {V : Q ⟶ Q'} {c : A ⟶ Q} {c' : A' ⟶ Q'}
    {S : P ⟶ Q} {S' : P' ⟶ Q'} {R : Q ⟶ P} {R' : Q' ⟶ P'} (N : σ ≫ T' ≅ T ≫ U) (G : T ≫ S ≅ c)
    (G' : T' ≫ S' ≅ c') (ν : σ ≫ c' ≅ c ≫ V) (θ : U ≫ S' ≅ S ≫ V) (K : S ≫ R ≅ 𝟙 P)
    (K' : S' ≫ R' ≅ 𝟙 P') (m : V ≫ R' ≅ R ≫ U)
    (hm : S ◁ m.hom = ((α_ _ _ _).symm ≪≫ whiskerRightIso θ.symm R' ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso U K' ≪≫ ρ_ U ≪≫ (λ_ U).symm ≪≫ whiskerRightIso K.symm U ≪≫ α_ _ _ _).hom)
    (h : whiskerLeftIso σ G' ≪≫ ν =
      (α_ _ _ _).symm ≪≫ whiskerRightIso N S' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso T θ ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso G V) :
    whiskerLeftIso σ
          (whiskerRightIso G'.symm R' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso T' K' ≪≫ ρ_ T').symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ν R' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso c m ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso G.symm R ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso T K ≪≫ ρ_ T) U =
      N := by
  have h' := congrArg Iso.hom h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h' hm ⊢
  calc
    _ = 𝟙 _ ⊗≫ σ ◁ T' ◁ K'.inv ⊗≫ (σ ◁ G'.hom ≫ ν.hom) ▷ R' ⊗≫
          (c ◁ m.hom ≫ G.inv ▷ (R ≫ U)) ⊗≫ T ◁ K.hom ▷ U ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ σ ◁ T' ◁ K'.inv ⊗≫ N.hom ▷ (S' ≫ R') ⊗≫ T ◁ θ.hom ▷ R' ⊗≫
          (G.hom ≫ G.inv) ▷ (V ≫ R') ⊗≫ T ◁ (S ◁ m.hom) ⊗≫ T ◁ K.hom ▷ U ⊗≫ 𝟙 _ := by
      rw [h', whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ σ ◁ T' ◁ K'.inv ⊗≫ N.hom ▷ (S' ≫ R') ⊗≫ T ◁ (θ.hom ≫ θ.inv) ▷ R' ⊗≫
          T ◁ U ◁ K'.hom ⊗≫ T ◁ (K.inv ≫ K.hom) ▷ U ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, hm]; bicategory
    _ = 𝟙 _ ⊗≫ ((σ ≫ T') ◁ K'.inv ≫ N.hom ▷ (S' ≫ R')) ⊗≫ T ◁ U ◁ K'.hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ N.hom ⊗≫ T ◁ U ◁ (K'.inv ≫ K'.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Two undone slides, one after the other, are both slides undone. -/
theorem twice_undone {B : Type u} [Bicategory.{w, v} B] {z p q r : B} {T₂ : z ⟶ p}
    {A₂ : p ⟶ q} {R₂ : q ⟶ p} {T₁ : z ⟶ q} {A₁ : q ⟶ r} {R₁ : r ⟶ q} {c : z ⟶ r}
    (s₂ : T₂ ≫ A₂ ≅ T₁) (s₁ : T₁ ≫ A₁ ≅ c) (J₂ : A₂ ≫ R₂ ≅ 𝟙 p) (J₁ : A₁ ≫ R₁ ≅ 𝟙 q) :
    (α_ c R₁ R₂).symm ≪≫
        whiskerRightIso (whiskerRightIso s₁.symm R₁ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso T₁ J₁ ≪≫
          ρ_ T₁) R₂ ≪≫
        (whiskerRightIso s₂.symm R₂ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso T₂ J₂ ≪≫ ρ_ T₂) =
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso s₂ _ ≪≫ s₁).symm (R₁ ≫ R₂) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso T₂ (α_ _ _ _ ≪≫ whiskerLeftIso A₂ ((α_ _ _ _).symm ≪≫
          whiskerRightIso J₁ R₂ ≪≫ λ_ R₂) ≪≫ J₂) ≪≫ ρ_ T₂ := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ s₁.inv ▷ (R₁ ≫ R₂) ⊗≫ (T₁ ◁ (J₁.hom ▷ R₂) ≫ s₂.inv ▷ (𝟙 q ≫ R₂)) ⊗≫
          T₂ ◁ J₂.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {O : Type o}
  (obj : O → M) {a b : O}

/-- Two factors slide past an inserted pair. -/
abbrev coevSlideTwice {a b : M} (c : unit ⟶ tensorObj a b) (y x z : M) :
    tensorHom (𝟙 y) (tensorHom (𝟙 x) (coevHead c z)) ≫
        (tensorHom (𝟙 y) (swapPair x a b z) ≫ swapPair y a b (tensorObj x z)) ≅
      coevHead c (tensorObj y (tensorObj x z)) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft y _ _ ≪≫ tensorIso (Iso.refl _) (coevHeadSlide c x z)) _ ≪≫
    coevHeadSlide c y (tensorObj x z)

/-- Two letters slid behind a pair and back again stay. -/
@[reducible]
def slideTwiceBackMove (a b y x : O) (L : List O) :
    SwapMove (.comp (slideTwiceWord a b y x L) (slideTwiceBackWord a b y x L)) (.id _) :=
  .trans (.assoc _ _ _) <| .trans
    (.whiskerLeft _ (.trans (.symm (.assoc _ _ _))
      (.trans (.whiskerRight (slideBackMove a b y (x :: L)) _) (.leftUnit _))))
    (.trans (.liftComp y _ _) (.trans (.lift y (slideBackMove a b x L)) (.liftId y _)))

/-- Two letters slide back from an inserted pair by their slides undone and a move. -/
theorem coevHeadSlideTwice_eq (c : unit ⟶ tensorObj (obj a) (obj b)) (y x : O) (L : List O) :
    coevHeadSlideTwice obj c y x L =
      whiskerRightIso (coevSlideTwice c (obj y) (obj x) (nest obj L)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((slideTwiceBackMove a b y x L).eval obj) ≪≫ ρ_ _ := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring (M := M) (obj y)
  have hid : ∀ p : M, F.mapId p = tensorId (obj y) p := fun p => by
    ext
    exact (congrArg (· ≫ (tensorId (obj y) p).hom) (tensor.map₂_id _)).trans (Category.id_comp _)
  have hx := map_slide_back F (coevHeadSlide c (obj x) (nest obj L))
    ((slideBackMove a b x L).eval obj)
  rw [← coevHeadShift_symm, hid] at hx
  simp only [F, ← SymmetricMonoidalHomomorphism.compTensorLeft_eq] at hx
  simp only [coevHeadSlideTwice]
  rw [coevHeadShift_symm c y (x :: L)]
  refine Eq.trans ?_ ((twice_undone
    (compTensorLeft (obj y) (tensorHom (𝟙 (obj x)) (coevHead c (nest obj L)))
        (swapPair (obj x) (obj a) (obj b) (nest obj L)) ≪≫
      tensorIso (Iso.refl _) (coevHeadSlide c (obj x) (nest obj L)))
    (coevHeadSlide c (obj y) (nest obj (x :: L)))
    (compTensorLeft (obj y) _ _ ≪≫
      tensorIso (Iso.refl _) ((slideBackMove a b x L).eval obj) ≪≫ tensorId _ _)
    ((slideBackMove a b y (x :: L)).eval obj)).trans ?_)
  · exact congrArg (fun t => _ ≪≫ _ ≪≫ t) hx
  · rfl

/-- The slide of an exchange past an inserted pair is computed by sliding both letters back, if
it is by sliding both forward. -/
theorem slideTwiceCoev_of_forward (c : unit ⟶ tensorObj (obj a) (obj b))
    (h : ∀ x y z : M,
      whiskerLeftIso _ (coevSlideTwice c y x z) ≪≫ coevHeadNat c (swapHead x y z) =
        (α_ _ _ _).symm ≪≫
          whiskerRightIso (swapHeadNat (𝟙 x) (𝟙 y) (coevHead c z)).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (pairBraid x y (obj a) (obj b) z) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (coevSlideTwice c x y z) _) :
    SlideTwiceCoev obj c := fun x y L => by
  let R := slideTwiceBackWord a b x y L
  let back : SwapMove (.comp R (slideTwiceWord a b x y L)) (.id _) :=
    SwapMove.reverseComp (slideTwiceWord a b x y L)
  let mid : SwapMove
      (.comp (slideTwiceWord a b x y L)
        (.comp (.lift a (.lift b (.swap x y L))) (slideTwiceBackWord a b y x L)))
      (.comp (slideTwiceWord a b x y L) (.comp R (.swap x y (a :: b :: L)))) :=
    .trans (.symm (.assoc _ _ _)) <|
      .trans (.whiskerRight (.symm (SwapMove.pairBraid x y a b L)) _) <| .trans (.assoc _ _ _) <|
      .trans (.whiskerLeft _ (slideTwiceBackMove a b y x L)) <| .trans (.rightUnit _) <|
      .trans (.symm (.leftUnit _)) <|
      .trans (.whiskerRight (.symm (slideTwiceBackMove a b x y L)) _) (.assoc _ _ _)
  refine ⟨.trans (.symm (.leftUnit _)) <| .trans (.whiskerRight (.symm back) _) <|
    .trans (.assoc _ _ _) <| .trans (.whiskerLeft _ mid) <| .trans (.symm (.assoc _ _ _)) <|
    .trans (.whiskerRight back _) (.leftUnit _), ?_⟩
  rw [coevHeadSlideTwice_eq, coevHeadSlideTwice_eq]
  refine exchange_undone _ _ _ _ _ _ _ _ ?_ (h (obj x) (obj y) (nest obj L))
  let i : WeakInverse ((slideTwiceWord a b x y L).eval obj) (R.eval obj) :=
    ⟨((slideTwiceBackMove a b x y L).eval obj).symm, back.eval obj⟩
  refine (i.whiskerLeft_whiskerLeftPreimage (mid.eval obj)).trans ?_
  simp only [mid, SwapMove.eval, SwapMove.pairBraid_eval]

end Canon.SymmetricMonoidalBicategoryData
