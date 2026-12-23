import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Outside
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SlideMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorLeftThree

/-!
# Interchanges with letters in front

With a letter in front, the interchange of an elbow with a layer is the interchange behind the
slide of that letter past the pair. Hence the interchanges are robust as soon as they are
compatible with reduction at the head and exchanges slide robustly past layers.

## Main definitions

* `ElbowMove.shiftEv`, `ElbowMove.shiftCoev`: the interchanges with a letter in front, by slides.

## Main results

* `PairNormal.isRobust_natEv_of_compatible`, `PairNormal.isRobust_natCoev_of_compatible`.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O}

/-- The interchange of a removal with a layer, with a letter in front, by slides. -/
def ElbowMove.shiftEv (x : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    ElbowMove a b
      (.cons (.cons x (.cons a (.cons b f))) (.single (.cons x (.of (.ev L')))))
      (.cons (.cons x (.of (.ev L))) (.single (.cons x f))) :=
  .trans (.prepend (.cons x (.cons a (.cons b f))) (.symm (.slideEv x L')))
    (.trans (.append (.ofMove (.symm (.slide x a (.cons b f))))
        (.cons (.cons a (.swap x b L')) (.single (.of (.ev (x :: L'))))))
      (.trans (.prepend (.swap x a (b :: L))
          (.append (.lift a (.ofMove (.symm (.slide x b f)))) (.single (.of (.ev (x :: L'))))))
        (.trans (.prepend (.swap x a (b :: L))
            (.prepend (.cons a (.swap x b L)) (.natEv (.cons x f))))
          (.append (.slideEv x L) (.single (.cons x f))))))

/-- A letter in front of an insertion comes from behind it. -/
def ElbowMove.shiftCoevLayer (a b x : O) (L : List O) :
    ElbowMove a b (.single (.cons x (.of (.coev L))))
      (.cons (.of (.coev (x :: L)))
        (.cons (.cons a (.swap b x L)) (.single (.swap a x (b :: L))))) :=
  .trans
    (.symm (.prepend (.cons x (.of (.coev L)))
      (.trans
        (.prepend (.swap x a (b :: L))
          (.append (.lift a (.ofMove (.involution x b L))) (.single (.swap a x (b :: L)))))
        (.ofMove (.involution x a (b :: L))))))
    (.append (.slideCoev x L) (.cons (.cons a (.swap b x L)) (.single (.swap a x (b :: L)))))

/-- The interchange of an insertion with a layer, with a letter in front, by slides. -/
def ElbowMove.shiftCoev (x : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    ElbowMove a b
      (.cons (.cons x f) (.single (.cons x (.of (.coev L')))))
      (.cons (.cons x (.of (.coev L))) (.single (.cons x (.cons a (.cons b f))))) :=
  .trans (.prepend (.cons x f) (.shiftCoevLayer a b x L'))
    (.trans (.append (.natCoev (.cons x f))
        (.cons (.cons a (.swap b x L')) (.single (.swap a x (b :: L')))))
      (.trans (.prepend (.of (.coev (x :: L)))
          (.append (.symm (.lift a (.ofMove (.slide b x f)))) (.single (.swap a x (b :: L')))))
        (.trans (.prepend (.of (.coev (x :: L))) (.prepend (.cons a (.swap b x L))
            (.symm (.ofMove (.slide a x (.cons b f))))))
          (.symm (.append (.shiftCoevLayer a b x L)
            (.single (.cons x (.cons a (.cons b f)))))))))

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A tensored interchange from the naturality of the slide. -/
private theorem shiftEv_conj {B : Type u} [Bicategory.{w, v} B] {p p' q q' r r' s s' : B}
    {s₁ : p ⟶ q} {t : q ⟶ r} {E : r ⟶ s} {U : p ⟶ s} {s₁' : p' ⟶ q'} {t' : q' ⟶ r'}
    {E' : r' ⟶ s'} {U' : p' ⟶ s'} {F : p ⟶ p'} {G : q ⟶ q'} {K : r ⟶ r'} {k : s ⟶ s'}
    (N₁ : BicatSquare s₁ s₁' F G) (N₂ : BicatSquare t t' G K) (E₀ : BicatSquare E E' K k)
    (T : BicatSquare U U' F k) (S : s₁ ≫ t ≫ E ≅ U) (S' : s₁' ≫ t' ≫ E' ≅ U')
    (h : BicatSquare.IsCompatible (BicatSquare.paste N₁ (BicatSquare.paste N₂ E₀)) T S S') :
    T.hom = 𝟙 _ ⊗≫ F ◁ S'.inv ⊗≫ N₁.hom ▷ (t' ≫ E') ⊗≫ s₁ ◁ N₂.hom ▷ E' ⊗≫
      s₁ ◁ t ◁ E₀.hom ⊗≫ S.hom ▷ k ⊗≫ 𝟙 _ := by
  simp only [BicatSquare.IsCompatible] at h
  rw [← cancel_epi (F ◁ S'.hom), h]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ N₁.hom ▷ (t' ≫ E') ⊗≫ s₁ ◁ N₂.hom ▷ E' ⊗≫
          s₁ ◁ t ◁ E₀.hom ⊗≫ S.hom ▷ k ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ (S'.hom ≫ S'.inv) ⊗≫ N₁.hom ▷ (t' ≫ E') ⊗≫ s₁ ◁ N₂.hom ▷ E' ⊗≫
          s₁ ◁ t ◁ E₀.hom ⊗≫ S.hom ▷ k ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

/-- A tensored interchange from the naturality of the shift. -/
private theorem shiftCoev_conj {B : Type u} [Bicategory.{w, v} B] {p p' q q' r r' s s' : B}
    {C : p ⟶ q} {t : q ⟶ r} {s₁ : r ⟶ s} {U : p ⟶ s} {C' : p' ⟶ q'} {t' : q' ⟶ r'}
    {s₁' : r' ⟶ s'} {U' : p' ⟶ s'} {F : p ⟶ p'} {G : q ⟶ q'} {K : r ⟶ r'} {k : s ⟶ s'}
    (C₀ : BicatSquare C C' F G) (N₂ : BicatSquare t t' G K) (N₁ : BicatSquare s₁ s₁' K k)
    (T : BicatSquare U U' F k) (S : U ≅ C ≫ t ≫ s₁) (S' : U' ≅ C' ≫ t' ≫ s₁')
    (h : BicatSquare.IsCompatible T (BicatSquare.paste C₀ (BicatSquare.paste N₂ N₁)) S S') :
    T.hom = 𝟙 _ ⊗≫ F ◁ S'.hom ⊗≫ C₀.hom ▷ (t' ≫ s₁') ⊗≫ C ◁ N₂.hom ▷ s₁' ⊗≫
      C ◁ t ◁ N₁.hom ⊗≫ S.inv ▷ k ⊗≫ 𝟙 _ := by
  simp only [BicatSquare.IsCompatible] at h
  have h' : T.hom = F ◁ S'.hom ≫
      (BicatSquare.paste C₀ (BicatSquare.paste N₂ N₁)).hom ≫ S.inv ▷ k := by
    rw [reassoc_of% h, hom_inv_whiskerRight, Category.comp_id]
  rw [h']
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The shift of a letter in front of an insertion names the shift cell. -/
theorem eval_shiftCoevLayer (x : O) (L : List O) :
    (ElbowMove.shiftCoevLayer a b x L).eval (ElbowIsos.ofCusps φ' φ) =
      ρ_ _ ≪≫ coevHeadShift c (obj x) (nest obj L) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm) := by
  have hl : ((ElbowMove.lift a (.ofMove (.involution x b L)) :
        ElbowMove a b _ _)).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫
        (compTensorLeft (obj a) (swapHead (obj x) (obj b) (nest obj L))
            (swapHead (obj b) (obj x) (nest obj L)) ≪≫
          tensorIso (Iso.refl _) (swapHeadInvolution (obj x) (obj b) (nest obj L)) ≪≫
          tensorId (obj a) _) := by
    ext
    simp only [ElbowMove.eval, Layers.evalLift_pair, Move.eval]
    simp only [Layers.evalLift, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M))]
    simp
    erw [← HomFunctor.tensorHom₂_comp (B := M)]
    simp
    erw [← HomFunctor.tensorHom₂_comp (B := M)]
    simp
  simp only [ElbowMove.eval] at hl
  ext
  simp only [ElbowMove.shiftCoevLayer, ElbowMove.eval, hl]
  simp only [coevHeadShift, Move.eval, ElbowIsos.ofCusps, Layers.evalAppend, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, bicategoricalIso]
  bicategory

/-- With a letter in front, the interchange of a removal is the shifted move. -/
theorem eval_shiftEv (x : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    (ElbowMove.lift x (.natEv f) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.shiftEv x f).eval (ElbowIsos.ofCusps φ' φ) := by
  let F := f.eval obj (ElbowLayer.eval obj e c)
  have hπ := shiftEv_conj
    (swapHeadNat (𝟙 (obj x)) (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) F))
    (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) (swapHeadNat (𝟙 (obj x)) (𝟙 (obj b)) F))
    (evHeadNat e (tensorHom (𝟙 (obj x)) F))
    (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) (evHeadNat e F))
    (evHeadSlide e (obj x) (nest obj L)) (evHeadSlide e (obj x) (nest obj L'))
    (evHeadSlide_natural e (𝟙 (obj x)) F)
  have hT : ((ElbowMove.lift x (.natEv f)) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫
        BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) (evHeadNat e F) ≪≫
          whiskerLeftIso _ (ρ_ _).symm :=
    Layers.liftIso_square x (f := Layer.cons a (.cons b f)) (g := .of (.ev L'))
      (h := .of (.ev L)) (k := f) (evHeadNat e F)
  have hs : ((ElbowMove.lift a (.ofMove (.symm (.slide x b f)))) : ElbowMove a b _ _).eval
        (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫ BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
        (swapHeadNat (𝟙 (obj x)) (𝟙 (obj b)) F) ≪≫ whiskerLeftIso _ (ρ_ _).symm := by
    have h := Layers.liftIso_square (hom := ElbowLayer.eval obj e c) a
      (f := .cons x (.cons b f)) (g := .swap x b L')
      (h := .swap x b L) (k := .cons b (.cons x f))
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj b)) F)
    simp only [ElbowMove.eval, Move.eval, Layers.liftIso, Iso.trans_symm, Iso.symm_symm_eq,
      whiskerLeftIso, Iso.trans_assoc] at h ⊢
    exact h
  rw [hT]
  simp only [ElbowMove.eval] at hs
  simp only [ElbowMove.shiftEv, ElbowMove.eval]
  rw [hs]
  dsimp only [F] at hπ ⊢
  ext
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
    (swapHeadNat (𝟙 (obj x)) (𝟙 (obj b)) (f.eval obj (ElbowLayer.eval obj e c))) = S at hπ ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
    (evHeadNat e (f.eval obj (ElbowLayer.eval obj e c))) = T at hπ ⊢
  simp only [Move.eval, ElbowIsos.ofCusps, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  rw [hπ]
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval]
  bicategory

/-- With a letter in front, the interchange of an insertion is the shifted move. -/
theorem eval_shiftCoev (x : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    (ElbowMove.lift x (.natCoev f) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.shiftCoev x f).eval (ElbowIsos.ofCusps φ' φ) := by
  let F := f.eval obj (ElbowLayer.eval obj e c)
  have hπ := shiftCoev_conj (coevHeadNat c (tensorHom (𝟙 (obj x)) F))
    (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) (swapHeadNat (𝟙 (obj b)) (𝟙 (obj x)) F))
    (swapHeadNat (𝟙 (obj a)) (𝟙 (obj x)) (tensorHom (𝟙 (obj b)) F))
    (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) (coevHeadNat c F))
    (coevHeadShift c (obj x) (nest obj L)) (coevHeadShift c (obj x) (nest obj L'))
    (coevHeadShift_natural c (𝟙 (obj x)) F)
  have hT : ((ElbowMove.lift x (.natCoev f)) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫
        BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) (coevHeadNat c F) ≪≫
          whiskerLeftIso _ (ρ_ _).symm :=
    Layers.liftIso_square x (f := f) (g := .of (.coev L'))
      (h := .of (.coev L)) (k := Layer.cons a (.cons b f)) (coevHeadNat c F)
  have hs : ((ElbowMove.lift a (.ofMove (.slide b x f))) : ElbowMove a b _ _).eval
        (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫ (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
        (swapHeadNat (𝟙 (obj b)) (𝟙 (obj x)) F)).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm := by
    rw [← tensor_id_symm]
    exact Layers.liftIso_square a (f := .swap b x L) (g := .cons x (.cons b f))
      (h := .cons b (.cons x f)) (k := .swap b x L')
      (swapHeadNat (𝟙 (obj b)) (𝟙 (obj x)) F).symm
  rw [hT]
  simp only [ElbowMove.eval] at hs
  simp only [ElbowMove.shiftCoev, ElbowMove.eval, eval_shiftCoevLayer]
  rw [hs]
  dsimp only [F] at hπ ⊢
  ext
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
    (swapHeadNat (𝟙 (obj b)) (𝟙 (obj x)) (f.eval obj (ElbowLayer.eval obj e c))) = S at hπ ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
    (coevHeadNat c (f.eval obj (ElbowLayer.eval obj e c))) = T at hπ ⊢
  simp only [Move.eval, Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [hπ]
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval]
  bicategory

namespace PairNormal

/-- The interchange of a removal behind one more letter is compatible when it is with that letter
moved into the layer. -/
theorem IsCompatibleUnder.lift_natEv (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (n : ℕ) (x : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L')
    (ih : IsCompatibleUnder φ n
      ((ElbowMove.natEv (.cons x f)).eval (ElbowIsos.ofCusps φ' φ))) :
    IsCompatibleUnder φ n
      ((ElbowMove.lift x (.natEv f) : ElbowMove a b _ _).eval (ElbowIsos.ofCusps φ' φ)) := by
  refine cast (congrArg (IsCompatibleUnder φ n) (eval_shiftEv x f).symm) ?_
  have hE := fun y K => isRobust_slideEv (φ' := φ') H hφ hab y K n
  refine IsCompatibleUnder.trans hab n
    (IsCompatibleUnder.prepend H hφ hab n _ (IsCompatibleUnder.symm H n (hE x L'))) ?_
  refine IsCompatibleUnder.trans hab n
    (IsCompatibleUnder.append H hφ hab n ((IsRobust.symm H (hslide x a (.cons b f))) n) _) ?_
  refine IsCompatibleUnder.trans hab n
    (IsCompatibleUnder.prepend H hφ hab n _
      (IsCompatibleUnder.append H hφ hab n (((IsRobust.symm H (hslide x b f)).lift a) n) _)) ?_
  exact IsCompatibleUnder.trans hab n
    (IsCompatibleUnder.prepend H hφ hab n _ (IsCompatibleUnder.prepend H hφ hab n _ ih))
    (IsCompatibleUnder.append H hφ hab n (hE x L) _)

/-- Interchanges of removals compatible with reduction at the head are robust. -/
theorem isRobust_natEv_of_compatible (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (h : ∀ {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      Compatible φ ((ElbowMove.natEv f).eval (ElbowIsos.ofCusps φ' φ)))
    {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    IsRobust φ ((ElbowMove.natEv f).eval (ElbowIsos.ofCusps φ' φ)) := by
  intro n
  induction n generalizing L L' f with
  | zero => exact h f
  | succ n ih => exact fun x => IsCompatibleUnder.lift_natEv H hφ hab hslide n x f (ih _)

/-- Interchanges of insertions compatible with reduction at the head are robust. -/
theorem isRobust_natCoev_of_compatible (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (hinv : ∀ (x y : O) (L : List O),
      IsRobust φ ((Move.involution (G := ElbowLayer a b) x y L).eval obj
        (ElbowLayer.eval obj e c)))
    (h : ∀ {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      Compatible φ ((ElbowMove.natCoev f).eval (ElbowIsos.ofCusps φ' φ)))
    {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
    IsRobust φ ((ElbowMove.natCoev f).eval (ElbowIsos.ofCusps φ' φ)) := by
  intro n
  induction n generalizing L L' f with
  | zero => exact h f
  | succ n ih =>
    intro x
    refine cast (congrArg (IsCompatibleUnder φ n) (eval_shiftCoev x f).symm) ?_
    have hC : ∀ K, IsCompatibleUnder φ n
        ((ElbowMove.shiftCoevLayer a b x K).eval (ElbowIsos.ofCusps φ' φ)) := fun K => by
      refine IsRobust.trans hab (IsRobust.symm H (IsRobust.prepend H hφ hab _
        (IsRobust.trans hab ?_ (hinv x a (b :: K)))))
        (IsRobust.append H hφ hab (isRobust_slideCoev H hφ hab x K) _) n
      exact IsRobust.prepend H hφ hab _ (IsRobust.append H hφ hab ((hinv x b K).lift a) _)
    refine IsCompatibleUnder.trans hab n (IsCompatibleUnder.prepend H hφ hab n _ (hC L')) ?_
    refine IsCompatibleUnder.trans hab n
      (IsCompatibleUnder.append H hφ hab n (ih (.cons x f)) _) ?_
    refine IsCompatibleUnder.trans hab n
      (IsCompatibleUnder.prepend H hφ hab n _ (IsCompatibleUnder.append H hφ hab n
        ((IsRobust.symm H ((hslide b x f).lift a)) n) _)) ?_
    exact IsCompatibleUnder.trans hab n
      (IsCompatibleUnder.prepend H hφ hab n _ (IsCompatibleUnder.prepend H hφ hab n _
        ((IsRobust.symm H (hslide a x (.cons b f))) n)))
      (IsCompatibleUnder.symm H n (IsCompatibleUnder.append H hφ hab n (hC L) _))

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
