import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Robust

/-!
# A removal past a pair whose other letter is outside

Suppose that one letter of a removed pair at the head is joined by an inserted pair to the first
letter behind it. Straightening this zigzag commutes with a layer further to the right, and so
expresses the interchange of the removal with that layer by moves not interchanging two removals.

## Main definitions

* `ElbowMove.cancelSnd`: the move straightening the zigzag.
* `ElbowMove.outsideFst`, `ElbowMove.outsideSnd`: the interchange as a composite of other moves.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O}

/-- Tensoring on the left respects an identity behind a composite of two. -/
theorem compTensorLeft_pair (x : M) {p q r : M} (f : p ⟶ q) (g : q ⟶ r) :
    whiskerLeftIso (tensorHom (𝟙 x) f)
        (whiskerLeftIso (tensorHom (𝟙 x) g) (tensorId x r).symm ≪≫ compTensorLeft x g (𝟙 r)) ≪≫
        compTensorLeft x f (g ≫ 𝟙 r) =
      whiskerLeftIso _ (ρ_ _) ≪≫ compTensorLeft x f g ≪≫
        tensorIso (Iso.refl _) (whiskerLeftIso _ (ρ_ _)).symm := by
  have hg := compTensorLeft_comp_id x g
  have hn := HomFunctor.compTensorLeft_natural_right x f (ρ_ g).hom
  ext
  rw [← cancel_mono (tensorIso (Iso.refl (𝟙 x)) (whiskerLeftIso f (ρ_ g))).hom]
  change (_ ◁ (_ ◁ _ ≫ (compTensorLeft x g (𝟙 r)).hom) ≫ (compTensorLeft x f (g ≫ 𝟙 r)).hom) ≫
      tensorHom₂ (𝟙 (𝟙 x)) (f ◁ (ρ_ g).hom) =
    (_ ≫ (compTensorLeft x f g).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) (f ◁ (ρ_ g).inv)) ≫
      tensorHom₂ (𝟙 (𝟙 x)) (f ◁ (ρ_ g).hom)
  rw [Category.assoc, ← hn, ← Bicategory.whiskerLeft_comp_assoc, Category.assoc]
  erw [hg]
  rw [Category.assoc, Category.assoc, ← HomFunctor.tensorHom₂_comp]
  simp only [Category.comp_id, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, HomFunctor.tensorHom₂_id]
  rfl

/-- A letter in front of two layers. -/
theorem Layers.evalLift_pair {G : List O → List O → Type*}
    {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} (x : O) {L L' L'' : List O}
    (f : Layer G L L') (g : Layer G L' L'') :
    (Layers.cons f (.single g)).evalLift obj hom x =
      whiskerLeftIso _ (ρ_ _) ≪≫ compTensorLeft (obj x) (f.eval obj hom) (g.eval obj hom) ≪≫
        tensorIso (Iso.refl _) (whiskerLeftIso _ (ρ_ _)).symm :=
  compTensorLeft_pair _ _ _

/-- A letter in front of a square of two layers tensors the square with the identity. -/
theorem Layers.liftIso_square {G : List O → List O → Type*}
    {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} (x : O)
    {L₁ L₂ L₃ L₄ : List O} {f : Layer G L₁ L₂} {g : Layer G L₂ L₄} {h : Layer G L₁ L₃}
    {k : Layer G L₃ L₄} (σ : f.eval obj hom ≫ g.eval obj hom ≅ h.eval obj hom ≫ k.eval obj hom) :
    Layers.liftIso obj hom x (p := .cons f (.single g)) (q := .cons h (.single k))
        (whiskerLeftIso _ (ρ_ _) ≪≫ σ ≪≫ whiskerLeftIso _ (ρ_ _).symm) =
      whiskerLeftIso _ (ρ_ _) ≪≫ BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) σ ≪≫
        whiskerLeftIso _ (ρ_ _).symm := by
  simp only [Layers.liftIso, Layers.evalLift_pair]
  ext
  simp only [BicatSquare.id, unitors_equal, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  erw [← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M)),
    ← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M))]
  simp
  erw [← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M)),
    ← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M))]
  simp

/-- A pair inserted next to a second letter is straightened against the removal of that letter. -/
def ElbowMove.cancelSnd (a b : O) (L : List O) :
    ElbowMove a b
      (.cons (.of (.coev (b :: L))) (.cons (.cons a (.swap b b L)) (.single (.of (.ev (b :: L))))))
      (.nil (b :: L)) :=
  .trans
    (.prepend (.of (.coev (b :: L)))
      (.trans
        (.append (.ofMove (.symm (.involution a b (b :: L))))
          (.cons (.cons a (.swap b b L)) (.single (.of (.ev (b :: L))))))
        (.prepend (.swap a b (b :: L)) (.slideEv b L))))
    (.zigzagSnd L)

/-- The interchange behind an inserted pair whose second letter passes one letter. -/
def ElbowMove.outsideSnd {K K' : List O} (g : Layer (ElbowLayer a b) K K') :
    ElbowMove a b
      (.cons (.of (.coev (b :: K))) (.cons (.cons a (.swap b b K))
        (.cons (.cons a (.cons b (.cons b g))) (.single (.of (.ev (b :: K')))))))
      (.cons (.of (.coev (b :: K))) (.cons (.cons a (.swap b b K))
        (.cons (.of (.ev (b :: K))) (.single (.cons b g))))) :=
  .trans (.prepend (.of (.coev (b :: K)))
      (.append (.lift a (.ofMove (.slide b b g))) (.single (.of (.ev (b :: K'))))))
    (.trans
      (.append (.symm (.natCoev (.cons b g)))
        (.cons (.cons a (.swap b b K')) (.single (.of (.ev (b :: K'))))))
      (.trans (.prepend (.cons b g) (.cancelSnd a b K'))
        (.symm (.append (.cancelSnd a b K) (.single (.cons b g))))))

/-- The interchange behind an inserted pair whose first letter passes one letter. -/
def ElbowMove.outsideFst {K K' : List O} (g : Layer (ElbowLayer a b) K K') :
    ElbowMove a b
      (.cons (.cons a (.of (.coev K))) (.cons (.cons a (.swap a b K))
        (.cons (.cons a (.cons b (.cons a g))) (.single (.of (.ev (a :: K')))))))
      (.cons (.cons a (.of (.coev K))) (.cons (.cons a (.swap a b K))
        (.cons (.of (.ev (a :: K))) (.single (.cons a g))))) :=
  .trans (.prepend (.cons a (.of (.coev K)))
      (.append (.lift a (.ofMove (.slide a b g))) (.single (.of (.ev (a :: K'))))))
    (.trans
      (.append (.lift a (.symm (.natCoev g)))
        (.cons (.cons a (.swap a b K')) (.single (.of (.ev (a :: K'))))))
      (.trans (.prepend (.cons a g) (.zigzagFst K'))
        (.symm (.append (.zigzagFst K) (.single (.cons a g))))))

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- The tensor product of an inverse square with an identity is inverse. -/
theorem tensor_id_symm (x : M) {p q r t : M} {u : p ⟶ q} {v : r ⟶ t} {f : p ⟶ r} {g : q ⟶ t}
    (σ : BicatSquare u v f g) :
    BicatSquare.tensor (BicatSquare.id (𝟙 x)) σ.symm =
      (BicatSquare.tensor (BicatSquare.id (𝟙 x)) σ).symm := by
  ext
  simp [BicatSquare.id, unitors_equal]

/-- A zigzag natural in what follows carries an interchange behind it to the other moves. -/
theorem outside_conj {B : Type*} [Bicategory B] {x x' y y' w w' : B} {F : x ⟶ x'} {G : y ⟶ y'}
    {H : w ⟶ w'} {i : x ⟶ y} {i' : x' ⟶ y'} {j : y ⟶ w} {j' : y' ⟶ w'} {k : w ⟶ x}
    {k' : w' ⟶ x'} (ci : F ≫ i' ≅ i ≫ G) (sj : G ≫ j' ≅ j ≫ H) (ek : H ≫ k' ≅ k ≫ F)
    (π : i ≫ j ≫ k ≅ 𝟙 x) (π' : i' ≫ j' ≫ k' ≅ 𝟙 x')
    (hπ : BicatSquare.IsCompatible (BicatSquare.paste ci (BicatSquare.paste sj ek))
      (BicatSquare.id F) π π') :
    i ◁ j ◁ ek.hom =
      i ◁ ((α_ j H k').inv ≫ sj.inv ▷ k' ≫ (α_ G j' k').hom) ≫ (α_ i G (j' ≫ k')).inv ≫
        ci.inv ▷ (j' ≫ k') ≫ (α_ F i' (j' ≫ k')).hom ≫ F ◁ π'.hom ≫ (ρ_ F).hom ≫ (λ_ F).inv ≫
          π.inv ▷ F ≫ (α_ i (j ≫ k) F).hom ≫ i ◁ (α_ j k F).hom := by
  simp only [BicatSquare.IsCompatible] at hπ
  have h : F ◁ π'.hom ≫ (ρ_ F).hom ≫ (λ_ F).inv ≫ π.inv ▷ F =
      (BicatSquare.paste ci (BicatSquare.paste sj ek)).hom := by
    dsimp only [BicatSquare.id, Iso.trans_hom, Iso.symm_hom] at hπ
    rw [reassoc_of% hπ, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
    simp only [Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% h]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ i ◁ j ◁ ek.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ i ◁ (sj.inv ≫ sj.hom) ▷ k' ⊗≫ i ◁ j ◁ ek.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ i ◁ sj.inv ▷ k' ⊗≫ (ci.inv ≫ ci.hom) ▷ j' ▷ k' ⊗≫ i ◁ sj.hom ▷ k' ⊗≫
          i ◁ j ◁ ek.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id ci]; bicategory
    _ = _ := by bicategory

/-- The straightening move names the cancellation next to a further second letter. -/
theorem eval_cancelSnd (φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) (L : List O) :
    (ElbowMove.cancelSnd a b L).eval (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ pairCancelSnd φ (nest obj L) := by
  ext
  simp only [ElbowMove.cancelSnd, ElbowMove.eval, ElbowIsos.ofCusps, pairCancelSnd,
      Layers.evalAppend, Move.eval,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom]
  dsimp [whiskerLeftIso, whiskerRightIso, Layers.eval, Layer.eval]
  bicategory

/-- The interchange behind such a pair is the composite of the other moves. -/
theorem eval_outsideSnd (φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) {K K' : List O}
    (g : Layer (ElbowLayer a b) K K') :
    (ElbowMove.outsideSnd g).eval (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.prepend (.of (.coev (b :: K))) (.prepend (.cons a (.swap b b K))
        (.natEv (.cons b g)))).eval (ElbowIsos.ofCusps φ' φ) := by
  let F := g.eval obj (ElbowLayer.eval obj e c)
  have hπ := outside_conj (coevHeadNat c (tensorHom (𝟙 (obj b)) F))
    (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) (swapHeadNat (𝟙 (obj b)) (𝟙 (obj b)) F))
    (evHeadNat e (tensorHom (𝟙 (obj b)) F)) (pairCancelSnd φ (nest obj K))
    (pairCancelSnd φ (nest obj K')) (pairCancelSnd_natural φ F)
  have hs : ((ElbowMove.lift a (.ofMove (.slide b b g)) : ElbowMove a b _ _)).eval
        (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫ (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
        (swapHeadNat (𝟙 (obj b)) (𝟙 (obj b)) F)).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm := by
    rw [← tensor_id_symm]
    exact Layers.liftIso_square a (f := .swap b b K) (g := .cons b (.cons b g))
      (h := .cons b (.cons b g)) (k := .swap b b K')
      (swapHeadNat (𝟙 (obj b)) (𝟙 (obj b)) F).symm
  ext
  simp only [ElbowMove.eval] at hs
  simp only [ElbowMove.outsideSnd, ElbowMove.eval, eval_cancelSnd]
  rw [hs]
  dsimp only [F] at hπ ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
    (swapHeadNat (𝟙 (obj b)) (𝟙 (obj b)) (g.eval obj (ElbowLayer.eval obj e c))) = S at hπ ⊢
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  dsimp only [Layers.eval, Layer.eval] at hπ ⊢
  refine Eq.trans ?_ (Eq.trans (congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) hπ.symm) ?_)
  · dsimp only [ElbowLayer.eval, whiskerLeftIso, whiskerRightIso, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv]
    bicategory
  · dsimp only [ElbowLayer.eval, whiskerLeftIso, whiskerRightIso, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv]
    bicategory

/-- The interchange behind a pair with its first letter outside is the composite of the other
moves. -/
theorem eval_outsideFst (φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a))
    (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) {K K' : List O}
    (g : Layer (ElbowLayer a b) K K') :
    (ElbowMove.outsideFst g).eval (ElbowIsos.ofCusps φ' φ) =
      (ElbowMove.prepend (.cons a (.of (.coev K))) (.prepend (.cons a (.swap a b K))
        (.natEv (.cons a g)))).eval (ElbowIsos.ofCusps φ' φ) := by
  let F := g.eval obj (ElbowLayer.eval obj e c)
  have hπ := outside_conj (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) (coevHeadNat c F))
    (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) F))
    (evHeadNat e (tensorHom (𝟙 (obj a)) F)) (cuspFstHead φ' (nest obj K))
    (cuspFstHead φ' (nest obj K')) (cuspFstHead_natural φ' F)
  have hs : ((ElbowMove.lift a (.ofMove (.slide a b g)) : ElbowMove a b _ _)).eval
        (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫ (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
        (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) F)).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm := by
    rw [← tensor_id_symm]
    exact Layers.liftIso_square a (f := .swap a b K) (g := .cons b (.cons a g))
      (h := .cons a (.cons b g)) (k := .swap a b K')
      (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) F).symm
  have hc : ((ElbowMove.lift a (.symm (.natCoev g)) : ElbowMove a b _ _)).eval
        (ElbowIsos.ofCusps φ' φ) =
      whiskerLeftIso _ (ρ_ _) ≪≫ (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
        (coevHeadNat c F)).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm := by
    rw [← tensor_id_symm]
    have h := Layers.liftIso_square (hom := ElbowLayer.eval obj e c) a
      (f := Layer.of (ElbowLayer.coev (a := a) (b := b) K)) (g := .cons a (.cons b g))
      (h := g) (k := .of (.coev K')) (coevHeadNat c F).symm
    simp only [ElbowMove.eval, Layers.liftIso, Iso.trans_symm, Iso.symm_symm_eq,
      Iso.trans_assoc] at h ⊢
    exact h
  ext
  simp only [ElbowMove.eval] at hs hc
  simp only [ElbowMove.outsideFst, ElbowMove.eval, ElbowIsos.ofCusps]
  rw [hs, hc]
  dsimp only [F] at hπ ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
    (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (g.eval obj (ElbowLayer.eval obj e c))) = S at hπ ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
    (coevHeadNat c (g.eval obj (ElbowLayer.eval obj e c))) = C at hπ ⊢
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  dsimp only [Layers.eval, Layer.eval] at hπ ⊢
  refine Eq.trans ?_ (Eq.trans (congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) hπ.symm) ?_)
  · dsimp only [ElbowLayer.eval, whiskerLeftIso, whiskerRightIso, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv]
    bicategory
  · dsimp only [ElbowLayer.eval, whiskerLeftIso, whiskerRightIso, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv]
    bicategory

end Canon.SymmetricMonoidalBicategoryData
