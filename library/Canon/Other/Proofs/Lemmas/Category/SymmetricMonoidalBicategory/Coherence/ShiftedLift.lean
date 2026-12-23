import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Slide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ShiftedMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorLeftThree

/-!
# Letters in front of equal shifted layers

A letter put in front of equal shifted layers gives equal shifted layers, and commutes with words
absorbed on either side.

## Main results

* `ShiftedEq.cons`: equal shifted layers stay equal with a letter in front.
* `ShiftedLayer.cons_prependWord`, `ShiftedLayer.cons_appendWord`: words are absorbed in either
  order.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L L' : List O}

/-- A letter in front of a word carried past a removed pair. -/
theorem ShiftedEq.cons_evTransfer (x : O) {K K' : List O} (pre : SwapWord L (a :: b :: K))
    (v : SwapWord K K') (post : SwapWord K' L') :
    ShiftedEq obj e c ((ShiftedLayer.ev pre (SwapWord.comp v post)).cons x)
      ((ShiftedLayer.ev (SwapWord.comp pre (.lift a (.lift b v))) post).cons x)
      ((((ShiftedLayer.ev pre (SwapWord.comp v post)).consIso obj e c x).symm ≪≫
        tensorIso (Iso.refl _) (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (evHeadNat e (v.eval obj)).symm _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
        (ShiftedLayer.ev (SwapWord.comp pre (.lift a (.lift b v))) post).consIso obj e c x)) := by
  obtain ⟨k, hk⟩ := (isMoveSquare_swap (obj := obj) x a (.lift b v)).paste
    ((isMoveSquare_swap (obj := obj) x b v).lift a)
  convert ((ShiftedEq.ev (e := e) (c := c) (SwapMove.refl _)
      (SwapMove.liftComp x v post).symm).trans
    (ShiftedEq.evTransfer (e := e) (c := c)
      (.comp (.lift x pre) (.comp (.swap x a (b :: K)) (.lift a (.swap x b K))))
      (.lift x v) (.lift x post))).trans
    (ShiftedEq.ev (.trans (.assoc _ _ _) (.trans (.whiskerLeft _ k)
      (.trans (.symm (.assoc _ _ _))
        (.whiskerRight (.liftComp x pre (.lift a (.lift b v))) _)))) (SwapMove.refl _)) using 1
  have hn : tensorHom (𝟙 (obj x)) ((SwapWord.lift a (SwapWord.lift b v)).eval obj) ◁
        ((evHeadSlide e (obj x) (nest obj K')).symm ≪≫ (α_ _ _ _).symm).hom ≫
        (BicatSquare.paste
          (BicatSquare.paste (swapHeadNat (𝟙 (obj x)) (𝟙 (obj a)) ((SwapWord.lift b v).eval obj))
            (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
              (swapHeadNat (𝟙 (obj x)) (𝟙 (obj b)) (v.eval obj))))
          (evHeadNat e ((SwapWord.lift x v).eval obj))).hom =
      (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) (evHeadNat e (v.eval obj))).hom ≫
        ((evHeadSlide e (obj x) (nest obj K)).symm ≪≫ (α_ _ _ _).symm).hom ▷ _ :=
    ((evHeadSlide_natural e (𝟙 (obj x)) (v.eval obj)).symm.trans
      (BicatSquare.isCompatible_paste_assoc _ _ _).symm)
  have h := congrArg (fun i =>
      Iso.refl (((ShiftedLayer.ev pre (SwapWord.comp v post)).cons x).eval obj e c) ≪⊗≫ i ≪⊗≫
        Iso.refl (((ShiftedLayer.ev (SwapWord.comp pre (.lift a (.lift b v))) post).cons
          x).eval obj e c))
    (transfer_middle _ _ _ _ _ _ _ _ _ _
      (comp₃TensorLeft_transfer (obj x) (f := pre.eval obj) (h := post.eval obj)
        (evHeadNat e (v.eval obj))) hn)
  refine Eq.trans ?_ (h.trans ?_)
  all_goals
    ext
    simp only [ShiftedLayer.consIso, SwapMove.eval, hk, bicategoricalIsoComp,
      Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    simp only [whiskerLeftIso, whiskerRightIso, Functor.mapIso_inv, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, Iso.refl_inv]
    bicategory

/-- A letter in front of a word carried past an inserted pair. -/
theorem ShiftedEq.cons_coevTransfer (x : O) {K K' : List O} (pre : SwapWord L K)
    (v : SwapWord K K') (post : SwapWord (a :: b :: K') L') :
    ShiftedEq obj e c ((ShiftedLayer.coev pre (SwapWord.comp (.lift a (.lift b v)) post)).cons x)
      ((ShiftedLayer.coev (SwapWord.comp pre v) post).cons x)
      ((((ShiftedLayer.coev pre
            (SwapWord.comp (.lift a (.lift b v)) post)).consIso obj e c x).symm ≪≫
        tensorIso (Iso.refl _) (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (coevHeadNat c (v.eval obj)).symm _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
        (ShiftedLayer.coev (SwapWord.comp pre v) post).consIso obj e c x)) := by
  obtain ⟨k, hk⟩ := ((isMoveSquare_swap (obj := obj) b x v).lift a).paste
    (isMoveSquare_swap (obj := obj) a x (.lift b v))
  convert ((ShiftedEq.coev (e := e) (c := c) (SwapMove.refl _)
      (.trans (.whiskerLeft (.comp (.lift a (.swap b x K)) (.swap a x (b :: K)))
          (SwapMove.liftComp x (.lift a (.lift b v)) post).symm)
        (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight k _) (.assoc _ _ _))))).trans
    (ShiftedEq.coevTransfer (e := e) (c := c) (.lift x pre) (.lift x v)
      (.comp (.comp (.lift a (.swap b x K')) (.swap a x (b :: K'))) (.lift x post))).symm).trans
    (ShiftedEq.coev (SwapMove.liftComp x pre v) (SwapMove.refl _)) using 1
  have hn : tensorHom (𝟙 (obj x)) (v.eval obj) ◁ (coevHeadShift c (obj x) (nest obj K')).hom ≫
        (BicatSquare.paste (coevHeadNat c ((SwapWord.lift x v).eval obj))
          (BicatSquare.paste
            (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
              (swapHeadNat (𝟙 (obj b)) (𝟙 (obj x)) (v.eval obj)))
            (swapHeadNat (𝟙 (obj a)) (𝟙 (obj x)) ((SwapWord.lift b v).eval obj)))).hom =
      (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) (coevHeadNat c (v.eval obj))).hom ≫
        (coevHeadShift c (obj x) (nest obj K)).hom ▷ _ :=
    coevHeadShift_natural c (𝟙 (obj x)) (v.eval obj)
  have h := congrArg (fun i =>
      Iso.refl (((ShiftedLayer.coev pre
        (SwapWord.comp (.lift a (.lift b v)) post)).cons x).eval obj e c) ≪⊗≫ i ≪⊗≫
        Iso.refl (((ShiftedLayer.coev (SwapWord.comp pre v) post).cons x).eval obj e c))
    (transfer_middle _ _ _ _ _ _ _ _ _ _
      (comp₃TensorLeft_transfer (obj x) (f := pre.eval obj) (h := post.eval obj)
        (coevHeadNat c (v.eval obj))) hn)
  refine Eq.trans ?_ (h.trans ?_)
  all_goals
    ext
    simp only [ShiftedLayer.consIso, SwapMove.eval, hk, bicategoricalIsoComp, Iso.trans_hom,
      Iso.symm_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    simp only [whiskerLeftIso, whiskerRightIso, Functor.mapIso_inv, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, Iso.refl_inv]
    bicategory

/-- Equal shifted layers stay equal with a letter in front. -/
theorem ShiftedEq.cons (x : O) : ∀ {L L' : List O} {s s' : ShiftedLayer a b L L'}
    {ρ : s.eval obj e c ≅ s'.eval obj e c}, ShiftedEq obj e c s s' ρ →
    ShiftedEq obj e c (s.cons x) (s'.cons x)
      ((s.consIso obj e c x).symm ≪≫ tensorIso (Iso.refl _) ρ ≪≫ s'.consIso obj e c x) := by
  intro L L' s s' ρ h
  induction h with
  | word m =>
    convert ShiftedEq.word (e := e) (c := c) (SwapMove.lift x m) using 1
    ext
    simp [ShiftedLayer.consIso, SwapMove.eval]
  | @ev K L' pre pre' post post' m n =>
    convert ShiftedEq.ev (e := e) (c := c)
      (SwapMove.whiskerRight (SwapMove.lift x m)
        (.comp (.swap x a (b :: K)) (.lift a (.swap x b K))))
      (SwapMove.lift x n) using 1
    have h := congrArg (fun i =>
        Iso.refl (((ShiftedLayer.ev pre post).cons x).eval obj e c) ≪⊗≫ i ≪⊗≫
          Iso.refl (((ShiftedLayer.ev pre' post').cons x).eval obj e c))
      (conj_middle (evHeadSlide e (obj x) (nest obj K)).symm _ _ _ _ _
        (comp₃TensorLeft_natural (obj x) (evHead e (nest obj K)) (m.eval obj) (n.eval obj)))
    refine Eq.trans ?_ (h.trans ?_)
    all_goals
      ext
      dsimp [ShiftedLayer.consIso, SwapMove.eval, bicategoricalIsoComp, bicategoricalIso,
        whiskerLeftIso, whiskerRightIso]
      bicategory
  | @coev K L' pre pre' post post' m n =>
    convert ShiftedEq.coev (e := e) (c := c) (SwapMove.lift x m)
      (SwapMove.whiskerLeft (.comp (.lift a (.swap b x K)) (.swap a x (b :: K)))
        (SwapMove.lift x n)) using 1
    have h := congrArg (fun i =>
        Iso.refl (((ShiftedLayer.coev pre post).cons x).eval obj e c) ≪⊗≫ i ≪⊗≫
          Iso.refl (((ShiftedLayer.coev pre' post').cons x).eval obj e c))
      (conj_middle (coevHeadShift c (obj x) (nest obj K)) _ _ _ _ _
        (comp₃TensorLeft_natural (obj x) (coevHead c (nest obj K)) (m.eval obj) (n.eval obj)))
    refine Eq.trans ?_ (h.trans ?_)
    all_goals
      ext
      dsimp [ShiftedLayer.consIso, SwapMove.eval, bicategoricalIsoComp, bicategoricalIso,
        whiskerLeftIso, whiskerRightIso]
      bicategory
  | @evTransfer K K' L' pre v post => exact ShiftedEq.cons_evTransfer x pre v post
  | @coevTransfer K K' L' pre v post =>
    convert (ShiftedEq.cons_coevTransfer x pre v post).symm using 1
    ext
    simp
  | @symm L' s s' ρ h ih =>
    convert ih.symm using 1
    ext
    simp
  | @trans L' s s' s'' ρ ρ' h h' ih ih' =>
    convert ih.trans ih' using 1
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc]
    erw [← tensor.map₂_comp_assoc]
    simp

/-- A letter in front commutes with a word in front. -/
theorem ShiftedLayer.cons_prependWord (x : O) {L₀ : List O} (u : SwapWord L₀ L)
    (s : ShiftedLayer a b L L') :
    ShiftedEq obj e c ((s.cons x).prependWord (.lift x u)) ((s.prependWord u).cons x)
      (((s.cons x).prependWordIso obj e c (.lift x u)).symm ≪≫
        whiskerLeftIso _ (s.consIso obj e c x).symm ≪≫ compTensorLeft (obj x) _ _ ≪≫
        tensorIso (Iso.refl _) (s.prependWordIso obj e c u) ≪≫
        (s.prependWord u).consIso obj e c x) := by
  cases s with
  | word w =>
    convert ShiftedEq.word (e := e) (c := c) (SwapMove.liftComp x u w) using 1
    ext
    simp [ShiftedLayer.consIso, ShiftedLayer.prependWordIso, SwapMove.eval]
    erw [← tensor.map₂_comp]
    simp
  | @ev K _ pre post =>
    convert ShiftedEq.ev (e := e) (c := c)
      ((SwapMove.assoc _ _ (.comp (.swap x a (b :: K)) (.lift a (.swap x b K)))).symm.trans
        (SwapMove.whiskerRight (SwapMove.liftComp x u pre) _))
      (SwapMove.refl (.lift x post)) using 1
    have h := congrArg (fun i =>
        Iso.refl ((((ShiftedLayer.ev pre post).cons x).prependWord (.lift x u)).eval obj e c) ≪⊗≫
          i ≪⊗≫ Iso.refl ((((ShiftedLayer.ev pre post).prependWord u).cons x).eval obj e c))
      (prepend_middle (evHeadSlide e (obj x) (nest obj K)).symm _ _ _ _ _
        (comp₃TensorLeft_prepend (obj x) (u.eval obj) (pre.eval obj) (evHead e (nest obj K))
          (post.eval obj)))
    refine Eq.trans ?_ (h.trans ?_)
    all_goals
      ext
      dsimp [ShiftedLayer.consIso, ShiftedLayer.prependWordIso, SwapMove.eval,
        bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
      bicategory
  | @coev K _ pre post =>
    convert ShiftedEq.coev (e := e) (c := c) (SwapMove.liftComp x u pre)
      (SwapMove.refl (.comp (.comp (.lift a (.swap b x K)) (.swap a x (b :: K))) (.lift x post)))
      using 1
    have h := congrArg (fun i =>
        Iso.refl ((((ShiftedLayer.coev pre post).cons x).prependWord (.lift x u)).eval obj e c) ≪⊗≫
          i ≪⊗≫ Iso.refl ((((ShiftedLayer.coev pre post).prependWord u).cons x).eval obj e c))
      (prepend_middle (coevHeadShift c (obj x) (nest obj K)) _ _ _ _ _
        (comp₃TensorLeft_prepend (obj x) (u.eval obj) (pre.eval obj) (coevHead c (nest obj K))
          (post.eval obj)))
    refine Eq.trans ?_ (h.trans ?_)
    all_goals
      ext
      dsimp [ShiftedLayer.consIso, ShiftedLayer.prependWordIso, SwapMove.eval,
        bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
      bicategory

/-- A letter in front commutes with a word behind. -/
theorem ShiftedLayer.cons_appendWord (x : O) {L'' : List O} (u : SwapWord L' L'')
    (s : ShiftedLayer a b L L') :
    ShiftedEq obj e c ((s.cons x).appendWord (.lift x u)) ((s.appendWord u).cons x)
      (((s.cons x).appendWordIso obj e c (.lift x u)).symm ≪≫
        whiskerRightIso (s.consIso obj e c x).symm _ ≪≫ compTensorLeft (obj x) _ _ ≪≫
        tensorIso (Iso.refl _) (s.appendWordIso obj e c u) ≪≫
        (s.appendWord u).consIso obj e c x) := by
  cases s with
  | word w =>
    convert ShiftedEq.word (e := e) (c := c) (SwapMove.liftComp x w u) using 1
    ext
    simp [ShiftedLayer.consIso, ShiftedLayer.appendWordIso, SwapMove.eval]
    erw [← tensor.map₂_comp]
    simp
  | @ev K _ pre post =>
    convert ShiftedEq.ev (e := e) (c := c)
      (SwapMove.refl (.comp (.lift x pre) (.comp (.swap x a (b :: K)) (.lift a (.swap x b K)))))
      (SwapMove.liftComp x post u) using 1
    have h := congrArg (fun i =>
        Iso.refl ((((ShiftedLayer.ev pre post).cons x).appendWord (.lift x u)).eval obj e c) ≪⊗≫
          i ≪⊗≫ Iso.refl ((((ShiftedLayer.ev pre post).appendWord u).cons x).eval obj e c))
      (append_middle (evHeadSlide e (obj x) (nest obj K)).symm _ _ _ _ _
        (comp₃TensorLeft_append (obj x) (pre.eval obj) (evHead e (nest obj K)) (post.eval obj)
          (u.eval obj)))
    refine Eq.trans ?_ (h.trans ?_)
    all_goals
      ext
      dsimp [ShiftedLayer.consIso, ShiftedLayer.appendWordIso, SwapMove.eval,
        bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
      bicategory
  | @coev K _ pre post =>
    convert ShiftedEq.coev (e := e) (c := c) (SwapMove.refl (.lift x pre))
      ((SwapMove.assoc (.comp (.lift a (.swap b x K)) (.swap a x (b :: K))) _ _).trans
        (SwapMove.whiskerLeft _ (SwapMove.liftComp x post u))) using 1
    have h := congrArg (fun i =>
        Iso.refl ((((ShiftedLayer.coev pre post).cons x).appendWord (.lift x u)).eval obj e c) ≪⊗≫
          i ≪⊗≫ Iso.refl ((((ShiftedLayer.coev pre post).appendWord u).cons x).eval obj e c))
      (append_middle (coevHeadShift c (obj x) (nest obj K)) _ _ _ _ _
        (comp₃TensorLeft_append (obj x) (pre.eval obj) (coevHead c (nest obj K)) (post.eval obj)
          (u.eval obj)))
    refine Eq.trans ?_ (h.trans ?_)
    all_goals
      ext
      dsimp [ShiftedLayer.consIso, ShiftedLayer.appendWordIso, SwapMove.eval,
        bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
      bicategory

end Canon.SymmetricMonoidalBicategoryData
