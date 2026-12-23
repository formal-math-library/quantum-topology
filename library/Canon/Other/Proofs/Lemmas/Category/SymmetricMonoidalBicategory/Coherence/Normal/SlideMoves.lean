import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationZigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ShiftedPath

/-!
# Moves of one elbow are robust

The naturality of an elbow at the head along an exchange, and the slide of a letter past an elbow,
relate two paths named by equal shifted layers. Hence their cells are compatible with reduction
under any letters in front.

## Main results

* `PairNormal.isRobust_natEv`, `isRobust_natCoev`: elbows past exchange layers.
* `PairNormal.isRobust_slideEv`, `isRobust_slideCoev`: letters past elbows.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- Tensoring on the left omits identities around a middle factor. -/
theorem comp₃TensorLeft_id (x : M) {p q : M} (g : p ⟶ q) :
    comp₃TensorLeft x (𝟙 p) g (𝟙 q) ≪≫ tensorIso (Iso.refl (𝟙 x)) (λ_ _ ≪≫ ρ_ g) =
      whiskerRightIso (tensorId x p) _ ≪≫ λ_ _ ≪≫ whiskerLeftIso _ (tensorId x q) ≪≫ ρ_ _ := by
  rw [comp₃TensorLeft_eq_map₃Iso, ← leftTensoring_mapId, ← leftTensoring_mapId]
  exact map₃Iso_id (SymmetricMonoidalHomomorphism.leftTensoring x) g

/-- A tensored middle factor replaced along a cell, with identities around it omitted. -/
theorem comp₃TensorLeft_id_conj (x : M) {p q : M} (g : p ⟶ q)
    {Q : tensorObj x p ⟶ tensorObj x q} (S : tensorHom (𝟙 x) g ≅ Q) :
    tensorIso (Iso.refl (𝟙 x)) ((λ_ g).symm ≪≫ whiskerLeftIso (𝟙 p) (ρ_ g).symm) ≪≫
        (comp₃TensorLeft x (𝟙 p) g (𝟙 q)).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso S _) =
      S ≪≫ (λ_ Q).symm ≪≫ whiskerLeftIso _ (ρ_ Q).symm ≪≫
        whiskerRightIso (tensorId x p).symm _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (tensorId x q).symm) := by
  have h : comp₃TensorLeft x (𝟙 p) g (𝟙 q) =
      (whiskerRightIso (tensorId x p) _ ≪≫ λ_ _ ≪≫ whiskerLeftIso _ (tensorId x q) ≪≫ ρ_ _) ≪≫
        tensorIso (Iso.refl (𝟙 x)) ((λ_ g).symm ≪≫ whiskerLeftIso (𝟙 p) (ρ_ g).symm) := by
    have hi := congrArg Iso.hom (show (λ_ (g ≫ 𝟙 q) ≪≫ ρ_ g) ≪≫
        ((λ_ g).symm ≪≫ whiskerLeftIso (𝟙 p) (ρ_ g).symm) = Iso.refl _ by
      ext
      dsimp [whiskerLeftIso]
      bicategory)
    rw [← comp₃TensorLeft_id]
    generalize comp₃TensorLeft x (𝟙 p) g (𝟙 q) = C
    ext
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.assoc] at hi ⊢
    erw [← HomFunctor.tensorHom₂_comp]
    rw [Category.comp_id, Category.assoc, hi, HomFunctor.tensorHom₂_id, Category.comp_id]
  rw [h]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 x) g ◁ (tensorId x q).inv ⊗≫
          ((tensorId x p).inv ▷ (tensorHom (𝟙 x) g ≫ tensorHom (𝟙 x) (𝟙 q)) ≫
            tensorHom (𝟙 x) (𝟙 p) ◁ S.hom ▷ tensorHom (𝟙 x) (𝟙 q)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (tensorHom (𝟙 x) g ◁ (tensorId x q).inv ≫ S.hom ▷ tensorHom (𝟙 x) (𝟙 q)) ⊗≫
          (tensorId x p).inv ▷ (Q ≫ tensorHom (𝟙 x) (𝟙 q)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ S.hom ⊗≫ (𝟙 (tensorObj x p) ◁ Q ◁ (tensorId x q).inv ≫
          (tensorId x p).inv ▷ (Q ≫ tensorHom (𝟙 x) (𝟙 q))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

section

variable {B : Type u} [Bicategory.{w, v} B] {p q q' r : B}

/-- A slide behind an elbow, read between shifted layers. -/
private theorem slideEv_conj {W₁ : p ⟶ q} {W₂ : q ⟶ q'} {E : q' ⟶ r} {Q : p ⟶ r} {T : p ⟶ p}
    {T' : r ⟶ r} (tp : T ≅ 𝟙 p) (tr : T' ≅ 𝟙 r) (S : W₁ ≫ W₂ ≫ E ≅ Q) :
    W₁ ◁ W₂ ◁ (ρ_ E).hom ≫ S.hom ≫ (ρ_ Q).inv =
      𝟙 _ ⊗≫ tp.inv ▷ (W₁ ≫ W₂ ≫ E ≫ 𝟙 r) ⊗≫ T ◁ W₁ ◁ W₂ ◁ E ◁ tr.inv ⊗≫
        T ◁ W₁ ◁ W₂ ◁ E ◁ tr.hom ⊗≫ tp.hom ▷ (W₁ ≫ W₂ ≫ E ≫ 𝟙 r) ⊗≫ S.hom ⊗≫ 𝟙 _ := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ tp.inv ▷ (W₁ ≫ W₂ ≫ E ≫ 𝟙 r) ⊗≫
          T ◁ W₁ ◁ W₂ ◁ E ◁ (tr.inv ≫ tr.hom) ⊗≫
          tp.hom ▷ (W₁ ≫ W₂ ≫ E ≫ 𝟙 r) ⊗≫ S.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (tp.inv ≫ tp.hom) ▷ (W₁ ≫ W₂ ≫ E ≫ 𝟙 r) ⊗≫ S.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

/-- The composite of a shifted slide with the cancellations of its exchanges is the slide. -/
private theorem slideCoev_conj {C : p ⟶ q} {W₁ : q ⟶ q'} {W₂ : q' ⟶ r} {C' : p ⟶ r} {V : r ⟶ q}
    {T : p ⟶ p} {T' : q ⟶ q} (tp : T ≅ 𝟙 p) (tq : T' ≅ 𝟙 q)
    (i : (W₁ ≫ W₂) ≫ V ≅ 𝟙 q) (j : V ≫ W₁ ≫ W₂ ≅ 𝟙 r) (S : C ≫ W₁ ≫ W₂ ≅ C')
    (h : i.inv ▷ (W₁ ≫ W₂) ≫ (α_ (W₁ ≫ W₂) V (W₁ ≫ W₂)).hom ≫ (W₁ ≫ W₂) ◁ j.hom =
      (λ_ (W₁ ≫ W₂)).hom ≫ (ρ_ (W₁ ≫ W₂)).inv) :
    C ◁ W₁ ◁ (ρ_ W₂).hom ≫ S.hom ≫ (ρ_ C').inv =
      𝟙 _ ⊗≫ C ◁ i.inv ▷ (W₁ ≫ W₂) ⊗≫ S.hom ▷ V ▷ (W₁ ≫ W₂) ⊗≫
        (tp.inv ▷ (C' ≫ V ≫ 𝟙 q) ≫ T ◁ C' ◁ V ◁ tq.inv) ▷ (W₁ ≫ W₂) ⊗≫
        tp.hom ▷ (C' ≫ (V ≫ T') ≫ W₁ ≫ W₂) ⊗≫ C' ◁ (V ◁ tq.hom) ▷ (W₁ ≫ W₂) ⊗≫
        C' ◁ j.hom ⊗≫ 𝟙 _ := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ C ◁ i.inv ▷ (W₁ ≫ W₂) ⊗≫ S.hom ▷ V ▷ (W₁ ≫ W₂) ⊗≫
          C' ◁ (V ◁ tq.inv) ▷ (W₁ ≫ W₂) ⊗≫ (tp.inv ≫ tp.hom) ▷ (C' ≫ (V ≫ T') ≫ W₁ ≫ W₂) ⊗≫
          C' ◁ (V ◁ tq.hom) ▷ (W₁ ≫ W₂) ⊗≫ C' ◁ j.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ C ◁ i.inv ▷ (W₁ ≫ W₂) ⊗≫ S.hom ▷ V ▷ (W₁ ≫ W₂) ⊗≫
          C' ◁ (V ◁ (tq.inv ≫ tq.hom)) ▷ (W₁ ≫ W₂) ⊗≫ C' ◁ j.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id tp]
      bicategory
    _ = 𝟙 _ ⊗≫ C ◁ i.inv ▷ (W₁ ≫ W₂) ⊗≫
          (S.hom ▷ (V ≫ W₁ ≫ W₂) ≫ C' ◁ j.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id tq]
      bicategory
    _ = 𝟙 _ ⊗≫ C ◁ (i.inv ▷ (W₁ ≫ W₂) ≫ (α_ (W₁ ≫ W₂) V (W₁ ≫ W₂)).hom ≫
          (W₁ ≫ W₂) ◁ j.hom) ⊗≫ S.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [h]
      bicategory

end

namespace PairNormal

variable {L L' : List O}

/-- A single layer is named by its shifted layer. -/
theorem IsShiftedPath.single (f : Layer (ElbowLayer a b) L L') :
    IsShiftedPath obj e c (.single f) f.shifted
      ((f.shiftedIso obj e c).symm ≪≫ (ρ_ _).symm) := by
  have hρ : ∀ s : ShiftedLayer a b L L', ShiftedEq obj e c s (s.appendWord (.id L'))
      ((ρ_ _).symm ≪≫ s.appendWordIso obj e c (.id L')) := by
    intro s
    cases s with
    | word w =>
      convert ShiftedEq.word (e := e) (c := c) (SwapMove.rightUnit w).symm using 1
      ext
      simp [ShiftedLayer.appendWordIso, SwapMove.eval]
    | ev pre post =>
      convert ShiftedEq.ev (e := e) (c := c) (SwapMove.refl pre) (SwapMove.rightUnit post).symm
        using 1
      ext
      simp only [ShiftedLayer.appendWordIso, SwapMove.eval]
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory
    | coev pre post =>
      convert ShiftedEq.coev (e := e) (c := c) (SwapMove.refl pre) (SwapMove.rightUnit post).symm
        using 1
      ext
      simp only [ShiftedLayer.appendWordIso, SwapMove.eval]
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory
  convert (IsShiftedPath.layer f (.nil L')).move (hρ f.shifted) using 1
  ext
  simp

/-- A single exchange layer is named by its word. -/
theorem IsExchangeLayer.single {f : Layer (ElbowLayer a b) L L'} {v : SwapWord L L'}
    {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)}
    (hf : IsExchangeLayer obj e c f v ι) :
    IsExchangePath obj e c (.single f) v (ι ≪≫ (ρ_ _).symm) := by
  convert (IsExchangePath.cons hf (.nil L')).move (SwapMove.rightUnit v).symm using 1
  ext
  simp [SwapMove.eval]

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}
  {φ' : SymmetricMonoidalBicategoryData.zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}

/-- The interchange of a removed pair with an exchange further to the right is robust. -/
theorem isRobust_natEv (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {f : Layer (ElbowLayer a b) L L'} {v : SwapWord L L'}
    {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)} (hf : IsExchangeLayer obj e c f v ι)
    (d : ElbowIsos obj a b e c) : IsRobust φ ((ElbowMove.natEv f).eval d) := by
  have hp := IsShiftedPath.cons ((hf.cons b).cons a)
    (IsShiftedPath.single (obj := obj) (e := e) (c := c) (.of (.ev L')))
  have hq := IsShiftedPath.layer (obj := obj) (e := e) (c := c) (.of (.ev L)) hf.single
  have h := ((ShiftedEq.ev (e := e) (c := c)
      ((SwapMove.rightUnit (.lift a (.lift b v))).trans (SwapMove.leftUnit _).symm)
      (SwapMove.refl (.id L'))).trans
    (ShiftedEq.evTransfer (obj := obj) (e := e) (c := c) (.id _) v (.id L')).symm).trans
    (ShiftedEq.ev (e := e) (c := c) (SwapMove.refl (.id _))
      ((SwapMove.rightUnit v).trans (SwapMove.leftUnit v).symm))
  convert isRobust_of_shiftedEq H hφ hab hp hq h using 1
  have hn := evHeadNat_natural e ι.hom
  simp only [BicatSquare.IsNatural] at hn
  have hn' : (evHeadNat e (f.eval obj (ElbowLayer.eval obj e c))).hom =
      (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) ι)).inv ▷ _ ≫
        (evHeadNat e (v.eval obj)).hom ≫ evHead e (nest obj L) ◁ ι.hom := by
    rw [← hn]
    exact (inv_hom_whiskerRight_assoc
      (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) ι)) _ _).symm
  ext
  simp only [ElbowMove.eval, SwapMove.eval, ShiftedLayer.prependWordIso,
    ShiftedLayer.appendWordIso, Layer.shiftedIso, ElbowLayer.shiftedIso]
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [hn']
  bicategory

/-- The interchange of an inserted pair with an exchange further to the right is robust. -/
theorem isRobust_natCoev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {f : Layer (ElbowLayer a b) L L'} {v : SwapWord L L'}
    {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)} (hf : IsExchangeLayer obj e c f v ι)
    (d : ElbowIsos obj a b e c) : IsRobust φ ((ElbowMove.natCoev f).eval d) := by
  have hp := IsShiftedPath.cons hf
    (IsShiftedPath.single (obj := obj) (e := e) (c := c) (.of (.coev L')))
  have hq := IsShiftedPath.layer (obj := obj) (e := e) (c := c) (.of (.coev L))
    ((hf.cons b).cons a).single
  have h := ((ShiftedEq.coev (e := e) (c := c)
      ((SwapMove.rightUnit v).trans (SwapMove.leftUnit v).symm) (SwapMove.refl (.id _))).trans
    (ShiftedEq.coevTransfer (obj := obj) (e := e) (c := c) (.id L) v (.id _))).trans
    (ShiftedEq.coev (e := e) (c := c) (SwapMove.refl (.id L))
      ((SwapMove.rightUnit (.lift a (.lift b v))).trans (SwapMove.leftUnit _).symm))
  convert isRobust_of_shiftedEq H hφ hab hp hq h using 1
  have hn := coevHeadNat_natural c ι.hom
  simp only [BicatSquare.IsNatural] at hn
  have hn' : (coevHeadNat c (f.eval obj (ElbowLayer.eval obj e c))).hom =
      ι.inv ▷ _ ≫ (coevHeadNat c (v.eval obj)).hom ≫ coevHead c (nest obj L) ◁
        (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) ι)).hom :=
    (inv_hom_whiskerRight_assoc ι _ _).symm.trans (congrArg (ι.inv ▷ _ ≫ ·) hn)
  ext
  simp only [ElbowMove.eval, SwapMove.eval, ShiftedLayer.prependWordIso,
    ShiftedLayer.appendWordIso, Layer.shiftedIso, ElbowLayer.shiftedIso]
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [hn']
  bicategory

/-- The slide of a letter past a removed pair is robust. -/
theorem isRobust_slideEv (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b) (x : O)
    (L : List O) : IsRobust φ ((ElbowMove.slideEv x L).eval (ElbowIsos.ofCusps φ' φ)) := by
  have hp := IsShiftedPath.cons (IsExchangeLayer.swap (e := e) (c := c) x a (b :: L))
    (IsShiftedPath.cons ((IsExchangeLayer.swap (e := e) (c := c) x b L).cons a)
      (IsShiftedPath.single (obj := obj) (e := e) (c := c) (.of (.ev (x :: L)))))
  have hq := IsShiftedPath.single (obj := obj) (e := e) (c := c) (.cons x (.of (.ev L)))
  have h := ShiftedEq.ev (e := e) (c := c)
    ((SwapMove.whiskerLeft (.swap x a (b :: L)) (SwapMove.rightUnit (.lift a (.swap x b L)))).trans
      ((SwapMove.leftUnit (.comp (.swap x a (b :: L)) (.lift a (.swap x b L)))).symm.trans
        (SwapMove.whiskerRight (SwapMove.liftId x (a :: b :: L)).symm
          (.comp (.swap x a (b :: L)) (.lift a (.swap x b L))))))
    (SwapMove.liftId x L).symm
  convert isRobust_of_shiftedEq H hφ hab hp hq h using 1
  have hc := comp₃TensorLeft_id_conj (obj x) (evHead e (nest obj L))
    (evHeadSlide e (obj x) (nest obj L)).symm
  have hc' : (Layer.cons x (.of (ElbowLayer.ev (a := a) (b := b) L))).shiftedIso obj e c =
      (tensorIso (Iso.refl (𝟙 (obj x))) ((λ_ _).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm) ≪≫
        (comp₃TensorLeft (obj x) _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerRightIso
          (evHeadSlide e (obj x) (nest obj L)).symm _)) ≪⊗≫
        Iso.refl (((ShiftedLayer.ev (.id (a :: b :: L)) (.id L)).cons x).eval obj e c) := by
    ext
    simp only [Layer.shiftedIso, ElbowLayer.shiftedIso, ShiftedLayer.consIso]
    dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
    bicategory
  rw [hc', hc]
  have hi : ∀ {y z : M} (g : y ⟶ z), tensor.map₂ (Prod.mkHom (𝟙 (𝟙 (obj a))) (𝟙 g)) =
      𝟙 (tensorHom (𝟙 (obj a)) g) := fun g => HomFunctor.tensorHom₂_id _ g
  ext
  simp only [ElbowMove.eval, SwapMove.eval, ShiftedLayer.prependWordIso, Layer.shiftedIso,
    ElbowLayer.shiftedIso, ElbowIsos.ofCusps, Iso.trans_hom, Iso.trans_symm, Iso.symm_hom,
    Iso.symm_symm_eq, Iso.refl_hom, Iso.refl_symm, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv,
    bicategoricalIsoComp, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv]
  simp only [hi, id_whiskerRight]
  refine Eq.trans (slideEv_conj (tensorId (obj x) (nest obj (a :: b :: L)))
    (tensorId (obj x) (nest obj L)) (evHeadSlide e (obj x) (nest obj L))) ?_
  bicategory

/-- The slide of a letter past an inserted pair is robust. -/
theorem isRobust_slideCoev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b) (x : O)
    (L : List O) : IsRobust φ ((ElbowMove.slideCoev x L).eval (ElbowIsos.ofCusps φ' φ)) := by
  have hp := IsShiftedPath.layer (obj := obj) (e := e) (c := c) (.cons x (.of (.coev L)))
    (IsExchangePath.cons (IsExchangeLayer.swap (e := e) (c := c) x a (b :: L))
      ((IsExchangeLayer.swap (e := e) (c := c) x b L).cons a).single)
  have hq := IsShiftedPath.single (obj := obj) (e := e) (c := c) (.of (.coev (x :: L)))
  let W : SwapWord (x :: a :: b :: L) (a :: b :: x :: L) :=
    .comp (.swap x a (b :: L)) (.lift a (.swap x b L))
  let W' : SwapWord (a :: b :: x :: L) (x :: a :: b :: L) :=
    .comp (.lift a (.swap b x L)) (.swap a x (b :: L))
  let mW : SwapMove (.comp W W') (.id _) :=
    (SwapMove.assoc _ _ _).trans
      ((SwapMove.whiskerLeft _ ((SwapMove.assoc _ _ _).symm.trans
        ((SwapMove.whiskerRight ((SwapMove.liftComp a (.swap x b L) (.swap b x L)).trans
            ((SwapMove.lift a (SwapMove.involution x b L)).trans (SwapMove.liftId a _))) _).trans
          (SwapMove.leftUnit _)))).trans (SwapMove.involution x a (b :: L)))
  let mW' : SwapMove (.comp W' W) (.id _) :=
    (SwapMove.assoc _ _ _).trans
      ((SwapMove.whiskerLeft _ ((SwapMove.assoc _ _ _).symm.trans
        ((SwapMove.whiskerRight (SwapMove.involution a x (b :: L)) _).trans
          (SwapMove.leftUnit _)))).trans
        ((SwapMove.liftComp a (.swap b x L) (.swap x b L)).trans
          ((SwapMove.lift a (SwapMove.involution b x L)).trans (SwapMove.liftId a _))))
  have h := ShiftedEq.coev (e := e) (c := c) (SwapMove.liftId x L)
    ((SwapMove.whiskerRight ((SwapMove.whiskerLeft W' (SwapMove.liftId x (a :: b :: L))).trans
      (SwapMove.rightUnit _)) W).trans mW')
  convert isRobust_of_shiftedEq H hφ hab hp hq h using 1
  have hshift : coevHeadShift c (obj x) (nest obj L) =
      (ρ_ _).symm ≪≫ whiskerLeftIso _ (mW.eval obj).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadSlide c (obj x) (nest obj L)) _ := by
    ext
    simp only [coevHeadShift, mW, SwapMove.eval]
    dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
    bicategory
  have ht := congrArg Iso.hom (H.thin
    ((SwapMove.whiskerRight mW.symm W).trans
      ((SwapMove.assoc W W' W).trans (SwapMove.whiskerLeft W mW')))
    ((SwapMove.leftUnit W).trans (SwapMove.rightUnit W).symm))
  have hc := comp₃TensorLeft_id_conj (obj x) (coevHead c (nest obj L))
    (coevHeadShift c (obj x) (nest obj L))
  have hc' : (Layer.cons x (.of (ElbowLayer.coev (a := a) (b := b) L))).shiftedIso obj e c =
      (tensorIso (Iso.refl (𝟙 (obj x))) ((λ_ _).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm) ≪≫
        (comp₃TensorLeft (obj x) _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerRightIso
          (coevHeadShift c (obj x) (nest obj L)) _)) ≪⊗≫
        Iso.refl (((ShiftedLayer.coev (.id L) (.id (a :: b :: L))).cons x).eval obj e c) := by
    ext
    simp only [Layer.shiftedIso, ElbowLayer.shiftedIso, ShiftedLayer.consIso]
    dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
    bicategory
  rw [hc', hc, hshift]
  have hi : ∀ {y z : M} (g : y ⟶ z), tensor.map₂ (Prod.mkHom (𝟙 (𝟙 (obj a))) (𝟙 g)) =
      𝟙 (tensorHom (𝟙 (obj a)) g) := fun g => HomFunctor.tensorHom₂_id _ g
  ext
  refine Eq.trans (slideCoev_conj (tensorId (obj x) (nest obj L))
    (tensorId (obj x) (nest obj (a :: b :: L))) (mW.eval obj) (mW'.eval obj)
    (coevHeadSlide c (obj x) (nest obj L)) ht) ?_
  simp only [SwapMove.eval, ShiftedLayer.appendWordIso, Layer.shiftedIso,
    ElbowLayer.shiftedIso, Iso.trans_hom, Iso.trans_symm, Iso.symm_hom,
    Iso.symm_symm_eq, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv,
    bicategoricalIsoComp, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    id_whiskerRight, W, W']
  simp only [hi]
  bicategory

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
