import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Exchanges
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ShiftedRelated
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ShiftedLift

/-!
# Paths with at most one elbow

A path of one layer among exchanges names a shifted layer and reduces as that layer advances. Hence
a cell between two such paths is robust as soon as their shifted layers are equal along it.

## Main definitions

* `PairNormal.IsShiftedPath`: a path named by a shifted layer.

## Main results

* `PairNormal.isRobust_of_shiftedEq`: cells between equal shifted layers are robust on their paths.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)} {L L' L'' : List O}

namespace PairNormal

variable (obj e c) in
/-- A path of one layer among exchanges, named by a shifted layer. -/
inductive IsShiftedPath : ∀ {L L' : List O} (p : Layers (ElbowLayer a b) L L')
    (s : ShiftedLayer a b L L'),
    (s.eval obj e c ≅ p.eval obj (ElbowLayer.eval obj e c)) → Prop
  /-- A layer followed by exchanges. -/
  | layer {L L' L'' : List O} (f : Layer (ElbowLayer a b) L L')
      {q : Layers (ElbowLayer a b) L' L''} {u : SwapWord L' L''}
      {κ : u.eval obj ≅ q.eval obj (ElbowLayer.eval obj e c)}
      (hq : IsExchangePath obj e c q u κ) :
      IsShiftedPath (.cons f q) (f.shifted.appendWord u)
        ((f.shifted.appendWordIso obj e c u).symm ≪≫
          whiskerRightIso (f.shiftedIso obj e c).symm _ ≪≫ whiskerLeftIso _ κ)
  /-- An exchange followed by such a path. -/
  | cons {L L' L'' : List O} {f : Layer (ElbowLayer a b) L L'} {v : SwapWord L L'}
      {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)}
      (hf : IsExchangeLayer obj e c f v ι) {p : Layers (ElbowLayer a b) L' L''}
      {s : ShiftedLayer a b L' L''}
      {ι' : s.eval obj e c ≅ p.eval obj (ElbowLayer.eval obj e c)} (hp : IsShiftedPath p s ι') :
      IsShiftedPath (.cons f p) (s.prependWord v)
        ((s.prependWordIso obj e c v).symm ≪≫ whiskerRightIso ι _ ≪≫ whiskerLeftIso _ ι')
  /-- An equal shifted layer names the same path. -/
  | move {L L' : List O} {p : Layers (ElbowLayer a b) L L'} {s s' : ShiftedLayer a b L L'}
      {ι : s.eval obj e c ≅ p.eval obj (ElbowLayer.eval obj e c)} (hp : IsShiftedPath p s ι)
      {ρ : s'.eval obj e c ≅ s.eval obj e c} (h : ShiftedEq obj e c s' s ρ) :
      IsShiftedPath p s' (ρ ≪≫ ι)

/-- An advance extends along a word behind the shifted layer. -/
theorem Advances.exists_appendWord {N : PairNormal a b L} {s : ShiftedLayer a b L L'}
    {N₁ : PairNormal a b L'} {θ : N.eval obj e c ≫ s.eval obj e c ≅ N₁.eval obj e c}
    (h : Advances φ N s N₁ θ) (u : SwapWord L' L'') :
    ∃ K ψ, Advances φ N (s.appendWord u) K ψ ∧
      Related obj e c K (N₁.appendWord u)
        (ψ.symm ≪≫ whiskerLeftIso _ (s.appendWordIso obj e c u).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso θ _ ≪≫ N₁.evalAppendWord obj e c u) := by
  cases h with
  | word _ w =>
    refine ⟨_, _, .word N (.comp w u), ?_⟩
    convert Related.moveWord (obj := obj) (e := e) (c := c) (n := N.loops)
      (SwapMove.assoc N.word w u).symm using 1
    ext
    simp only [ShiftedLayer.appendWordIso, evalAppendWord, SwapMove.eval]
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  | @coev K _ _ pre post =>
    refine ⟨_, _, .coev N pre (.comp post u), ?_⟩
    convert Related.moveWord (obj := obj) (e := e) (c := c) (n := N.loops) (P := () :: N.pairs)
      (SwapMove.assoc (N.appendWord pre).addPair.word post u).symm using 1
    ext
    simp only [ShiftedLayer.appendWordIso, evalAppendWord, SwapMove.eval]
    dsimp [whiskerLeftIso, whiskerRightIso]
    calc _ = 𝟙 _ ⊗≫ ((evalAddPair obj e c (N.appendWord pre)).inv ≫
          (evalAddPair obj e c (N.appendWord pre)).hom) ▷ post.eval obj ▷ u.eval obj ⊗≫ 𝟙 _ := by
            bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  | @ev K _ _ pre post N' θ' h =>
    refine ⟨_, _, .ev N pre (.comp post u) h, ?_⟩
    convert Related.moveWord (obj := obj) (e := e) (c := c) (n := N'.loops)
      (SwapMove.assoc N'.word post u).symm using 1
    ext
    simp only [ShiftedLayer.appendWordIso, evalAppendWord, SwapMove.eval]
    dsimp [whiskerLeftIso, whiskerRightIso]
    calc _ = 𝟙 _ ⊗≫ (θ'.inv ≫ θ'.hom) ▷ post.eval obj ▷ u.eval obj ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An advance after exchanges is an advance along a word in front of the shifted layer. -/
theorem Advances.exists_prependWord (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {N : PairNormal a b L} (v : SwapWord L L') {s : ShiftedLayer a b L' L''}
    {N₁ : PairNormal a b L''}
    {θ : (N.appendWord v).eval obj e c ≫ s.eval obj e c ≅ N₁.eval obj e c}
    (h : Advances φ (N.appendWord v) s N₁ θ) :
    ∃ K ψ, Advances φ N (s.prependWord v) K ψ ∧
      Related obj e c K N₁
        (ψ.symm ≪≫ whiskerLeftIso _ (s.prependWordIso obj e c v).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (N.evalAppendWord obj e c v) _ ≪≫ θ) := by
  cases h with
  | word _ w =>
    refine ⟨_, _, .word N (.comp v w), ?_⟩
    convert Related.moveWord (obj := obj) (e := e) (c := c) (n := N.loops)
      (SwapMove.assoc N.word v w).symm using 1
    ext
    simp only [ShiftedLayer.prependWordIso, evalAppendWord, SwapMove.eval]
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  | @coev K _ _ pre post =>
    refine ⟨_, _, .coev N (.comp v pre) post, ?_⟩
    have hρ : Related obj e c (N.appendWord (.comp v pre)) ((N.appendWord v).appendWord pre) _ :=
      Related.moveWord (SwapMove.assoc N.word v pre).symm
    convert hρ.addPair.appendWord post using 1
    ext
    simp only [ShiftedLayer.prependWordIso, evalAppendWord, SwapMove.eval]
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  | @ev K _ _ pre post N' θ' h =>
    obtain ⟨N₂, θ₂, h₂⟩ := Removes.exists_of_ne (φ := φ) (e := e) (c := c) hab
      (N.appendWord (.comp v pre))
    refine ⟨_, _, .ev N (.comp v pre) post h₂, ?_⟩
    have hρ : Related obj e c (N.appendWord (.comp v pre)) ((N.appendWord v).appendWord pre) _ :=
      Related.moveWord (SwapMove.assoc N.word v pre).symm
    convert (Removes.related H hφ hρ h₂ h).appendWord post using 1
    ext
    simp only [ShiftedLayer.prependWordIso, evalAppendWord, SwapMove.eval]
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory

/-- A path named by a shifted layer reduces as that layer advances. -/
theorem IsShiftedPath.reduces (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b) :
    ∀ {L L' : List O} {p : Layers (ElbowLayer a b) L L'} {s : ShiftedLayer a b L L'}
    {ι : s.eval obj e c ≅ p.eval obj (ElbowLayer.eval obj e c)},
    IsShiftedPath obj e c p s ι → ∀ N : PairNormal a b L,
    ∃ K θ M ψ, Reduces φ N p K θ ∧ Advances φ N s M ψ ∧
      Related obj e c M K (ψ.symm ≪≫ whiskerLeftIso _ ι ≪≫ θ) := by
  intro L L' p s ι hp
  induction hp with
  | @layer L L' L'' f q u κ hq =>
    intro N
    obtain ⟨N₁, θ₁, hs⟩ := Steps.exists_of_ne (φ := φ) (e := e) (c := c) hab N f
    obtain ⟨K, θ₂, hq', hr⟩ := hq.reduces (φ := φ) N₁
    cases hs with
    | mk hA =>
      obtain ⟨M₁, ψ, hA', hr'⟩ := hA.exists_appendWord u
      refine ⟨K, _, M₁, ψ, .cons (.mk hA) hq', hA', ?_⟩
      convert hr'.trans hr using 1
      ext
      dsimp [whiskerLeftIso, whiskerRightIso]
      simp only [Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp,
        Iso.hom_inv_id_assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id]
      simp
  | @cons L L' L'' f v ι hf p s ι' hp ih =>
    intro N
    obtain ⟨K, θ, M₁, ψ, hR, hA, hr⟩ := ih (N.appendWord v)
    obtain ⟨M₂, ψ', hA', hr'⟩ := hA.exists_prependWord H hφ hab v
    refine ⟨K, _, M₂, ψ', .cons (hf.steps N) hR, hA', ?_⟩
    convert hr'.trans hr using 1
    ext
    dsimp [whiskerLeftIso, whiskerRightIso]
    simp only [Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Iso.hom_inv_id_assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id]
    simp
  | @move L L' p s s' ι hp ρ h ih =>
    intro N
    obtain ⟨K, θ, M₁, ψ, hR, hA, hr⟩ := ih N
    obtain ⟨M₂, ψ', hA'⟩ := Advances.exists_of_ne (φ := φ) (e := e) (c := c) hab N s'
    refine ⟨K, θ, M₂, ψ', hR, hA', ?_⟩
    convert (h.related H hφ hab hA' hA).trans hr using 1
    ext
    simp

/-- A path named by a shifted layer has, with a letter in front, that layer's lift. -/
theorem IsShiftedPath.lift (x : O) : ∀ {L L' : List O} {p : Layers (ElbowLayer a b) L L'}
    {s : ShiftedLayer a b L L'} {ι : s.eval obj e c ≅ p.eval obj (ElbowLayer.eval obj e c)},
    IsShiftedPath obj e c p s ι →
    IsShiftedPath obj e c (p.lift x) (s.cons x)
      ((s.consIso obj e c x).symm ≪≫ tensorIso (Iso.refl _) ι ≪≫
        (p.evalLift obj (ElbowLayer.eval obj e c) x).symm) := by
  intro L L' p s ι hp
  induction hp with
  | @layer L L' L'' f q u κ hq =>
    convert (IsShiftedPath.layer (.cons x f) (hq.lift x)).move
      (f.shifted.cons_appendWord (obj := obj) (e := e) (c := c) x u).symm using 1
    ext
    have hk := tensor_conj (obj x) (q.evalLift obj (ElbowLayer.eval obj e c) x)
      (f.shiftedIso obj e c).symm κ
    have hs := HomFunctor.tensorHom₂_comp (𝟙 (𝟙 (obj x))) (𝟙 (𝟙 (obj x)))
      (f.shifted.appendWordIso obj e c u).inv
      ((f.shiftedIso obj e c).inv ▷ u.eval obj ≫ f.eval obj (ElbowLayer.eval obj e c) ◁ κ.hom)
    rw [Category.comp_id] at hs
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_symm, Iso.symm_symm_eq,
      Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
      Iso.hom_inv_id_assoc, Layer.shiftedIso, Iso.trans_inv, comp_whiskerRight,
      hom_inv_whiskerRight_assoc, Layers.evalLift] at hk ⊢
    exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) hs).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hk)))
  | @cons L L' L'' f v ι hf p s ι' hp ih =>
    convert (IsShiftedPath.cons (.cons x hf) ih).move
      (s.cons_prependWord (obj := obj) (e := e) (c := c) x v).symm using 1
    ext
    have hk := tensor_conj (obj x) (p.evalLift obj (ElbowLayer.eval obj e c) x) ι ι'
    have hs := HomFunctor.tensorHom₂_comp (𝟙 (𝟙 (obj x))) (𝟙 (𝟙 (obj x)))
      (s.prependWordIso obj e c v).inv
      (ι.hom ▷ s.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ◁ ι'.hom)
    rw [Category.comp_id] at hs
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_symm, Iso.symm_symm_eq,
      Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.trans_inv, Bicategory.whiskerLeft_comp,
      Layers.evalLift] at hk ⊢
    erw [whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
    exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) hs).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hk)))
  | @move L L' p s s' ι hp ρ h ih =>
    convert ih.move (h.cons x) using 1
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc]
    erw [← tensor.map₂_comp_assoc]
    simp

/-- A cell between paths named by equal shifted layers is compatible with reduction, with any
letters in front. -/
theorem isRobust_of_shiftedEq (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {p q : Layers (ElbowLayer a b) L L'} {s s' : ShiftedLayer a b L L'}
    {ι : s.eval obj e c ≅ p.eval obj (ElbowLayer.eval obj e c)}
    {ι' : s'.eval obj e c ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (hp : IsShiftedPath obj e c p s ι) (hq : IsShiftedPath obj e c q s' ι')
    {ρ : s.eval obj e c ≅ s'.eval obj e c} (h : ShiftedEq obj e c s s' ρ) :
    IsRobust φ (ι.symm ≪≫ ρ ≪≫ ι') := by
  intro n
  induction n generalizing L L' p q s s' ι ι' ρ with
  | zero =>
    refine compatible_of_exists H hφ fun N => ?_
    obtain ⟨K₁, θ₁, M₁, ψ₁, h₁, a₁, r₁⟩ := hp.reduces H hφ hab N
    obtain ⟨K₂, θ₂, M₂, ψ₂, h₂, a₂, r₂⟩ := hq.reduces H hφ hab N
    refine ⟨N, _, K₁, K₂, θ₁, θ₂, Related.refl N, h₁, h₂, ?_⟩
    convert (r₁.symm H).trans ((h.related H hφ hab a₁ a₂).trans r₂) using 1
    ext
    simp
  | succ n ih =>
    intro x
    convert ih (hp.lift x) (hq.lift x) (h.cons x) using 1
    ext
    simp only [Layers.liftIso, Iso.trans_hom, Iso.trans_symm, Iso.symm_hom, Iso.symm_symm_eq,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc,
      Iso.hom_inv_id_assoc]
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    simp

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
