import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Cancellation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Partners
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Related
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Shifted

/-!
# Reduction of paths to normal forms

A normal form followed by a layer has a normal form: exchanges and insertions are absorbed, and a
removed pair closes a circle or cancels against the two pairs of its letters. For letters `a ≠ b`
every path from a normal form reduces to one.

## Main definitions

* `PairNormal.evalCancel`: the cancellation step, as an invertible 2-cell.
* `PairNormal.Removes`, `PairNormal.Advances`, `PairNormal.Steps`, `PairNormal.Reduces`: a normal
  form followed by a removal, a shifted layer, a layer, a path reduces to another by a given cell.

## Main results

* `PairNormal.Reduces.exists_of_ne`: every path from a normal form reduces.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

namespace PairNormal

/-- Two pairs crossed at the front, as a normal form. -/
@[reducible]
def crossed (n : ℕ) (P : List Unit) {L : List O} (r : SwapWord (a :: b :: pairList a b P) L) :
    PairNormal a b (a :: b :: L) :=
  ⟨n, () :: () :: P, .comp (pairCross a b (pairList a b P)) (.lift a (.lift b r))⟩

variable (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b))

/-- Two crossed pairs of which one is removed are one pair. -/
def evalCancel (n : ℕ) (P : List Unit) {L : List O}
    (r : SwapWord (a :: b :: pairList a b P) L) :
    (crossed n P r).eval obj e c ≫ evHead e (nest obj L) ≅
      (⟨n, () :: P, r⟩ : PairNormal a b L).eval obj e c :=
  α_ _ _ _ ≪≫ whiskerLeftIso (endoPow (c ≫ e) n)
    (α_ _ _ _ ≪≫ whiskerLeftIso (pairsHom obj c (() :: () :: P))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (evHeadNat e (r.eval obj)) ≪≫ (α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso
        (α_ (pairsHom obj c (() :: P)) (coevHead c (nest obj (a :: b :: pairList a b P))) _ ≪≫
          whiskerLeftIso _ (pairCancel φ (nest obj (pairList a b P))) ≪≫ ρ_ _)
        (r.eval obj))

/-- A normal form followed by the removal of the pair at the head reduces to another. -/
inductive Removes : ∀ {L : List O} (N : PairNormal a b (a :: b :: L)) (N' : PairNormal a b L),
    (N.eval obj e c ≫ evHead e (nest obj L) ≅ N'.eval obj e c) → Prop
  /-- The letters belong to one pair, which closes a circle. -/
  | close {L : List O} {N : PairNormal a b (a :: b :: L)} {K : PairNormal a b L}
      {θ : N.eval obj e c ≅ K.addPair.eval obj e c} (h : Related obj e c N K.addPair θ) :
      Removes N K.addLoop (whiskerRightIso θ _ ≪≫ K.evalClosePair obj e c)
  /-- The letters belong to two pairs, which cancel to one. -/
  | cancel {L : List O} {N : PairNormal a b (a :: b :: L)} {n : ℕ} {P : List Unit}
      {r : SwapWord (a :: b :: pairList a b P) L}
      {θ : N.eval obj e c ≅ (crossed n P r).eval obj e c}
      (h : Related obj e c N (crossed n P r) θ) :
      Removes N ⟨n, () :: P, r⟩ (whiskerRightIso θ _ ≪≫ evalCancel φ n P r)

/-- A normal form followed by a shifted layer reduces to another. -/
inductive Advances : ∀ {L L' : List O} (N : PairNormal a b L) (s : ShiftedLayer a b L L')
    (N' : PairNormal a b L'), (N.eval obj e c ≫ s.eval obj e c ≅ N'.eval obj e c) → Prop
  /-- Exchanges are appended. -/
  | word {L L' : List O} (N : PairNormal a b L) (w : SwapWord L L') :
      Advances N (.word w) (N.appendWord w) (N.evalAppendWord obj e c w)
  /-- A pair is inserted. -/
  | coev {L K L' : List O} (N : PairNormal a b L) (pre : SwapWord L K)
      (post : SwapWord (a :: b :: K) L') :
      Advances N (.coev pre post) ((N.appendWord pre).addPair.appendWord post)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (N.evalAppendWord obj e c pre) _ ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso ((N.appendWord pre).evalAddPair obj e c) _ ≪≫
          (N.appendWord pre).addPair.evalAppendWord obj e c post)
  /-- A pair is removed. -/
  | ev {L K L' : List O} (N : PairNormal a b L) (pre : SwapWord L (a :: b :: K))
      (post : SwapWord K L') {N' : PairNormal a b K}
      {θ : (N.appendWord pre).eval obj e c ≫ evHead e (nest obj K) ≅ N'.eval obj e c}
      (h : Removes φ (N.appendWord pre) N' θ) :
      Advances N (.ev pre post) (N'.appendWord post)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (N.evalAppendWord obj e c pre) _ ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso θ _ ≪≫ N'.evalAppendWord obj e c post)

/-- A normal form followed by a layer reduces to another. -/
inductive Steps : ∀ {L L' : List O} (N : PairNormal a b L) (f : Layer (ElbowLayer a b) L L')
    (N' : PairNormal a b L'),
    (N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c) → Prop
  /-- The layer is shifted to the head. -/
  | mk {L L' : List O} {N : PairNormal a b L} {f : Layer (ElbowLayer a b) L L'}
      {N' : PairNormal a b L'} {θ : N.eval obj e c ≫ f.shifted.eval obj e c ≅ N'.eval obj e c}
      (h : Advances φ N f.shifted N' θ) :
      Steps N f N' (whiskerLeftIso _ (f.shiftedIso obj e c) ≪≫ θ)

/-- A normal form followed by a path reduces to another. -/
inductive Reduces : ∀ {L L' : List O} (N : PairNormal a b L)
    (p : Layers (ElbowLayer a b) L L') (N' : PairNormal a b L'),
    (N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c) → Prop
  /-- The empty path. -/
  | nil {L : List O} (N : PairNormal a b L) : Reduces N (.nil L) N (ρ_ _)
  /-- A layer and a path. -/
  | cons {L L' L'' : List O} {N : PairNormal a b L} {f : Layer (ElbowLayer a b) L L'}
      {p : Layers (ElbowLayer a b) L' L''} {N' : PairNormal a b L'} {N'' : PairNormal a b L''}
      {θ : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ N'.eval obj e c}
      {θ' : N'.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ N''.eval obj e c}
      (h : Steps φ N f N' θ) (h' : Reduces N' p N'' θ') :
      Reduces N (.cons f p) N'' ((α_ _ _ _).symm ≪≫ whiskerRightIso θ _ ≪≫ θ')

variable {φ}

/-- With distinct letters, a removal from any normal form reduces. -/
theorem Removes.exists_of_ne (hab : a ≠ b) {L : List O} (N : PairNormal a b (a :: b :: L)) :
    ∃ N' θ, Removes (e := e) (c := c) φ N N' θ := by
  obtain ⟨n, P, w⟩ := N
  rcases w.exists_partners hab with ⟨P', g, r, ⟨m⟩⟩ | ⟨P', g, r, ⟨m⟩⟩
  · exact ⟨_, _, .close (K := ⟨n, P', r⟩) (.mk (.refl n) g m)⟩
  · exact ⟨_, _, .cancel (.mk (.refl n) g m)⟩

/-- With distinct letters, a layer from any normal form reduces. -/
theorem Steps.exists_of_ne (hab : a ≠ b) {L L' : List O} (N : PairNormal a b L)
    (f : Layer (ElbowLayer a b) L L') : ∃ N' θ, Steps (e := e) (c := c) φ N f N' θ := by
  suffices ∃ N' θ, Advances (e := e) (c := c) φ N f.shifted N' θ from
    let ⟨N', _, h⟩ := this
    ⟨N', _, .mk h⟩
  generalize f.shifted = s
  cases s with
  | word w => exact ⟨_, _, .word N w⟩
  | coev pre post => exact ⟨_, _, .coev N pre post⟩
  | ev pre post =>
    obtain ⟨N', θ, h⟩ := Removes.exists_of_ne (φ := φ) hab (N.appendWord pre)
    exact ⟨_, _, .ev N pre post h⟩

/-- With distinct letters, every path from a normal form reduces. -/
theorem Reduces.exists_of_ne (hab : a ≠ b) : ∀ {L L' : List O} (N : PairNormal a b L)
    (p : Layers (ElbowLayer a b) L L'), ∃ N' θ, Reduces (e := e) (c := c) φ N p N' θ
  | _, _, N, .nil _ => ⟨N, _, .nil N⟩
  | _, _, N, .cons f p => by
    obtain ⟨N', θ, h⟩ := Steps.exists_of_ne (φ := φ) hab N f
    obtain ⟨N'', θ', h'⟩ := Reduces.exists_of_ne hab N' p
    exact ⟨_, _, .cons h h'⟩

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
