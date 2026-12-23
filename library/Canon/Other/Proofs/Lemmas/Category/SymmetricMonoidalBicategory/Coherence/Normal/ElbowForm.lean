import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SlideMoves

/-!
# A layer is an exchange or one elbow at the head among exchanges

A layer that is no exchange is, along a cell robust for reduction, a path made of one elbow at the
head with exchanges in front and behind.

## Main results

* `PairNormal.exists_elbowForm`: the form of a layer.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L L' L'' : List O}

variable (obj e c) in
/-- A layer is an exchange, or its shifted form has an elbow. -/
theorem exists_exchange_or_shifted (f : Layer (ElbowLayer a b) L L') :
    (∃ v ι, PairNormal.IsExchangeLayer obj e c f v ι) ∨
      (∃ (K : List O) (pre : SwapWord L (a :: b :: K)) (post : SwapWord K L'),
        f.shifted = .ev pre post) ∨
      (∃ (K : List O) (pre : SwapWord L K) (post : SwapWord (a :: b :: K) L'),
        f.shifted = .coev pre post) := by
  induction f with
  | swap x y L => exact .inl ⟨_, _, .swap x y L⟩
  | of g =>
    cases g with
    | ev L => exact .inr (.inl ⟨_, _, _, rfl⟩)
    | coev L => exact .inr (.inr ⟨_, _, _, rfl⟩)
  | cons x f ih =>
    rcases ih with ⟨v, ι, h⟩ | ⟨K, pre, post, h⟩ | ⟨K, pre, post, h⟩
    · exact .inl ⟨_, _, h.cons x⟩
    · exact .inr (.inl ⟨_, _, _, congrArg (ShiftedLayer.cons x) h⟩)
    · exact .inr (.inr ⟨_, _, _, congrArg (ShiftedLayer.cons x) h⟩)

namespace PairNormal

/-- An exchange path in front of a path named by a shifted layer is absorbed into it. -/
theorem IsExchangePath.exists_isShiftedPath {p : Layers (ElbowLayer a b) L L'}
    {u : SwapWord L L'} {ι : u.eval obj ≅ p.eval obj (ElbowLayer.eval obj e c)}
    (hp : IsExchangePath obj e c p u ι) {q : Layers (ElbowLayer a b) L' L''}
    {s : ShiftedLayer a b L' L''} {ι' : s.eval obj e c ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (hq : IsShiftedPath obj e c q s ι') :
    ∃ j, IsShiftedPath obj e c (p.append q) (s.prependWord u) j := by
  induction hp with
  | nil L =>
    cases s with
    | word w => exact ⟨_, hq.move (.word (.leftUnit w))⟩
    | ev pre post => exact ⟨_, hq.move (.ev (.leftUnit pre) (.refl post))⟩
    | coev pre post => exact ⟨_, hq.move (.coev (.leftUnit pre) (.refl post))⟩
  | @cons L L' L'' f v ι hf p u ι₁ hp ih =>
    obtain ⟨j, h⟩ := ih hq
    cases s with
    | word w => exact ⟨_, (IsShiftedPath.cons hf h).move (.word (.assoc v u w))⟩
    | ev pre post => exact ⟨_, (IsShiftedPath.cons hf h).move (.ev (.assoc v u pre) (.refl post))⟩
    | coev pre post =>
      exact ⟨_, (IsShiftedPath.cons hf h).move (.coev (.assoc v u pre) (.refl post))⟩
  | move hp m ih =>
    obtain ⟨j, h⟩ := ih hq
    cases s with
    | word w => exact ⟨_, h.move (.word (.whiskerRight m w))⟩
    | ev pre post => exact ⟨_, h.move (.ev (.whiskerRight m pre) (.refl post))⟩
    | coev pre post => exact ⟨_, h.move (.coev (.whiskerRight m pre) (.refl post))⟩

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A layer is an exchange, or robustly one elbow at the head among exchanges. -/
theorem exists_elbowForm (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (f : Layer (ElbowLayer a b) L L') :
    (∃ v ι, IsExchangeLayer obj e c f v ι) ∨
      ∃ (K K' : List O) (g : ElbowLayer a b K K') (u : SwapWord L K) (w : SwapWord K' L'),
        ∃ κ : (u.path.append (.cons (.of g) w.path)).eval obj (ElbowLayer.eval obj e c) ≅
            (Layers.single f).eval obj (ElbowLayer.eval obj e c),
          IsRobust φ κ := by
  rcases exists_exchange_or_shifted obj e c f with h | ⟨K, pre, post, h⟩ | ⟨K, pre, post, h⟩
  · exact .inl h
  · obtain ⟨j, hj⟩ := IsExchangePath.exists_isShiftedPath (e := e) (c := c)
      (isExchangePath_path pre) ((IsShiftedPath.layer (.of (.ev K)) (isExchangePath_path post)).move
        (ShiftedEq.ev (.refl (.id _)) (.symm (.leftUnit post))))
    obtain ⟨ι, hf⟩ : ∃ ι, IsShiftedPath obj e c (.single f) (.ev pre post) ι :=
      h ▸ ⟨_, IsShiftedPath.single f⟩
    exact .inr ⟨_, _, .ev K, pre, post, _, isRobust_of_shiftedEq H hφ hab
      (hj.move (ShiftedEq.ev (.symm (.rightUnit pre)) (.refl post))) hf
      (.ev (.refl pre) (.refl post))⟩
  · obtain ⟨j, hj⟩ := IsExchangePath.exists_isShiftedPath (e := e) (c := c)
      (isExchangePath_path pre)
      ((IsShiftedPath.layer (.of (.coev K)) (isExchangePath_path post)).move
        (ShiftedEq.coev (.refl (.id _)) (.symm (.leftUnit post))))
    obtain ⟨ι, hf⟩ : ∃ ι, IsShiftedPath obj e c (.single f) (.coev pre post) ι :=
      h ▸ ⟨_, IsShiftedPath.single f⟩
    exact .inr ⟨_, _, .coev K, pre, post, _, isRobust_of_shiftedEq H hφ hab
      (hj.move (ShiftedEq.coev (.symm (.rightUnit pre)) (.refl post))) hf
      (.coev (.refl pre) (.refl post))⟩

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
