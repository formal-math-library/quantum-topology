import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CompatibleAt
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.RemovesAppend

/-!
# Reduction up to relatedness

It is often convenient to name the normal form and 2-cell that a layer or a path reduces to only up
to relatedness. Such reductions compose and suffice to test compatibility.

## Main definitions

* `PairNormal.StepsUpTo`, `PairNormal.ReducesUpTo`: reduction up to relatedness.

## Main results

* `PairNormal.stepsUpTo_coev`, `PairNormal.stepsUpTo_ev`: elbows at the head.
* `PairNormal.compatibleAt_of_upTo`: compatibility from reductions up to relatedness.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

namespace PairNormal

variable (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) {L L' L'' : List O}

/-- A normal form followed by a layer reduces to another up to relatedness. -/
def StepsUpTo (N : PairNormal a b L) (f : Layer (ElbowLayer a b) L L') (K : PairNormal a b L')
    (η : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c) : Prop :=
  ∃ K' η', Steps φ N f K' η' ∧ Related obj e c K' K (η'.symm ≪≫ η)

/-- A normal form followed by a path reduces to another up to relatedness. -/
def ReducesUpTo (N : PairNormal a b L) (p : Layers (ElbowLayer a b) L L') (K : PairNormal a b L')
    (θ : N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c) : Prop :=
  ∃ K' θ', Reduces φ N p K' θ' ∧ Related obj e c K' K (θ'.symm ≪≫ θ)

variable {φ}

/-- A step is a step up to relatedness. -/
theorem Steps.upTo {N : PairNormal a b L} {f : Layer (ElbowLayer a b) L L'}
    {K : PairNormal a b L'}
    {η : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    (h : Steps φ N f K η) : StepsUpTo φ N f K η := by
  refine ⟨K, η, h, ?_⟩
  rw [Iso.symm_self_id]
  exact Related.refl K

/-- The empty path reduces every normal form to itself. -/
theorem reducesUpTo_nil (N : PairNormal a b L) :
    ReducesUpTo (e := e) (c := c) φ N (.nil L) N (ρ_ _) := by
  refine ⟨N, _, .nil N, ?_⟩
  rw [Iso.symm_self_id]
  exact Related.refl N

/-- A step followed by a reduction, both up to relatedness. -/
theorem ReducesUpTo.cons (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {N : PairNormal a b L} {f : Layer (ElbowLayer a b) L L'}
    {p : Layers (ElbowLayer a b) L' L''} {K₁ : PairNormal a b L'} {K : PairNormal a b L''}
    {η : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ K₁.eval obj e c}
    {θ : K₁.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    (hf : StepsUpTo φ N f K₁ η) (hp : ReducesUpTo φ K₁ p K θ) :
    ReducesUpTo φ N (.cons f p) K ((α_ _ _ _).symm ≪≫ whiskerRightIso η _ ≪≫ θ) := by
  obtain ⟨K₁', η', hf', hr⟩ := hf
  obtain ⟨K', θ', hp', hs⟩ := hp
  obtain ⟨K'', θ'', hp''⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K₁' p
  refine ⟨K'', _, .cons hf' hp'', ?_⟩
  convert (Reduces.related H hφ hr hp'' hp').trans hs using 1
  ext
  simp

/-- Up to relatedness the target may be changed. -/
theorem StepsUpTo.trans_related {N : PairNormal a b L} {f : Layer (ElbowLayer a b) L L'}
    {K K₂ : PairNormal a b L'}
    {η : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    {ρ : K.eval obj e c ≅ K₂.eval obj e c} (h : StepsUpTo φ N f K η)
    (hρ : Related obj e c K K₂ ρ) : StepsUpTo φ N f K₂ (η ≪≫ ρ) := by
  obtain ⟨K', η', hf, hr⟩ := h
  refine ⟨K', η', hf, ?_⟩
  convert hr.trans hρ using 1
  ext
  simp

/-- An inserted pair at the head is a step. -/
theorem stepsUpTo_coev (N : PairNormal a b L) :
    StepsUpTo φ N (.of (.coev L)) N.addPair (N.evalAddPair obj e c) := by
  refine ⟨_, _, .mk (.coev N (.id L) (.id (a :: b :: L))), ?_⟩
  have h₁ : Related obj e c (N.appendWord (.id L)) N _ :=
    Related.moveWord (SwapMove.rightUnit N.word)
  have h₂ : Related obj e c ((N.appendWord (.id L)).addPair.appendWord (.id _))
      (N.appendWord (.id L)).addPair _ :=
    Related.moveWord (SwapMove.rightUnit _)
  convert h₂.trans h₁.addPair using 1
  ext
  simp only [Layer.shiftedIso, ElbowLayer.shiftedIso, evalAppendWord, SwapMove.eval]
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A removed pair at the head is a step. -/
theorem stepsUpTo_ev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {N : PairNormal a b (a :: b :: L)} {N' : PairNormal a b L}
    {θ : N.eval obj e c ≫ evHead e (nest obj L) ≅ N'.eval obj e c} (h : Removes φ N N' θ) :
    StepsUpTo φ N (.of (.ev L)) N' θ := by
  obtain ⟨K, η, hK⟩ := Removes.exists_of_ne (e := e) (c := c) (φ := φ) hab
    (N.appendWord (.id (a :: b :: L)))
  refine ⟨_, _, .mk (.ev N (.id _) (.id L) hK), ?_⟩
  have h₁ : Related obj e c (N.appendWord (.id (a :: b :: L))) N _ :=
    Related.moveWord (SwapMove.rightUnit N.word)
  have h₂ : Related obj e c (K.appendWord (.id L)) K _ :=
    Related.moveWord (SwapMove.rightUnit _)
  convert h₂.trans (Removes.related H hφ h₁ hK h) using 1
  ext
  simp only [Layer.shiftedIso, ElbowLayer.shiftedIso, evalAppendWord, SwapMove.eval]
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Removing the pair just inserted at the head closes a circle. -/
theorem stepsUpTo_ev_addPair (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (K : PairNormal a b L) :
    StepsUpTo φ K.addPair (.of (.ev L)) K.addLoop (K.evalClosePair obj e c) := by
  convert stepsUpTo_ev H hφ hab (Removes.close (φ := φ) (Related.refl K.addPair)) using 1
  ext
  simp

variable {N K K₁ K₂ : PairNormal a b L} {p q : Layers (ElbowLayer a b) L L'}

/-- Reductions up to relatedness suffice for compatibility. -/
theorem compatibleAt_of_upTo (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    {K₁ K₂ : PairNormal a b L'}
    {θ₁ : N.eval obj e c ≫ p.eval obj (ElbowLayer.eval obj e c) ≅ K₁.eval obj e c}
    {θ₂ : N.eval obj e c ≫ q.eval obj (ElbowLayer.eval obj e c) ≅ K₂.eval obj e c}
    (h₁ : ReducesUpTo φ N p K₁ θ₁) (h₂ : ReducesUpTo φ N q K₂ θ₂)
    (h : Related obj e c K₁ K₂ (θ₁.symm ≪≫ whiskerLeftIso _ κ ≪≫ θ₂)) :
    CompatibleAt φ N κ := by
  obtain ⟨K₁', θ₁', hp, r₁⟩ := h₁
  obtain ⟨K₂', θ₂', hq, r₂⟩ := h₂
  refine compatibleAt_of_exists H hφ (Related.refl N) hp hq ?_
  convert r₁.trans (h.trans (r₂.symm H)) using 1
  ext
  simp

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
