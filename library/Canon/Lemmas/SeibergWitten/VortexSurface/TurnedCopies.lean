/-
The complex structures which exchange two copies, over turned and carried slices.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CopiedSides
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedSides

/-!
# Exchanges over slices which are turned and carried

The complex structures which exchange two copies correspond to each other if both copies are first
turned, then carried by isometries, and then turned again.

## Main result

* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.exchange_comp_copiesEquiv`: **the complex
  structures correspond.**
-/

open FloerAnalysis FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot UniformSpace
open scoped Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.ExchangeSide.AreSides

variable {D D' M M' : SliceDatum} {g : ℕ} {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
  {E : ExchangeSide D.Slice g} {E' : ExchangeSide D'.Slice g} {G : ExchangeSide M.Slice g}
  {G' : ExchangeSide M'.Slice g} {w : D.Slice → Fin 3 → ℝ} {w' : D'.Slice → Fin 3 → ℝ}
  {u : M.Slice → Fin 3 → ℝ} {u' : M'.Slice → Fin 3 → ℝ} {F : PairIso D.Slice M.Slice}
  {F' : PairIso D'.Slice M'.Slice}

section Abstract

variable {H S H' S' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K']

/-- Complex structures on two copies which correspond after turns. -/
private theorem comp_copiesEquiv {J J₁ : Copies H S H' S' →L[ℝ] Copies H S H' S'}
    {I I₁ : Copies H K H' K' →L[ℝ] Copies H K H' K'} {A : S →L[ℝ] S} {A' : S' →L[ℝ] S'}
    {L V : S ≃L[ℝ] K} {L' V' : S' ≃L[ℝ] K'} {A₁ : K →L[ℝ] K} {A₁' : K' →L[ℝ] K'}
    (hA : J₁ ∘L termSum (termSum (.id ℝ H) A) (termSum (.id ℝ H') A') =
      termSum (termSum (.id ℝ H) A) (termSum (.id ℝ H') A') ∘L J)
    (hL : (copiesEquiv H H' L L').arrowCongr (copiesEquiv H H' L L') J₁ = I₁)
    (hA₁ : I ∘L termSum (termSum (.id ℝ H) A₁) (termSum (.id ℝ H') A₁') =
      termSum (termSum (.id ℝ H) A₁) (termSum (.id ℝ H') A₁') ∘L I₁)
    (hV : ∀ x, V x = A₁ (L (A x))) (hV' : ∀ x, V' x = A₁' (L' (A' x))) :
    I ∘L (copiesEquiv H H' V V' : Copies H S H' S' →L[ℝ] Copies H K H' K') =
      (copiesEquiv H H' V V' : Copies H S H' S' →L[ℝ] Copies H K H' K') ∘L J := by
  obtain ⟨T, hT⟩ : ∃ T, T = termSum (termSum (.id ℝ H) A) (termSum (.id ℝ H') A') := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = termSum (termSum (.id ℝ H) A₁) (termSum (.id ℝ H') A₁') :=
    ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = copiesEquiv H H' L L' := ⟨_, rfl⟩
  have h1 : (copiesEquiv H H' V V' : Copies H S H' S' →L[ℝ] Copies H K H' K') =
      T₁ ∘L (X : Copies H S H' S' →L[ℝ] Copies H K H' K') ∘L T := by
    rw [hT, hT₁, hX]
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨⟨⟨a, b⟩⟩, ⟨⟨a', b'⟩⟩⟩ := x
    exact congrArg₂ (fun y y' => WithLp.toLp 2 (WithLp.toLp 2 (a, y), WithLp.toLp 2 (a', y')))
      (hV b) (hV' b')
  rw [← hT] at hA
  rw [← hT₁] at hA₁
  rw [← hX] at hL
  have h2 : I₁ ∘L (X : Copies H S H' S' →L[ℝ] Copies H K H' K') =
      (X : Copies H S H' S' →L[ℝ] Copies H K H' K') ∘L J₁ := by
    rw [← hL]
    exact ContinuousLinearMap.ext fun x => congrArg (fun y => X (J₁ y)) (X.symm_apply_apply x)
  rw [h1, ← ContinuousLinearMap.comp_assoc, hA₁, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc I₁, h2, ContinuousLinearMap.comp_assoc, hA]
  rfl

end Abstract

/-- **The complex structures correspond to each other** if both copies are first turned, then
carried by isometries, and then turned again. -/
theorem exchange_comp_copiesEquiv
    (hF : F.CarriesGradient D.isLocalFrameOn D.field D.perturbation M.isLocalFrameOn M.field
      M.perturbation) (hi : F.IsIsometry)
    (hF' : F'.CarriesGradient D'.isLocalFrameOn D'.field D'.perturbation M'.isLocalFrameOn M'.field
      M'.perturbation) (hi' : F'.IsIsometry) (h : AreSides D D' Z B E E')
    (h₁ : AreSides D D' Z B { E with v := w } { E' with v := w' }) (k : AreSides M M' Z B G G')
    (k₁ : AreSides M M' Z B { G with v := u } { G' with v := u' })
    (hE : IsCarried F { E with v := w } { G with v := u })
    (hE' : IsCarried F' { E' with v := w' } { G' with v := u' })
    (hZ : G.unit = E.unit ∧ G.cosine₁ = E.cosine₁ ∧ G.sine₁ = E.sine₁)
    (hB : ∀ s i, ∀ p ∈ (G'.handle i s).source, G'.cosine (G'.handle i s p) ≠ 0 →
      ∃ q ∈ (E'.handle i s).source, F'.map (G'.handle i s p) = E'.handle i s q ∧ ∀ j, B s j i ≠ 0 →
        F.map (G.handle j s p) = E.handle j s q ∧
          F.value (G.handle j s p) = F'.value (G'.handle i s p))
    {Q : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {Q' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)}
    {q : D.Slice → ℍ[ℝ]} {q' : D'.Slice → ℍ[ℝ]} (hQ : IsTurnedBy { E with v := w } E.v Q q)
    (hQ' : IsTurnedBy { E' with v := w' } E'.v Q' q')
    (hq : ∀ {s : Bool} {i j : Fin g}, B s i j ≠ 0 → ∀ {x}, x ∈ (E.handle i s).source →
      E.cosine (E.handle i s x) ≠ 0 → q' (E'.handle j s x) = q (E.handle i s x))
    {P : C(M.Slice, SpinorPair →L[ℝ] SpinorPair)} {P' : C(M'.Slice, SpinorPair →L[ℝ] SpinorPair)}
    {p : M.Slice → ℍ[ℝ]} {p' : M'.Slice → ℍ[ℝ]} (hP : G.IsTurnedBy u P p)
    (hP' : G'.IsTurnedBy u' P' p')
    (hp : ∀ {s : Bool} {i j : Fin g}, B s i j ≠ 0 → ∀ {x}, x ∈ (G.handle i s).source →
      G.cosine (G.handle i s x) ≠ 0 → p' (G'.handle j s x) = p (G.handle i s x))
    {V : Completion (SmoothSection D.pairs) ≃L[ℝ] Completion (SmoothSection M.pairs)}
    {V' : Completion (SmoothSection D'.pairs) ≃L[ℝ] Completion (SmoothSection M'.pairs)}
    (hV : ∀ x, V x = M.fieldTerm P (PairIso.sectionIso hF hi (D.fieldTerm Q x)))
    (hV' : ∀ x, V' x = M'.fieldTerm P' (PairIso.sectionIso hF' hi' (D'.fieldTerm Q' x))) :
    let X := copiesEquiv (IntervalFunctions g Z.α Z.β) (IntervalFunctions g Z.α Z.β) V V'
    k.exchange ∘L X.toContinuousLinearMap = X.toContinuousLinearMap ∘L h.exchange := by
  have h2 := h₁.exchange_comp_fieldTerm (w := E.v) (w' := E'.v) h hQ hQ' hq
  have h3 := k.exchange_comp_fieldTerm k₁ hP hP' hp
  have h4 := h₁.arrowCongr_exchange hF hi hF' hi' k₁ hE hE' hZ hB
  exact comp_copiesEquiv h2 h4 h3 hV hV'

end SeibergWitten.VortexSurface.ExchangeSide.AreSides
