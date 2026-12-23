/-
The complex structure which exchanges two copies, for other unit fields.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedForms
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Turning the complex structure which exchanges two copies

The complex structure which exchanges two copies of a three-manifold reads a unit field in the frame
of each copy. We show that multiplications of the one-forms by quaternions which turn one pair of
unit fields into another carry the complex structures into each other.

## Main definition

* `SeibergWitten.VortexSurface.ExchangeSide.IsTurnedBy`: multiplications which turn the unit field.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.AreCores.coreTerm_comp_fieldTerm`: fields of linear maps
  which correspond in the cores.
* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.withUnit`: the sides with other unit fields.
* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.exchange_comp_fieldTerm`: **the turned
  structure.**
-/

open ContinuousLinearMap (adjoint)
open Manifold Matrix FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open private AreCores.comp_fieldTerm from Canon.Lemmas.MonopoleFloer.Signs.ExchangedCores

variable {D D' : SliceDatum} {X ι : Type*} [TopologicalSpace X] [Fintype ι]
  {H : ι → OpenPartialHomeomorph X D.Slice} {H' : ι → OpenPartialHomeomorph X D'.Slice}
  {B : Matrix ι ι ℝ} {χ : D.Slice → ℝ} {χ' : D'.Slice → ℝ}
  {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {K' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)}

/-- Fields of linear maps that correspond in the cores. -/
theorem AreCores.coreTerm_comp_fieldTerm (h : AreCores D D' H H' B χ χ')
    (hK : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K)
    (hK' : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K')
    (hKK' : ∀ {k i}, B k i ≠ 0 → ∀ p ∈ (H i).source, χ (H i p) ≠ 0 → K' (H' k p) = K (H i p)) :
    h.coreTerm ∘L D.fieldTerm K = D'.fieldTerm K' ∘L h.coreTerm := by
  have h1 := AreCores.comp_fieldTerm h hK (K' := -K') hK'.neg fun hB p hp h0 =>
    congrArg Neg.neg (hKK' hB p hp h0)
  rw [h1, map_neg, ContinuousLinearMap.neg_comp, neg_neg]

end FurtherProofs.MonopoleKnot.SliceDatum

namespace SeibergWitten.VortexSurface

section Abstract

open private termSum_eq_blockTerm from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyExchange

variable {H S H' S' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S']

/-- Isomorphisms of the values that do not belong to the strips. -/
private theorem copiesExchange_comp (w : H →L[ℝ] H) (w' : H' →L[ℝ] H') (a : H →L[ℝ] H')
    {k k₁ T : S →L[ℝ] S} {k' k₁' T' : S' →L[ℝ] S'} {e : S →L[ℝ] S'} {e' : S' →L[ℝ] S}
    (hk : k ∘L T = T ∘L k₁) (hk' : k' ∘L T' = T' ∘L k₁') (he : e ∘L T = T' ∘L e)
    (hee' : adjoint e = e') (he' : e' ∘L T' = T ∘L e') :
    copiesExchange w w' a k k' e ∘L termSum (termSum (.id ℝ H) T) (termSum (.id ℝ H') T') =
      termSum (termSum (.id ℝ H) T) (termSum (.id ℝ H') T') ∘L copiesExchange w w' a k₁ k₁' e := by
  subst hee'
  simp only [termSum_eq_blockTerm, copiesExchange, exchange, adjoint_blockTerm, blockTerm_comp,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add, neg_zero,
    map_zero, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hk, hk', he, he',
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]

end Abstract

variable {D D' : SliceDatum} {g : ℕ} {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
  {E : ExchangeSide D.Slice g} {E' : ExchangeSide D'.Slice g} {w : D.Slice → Fin 3 → ℝ}
  {w' : D'.Slice → Fin 3 → ℝ}

/-- The multiplications `M` of the one-forms by the quaternions `q` turn the unit field of the side
`E` to `w`. -/
structure ExchangeSide.IsTurnedBy {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {g : ℕ} (E : ExchangeSide Y g) (w : Y → Fin 3 → ℝ)
    (M : C(Y, SpinorPair →L[ℝ] SpinorPair)) (q : Y → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ M
  eq (y : Y) : M y = formMul (q y)
  mul_imQ {y : Y} (hy : E.sine y ≠ 0) : q y * imQ (E.v y) = imQ (w y) * q y

namespace ExchangeSide.AreSides

/-- The sides with other unit fields, which are the same in the cores. -/
theorem withUnit (h : AreSides D D' Z B E E') (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
    (hw' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w') (hw1 : ∀ {y}, E.sine y ≠ 0 → w y ⬝ᵥ w y = 1)
    (hw1' : ∀ {y}, E'.sine y ≠ 0 → w' y ⬝ᵥ w' y = 1)
    (heq : ∀ {s : Bool} {i j : Fin g}, B s i j ≠ 0 → ∀ {x}, x ∈ (E.handle i s).source →
      E.cosine (E.handle i s x) ≠ 0 → w' (E'.handle j s x) = w (E.handle i s x)) :
    AreSides D D' Z B { E with v := w } { E' with v := w' } where
  exists_isStripExchange := h.exists_isStripExchange
  lt := h.lt
  sine₁_eq_zero := h.sine₁_eq_zero
  areCores := h.areCores
  isSmooth := ⟨h.isSmooth.contMDiff_sine, hw, h.isSmooth.sq_add_sq, hw1⟩
  isSmooth' := ⟨h.isSmooth'.contMDiff_sine, hw', h.isSmooth'.sq_add_sq, hw1'⟩
  eq hB _ hx h0 := ⟨(h.eq hB hx h0).1, heq hB hx h0, (h.eq hB hx h0).2.2⟩

/-- The own fields of one side. -/
private theorem turn_comp (h : E.IsSmooth) (h₁ : ExchangeSide.IsSmooth { E with v := w })
    {M : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {q : D.Slice → ℍ[ℝ]} (hM : E.IsTurnedBy w M q) :
    D.fieldTerm h.turn ∘L D.fieldTerm M = D.fieldTerm M ∘L D.fieldTerm h₁.turn := by
  rw [← SliceDatum.fieldTerm_mul, ← SliceDatum.fieldTerm_mul]
  refine congrArg _ (ContinuousMap.ext fun y => ContinuousLinearMap.ext fun p => ?_)
  change h.turn y (M y p) = M y (h₁.turn y p)
  rw [hM.eq]
  refine (turnField_apply _ _ _ _ _).trans (Eq.trans ?_
    (congrArg (formMul _) (turnField_apply _ _ _ _ _)).symm)
  rw [map_smul]
  by_cases hy : E.sine y = 0
  · rw [hy, zero_smul]
    exact (zero_smul _ _).symm
  · rw [turnPair_formMul (hM.mul_imQ hy)]

variable {M : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
  {M' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)} {q : D.Slice → ℍ[ℝ]} {q' : D'.Slice → ℍ[ℝ]}

/-- **Other unit fields.** Multiplications of the one-forms which turn the unit fields into each
other carry the complex structures which exchange both copies into each other. -/
theorem exchange_comp_fieldTerm (h : AreSides D D' Z B E E')
    (h₁ : AreSides D D' Z B { E with v := w } { E' with v := w' }) (hM : E.IsTurnedBy w M q)
    (hM' : E'.IsTurnedBy w' M' q')
    (heq : ∀ {s : Bool} {i j : Fin g}, B s i j ≠ 0 → ∀ {x}, x ∈ (E.handle i s).source →
      E.cosine (E.handle i s x) ≠ 0 → q' (E'.handle j s x) = q (E.handle i s x)) :
    h.exchange ∘L termSum (termSum (.id ℝ _) (D.fieldTerm M))
        (termSum (.id ℝ _) (D'.fieldTerm M')) =
      termSum (termSum (.id ℝ _) (D.fieldTerm M)) (termSum (.id ℝ _) (D'.fieldTerm M')) ∘L
        h₁.exchange := by
  have h3 {k i : Fin g × Bool} (hB : (blockDiagonal fun s => (B s)ᵀ) k i ≠ 0)
      {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (E.handle i.1 i.2).source)
      (h0 : E.cosine (E.handle i.1 i.2 x) ≠ 0) :
      M' (E'.handle k.1 k.2 x) = M (E.handle i.1 i.2 x) := by
    obtain ⟨k, s⟩ := k
    obtain ⟨i, s'⟩ := i
    rw [blockDiagonal_apply] at hB
    obtain ⟨rfl, hB⟩ := ite_ne_right_iff.1 hB
    rw [hM.eq, hM'.eq, heq hB hx h0]
  have h5 : h.areCores.coreTerm ∘L D.fieldTerm M = D'.fieldTerm M' ∘L h.areCores.coreTerm :=
    h.areCores.coreTerm_comp_fieldTerm hM.contMDiff hM'.contMDiff fun hB _ hx h0 => h3 hB hx h0
  exact copiesExchange_comp (h.isStripExchange.turnTerm Z.α Z.β)
    (-h.isStripExchange.turnTerm Z.α Z.β) (h.isStripExchange.mixTerm Z.α Z.β)
    (turn_comp h.isSmooth h₁.isSmooth hM) (turn_comp h.isSmooth' h₁.isSmooth' hM') h5
    h.areCores.adjoint_coreTerm <| h.areCores.symm.coreTerm_comp_fieldTerm hM'.contMDiff
      hM.contMDiff fun {k i} hB x hx h0 =>
        have hx' := h.areCores.source_eq i k ▸ hx
        (h3 hB hx' (h.areCores.apply_eq hB hx' ▸ h0)).symm

end ExchangeSide.AreSides

end SeibergWitten.VortexSurface
