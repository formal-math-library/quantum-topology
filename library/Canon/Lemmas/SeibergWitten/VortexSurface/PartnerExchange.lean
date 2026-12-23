/-
The partner of a holomorphic curve at one scale exists.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.TestMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OppositeGreen
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.StripsOfCopies

/-!
# The exchange of a curve and its partner

A holomorphic curve and its partner are exchanged in the cores of two copies of a manifold. At each
scale, the complex structure which exchanges the fields over both copies, and the functions on both
strips, belongs to the linearised equations.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasPartner.isCopy`: **the partner at one scale.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum Set UniformSpace
open scoped ContDiff Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Strips

variable {d : ℕ} {K : ℝ} {p : Fin d → Bool → ℝ} {B : Bool → Matrix (Fin d) (Fin d) ℝ} {υ : ℂ}
  {c s : ℝ → ℝ} {α β l : ℝ} {a a' : ℂ → EuclideanSpace ℂ (Fin d)}
  {x x' y y' : SquarePaths (IntervalFunctions d α β)}

/-- The functions on both strips after the exchange, in another unit of time. -/
private theorem compLpL_strips (h : IsStripExchange K p B υ c s) (hl : 0 < l) (hx : IsPlanePath a x)
    (hx' : IsPlanePath a' x') (hy : IsPlanePath (exchangeStrip B υ c s a a') y)
    (hy' : IsPlanePath (fun z => -exchangeStrip (fun i => (B i)ᵀ) υ c s a' a z) y') :
    (h.turnTerm α β).compLpL 2 volume (dilatedPath hl x) -
        (adjoint (h.mixTerm α β)).compLpL 2 volume (dilatedPath hl x') = dilatedPath hl y ∧
      (h.mixTerm α β).compLpL 2 volume (dilatedPath hl x) +
        (-h.turnTerm α β).compLpL 2 volume (dilatedPath hl x') = dilatedPath hl y' := by
  simp only [compLpL_dilatedPath, ← map_sub, ← map_add]
  exact ⟨congrArg _ ((h.isPlanePath_fst hx hx').unique hy),
    congrArg _ ((h.isPlanePath_snd hx hx').unique hy')⟩

/-- The Green operator on the strip is static. -/
private theorem StripSize.isStatic_green {g : ℕ} (Z : StripSize g) (h : Z.α < Z.β) :
    IsStatic (1 / Z.c) Z.green :=
  IsStatic.dilatedOperator ⟨intervalInverse Z.α Z.β, isSymmetric_intervalInverse h Subset.rfl,
    isCompactOperator_intervalInverse _ _, injective_intervalInverse h, (one_smul ℝ _).symm⟩ Z.c_pos

end Strips

section Pairs

variable {S H S' H' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] [CompleteSpace S'] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [CompleteSpace H'] {w : S →L[ℝ] S} {w' : S' →L[ℝ] S'} {a : S →L[ℝ] S'} {K : H →L[ℝ] H}
  {K' : H' →L[ℝ] H'} {A : H →L[ℝ] H'}

/-- The exchange of two copies on paths. -/
private theorem copiesExchange_compLpL {x y : SquarePaths S} {x' y' : SquarePaths S'}
    {v u : SquarePaths H} {v' u' : SquarePaths H'}
    (h₁ : w.compLpL 2 volume x - (adjoint a).compLpL 2 volume x' = y ∧
      a.compLpL 2 volume x + w'.compLpL 2 volume x' = y')
    (h₂ : K.compLpL 2 volume v - (adjoint A).compLpL 2 volume v' = u ∧
      A.compLpL 2 volume v + K'.compLpL 2 volume v' = u') :
    (copiesExchange w w' a K K' A).compLpL 2 volume ((lpPairs _ _ _ _).symm ((x, v), x', v')) =
      (lpPairs _ _ _ _).symm ((y, u), y', u') :=
  exchange_compLpL h₁.1 h₁.2 h₂.1 h₂.2

/-- The structures on two copies, for operators whose adjoints belong to the copies. -/
private theorem isComplexFor_adjoint {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {T : PathOperator S}
    {T' : PathOperator S'} {R G : PathOperator H} {R' G' : PathOperator H'} {J C}
    (h : IsCopiesStructure T G T' G' J C) (hT : IsStatic a T) (hT' : IsStatic a T')
    (hG : IsStatic b G) (hG' : IsStatic b G') (hR : adjoint R = G) (hR' : adjoint R' = G') :
    IsComplexFor (greenSum (greenSum T (adjoint R)) (greenSum T' (adjoint R'))) J C := by
  rw [hR, hR']
  exact h.isComplexFor ha hb hT hG hT' hG'

end Pairs

/-- Sums over the cores. -/
private theorem sum_blockDiagonal {g : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (B : Bool → Matrix (Fin g) (Fin g) ℝ) (k : Fin g × Bool) (f : Fin g × Bool → M) :
    ∑ i, Matrix.blockDiagonal B k i • f i = ∑ j, B k.2 k.1 j • f (j, k.2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => (Finset.sum_eq_single k.2 (fun s _ hs => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · rw [Matrix.blockDiagonal_apply, if_neg hs.symm, zero_smul]
  · rw [Matrix.blockDiagonal_apply, if_pos rfl]

section Sides

variable {D D' : SliceDatum} {g : ℕ} {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
  {E : ExchangeSide D.Slice g} {E' : ExchangeSide D'.Slice g}

/-- The complex structure on paths of functions on the strips and of fields. -/
private theorem exchange_compLpL_pairs (h : ExchangeSide.AreSides D D' Z B E E')
    {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)}
    {v u : SquarePaths (Completion (SmoothSection D.pairs))}
    {v' u' : SquarePaths (Completion (SmoothSection D'.pairs))}
    (h₁ : (h.isStripExchange.turnTerm Z.α Z.β).compLpL 2 volume x -
        (adjoint (h.isStripExchange.mixTerm Z.α Z.β)).compLpL 2 volume x' = y ∧
      (h.isStripExchange.mixTerm Z.α Z.β).compLpL 2 volume x +
        (-h.isStripExchange.turnTerm Z.α Z.β).compLpL 2 volume x' = y')
    (h₂ : (D.fieldTerm h.isSmooth.turn).compLpL 2 volume v -
        (adjoint h.areCores.coreTerm).compLpL 2 volume v' = u ∧
      h.areCores.coreTerm.compLpL 2 volume v +
        (D'.fieldTerm h.isSmooth'.turn).compLpL 2 volume v' = u') :
    let L := lpPairs (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))
      (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D'.pairs))
    h.exchange.compLpL 2 volume (L.symm ((x, v), x', v')) = L.symm ((y, u), y', u') := by
  have h3 := copiesExchange_compLpL h₁ h₂
  exact h3

end Sides

section Fields

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {V V' : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {D : DataPath Y V} {D' : DataPath Y V'} {t : V} {t' : V'} {g : ℕ} {E E' : ExchangeSide Y g}
  {B : Bool → Matrix (Fin g) (Fin g) ℝ} {Z : StripSize g}
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {γ γ' : Y → ℂ} {v v' : ℝ → Y → Fin 3 → ℝ}
  {F F' U U' : ℝ → Y → SpinorPair} (h : ExchangeSide.AreSides (D.datum t) (D'.datum t') Z B E E')
  (hT : IsTurned (D.datum t) γ E.sine v E.v) (hT' : IsTurned (D'.datum t') γ' E'.sine v' E'.v)
  (hD : direction (D.datum t).isLocalFrameOn (D.datum t).field = direction he u)
  (hD' : direction (D'.datum t').isLocalFrameOn (D'.datum t').field = direction he' u')
  (hTT' : ∀ {i j s}, B s i j ≠ 0 → ∀ x ∈ (E.handle i s).source, E.cosine (E.handle i s x) ≠ 0 →
    ∀ t, v t (E.handle i s x) = E.v (E.handle i s x) ∧
      v' t (E'.handle j s x) = E'.v (E'.handle j s x) ∧ γ' (E'.handle j s x) = γ (E.handle i s x))
  (hF : IsTestField univ F) (hF' : IsTestField univ F')
  (hU : ∀ t, E.Turns E' B he u (v t) (F t) (F' t) (U t))
  (hU' : ∀ t, E'.Turns E (fun s => (B s)ᵀ) he' u' (v' t) (F' t) (F t) (U' t))

include hT hT' hD hD' hTT' hF hF' hU hU'

/-- The fields over both copies after the exchange. -/
private theorem compLpL_fields :
    let ι (V : ℝ → Y → SpinorPair) := (D.datum t).oppositePath γ (turnBack v E.v 1 V)
    let ι' (V : ℝ → Y → SpinorPair) := (D'.datum t').oppositePath γ' (turnBack v' E'.v 1 V)
    ((D.datum t).fieldTerm h.isSmooth.turn).compLpL 2 volume (ι F) -
        (adjoint h.areCores.coreTerm).compLpL 2 volume (ι' F') = ι U ∧
      h.areCores.coreTerm.compLpL 2 volume (ι F) +
        ((D'.datum t').fieldTerm h.isSmooth'.turn).compLpL 2 volume (ι' F') = ι' U' := by
  choose W hW hU using hU
  choose W' hW' hU' using hU'
  refine h.areCores.exchange_oppositePath hT hT' (W := W) (W' := W') (fun {k i} hki p hp h0 t => ?_)
    hF hF' (fun t i p hp => ?_) (fun t k p hp => ?_) (fun t y => ?_) fun t y => ?_
  · obtain ⟨k, s⟩ := k
    obtain ⟨i, s'⟩ := i
    rw [Matrix.blockDiagonal_apply] at hki
    obtain ⟨rfl, hki⟩ := ite_ne_right_iff.1 hki
    obtain ⟨h1, h2, h3⟩ := hTT' hki p hp h0 t
    exact ⟨h1, h2, h3, (h.eq hki hp h0).2.2⟩
  · rw [← Matrix.blockDiagonal_transpose]
    exact (hW t i.1 i.2 p hp).trans
      (sum_blockDiagonal B i fun k => F' t (E'.handle k.1 k.2 p)).symm
  · exact (hW' t k.1 k.2 p hp).trans
      (sum_blockDiagonal (fun s => (B s)ᵀ) k fun i => F t (E.handle i.1 i.2 p)).symm
  · rw [hD]
    exact hU t y
  · rw [hD']
    exact (hU' t y).trans ((sub_eq_add_neg _ _).trans (congrArg _ (neg_smul _ _).symm))

/-- **The values** of the exchange. -/
private theorem exchange_values
    (hE : E'.unit = E.unit ∧ ∀ x, E'.cosine₁ x = -E.cosine₁ x ∧ E'.sine₁ x = -E.sine₁ x)
    {a a' : ℂ → EuclideanSpace ℂ (Fin g)} {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)}
    (hx : IsPlanePath a x) (hx' : IsPlanePath a' x') (hy : IsPlanePath (E.turnStrip B a a') y)
    (hy' : IsPlanePath (E'.turnStrip (fun s => (B s)ᵀ) a' a) y') :
    let ι (V : ℝ → Y → SpinorPair) := (D.datum t).oppositePath γ (turnBack v E.v 1 V)
    let ι' (V : ℝ → Y → SpinorPair) := (D'.datum t').oppositePath γ' (turnBack v' E'.v 1 V)
    let L := lpPairs (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (D.datum t).pairs))
      (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (D'.datum t').pairs))
    h.exchange.compLpL 2 volume
        (L.symm ((dilatedPath Z.c_pos x, ι F), dilatedPath Z.c_pos x', ι' F')) =
      L.symm ((dilatedPath Z.c_pos y, ι U), dilatedPath Z.c_pos y', ι' U') := by
  rw [ExchangeSide.turnStrip_eq] at hy
  have h1 : E'.turnStrip (fun s => (B s)ᵀ) a' a =
      fun z => -exchangeStrip (fun s => (B s)ᵀᵀ) E.unit E.cosine₁ E.sine₁ a' a z := by
    rw [ExchangeSide.turnStrip_eq]
    ext1 z
    rw [exchangeStrip, exchangeStrip, hE.1, (hE.2 _).1, (hE.2 _).2]
    push_cast
    module
  have h2 := compLpL_strips h.isStripExchange Z.c_pos hx hx' hy (h1 ▸ hy')
  have h3 := exchange_compLpL_pairs h h2 (compLpL_fields h hT hT' hD hD' hTT' hF hF' hU hU')
  exact h3

end Fields

section Copies

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {D : DataPath Y V} {D' : DataPath Y V'} {t : V} {t' : V'} {g m : ℕ}
  {B : Bool → Matrix (Fin g) (Fin g) ℝ} {Z : StripSize g} {f : ℂ → ℝ} {θ : ℝ → Y → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {Q : Partner Y g}
  {X : WideCurve Y g} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {γ γ' : Y → ℂ}
  {η : Fin g → ℝ → ℝ} {ρ : ℝ}

/-- The moving field of a copy. -/
private theorem CurveCopy.IsExchangeable.isTurned {P : CurveCopy Y g} (hP : P.IsExchangeable Z f G)
    (hγ : γ ∈ gaugeGroup Y) : IsTurned (D.datum t) γ P.sine P.turn P.v where
  mem_gaugeGroup := hγ
  contMDiff_factor := hP.contMDiff_sine
  contMDiff := hP.isSteady_turn.contMDiff
  contMDiff_static := hP.contMDiff_unitField
  pos t y := hP.exists_le_dotProduct.elim fun _ h => h.1.trans_le (h.2 t y)
  dotProduct_self hy t := (hP.dotProduct_self hy t).symm

/-- **The partner at one scale**: the exchange of both copies. -/
theorem WideCurve.HasPartner.isCopy (h : X.HasPartner he u w Z f θ G A φ Q) (hB : Q.first.Mixes B)
    (hη : ∀ {i j : Fin g} {x : ℝ}, B (decide (1 / 2 < x)) i j ≠ 0 → η i x = η j x)
    (hD : AreOpposite e (D.datum t).frame u (D.datum t).field 0 0)
    (hD' : AreOpposite Q.frame (D'.datum t').frame Q.field (D'.datum t').field 0 0)
    (hγ : γ ∈ gaugeGroup Y) (hγ' : γ' ∈ gaugeGroup Y) (hγ1 : ∀ y, Q.first.cosine y ≠ 0 → γ y = 1)
    (hγ1' : ∀ y, Q.cosine y ≠ 0 → γ' y = 1) {β : (D.datum t).ZeroTerm}
    {β' : (D'.datum t').ZeroTerm} (hβ : β.toLinearMap.IsSymmetric)
    (hβ' : β'.toLinearMap.IsSymmetric) (hi : ((D.datum t).line (.const ℝ β)).IsInvertible)
    (hi' : ((D'.datum t').line (.const ℝ β')).IsInvertible)
    (hS : ExchangeSide.AreSides (D.datum t) (D'.datum t') Z B Q.first Q.toExchangeSide)
    {C} (hC : IsCopiesStructure Z.green (-(D.datum t).green β) Z.green (-(D'.datum t').green β')
      hS.exchange C) {s : CoupledEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (D'.datum t').pairs))}
    (hs : Q.curve.IsStaticEnd Q.isFrame Q.field Z f η ρ (Q.form ρ 0) (Q.spinor ρ 0)
      (fun V => (D'.datum t').oppositePath γ' (turnBack Q.turn Q.v 1 V))
        (oppositeOperator ((D'.datum t').green β')) s) :
    Q.IsCopy w he u Z f η ρ (fun V => (D.datum t).oppositePath γ (turnBack w Q.first.v 1 V))
      (oppositeOperator ((D.datum t).green β))
      (fun V => (D'.datum t').oppositePath γ' (turnBack Q.turn Q.v 1 V))
      (oppositeOperator ((D'.datum t').green β')) s B hS.exchange C where
  mixes := hB
  cutoff_eq := hη
  inner_eq hV hV' := by
    have h1 := h.isExchangeable'.isTurned (D := D') (t := t') hγ'
    obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
    exact h1.inner_oppositePath Q.isFrame hD' hV hV'
  isStaticEnd := hs
  isComplexFor := by
    have h1 := isComplexFor_adjoint (one_div_pos.2 Z.c_pos).ne' (neg_ne_zero.2 one_ne_zero) hC
      (Z.isStatic_green hS.lt) (Z.isStatic_green hS.lt) ((D.datum t).isStatic_green hβ hi).neg
      ((D'.datum t').isStatic_green hβ' hi').neg
      ((D.datum t).adjoint_oppositeOperator_green hβ hi)
      ((D'.datum t').adjoint_oppositeOperator_green hβ' hi')
    exact h1
  adjoint_eq := hC.adjoint_eq
  apply_eq {V V' U U' a a' x x' y y'} hV hV' hU hU' hx hx' hy hy' := by
    have h1 := exchange_values hS (h.isExchangeable.isTurned hγ) (h.isExchangeable'.isTurned hγ')
      (hD.direction he _) (hD'.direction Q.isFrame _) (fun hB' x hx h0 t => ?_) hV hV' hU hU'
      ⟨h.areExchanged.unit_eq, h.areExchanged.strip_eq⟩ hx hx' hy hy'
    · exact h1
    · have h2 := (h.areExchanged.eq (hB.mixed hB') hx).2.1 ▸ neg_ne_zero.2 h0
      exact ⟨h.isExchangeable.turn_eq_unitField h0 t, h.isExchangeable'.turn_eq_unitField h2 t,
        (hγ1' _ h2).trans (hγ1 _ h0).symm⟩

end Copies

end SeibergWitten.VortexSurface
