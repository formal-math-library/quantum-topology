/-
Signs of pairs of static ends in a plug, for other zero terms.
-/
import Canon.Lemmas.MonopoleFloer.Signs.RebasedPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OtherPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopSigns

/-!
# Signs of pairs of static ends and zero terms

The signs of pairs of static ends are defined with the mass terms of the data. They can be read with
other zero terms, as well.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_areStopSigns_of_arePairSigns`: **signs of pairs
  for other zero terms** are signs of pairs of static ends.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FloerAnalysis.Orientation FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open UniformSpace
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]
  [CompleteSpace H₄]

/-- The complex structure on both copies, for other Green operators. -/
private theorem isCopiesStructure_of_isComplexFor {R₁ : PathOperator H₁}
    {R₂ S₂ T₂ : PathOperator H₂} {R₃ : PathOperator H₃} {R₄ S₄ T₄ : PathOperator H₄} {J C C'}
    (h : IsCopiesStructure R₁ R₂ R₃ R₄ J C)
    (h' : IsComplexFor (greenSum (greenSum R₁ S₂) (greenSum R₃ S₄)) J C') (h₂ : S₂ = T₂)
    (h₄ : S₄ = T₄) : IsCopiesStructure R₁ T₂ R₃ T₄ J C' := by
  subst h₂ h₄
  exact { h with hasCommutator := h'.comm }

/-- The path of the limits of an end, seen from the shifted one. -/
private theorem path_eq_add {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    (s : MovedEnd H H') (a b : H' →L[ℝ] H') (κ : ℝ) (z : unitInterval) : s.path κ z =
      (s.shift (b - a)).path κ z + termSum (0 : H →L[ℝ] H) (adjoint (a - b)) := by
  rw [s.path_shift (b - a), ← neg_sub a b, map_neg, sub_eq_add_neg]
  congr 1
  exact ContinuousLinearMap.ext fun v => WithLp.ofLp_injective 2
    (Prod.ext neg_zero (neg_neg _))

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {r : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q Q' : DataPath Y V} {v : V}
  {Z : StripSize (E.genus + 1 - 1)} {G G' : ExactField (-o)}
  {C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
  {ρ : (Q.datum v).Limit → (Q.datum v).Limit → BorderFunction (Q.datum v).spinc.pairs.jets
    (Lp PairSpace 2 (Q.datum v).metric.cylinder.volume)}
  {ρ' : (Q'.datum v).Limit → (Q'.datum v).Limit → BorderFunction (Q'.datum v).spinc.pairs.jets
    (Lp PairSpace 2 (Q'.datum v).metric.cylinder.volume)}
  {β : (Q.datum v).ZeroTerm} {β' : (Q'.datum v).ZeroTerm}

/-- The signs of pairs of static ends for the mass terms and for other zero terms. -/
private theorem areEndNumbers_of_massTerm {m : Y → Fin 3 → ℝ} {J K K₁ E' E₁}
    {S : StopEnd E × ℤ → StopEnd E → ℤˣ} (hβ : ((Q.datum v).line (.const ℝ β)).IsInvertible)
    (hβ' : ((Q'.datum v).line (.const ℝ β')).IsInvertible)
    (h : N.AreEndNumbers Ω n₀ s m r Z Q Q' v (Q.datum v).massTerm (Q'.datum v).massTerm J K₁ E₁ S)
    (hE : ∀ {l l' p q}
      {x : LimitPath ((Q.datum v).besideLimit Z β fun l : N.StripLabel Ω s n₀ m => l.term Z)}
      {y : LimitPath ((Q'.datum v).besideLimit Z β' fun l : N.StripLabel Ω s n₀ m => l.term Z)}
      {x₁ y₁}, x.1 = (l, p) → y.1 = (l', q) →
        ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J K x.1.2
          y.1.2 →
        (∀ z, p z = x₁ z + termSum 0 (adjoint (β - (Q.datum v).massTerm))) →
        (∀ z, q z = y₁ z + termSum 0 (adjoint (β' - (Q'.datum v).massTerm))) →
          ∃ p₁ q₁, p₁.1 = (l, x₁) ∧ q₁.1 = (l', y₁) ∧
            ArePartnerPaths ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
              ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm) J K₁ p₁.1.2 q₁.1.2 ∧
            E₁ p₁ q₁ = E' x y) :
    N.AreEndNumbers Ω n₀ s m r Z Q Q' v β β' J K E' S := by
  intro l l' t t' a a' p p' i h0 hi hl hl' hp hp' hpp
  have h1 := path_eq_add a β (Q.datum v).massTerm (Z.M / Z.r)
  have h1' := path_eq_add a' β' (Q'.datum v).massTerm (Z.M / Z.r)
  obtain ⟨p₁, q₁, h6, h7, h8, h9⟩ := hE hp hp' hpp h1 h1'
  rw [← h9]
  exact h l l' t t' _ _ p₁ q₁ i h0 hi ⟨hl.1, hl.2.shift hβ (Q.isInvertible_massTerm v)⟩
    ⟨hl'.1, hl'.2.shift hβ' (Q'.isInvertible_massTerm v)⟩ h6 h7 h8

/-- **Signs of pairs for other zero terms** are signs of pairs of static ends, if both copies of the
plug are exchanged. -/
theorem AlignedField.exists_areStopSigns_of_arePairSigns (hρ : (Q.datum v).IsLimitLine ρ)
    (hρ' : (Q'.datum v).IsLimitLine ρ')
    (hS : ∀ Z, N.IsStripSize s Z → ∃ σ, N.AreStripSigns Ω s n₀ Q.direction Z σ)
    (hZ : N.IsStripSize s Z) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) (hG : G.form = N.form)
    (hG' : G'.form = N.form) (hQ : Q.frame v = fun k y => -G.frame k y)
    (hQ' : Q'.frame v = fun k y => -G'.frame k y) {J K τ₀ τ₀' τ E'}
    (hJ : N.IsExchange s Z G G' C₀ β β' J K)
    (h : (Q.datum v).AreEndSigns β ρ Z.green (fun l : N.StripLabel Ω s n₀ Q.direction => l.term Z)
      (N.stripSigns Ω s n₀ Q.direction Z) τ₀)
    (h' : (Q'.datum v).AreEndSigns β' ρ' Z.green
      (fun l : N.StripLabel Ω s n₀ Q.direction => l.term Z) (N.stripSigns Ω s n₀ Q.direction Z) τ₀')
    (hE : FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ)) ((Q.datum v).besideStrip Z β)
      ((Q'.datum v).besideStrip Z β') J K
      ((Q.datum v).besideLimit Z β fun l : N.StripLabel Ω s n₀ Q.direction => l.term Z)
      ((Q'.datum v).besideLimit Z β' fun l : N.StripLabel Ω s n₀ Q.direction => l.term Z)
      τ₀ τ₀' τ E') :
    ∃ S, (∀ b : StripBounds, N.AreEndNumbers Ω n₀ s Q.direction r { Z with toStripBounds := b } Q Q'
        v β β' J K E' S) ∧ N.AreStopSigns Ω n₀ s r Q Q' v ρ ρ' C₀ S := by
  obtain ⟨K₁, υ, E₁, h3, h4⟩ := SliceDatum.exists_arePairSigns_of_areEndSigns h h'
    (areEndSigns_endSigns hS hZ hρ) (areEndSigns_endSigns hS hZ hρ') hE
  obtain ⟨S, h5⟩ := hZ.exists_forall_areEndNumbers (r := r) hη (Q.isInvertible_massTerm v)
    (Q'.isInvertible_massTerm v) h3.mul_self
  refine ⟨S, fun b => areEndNumbers_of_massTerm h.1 h'.1 (h5 b J K₁) h4,
    areStopSigns_of_forall hρ hρ' hS hZ hG hG' hQ hQ' ?_ h3 fun b => h5 b J K₁⟩
  obtain ⟨h7, rfl, h8⟩ := hJ
  exact ⟨h7, rfl, isCopiesStructure_of_isComplexFor h8 h3.isComplexFor
    (Q.adjoint_oppositeOperator_massTerm v) (Q'.adjoint_oppositeOperator_massTerm v)⟩

end SeibergWitten.HeegaardPlug
