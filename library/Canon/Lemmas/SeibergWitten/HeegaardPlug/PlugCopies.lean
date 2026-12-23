/-
The exchange of two copies of the plug for a line and its partner.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCutoff

/-!
# A line and its partner in two copies of the plug

Two copies of the plug are exchanged by a complex structure near the handles. It does not depend on
the lines in both copies. So it exchanges each line and its partner.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchangeScale.cutoff_eq`: all components of the strip
  are cut off by the same function.
* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange.isCopy`: **a line and its partner** are
  exchanged.
-/

open FloerAnalysis Manifold MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {K K' : ExactField o} {m m' m₀ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {V V' : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {D : DataPath M V} {D' : DataPath M V'} {t : V} {t' : V'} {β : (D.datum t).ZeroTerm}
  {β' : (D'.datum t').ZeroTerm}
  {J C : Copies (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (D.datum t).pairs))
      (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (D'.datum t').pairs)) →L[ℝ]
    Copies (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (D.datum t).pairs))
      (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (D'.datum t').pairs))}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The exchange does not see the pairs of the copies. -/
private theorem IsExchange.exists_areSides (h : N.IsExchange s Z K K' m β β' J C)
    {E E' : ExchangeSide M g} {A₁ φ₁ A₂ φ₂ : ℝ → ℝ → M → ℍ[ℝ]}
    (hE : E = N.exchangeSide s m₀ (-1) K A₁ φ₁) (hE' : E' = N.exchangeSide s m' 1 K' A₂ φ₂) :
    ∃ h : ExchangeSide.AreSides (D.datum t) (D'.datum t') Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e)) E E', J = h.exchange ∧
        IsCopiesStructure Z.green (-(D.datum t).green β) Z.green (-(D'.datum t').green β') J C := by
  subst hE hE'
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨⟨h1.exists_isStripExchange, h1.lt, h1.sine₁_eq_zero, h1.areCores,
    ⟨h1.isSmooth.1, h1.isSmooth.2, h1.isSmooth.3, h1.isSmooth.4⟩,
    ⟨h1.isSmooth'.1, h1.isSmooth'.2, h1.isSmooth'.3, h1.isSmooth'.4⟩, h1.eq⟩, h2, h3⟩

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- All components of the strip are cut off by the same function. -/
theorem IsExchangeScale.cutoff_eq (h : N.IsExchangeScale s Z) (i j : Fin g) :
    Z.cutoff i = Z.cutoff j := by
  have h1 {r : ℝ} (hr : r ≤ s.right + s.room) :
      edgePlaces (N.rayPlace s r) i = edgePlaces (N.rayPlace s r) j :=
    funext fun _ => by simp only [edgePlaces, h.rayPlace_eq _ hr]
  have h2 := s.room_pos
  refine StripSize.cutoff_eq ?_ ?_
  · rw [h.isStripSize.p₁_eq, h1 (by linarith)]
  · rw [h.isStripSize.q_eq, h1 (by linarith)]

variable {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {v : ℝ → M → Fin 3 → ℝ} {f : ℂ → ℝ} {θ : ℝ → M → ℝ} {n : ℕ}
  {G : Fin n → ℝ → ℝ → M → SpinorPair} {A₁ φ₁ A₂ φ₂ A₃ φ₃ : ℝ → ℝ → M → ℍ[ℝ]} {Q : Partner M g}
  {X : WideCurve M g} {ρ : ℝ} {γ γ' : M → ℂ}

/-- **The exchange of two copies of the plug** exchanges a line and its partner. The matrix `m` of
the exchange mixes only cores which the matrix `m₀` of the partner mixes. -/
theorem IsExchange.isCopy (hJ : N.IsExchange s Z K K' m β β' J C)
    (hZ : N.IsExchangeScale s Z) (h : X.HasPartner he u v Z f θ G A₁ φ₁ Q)
    (h₁ : Q.first = N.exchangeSide s m₀ (-1) K A₂ φ₂)
    (h₂ : Q.toExchangeSide = N.exchangeSide s m' 1 K' A₃ φ₃) (hm : ∀ i j, m i j ≠ 0 → m₀ i j ≠ 0)
    (hD : AreOpposite e (D.datum t).frame u (D.datum t).field 0 0)
    (hD' : AreOpposite Q.frame (D'.datum t').frame Q.field (D'.datum t').field 0 0)
    (hγ : γ ∈ gaugeGroup M) (hγ' : γ' ∈ gaugeGroup M) (hγ1 : ∀ y, Q.first.cosine y ≠ 0 → γ y = 1)
    (hγ1' : ∀ y, Q.cosine y ≠ 0 → γ' y = 1) (hβ : β.toLinearMap.IsSymmetric)
    (hβ' : β'.toLinearMap.IsSymmetric) (hi : ((D.datum t).line (.const ℝ β)).IsInvertible)
    (hi' : ((D'.datum t').line (.const ℝ β')).IsInvertible)
    {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (D'.datum t').pairs))}
    (hs : Q.curve.IsStaticEnd Q.isFrame Q.field Z f Z.cutoff ρ (Q.form ρ 0) (Q.spinor ρ 0)
      (fun V => (D'.datum t').oppositePath γ' (turnBack Q.turn Q.v 1 V))
        (oppositeOperator ((D'.datum t').green β')) s') :
    Q.IsCopy v he u Z f Z.cutoff ρ (fun V => (D.datum t).oppositePath γ (turnBack v Q.first.v 1 V))
      (oppositeOperator ((D.datum t).green β))
      (fun V => (D'.datum t').oppositePath γ' (turnBack Q.turn Q.v 1 V))
      (oppositeOperator ((D'.datum t').green β')) s'
      (fun e i j => m (edgeHandle i e) (edgeHandle j e)) J C := by
  obtain ⟨hS, rfl, hC⟩ := hJ.exists_areSides h₁ h₂
  refine h.isCopy ⟨hS.isStripExchange.transpose.mem_orthogonalGroup, fun {e i j} hij => ?_⟩
    (fun {i j x} _ => congrFun (hZ.cutoff_eq i j) x) hD hD' hγ hγ' hγ1 hγ1' hβ hβ' hi hi' hS hC hs
  rw [h₁]
  exact hm _ _ hij

end SeibergWitten.HeegaardPlug.AlignedField
