/-
The official signs of the solutions near a generator and a page of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.CurvesOfPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopLines
import Canon.Lemmas.SeibergWitten.VortexEnd.SharedRows

/-!
# The signs of pages

Near a generator and a page of a plug there are exact solutions with two clocks. Their official
signs are products of the signs of their ends.

## Main results

* `SeibergWitten.HeegaardPlug.holdsWithScale_hasClockSign_page`: the sign of a line with two clocks
  which belong together, from its curve.
* `SeibergWitten.HeegaardPlug.exists_holds_hasClockSign_page`: **the solutions near a page exist,
  with their signs.**
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} {m : Y → Fin 3 → ℝ}

/-- **The official sign of a line with two clocks** which belong together is the product of the
signs of its ends. -/
theorem holdsWithScale_hasClockSign_page (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (Ω : StripSigns E or P ν δ₀) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (n₀ : ℕ)
    (b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hb : ∀ (n : ℕ) {d : ℝ} (sc : FineScale w d) (K : ℝ), b n { sc with bound := K } = b n sc) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} sc η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
      Q.direction = m → ∀ {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ y, u y = N.vector (m y) y) →
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize sc Z → Z.toStripBounds = b n sc →
        N.HasEnds Ω sc η n₀ Q Z →
      ∀ {θ : ℝ → Y → ℝ} {w' : Fin 2 → ℝ → ℝ} {η' : Fin 2 → Y → Fin 3 → ℝ} {A' φ : ℝ → ℝ → Y → ℍ[ℝ]}
        {z : ℝ → ℝ → MonopoleFloer.Field Y} {l l' : N.StripLabel Ω sc n₀ m} {x : E.Generator}
        {u₁ u₂ : EndLabel (E.genus + 1 - 1)} {X : WideCurve Y (E.genus + 1 - 1)},
        l.1 = (N.liftEnd η x u₁, 0) → l'.1 = (N.liftEnd η x u₂, 0) → IsEndLabel P n₀ x u₁ →
        IsEndLabel P n₀ x u₂ → N.IsPageCurve Ω sc Z u w' η' θ A' φ z l l' X →
      ∀ᶠ r in atTop, let B := Q.opposite.datum r
        ∀ ρ, B.IsLimitLine ρ → ∀ σ₀ e, N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e →
        ∀ {W : ℝ → Y → Fin 3 → ℝ} {S : ℝ} {left right : MonopoleFloer.Field Y},
          B.IsRigidLine W S (fun j t => w' j (-t)) η' left right (reverseField (z r)) →
          ∀ s t, B.IsLimitAt (W (-S)) left s → B.IsLimitAt (W S) right t →
            B.HasClockSign ρ (fun j t => w' j (-t)) η' s t (reverseField (z r))
              (frameSign (Pi.basisFun ℝ (Fin 2)) * (e u₂ * e u₁ : ℤˣ)) := by
  have hL := holdsWithScale_of_holdsForStrips hA
    (fun B => exists_hasStripSign_page B (VortexLine.exists_isProfile (κ := 1 / 2)
      (by norm_num)).choose_spec) b hb
  have hξ := holdsWithScale_exists_isEdgeCutoff (F := F) hA hw
  refine (((hL.and hξ).and (holdsWithScale_hasClockSign_common hA hF hwind hw Ω hm1 (x' := x') n₀ b
    hb 2 2)).and (holdsWithScale_sign_eq_one hA Ω n₀ b hb)).mono ?_
  rintro n d H μ B sc η N ⟨⟨⟨hL, hξ⟩, h0⟩, h2⟩ G G₀ Q hN hQ u hu Z hZ hZb hends
  intro θ w' η' A' φ z l l' x u₁ u₂ X hl hl' hu₁ hu₂ hX
  obtain ⟨G', v, X₀, X₁, hG, hX', hpart⟩ := hX.exists_isLabelledCurve
  have h1 := Z.isEdgeCutoff_cutoff (hξ hZ)
  obtain ⟨δ₁, hδ₁, hL⟩ := hL Z hZb hZ ∅ finite_empty (by simp) _ h1
  obtain ⟨δ₂, hδ₂, h0⟩ := h0 G G₀ Q hN hQ hu hZ hZb hends ∅ finite_empty (by simp) _ h1
  obtain ⟨χ, hχ⟩ := exists_isPointCutoff finite_empty one_pos
  have h3 {x : ℝ} : IsPointCutoff x ∅ χ := { hχ with eq_one := fun _ => hχ.eq_one (by simp) }
  obtain ⟨t₁, -, hL⟩ := hL χ h3
  obtain ⟨t₂, -, h0⟩ := h0 χ h3
  by_cases hσ : N.AreStripSigns Ω sc n₀ m Z (N.stripSigns Ω sc n₀ m Z)
  swap
  · refine .of_forall fun r => ?_
    rintro D ρ hρ σ₀ e ⟨e', y₀, v₀, -, -, -, -, ⟨S, hS, -⟩, -⟩
    exact (hσ (hQ ▸ (hS Z hZ).1)).elim
  have hl₁ : l.1.1.2.1 = x := by rw [hl]; rfl
  obtain ⟨i₁, h₁⟩ := h2 hZ hZb hX'.hasLine.isWide hX.potential_eq hσ (s := l) (t := l')
    (by rw [AlignedField.StripLabel.turns, hl])
    (by rw [AlignedField.StripLabel.turns, hl', hl₁]; rfl)
    (by rw [AlignedField.StripLabel.term, ← hX'.hasSameEnd_start.stripTerm_eq]
        exact hX'.isEnd_start.tendsto_stripTerm_atBot)
    (by rw [AlignedField.StripLabel.term, ← hX'.hasSameEnd_end.stripTerm_eq]
        exact hX'.isEnd_end.tendsto_stripTerm_atTop)
  have h4 := h0 ∅ (empty_subset _) rfl hX.eq_empty hl hl' hu₁ hu₂ hX' fun l₀ h4 h5 h6 => by
    obtain ⟨Q₀, hQ₀, hQ₁⟩ := hpart l₀ h4 h5 h6
    have h7 (y) (hy : y ∈ tsupport (η' 0)) : Q₀.first.cosine y = 0 ∧ Q₀.first.sine y = -1 := by
      have h8 : N.exchangeAngle sc y = Real.pi / 2 := by
        rw [AlignedField.exchangeAngle, N.coreFunction_eq_zero fun j h =>
          disjoint_left.1 (hX.disjoint_tsupport 0) hy (N.handle_subset j h), sub_zero, mul_one]
      rw [hQ₀.first_eq]
      simp [AlignedField.exchangeSide, h8]
    exact ⟨Q₀, hQ₀, hQ₁, hG.areLinear hX'.hasLine hQ₁ h7,
      hL ∅ (empty_subset _) hX.eq_empty hX'.hasLine hQ₁ hG h7 i₁⟩
  refine h4.mono fun r h => ?_
  intro D ρ hρ σ₀ e he W S left right hpath s₀ t₀ hs₀ ht₀
  have hp : (fun t => gaugeField D.isLocalFrameOn D.field (fun _ => 1) (reverseField (z r) t)) =
      reverseField (z r) := funext fun t => by
    rw [gaugeField_one]
    rfl
  have h5 := (congrArg (fun p => D.HasClockSign ρ (fun j t => w' j (-t)) η' s₀ t₀ p _) hp).mp <|
    h ρ hρ σ₀ e he (fun _ => 1) (const_mem_gaugeGroup norm_one)
      ((congrArg (D.IsRigidLine W S (fun j t => w' j (-t)) η' left right) hp).mpr hpath) s₀ t₀
        hs₀ ht₀
  rw [h₁, even_two.neg_one_pow, mul_one, one_mul, Int.units_coe_mul_self, one_mul] at h5
  rw [Units.val_mul]
  exact h5

/-- **The solutions near a generator and a page** exist for all fine fields. Their official signs
are the products of the signs of both ends. -/
theorem exists_holds_hasClockSign_page (hE : IsGenericDiagram E)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint) (hF : IsThinning F)
    (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀)
    (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (Ω : StripSigns E or P ν δ₀)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {n₀ : ℕ}
    (hn₀ : ∀ x j, |x' x j| ≤ n₀) (hT : T ≤ n₀)
    (x : E.spinGenerators s) (X : (F 0).PageDisc) :
    ∃ O ∈ 𝓝 ((0 : ℝ), X.point 0), ∀ {O' : Set (ℝ × Y)} (Z : X.Clocks O'), O' ⊆ O →
      ∃ (κ ℓ : ℝ) (C : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), 0 < κ ∧ 0 < ℓ ∧
        ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
        HoldsWithScale F w A P ν ε δ fun {_ h H _ _} sc η N =>
          ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
            (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ k : ℕ, (k + 1 : ℕ) < T →
            ∃ (v : (y : Y) → TangentSpace (𝓡 3) y) (δ₁ η₁ : ℝ)
              (R : N.RigidSurface (K h H.stretch H.radius) κ ℓ C η (fun _ => x.1.1) v (G x) (G x)
                x.1.1 k (k + 1) 2 δ₁ η₁ (some X.time)), δ₁ ≤ 1 / 10 ∧ η₁ ≤ 1 / 4 ∧
              direction N.isFrame v = m ∧
              ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) ∧
              R.IsPage (x' x) Z ∧ R.HasEnds x.1.1 ∧ ∃ x₁ x₂ z, R.AreLines x.1.1 ε₁ x₁ x₂ z ∧
              ∀ᶠ r in atTop, let B := Q.opposite.datum r
                ∀ ρ, B.IsLimitLine ρ → ∀ σ₀ e, N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e → ∀ left right,
                  B.IsRigidLine (fun _ => r • (G x).field) (-(1 / 2)) (fun i t => R.weight i (-t))
                    R.test left right (reverseField (z r)) → ∀ s t,
                  B.IsLimitAt (r • (G x).field) left s → B.IsLimitAt (r • (G x).field) right t →
                    B.HasClockSign ρ (fun i t => R.weight i (-t)) R.test s t (reverseField (z r))
                      (frameSign (Pi.basisFun ℝ (Fin 2)) *
                        (e (x' x, k + 1) * e (x' x, k) : ℤˣ)) := by
  refine (exists_holds_isPageCurve hE hD hz hF ht hcl hwind hv hw hA hx' Ω hm hm1 hn₀ hT x X).imp
    fun O => And.imp_right fun hG O' Z hO => ?_
  obtain ⟨κ, ℓ, C, K, hκ, hℓ, b, hb, ε₀, hε₀, hG⟩ := hG Z hO
  refine ⟨κ, ℓ, C, K, hκ, hℓ, ε₀, hε₀, fun ε₁ hε₁ hfine => ((hG ε₁ hε₁ hfine).and
    (holdsWithScale_hasClockSign_page hA hF hwind hw Ω hm1 (x' := x') n₀ b hb)).mono ?_⟩
  intro n d H μ B sc η N h G G₀ Q hN hQ hG₀ hs k hk
  obtain ⟨v, δ₁, η₁, R, Z₁, l, l', hδ₁, hη₁, hvm, hvN, hvs, hv0, hR, hends, hZ₁, hZ₁b, hZ₁e, hl,
    hl', x₁, x₂, z, hz, θ, A', φ, X', hX'⟩ := h.1 G G₀ Q hN hQ hG₀ hs k hk
  refine ⟨v, δ₁, η₁, R, hδ₁, hη₁, hvm, hvs, hR, hends, x₁, x₂, z, hz, ?_⟩
  have hu {i : ℕ} (hi : i < T) : IsEndLabel P n₀ x.1 (x' x, i) :=
    ⟨fun j => ⟨hx' x j, hn₀ x j⟩, Nat.cast_le.1 (hi.le.trans hT)⟩
  have hk' : (k : ℝ) < T := (Nat.cast_lt.2 k.lt_succ_self).trans hk
  filter_upwards [h.2 G G₀ Q hN hQ hvN hZ₁ hZ₁b hZ₁e hl hl' (hu hk') (hu hk) hX'] with r h
  exact fun ρ hρ σ₀ e he left right hpath s₁ t₁ hs₁ ht₁ => h ρ hρ σ₀ e he hpath s₁ t₁ hs₁ ht₁

end SeibergWitten.HeegaardPlug
