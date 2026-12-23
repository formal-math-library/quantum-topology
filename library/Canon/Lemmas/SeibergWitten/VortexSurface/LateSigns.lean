/-
Operators on paths for the late solutions near a holomorphic curve, with their official signs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Couplings
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedLines

/-!
# The official signs of late solutions

Near the vortices along a holomorphic curve there are exact solutions at all large scales. At late
scales each of them has operators with its official sign, which are coupled with functions on the
strip of the curve. The gauge of these operators is one in the cores where the curve may be
exchanged with a partner.

## Main results

* `SeibergWitten.VortexSurface.exists_hasSignedOperators`: **late solutions near a holomorphic
  curve** have operators with their official signs.
-/

open FloerAnalysis Filter Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

/-- **Late solutions near a holomorphic curve have operators with their official signs**, for each
perturbation in a family. The curve `X` has the ends `Xs` and `Xt` and a partner `Q`, and the gauge
of the operators is one where the fields of the partner are read. The static field of the partner is
the direction to which the moving one-forms `v` are turned. -/
theorem exists_hasSignedOperators (m : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z ξ τ C => ∀ {Y : Type} [TopologicalSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
      [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {b₀ : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X Xs Xt : WideCurve Y g}
      {Q : Partner Y g} {v : ℝ → Y → Fin 3 → ℝ} {x x' : Y → Fin 3 → ℝ}, X.Z = C →
      X.HasLine he u Z f θ G (fun _ i => clockField he (b₀ i) (η i)) A φ z →
      X.HasPartner he u v Z f θ G A φ Q → X.IsEnd he u Z (-1) Xs → X.IsEnd he u Z 1 Xt →
      (∀ i s, Convex ℝ (Q.first.handle i s).source) →
      (∀ y, Tendsto (fun t => v t y) atBot (𝓝 (x y))) →
      (∀ y, Tendsto (fun t => v t y) atTop (𝓝 (x' y))) → ∃ τ₁ ∈ Ioc (0 : ℝ) (1 / 64), ∀ ε > 0,
      ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)
        (p : V), WideCurve.HasSignedOperators (D := P.datum p) he u Z f ξ τ₁ r τ ε b₀ η (A r) (φ r)
          (z r) (tsupport Q.first.cosine) v x x' Q.first.v X Xs Xt := by
  refine (holdsForStrips_disjoint_tsupport B).mono ?_
  intro Z ξ τ C hξ hτ ⟨hα, hβ, hτ', hτC, hC⟩ Y _ _ _ _ _ _ _ _ e he u n θ G b₀ η A φ z X Xs Xt Q v x
    x' hXC h hQ hs ht hcore hx hx'
  borelize Y
  obtain ⟨K, τ₀, τ₁, hτ₀, hτ₀₁, hτ₁, hnear⟩ := h.exists_near
  refine ⟨τ₁, ⟨hτ₀.trans_le hτ₀₁, hτ₁⟩, fun ε hε => ?_⟩
  rw [← hXC] at hτC hC
  have h1 := hQ.isExchangeable
  obtain ⟨c, hc, hcv⟩ := h1.exists_le_dotProduct
  have hd : Pairwise fun a b : Fin g × Bool =>
      Disjoint (Q.first.handle a.1 a.2).target (Q.first.handle b.1 b.2).target := h1.disjoint
  have hK : tsupport Q.first.cosine ⊆ ⋃ a : Fin g × Bool, (Q.first.handle a.1 a.2).target := by
    rw [iUnion_prod']
    exact h1.tsupport_subset
  have hτ₂ : ContDiff ℝ ∞ τ := by
    obtain ⟨δ, Z₁, h2⟩ := hτ
    exact h2.contDiff
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [hnear, h.exists_couplings hf hs ht hξ hα hβ hτ' hτC hC hε,
    eventually_ge_atTop 1] with r ⟨v₀, m, w, V, hm, hV, hE⟩ h2 hr
  have hM (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsStripTest Z.α Z.β a) :
      IsTestField univ (X.mode he u (1 / 2) f r (cutStrip ξ τ a)) ∧
      IsTestField univ (Xs.mode he u (1 / 2) f r (cutStrip ξ 1 a)) ∧
      IsTestField univ (Xt.mode he u (1 / 2) f r (cutStrip ξ 1 a)) :=
    ⟨h.isWide.isTestField_mode_cutStrip Z.r_pos hf hκ hξ hτ₂ hτC hr ha,
      hs.isWide.isTestField_mode_cutStrip Z.r_pos hf hκ hξ contDiff_const
        (by rw [hs.eq_empty]; exact disjoint_bot_right) hr ha,
      ht.isWide.isTestField_mode_cutStrip Z.r_pos hf hκ hξ contDiff_const
        (by rw [ht.eq_empty]; exact disjoint_bot_right) hr ha⟩
  intro V' _ _ P p
  exact h2.hasSignedOperators (D := P.datum p) (c₀ := (P.form p, 0)) rfl hm hV hE hτ₀₁ hr
    (F := fun a : Fin g × Bool => Q.first.handle a.1 a.2) (fun a => hcore a.1 a.2) hd
    (isClosed_tsupport _) hK h.isWide hM h1.isSteady_turn hx hx' h1.contMDiff_unitField hc hcv

end SeibergWitten.VortexSurface
