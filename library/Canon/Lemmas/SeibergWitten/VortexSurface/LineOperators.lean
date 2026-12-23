/-
The operators of one line along a holomorphic curve exist.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedLines
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.EndMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedStrips

/-!
# The operators of one line exist

The linearised equations at an exact solution lead to those at an explicit pair near it. We put the
turn of the one-forms behind this path. If the operators at the explicit pair are coupled to the
functions on the strip of a curve, then so are the turned ones.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsExplicitPath.exists_hasOperators`: **the operators of
  one line.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer Set Topology UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace
open private inner_fibreMul from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryTurns
open private unitaryTerm_const from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedStrips

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {ξ : Fin g → ℝ → ℝ}
  {τ r : ℝ} {β : D.ZeroTerm} {k : D.Slice → ℂ}

/-- One end of a line, from its explicit limits, the isometries `γ` and the couplings. -/
private theorem isLineEnd {A φ : D.Slice → ℍ[ℝ]} (hP : ∀ a V, IsTestField univ V →
      IsTestField univ (pathHessian he u a (fun _ => A) (fun _ => φ) V))
    {v m x w : D.Slice → Fin 3 → ℝ} (hv : Continuous v ∧ (∀ y, v y ⬝ᵥ v y = 1) ∧
      IsUniformlyOnto he u (fun _ => v) (fun _ => m) τ r (fun _ _ => 1) (fun _ => A) fun _ => φ)
    {s : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {p₀ : D.ZeroTerm} {p : Path p₀ s.β₂} (hp : SliceDatum.IsExplicitEnd he u v m τ r (fun _ => 1)
      (oppositeOperator (D.green β)) k A φ p) {γ : unitInterval → D.ZeroTerm × D.ZeroTerm}
    (hγ : IsUnitaryPath (oppositeOperator (D.green β)) (fun z => .const ℝ (γ z).1)
      (fun z => .const ℝ (γ z).2) γ γ) (hγι : ∀ (z : unitInterval) V, IsTestField univ V →
      fibreMul volume 2 (.const ℝ (γ z).1) (D.oppositePath k (turnBack (fun _ => x) w z V)) =
        D.oppositePath k V) {p' : Path s.β₂ (s.turned (γ 1)).β₂}
    (hp' : ∀ z, p' z = unitaryLimit (γ z) s.β₂)
    (hi : ∀ z, (greenOperator (oppositeOperator (D.green β))
      (.const ℝ (p.trans p' z))).IsInvertible) {X : WideCurve D.Slice g}
    (hX : X.IsStaticEnd he u Z f ξ r A φ (D.oppositePath k) (oppositeOperator (D.green β)) s)
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f r (cutStrip ξ 1 a))) :
    IsLineEnd he u Z f ξ τ r A φ β k x w ⟨s.turned (γ 1), p₀, p.trans p'⟩ X where
  exists_terms := ⟨v, m, s.β₂, p, p', rfl, hv, hp, fun z => by
    rw [hp' z, ← unitaryTerm_const]
    exact hX.isPairOperator.turned (hγ.isTurnPath.isTurn z) (hγ.norm_apply z) (hγι z) hP⟩
  isInvertible := hi
  isStaticEnd := hX.of_isTurn (hγ.isTurnPath.isTurn 1) (hγ.norm_apply 1 0) (hγι 1) hP hM

/-- The operators of a line, from its moving terms, its ends and the isometries `γ`. -/
private theorem hasOperators {χ : ℂ → ℝ} {ε : ℝ} {n : ℕ} {W₁ : Fin n → ℝ → D.Slice → SpinorPair}
    {A φ : ℝ → D.Slice → ℍ[ℝ]} (hP : ∀ a V, IsTestField univ V →
      IsTestField univ (pathHessian he u a A φ V))
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪D.oppositePath k V, D.oppositePath k V'⟫ =
        ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {v : ℝ → D.Slice → Fin 3 → ℝ} {x x' w : D.Slice → Fin 3 → ℝ} {γ d b₁ : ℝ →ᵇ D.ZeroTerm}
    (hγ : IsTurn (oppositeOperator (D.green β)) γ d) (hγ1 : ∀ t x, ‖γ t x‖ = ‖x‖)
    (hγι : ∀ V, IsTestField univ V →
      fibreMul volume 2 γ (D.oppositePath k (turnBack v w 1 V)) = D.oppositePath k V)
    {s t : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {b : unitInterval → ℝ →ᵇ D.ZeroTerm}
    {W : unitInterval → Fin n → SquarePaths (Completion (SmoothSection D.pairs))}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs))} {X Xs Xt : WideCurve D.Slice g}
    (h : IsMovedLine 1 (oppositeOperator (D.green β)) s t b W)
    (hE : ∀ᶠ T in atTop, IsLineEnd he u Z f ξ τ r (A (-T)) (φ (-T)) β k x w s Xs ∧
      IsLineEnd he u Z f ξ τ r (A T) (φ T) β k x' w t Xt)
    (hW : W 1 = fun i => D.oppositePath k (turnBack v w 1 (W₁ i)))
    (hb₁ : IsPairOperator he u (D.oppositePath k) (oppositeOperator (D.green β)) b₁ A φ)
    (hb : b 1 = unitaryTerm γ d b₁)
    (hX : X.IsNearCoupling he u Z f ξ χ ε r A φ (D.oppositePath k) N N')
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f r (cutStrip ξ χ a)))
    (hXβ : Tendsto (X.stripTerm Z) atBot (𝓝 s.β₁) ∧ Tendsto (X.stripTerm Z) atTop (𝓝 t.β₁))
    (hK : ∀ κ, coupledOperator Z.green (oppositeOperator (D.green β))
        (fibreMul volume 2 (adjointTerm γ) ∘L N) (fibreMul volume 2 (adjointTerm γ) ∘L N')
          (X.stripTerm Z) (b 1) κ ∈
      greenHull 1 (greenSum Z.green (adjoint (oppositeOperator (D.green β))))
        (s.toCoupledEnd.path κ 1) (t.toCoupledEnd.path κ 1)) :
    WideCurve.HasOperators he u Z f ξ τ r χ ε W₁ A φ β k v x x' w s t b W
      (fibreMul volume 2 (adjointTerm γ) ∘L N) (fibreMul volume 2 (adjointTerm γ) ∘L N')
        X Xs Xt where
  isMovedLine := h
  eventually_isLineEnd := hE
  clock_eq := congrFun hW
  inner_eq hV hV' := (inner_fibreMul hγ1 _ _).symm.trans
    ((congrArg₂ (inner ℝ) (hγι _ hV) (hγι _ hV')).trans (hι _ _ hV hV'))
  isPairOperator := by
    rw [hb]
    exact hb₁.turned hγ hγ1 hγι hP
  isNearCoupling := hX.of_isTurn hγ hγ1 hγι (hP (-1)) hM
  tendsto_stripTerm := hXβ
  mem_greenHull := hK

/-- **The operators of one line**: the explicit path, and then the isometries `γ`, which turn the
one-forms from `v` to `w`. The couplings `N` and `N'` at the explicit pair are given. -/
theorem _root_.FurtherProofs.MonopoleKnot.SliceDatum.IsExplicitPath.exists_hasOperators
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) D.Slice))) (hu0 : ∀ x, u x ≠ 0)
    {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {σ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs)))} {n : ℕ} {c : Fin n → ℝ → ℝ}
    {η : Fin n → D.Slice → Fin 3 → ℝ} {A φ : ℝ → D.Slice → ℍ[ℝ]}
    {path : ℝ → MonopoleFloer.Field D.Slice} {s₀ t₀ : D.Limit}
    {b : unitInterval → ℝ →ᵇ D.ZeroTerm} {p q : unitInterval → D.ZeroTerm}
    (h : SliceDatum.IsExplicitPath he u ρ β σ c η A φ path s₀ t₀ k b p q)
    (hc : ∀ i, IsTestField univ (clockField he (c i) (η i)))
    {K τ₀ : ℝ} {v₀ m w₀ : ℝ → D.Slice → Fin 3 → ℝ} {n₀ : ℕ} {W₀ : Fin n₀ → ℝ → D.Slice → SpinorPair}
    (h₀ : IsMovingStart he u w₀ v₀ m K τ₀ r (fun _ _ => 1) W₀ A φ) (hτ : τ₀ ≤ τ) (hr : 1 ≤ r)
    (hp : SliceDatum.IsExplicitEnd he u (v₀ (-r ^ τ₀)) (m (-r ^ τ₀)) τ r (fun _ => 1)
      (oppositeOperator (D.green β)) k (A (-r ^ τ₀)) (φ (-r ^ τ₀)) p)
    (hq : SliceDatum.IsExplicitEnd he u (v₀ (r ^ τ₀)) (m (r ^ τ₀)) τ r (fun _ => 1)
      (oppositeOperator (D.green β)) k (A (r ^ τ₀)) (φ (r ^ τ₀)) q)
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪D.oppositePath k V, D.oppositePath k V'⟫ =
        ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {v : ℝ → D.Slice → Fin 3 → ℝ} {x x' w : D.Slice → Fin 3 → ℝ}
    {γ d : unitInterval → ℝ →ᵇ D.ZeroTerm} {g₀ g₁ : unitInterval → D.ZeroTerm × D.ZeroTerm}
    (hγ : IsUnitaryPath (oppositeOperator (D.green β)) γ d g₀ g₁)
    (hγι : ∀ (z : unitInterval) V, IsTestField univ V →
      fibreMul volume 2 (γ z) (D.oppositePath k (turnBack v w z V)) = D.oppositePath k V ∧
      fibreMul volume 2 (.const ℝ (g₀ z).1) (D.oppositePath k (turnBack (fun _ => x) w z V)) =
        D.oppositePath k V ∧
      fibreMul volume 2 (.const ℝ (g₁ z).1) (D.oppositePath k (turnBack (fun _ => x') w z V)) =
        D.oppositePath k V)
    {χ : ℂ → ℝ} {ε : ℝ}
    {s t : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs))} {X Xs Xt : WideCurve D.Slice g}
    (hs : p 1 = s.β₂) (ht : q 1 = t.β₂)
    (hXs : Xs.IsStaticEnd he u Z f ξ r (A (-r ^ τ₀)) (φ (-r ^ τ₀)) (D.oppositePath k)
      (oppositeOperator (D.green β)) s)
    (hXt : Xt.IsStaticEnd he u Z f ξ r (A (r ^ τ₀)) (φ (r ^ τ₀)) (D.oppositePath k)
      (oppositeOperator (D.green β)) t)
    (hX : X.IsNearCoupling he u Z f ξ χ ε r A φ (D.oppositePath k) N N')
    (hMs : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (Xs.mode he u (1 / 2) f r (cutStrip ξ 1 a)))
    (hMt : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (Xt.mode he u (1 / 2) f r (cutStrip ξ 1 a)))
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f r (cutStrip ξ χ a)))
    (hXβ : Tendsto (X.stripTerm Z) atBot (𝓝 s.β₁) ∧ Tendsto (X.stripTerm Z) atTop (𝓝 t.β₁))
    (hK : ∀ κ, coupledOperator Z.green (oppositeOperator (D.green β)) N N' (X.stripTerm Z) (b 1) κ ∈
      greenHull 1 (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) (s.path κ 1)
        (t.path κ 1)) :
    ∃ (s' t' : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)))
      (b' : unitInterval → ℝ →ᵇ D.ZeroTerm)
      (W : unitInterval → Fin n → SquarePaths (Completion (SmoothSection D.pairs)))
      (N₁ N₁' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
        SquarePaths (Completion (SmoothSection D.pairs))),
      s'.start = β - t₀.term ∧ t'.start = β - s₀.term ∧ b' 0 = b 0 ∧
      (W 0 = fun i => D.oppositePath k (clockField he (c i) (η i))) ∧
      WideCurve.HasOperators he u Z f ξ τ r χ ε (fun i => clockField he (c i) (η i)) A φ β k v x x'
        w s' t' b' W N₁ N₁' X Xs Xt := by
  have hA := h₀.contMDiff_form
  have hφ := h₀.contMDiff_spinor
  have hP (a : ℝ) (V : ℝ → D.Slice → SpinorPair) (hV : IsTestField univ V) :
      IsTestField univ (pathHessian he u a A φ V) := hV.pathHessian hu hu0 hA hφ a
  have hc' (t : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × D.Slice => (t, p.2) := contMDiff_const.prodMk contMDiff_snd
  have hP' (t a : ℝ) (V : ℝ → D.Slice → SpinorPair) (hV : IsTestField univ V) :
      IsTestField univ (pathHessian he u a (fun _ => A t) (fun _ => φ t) V) :=
    hV.pathHessian (A := fun _ => A t) (φ := fun _ => φ t) hu hu0 (hA.comp (hc' t))
      (hφ.comp (hc' t)) a
  have hv₀ (t : ℝ) : Continuous (v₀ t) :=
    (h₀.contMDiff_unit.comp (contMDiff_const.prodMk contMDiff_id)).continuous
  have h7 := (h₀.isUniformlyOnto.mono hτ hr).of_end h₀.eq_end (s := -1) (by simp)
  have h8 := (h₀.isUniformlyOnto.mono hτ hr).of_end h₀.eq_end (s := 1) (by simp)
  simp only [neg_one_mul, one_mul] at h7 h8
  let P : Path (p 0) s.β₂ := ⟨⟨p, h.continuous.2.1⟩, rfl, hs⟩
  let Q : Path (q 0) t.β₂ := ⟨⟨q, h.continuous.2.2⟩, rfl, ht⟩
  have h0 := hγ.exists_isMovedLine (⟨⟨b, h.continuous.1⟩, rfl, rfl⟩ : Path (b 0) (b 1)) P Q
    h.tendsto h.isInvertible
    (w' := fun z i => D.oppositePath k (turnBack v w z (clockField he (c i) (η i))))
    (fun z i => (hγι z _ (hc i)).1) hK
  obtain ⟨p', q', b', W, hp', hq', h1, h2, ⟨e0, e1, e2, e3⟩, h3⟩ := h0
  refine ⟨⟨s.turned (g₀ 1), p 0, P.trans p'⟩, ⟨t.turned (g₁ 1), q 0, Q.trans q'⟩, b', W,
    fibreMul volume 2 (adjointTerm (γ 1)) ∘L N, fibreMul volume 2 (adjointTerm (γ 1)) ∘L N',
    h.start_eq.1, h.start_eq.2, e0, e2, ?_⟩
  refine hasOperators hP hι (hγ.isTurnPath.isTurn 1) (hγ.norm_apply 1)
    (fun V hV => (hγι 1 V hV).1) h1 ?_ e3 h.isPairOperator e1 hX hM hXβ h3
  filter_upwards [eventually_ge_atTop (r ^ τ₀)] with T hT
  obtain ⟨-, -, -, -, h4, h5⟩ := h₀.eq_end (-1) (by simp) T hT
  obtain ⟨-, -, -, -, h4', h5'⟩ := h₀.eq_end 1 (by simp) T hT
  simp only [neg_one_mul, one_mul] at h4 h5 h4' h5'
  rw [h4, h5, h4', h5']
  exact ⟨isLineEnd (hP' _) ⟨hv₀ _, h₀.dotProduct_unit _, h7⟩ hp hγ.limit_atBot
      (fun z V hV => (hγι z V hV).2.1) hp' (fun z => (h2 z).1) hXs hMs,
    isLineEnd (hP' _) ⟨hv₀ _, h₀.dotProduct_unit _, h8⟩ hq hγ.limit_atTop
      (fun z V hV => (hγι z V hV).2.2) hq' (fun z => (h2 z).2) hXt hMt⟩

end SeibergWitten.VortexSurface
