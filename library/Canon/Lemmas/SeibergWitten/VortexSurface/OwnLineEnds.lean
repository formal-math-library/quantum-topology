/-
The signs of the own ends of a line.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OwnEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.EqualExactEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.StraightTerms

/-!
# The signs of the own ends of a line

A line in a plug comes to rest near the static curve of a label. Its last pair is explicit, and
there is an exact solution near it. The terms of both are near each other, so the straight path
between them has inverses, and the signs do not change. This solution is a turn of that of the
label.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasSameEnd.exists_eventually_eq`: **the own end of a line
  and the exact end of its label** have the same signs.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer Set Topology UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot.SliceDatum
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

open private isTestField_turnBack from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Datum

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
  {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice)

include he ho hγ

/-- The products of variations with turned one-forms. -/
private theorem inner_oppositePath_turnBack {v w : D.Slice → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
    (hc : 0 < c) (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) (r : unitInterval)
    {V V' : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V') :
    ⟪D.oppositePath γ (turnBack (fun _ => v) w r V),
      D.oppositePath γ (turnBack (fun _ => v) w r V')⟫ =
        ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
  have h1 := isTestField_turnBack hw hc (.const D.isLocalFrameOn hv) (fun _ => hvw) r hV
  have h2 := isTestField_turnBack hw hc (.const D.isLocalFrameOn hv) (fun _ => hvw) r hV'
  refine (SliceDatum.inner_oppositePath (he := he) hγ ho h1.1 h2.1).trans
    (integral_congr_ae (.of_forall fun p => ?_))
  let T : SpinorPair →ₗᵢ[ℝ] SpinorPair := ⟨formMul (star (turnPath (v p.2) (w p.2) r)),
    norm_formMul ((norm_star _).trans (norm_turnPath (hc.trans_le (hvw p.2)) r.2))⟩
  exact T.inner_map_map _ _

set_option maxHeartbeats 400000 in -- the statement is long
/-- The exact solution at the own end of a line, and the path between their last terms. -/
private theorem exists_exact {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {ε ρ τ : ℝ}
    (hρ : 1 ≤ ρ) (hτ : τ ≤ 1 / 64)
    (hst : ∀ {v m : D.Slice → Fin 3 → ℝ} {A φ : D.Slice → ℍ[ℝ]} {V : D.Slice → SpinorPair}
      {x : MonopoleFloer.Field D.Slice}
      {ι : (ℝ → D.Slice → SpinorPair) → SquarePaths (Completion (SmoothSection D.pairs))}
      {R : PathOperator (Completion (SmoothSection D.pairs))} {β γ : D.ZeroTerm},
      Continuous v → (∀ y, v y ⬝ᵥ v y = 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsUniformlyOnto he u (fun _ => v) (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => A)
        (fun _ => φ) →
      IsSlowlySmall he u (fun _ => v) (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => V) →
      IsNearbyEnd e (1 / 64) ρ A φ V x →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A) (fun _ => φ) →
      IsPairOperator he u ι R (.const ℝ γ) (fun _ y => imQ (x.1 y)) (fun _ => x.2) →
      IsSmallTerm ε R (β.compLpL 2 volume) ((γ - β).compLpL 2 volume) ∧
        ((greenOperator R (.const ℝ β)).IsInvertible → ∀ r ∈ Icc (0 : ℝ) 1,
          (greenOperator R (.const ℝ (AffineMap.lineMap β γ r))).IsInvertible))
    {A φ : D.Slice → ℍ[ℝ]} {β : D.ZeroTerm} {v w : D.Slice → Fin 3 → ℝ}
    {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {X X₀ : WideCurve D.Slice g} (h : IsLineEnd he u Z f η τ ρ A φ β γ v w s X)
    (hβ : (D.line (.const ℝ β)).IsInvertible) {b₀ : MonopoleFloer.Field D.Slice}
    (hb₀ : D.perturbation = fun _ => b₀) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c)
    (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) {t : D.Limit}
    {k₀ : D.turns} (hs : s.start = β - Limit.term (k₀ • t)) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) (ha₀ : a.start = β - t.term)
    (ha : IsExactEnd he u Z f η ρ 1 x β v w a X₀) (has : a.β₁ = s.β₁) :
    ∃ (k₁ : D.turns) (w₁ : D.Slice → ℂ) (V : D.Slice → SpinorPair)
      (s₁ : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)))
      (b : D.ZeroTerm) (p : Path s.start b) (p' : Path b s.β₂) (k : unitInterval → D.turns),
      (w₁ ∈ gaugeGroup D.Slice ∧ ∀ y, γ y * w₁ y = (k₁.1 y : ℂ)) ∧
      (IsNearbyEnd e (1 / 64) ρ A φ V (gaugeField he u w₁ x) ∧
        ∀ s, windowFour e (fun _ => V) s ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ)) ∧
      IsExactEnd he u Z f η ρ γ (gaugeField he u w₁ x) β v w s₁ X ∧
      (s₁.β₁ = s.β₁ ∧ s₁.n = s.n ∧ s₁.n' = s.n' ∧ s₁.start = β - Limit.term (k₁ • t)) ∧
      s.terms = p.trans p' ∧ k 0 = 1 ∧
      Continuous (fun q : unitInterval × D.Slice => ((k q.1).1 q.2 : ℂ)) ∧
      (∀ z : unitInterval, (z : ℝ) ≤ 1 / 2 → p z = β - Limit.term (k z • k₀ • t)) ∧
      (∀ z : unitInterval, (z : ℝ) = 1 / 2 → k z * k₀ = k₁) ∧
      (∀ z : unitInterval, 1 / 2 ≤ (z : ℝ) → p z = AffineMap.lineMap s₁.start b (2 * z - 1 : ℝ)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ z, (greenOperator (oppositeOperator (D.green β))
        (.const ℝ (AffineMap.lineMap (p' z) (s₁.terms z) r))).IsInvertible) ∧
      IsSmallTerm ε (oppositeOperator (D.green β)) (s.β₂.compLpL 2 volume)
        ((s₁.β₂ - s.β₂).compLpL 2 volume) := by
  have h0 := ha.isPairOperator 0
  rw [a.terms.source, ha₀] at h0
  refine (h.exists_turns ho hγ hβ hb₀ hv hw hc hvw hA hφ hs hx h0).elim fun v₁ h1 =>
    h1.elim fun m₁ h1 => h1.elim fun V h1 => h1.elim fun w₁ h1 => h1.elim fun k h1 =>
      h1.elim fun k₁ h1 => h1.elim fun b h1 => h1.elim fun p h1 => h1.elim fun p' h1 => ?_
  obtain ⟨⟨hv₁, hv₁', hU⟩, hV, hw₁, hk₁, hn, hp, hk0, hk, hp1, hkz, hp2, hp'⟩ := h1
  refine (ha.exists_gauged ho hβ hv hw hc hvw hx hw₁ hk₁ h.isStaticEnd has).elim fun s₁ h1 => ?_
  obtain ⟨hs₁, h2, h3, h4, h5⟩ := h1
  have hn' : IsNearbyEnd e (1 / 64) ρ A φ V (gaugeField he u w₁ x) :=
    { hn with
      norm_le := fun y => (hn.norm_le y).trans
        (Real.rpow_le_rpow_of_exponent_le hρ (by linarith))
      windowMean_le := hn.windowMean_le.trans (Real.rpow_le_rpow_of_exponent_le hρ (by linarith)) }
  have hV' := hV.mono hτ hρ
  have h6 (z : unitInterval) := hst hv₁ hv₁' hA hφ (hU.mono hτ hρ) hV' hn'
    (fun V V' hV hV' => inner_oppositePath_turnBack (he := he) ho hγ hv hw hc hvw z hV hV') (hp' z)
    (hs₁.isPairOperator z)
  refine ⟨k₁, w₁, V, s₁, b, p, p', k, ⟨hw₁, hk₁⟩, ⟨hn', fun s => (hV' s).1⟩, hs₁,
    ⟨h2, h3, h4, h5 t ha₀⟩, hp, hk0, hk, hp1, hkz, fun z hz => (h5 t ha₀).symm ▸ hp2 z hz,
    fun r hr z => (h6 z).2 ?_ r hr, ?_⟩
  · obtain ⟨z', hz'⟩ := (Path.trans_range p p').superset (Or.inr ⟨z, rfl⟩)
    rw [← hz', ← hp]
    exact h.isInvertible z'
  · have h7 := (h6 1).1
    rwa [p'.target, s₁.terms.target] at h7

omit he ho hγ in
set_option maxHeartbeats 1000000 in -- the statement is long
/-- The own end of a line and the exact solution at it have the same signs. -/
private theorem exists_eq_exact {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {D : SliceDatum}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
    {η : Fin g → ℝ → ℝ} {ρ : ℝ}, AreOpposite e D.frame u D.field 0 0 → 1 ≤ ρ →
    (∀ {v m : D.Slice → Fin 3 → ℝ} {A φ : D.Slice → ℍ[ℝ]} {V : D.Slice → SpinorPair}
      {x : MonopoleFloer.Field D.Slice}
      {ι : (ℝ → D.Slice → SpinorPair) → SquarePaths (Completion (SmoothSection D.pairs))}
      {R : PathOperator (Completion (SmoothSection D.pairs))} {β γ : D.ZeroTerm},
      Continuous v → (∀ y, v y ⬝ᵥ v y = 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsUniformlyOnto he u (fun _ => v) (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => A)
        (fun _ => φ) →
      IsSlowlySmall he u (fun _ => v) (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => V) →
      IsNearbyEnd e (1 / 64) ρ A φ V x →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A) (fun _ => φ) →
      IsPairOperator he u ι R (.const ℝ γ) (fun _ y => imQ (x.1 y)) (fun _ => x.2) →
      IsSmallTerm ε R (β.compLpL 2 volume) ((γ - β).compLpL 2 volume) ∧
        ((greenOperator R (.const ℝ β)).IsInvertible → ∀ r ∈ Icc (0 : ℝ) 1,
          (greenOperator R (.const ℝ (AffineMap.lineMap β γ r))).IsInvertible)) →
    ∀ {β : D.ZeroTerm} {σ : D.Limit → D.Limit →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)} {𝓛 𝓜 : Type}
      {b₁ : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
      {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g Z.α Z.β))
        (SquarePaths (IntervalFunctions g Z.α Z.β))}
      {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit → BorderFunction
        (SquarePaths (WithLp 2 (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D.pairs))))
        (SquarePaths (WithLp 2
          (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D.pairs))))}
      {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {R' : PathOperator H'} {β' : 𝓜 → H' →L[ℝ] H'}
      {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')} {J C τ E},
      D.IsLimitLine σ → D.AreEndSigns β σ Z.green b₁ σ₁ τ₀ →
      ArePairSigns (one_mul (1 : ℝ)) (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) R'
        J C (fun m : 𝓛 × D.Limit => termSum (b₁ m.1) (adjoint (β - m.2.term))) β' τ₀ τ' τ E →
      ‖J‖ ≤ K →
    ∀ {l : 𝓛} {t : D.Limit} {k₀ : D.turns} {γ : D.Slice → ℂ} {A φ : D.Slice → ℍ[ℝ]}
      {v w : D.Slice → Fin 3 → ℝ} {c₁ τ₁ κ : ℝ} {b₀ x : MonopoleFloer.Field D.Slice}
      {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
      {q : LimitPath β'} {X X₀ : WideCurve D.Slice g}, D.perturbation = (fun _ => b₀) →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
      0 < c₁ → (∀ y, c₁ ≤ 1 + w y ⬝ᵥ v y) → γ ∈ gaugeGroup D.Slice → τ₁ ≤ 1 / 64 → s.β₁ = b₁ l →
      s.start = β - Limit.term (k₀ • t) → IsLineEnd he u Z f η τ₁ ρ A φ β γ v w s X →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → IsSmoothField x →
      a.start = β - t.term → IsExactEnd he u Z f η ρ 1 x β v w a X₀ → a.β₁ = s.β₁ →
      0 < κ → Continuous q.1.2 → (∀ z, (greenOperator R' (.const ℝ (q.1.2 z))).IsInvertible) →
      IsBoundedEnd K Z.green (oppositeOperator (D.green β)) R' J C κ s.toCoupledEnd (q.1.2 1) →
      ∃ (k₁ : D.turns) (w₁ : D.Slice → ℂ) (V : D.Slice → SpinorPair)
        (s₁ : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)))
        (p₁ : LimitPath fun m : 𝓛 × D.Limit => termSum (b₁ m.1) (adjoint (β - m.2.term))),
        (w₁ ∈ gaugeGroup D.Slice ∧ ∀ y, γ y * w₁ y = (k₁.1 y : ℂ)) ∧
        (IsNearbyEnd e (1 / 64) ρ A φ V (gaugeField he u w₁ x) ∧
          ∀ s, windowFour e (fun _ => V) s ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ)) ∧
        IsExactEnd he u Z f η ρ γ (gaugeField he u w₁ x) β v w s₁ X ∧
        (s₁.β₁ = b₁ l ∧ s₁.start = β - Limit.term (k₁ • t) ∧ κ * (‖s₁.n‖ + ‖s₁.n'‖) ≤ K) ∧
        p₁.1 = ((l, k₁ • t), ⇑(s₁.path κ)) ∧
        ArePartnerPaths (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) R' J C
          (s.path κ) q.1.2 ∧
        ∀ p : LimitPath fun m : 𝓛 × D.Limit => termSum (b₁ m.1) (adjoint (β - m.2.term)),
          p.1 = ((l, k₀ • t), ⇑(s.path κ)) → E p q = E p₁ q := by
  refine (AreEndSigns.exists_eq_of_straight hK).imp fun ε h => ⟨h.1, ?_⟩
  intro D e he u g Z f η ρ ho hρ hst β σ 𝓛 𝓜 b₁ σ₁ τ₀ H' _ _ _ R' β' τ' J C τ E hσ hE hp hJ l t k₀ γ
    A φ v w c₁ τ₁ κ b₀ x s a q X X₀ hb₀ hv hw hc₁ hvw hγ hτ₁ hsl hs0 hs hA hφ hx ha0 ha has hκ hq
    hqi hbs
  have h' := exists_exact ho hγ hρ hτ₁ hst hs hE.1 hb₀ hv hw hc₁ hvw hA hφ hs0 hx ha0 ha has
  refine h'.elim fun k₁ h' => h'.elim fun w₁ h' => h'.elim fun V h' => h'.elim fun s₁ h' =>
    h'.elim fun b h' => h'.elim fun p h' => h'.elim fun p' h' => h'.elim fun k h' => ?_
  obtain ⟨hw₁, hV, hs₁, ⟨h1, h2, h3, h4⟩, hp', hk0, hk, hp1, hkz, hp2, hi, hsm⟩ := h'
  let z₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h5 := h.2 hσ hE hp hJ hκ hq hqi hsl hp' hk0 hk hp1 hp2 hs.isInvertible hbs h1 h2 h3 hi hsm
    (z := z₀) rfl
  have h6 : k z₀ • k₀ • t = k₁ • t := by rw [← mul_smul, hkz z₀ rfl]
  have h7 : termSum s₁.β₁ (adjoint s₁.start) =
      termSum (b₁ l) (adjoint (β - Limit.term (k₁ • t))) := by
    rw [h1, hsl, h4]
  exact ⟨k₁, w₁, V, s₁, ⟨((l, k₁ • t), ⇑(s₁.path κ)), (s₁.path κ).source.trans h7⟩, hw₁, hV, hs₁,
    ⟨h1.trans hsl, h4, h2.symm ▸ h3.symm ▸ hbs.norm_coupling_le⟩, rfl, h5.2.1,
    fun p hp => h5.2.2.2 p _ hp (congrArg (fun t => ((l, t), ⇑(s₁.path κ))) h6.symm)⟩

end Datum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {g : ℕ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0) {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- Small variations do not depend on the choice of the measurable sets. -/
private theorem isNearbyEnd_of_borel {ρ c : ℝ} {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair}
    {x : MonopoleFloer.Field Y}
    (h : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      IsNearbyEnd e (1 / 64) ρ A φ V x ∧ ∀ s, windowFour e (fun _ => V) s ≤ c) :
    IsNearbyEnd e (1 / 64) ρ A φ V x ∧ ∀ s, windowFour e (fun _ => V) s ≤ c := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  exact h

include hu hu0

set_option maxHeartbeats 1000000 in -- the statement is long
/-- **The own end `s` of a line and the exact end `a`** of the curve to which it comes have the same
signs beside each path `q` of a partner. The function `c` is the cosine of the exchange. -/
theorem WideCurve.HasSameEnd.exists_eventually_eq {X X₀ : WideCurve Y g}
    (hX : X.HasSameEnd he u Z X₀) (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {w₀ : Y → Fin 3 → ℝ} {A₀ φ₀ : ℝ → Y → ℍ[ℝ]}
    {x₀ : ℝ → MonopoleFloer.Field Y} (h₀ : IsNearExplicit he u w₀ A₀ φ₀ x₀)
    (hX₀ : ∀ δ > 0, ∀ᶠ ρ in atTop, X₀.IsNear he u (1 / 2) f δ ρ (fun _ => A₀ ρ) fun _ => φ₀ ρ)
    {c : Y → ℝ} {N : Set Y} (hN : IsOpen N) (hc : tsupport c ⊆ N) {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ > 0, ∀ᶠ ρ in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (P : DataPath Y V) (v₁ : V), let D := P.datum v₁
      AreOpposite e D.frame u D.field 0 0 →
      -- the signs
      ∀ {β : D.ZeroTerm} {σ : D.Limit → D.Limit →
          BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)} {𝓛 𝓜 : Type}
        {b₁ : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
        {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g Z.α Z.β))
          (SquarePaths (IntervalFunctions g Z.α Z.β))}
        {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit → BorderFunction
          (SquarePaths (WithLp 2
            (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D.pairs))))
          (SquarePaths (WithLp 2
            (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D.pairs))))}
        {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
        {R' : PathOperator H'} {β' : 𝓜 → H' →L[ℝ] H'}
        {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')} {J C τ E},
      Function.Injective R' ∧ DenseRange R' → D.IsLimitLine σ → D.AreEndSigns β σ Z.green b₁ σ₁ τ₀ →
      ArePairSigns (one_mul (1 : ℝ)) (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) R'
        J C (fun m : 𝓛 × D.Limit => termSum (b₁ m.1) (adjoint (β - m.2.term))) β' τ₀ τ' τ E →
      ‖J‖ ≤ K →
      (∀ k : D.turns, (∀ y, c y ≠ 0 → k.1 y = 1) →
        ActsAs J D.isComplexField.term (SliceDatum.turnValues k)) →
      -- the own end
      ∀ {l : 𝓛} {t₀ t : D.Limit} {γ : Y → ℂ} {A φ : Y → ℍ[ℝ]} {v w : Y → Fin 3 → ℝ} {c₁ τ₁ κ : ℝ}
        {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
        {a₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
        {q : LimitPath β'},
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
      0 < c₁ → (∀ y, c₁ ≤ 1 + w y ⬝ᵥ v y) →
      γ ∈ gaugeGroup Y → (∀ y, c y ≠ 0 → γ y = 1) → τ₁ ∈ Ioc 0 (1 / 64) → s.β₁ = b₁ l →
      s.start = β - t₀.term → IsLineEnd he u Z f η τ₁ ρ A φ β γ v w s X →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      X.IsNear he u (1 / 2) f δ ρ (fun _ => A) (fun _ => φ) →
      (∀ y ∈ N, A y = A₀ ρ y ∧ φ y = φ₀ ρ y) →
      -- the reference end, which has the same label
      a.start = β - t.term → IsExactEnd he u Z f η ρ 1 (x₀ ρ) β v w a X₀ →
      (∀ z, (greenOperator (oppositeOperator (D.green β)) (.const ℝ (a.terms z))).IsInvertible) →
      (∃ k₀ : D.turns, t₀ = k₀ • t) →
      X₀.IsStaticEnd he u Z f η ρ (A₀ ρ) (φ₀ ρ)
        (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V)) (oppositeOperator (D.green β))
          a₀ →
      -- the partner, and the bounds
      κ ∈ Ioc 0 K → Continuous q.1.2 → (∀ z, (greenOperator R' (.const ℝ (q.1.2 z))).IsInvertible) →
      IsBoundedEnd K Z.green (oppositeOperator (D.green β)) R' J C κ s.toCoupledEnd (q.1.2 1) →
      IsBoundedEnd K Z.green (oppositeOperator (D.green β)) R' J C κ a₀ (q.1.2 1) →
      ArePartnerPaths (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) R' J C (s.path κ)
          q.1.2 ∧
        ArePartnerPaths (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) R' J C
          (a.path κ) q.1.2 ∧
        ∀ p p₀ : LimitPath fun m : 𝓛 × D.Limit => termSum (b₁ m.1) (adjoint (β - m.2.term)),
          p.1 = ((l, t₀), ⇑(s.path κ)) → p₀.1 = ((l, t), ⇑(a.path κ)) → E p q = E p₀ q := by
  refine (exists_eq_exact hK).elim fun ε h1 => ?_
  refine (letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    exists_isSmallTerm_lineMap.{0} (he := he) hu hu0 (τ := 1 / 64) (by norm_num) (by norm_num)
      h1.1).elim fun ρ₀ h2 => ?_
  refine (hX.exists_eventually_eq_of_exact hu hu0 hf hη hα hβ h₀ hX₀ hN hc hK).imp fun δ h3 =>
    ⟨h3.1, ?_⟩
  refine h₀.elim fun _ h4 => h4.elim fun _ h4 => h4.elim fun _ h4 => ?_
  filter_upwards [h3.2, h4.2.2.2, eventually_ge_atTop 1, eventually_ge_atTop ρ₀] with ρ h3 h4 hρ1 hρ
  have hx : IsSmoothField (x₀ ρ) := by
    obtain ⟨v, m, V, hS, -, hx⟩ := h4
    have h0 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
      contMDiff_const.prodMk contMDiff_id
    exact hx.isSmoothField (hS.contMDiff_form.comp h0) (hS.contMDiff_spinor.comp h0)
  intro V _ _ P v₁ D ho β σ 𝓛 𝓜 b₁ σ₁ τ₀ H' _ _ _ R' β' τ' J C τ E hR' hσ hE hp hJ hk l t₀ t γ A φ v
    w c₁ τ₁ κ s a a₀ q hv hw hc₁ hvw hγ hγc hτ₁ hsl hs0 hs hA hφ hnear hAN ha0 ha hai hkt ha₀ hκ hq
    hqi hbs hba
  have has : a.β₁ = s.β₁ := (ha.isStaticEnd.stripTerm_eq 0).symm.trans
    (hX.stripTerm_eq.symm.trans (hs.isStaticEnd.stripTerm_eq 0))
  refine hkt.elim fun k₀ hk₀ => ?_
  have h5 := h1.2 (D := P.datum v₁) (he := he) ho hρ1
    (@fun v m A φ V x ι R β γ => @h2 ρ v m A φ V x
      (Completion (SmoothSection (P.datum v₁).pairs)) _ _ _ ι R β γ hρ) hσ hE hp hJ (l := l)
    (t := t) (k₀ := k₀) (b₀ := (P.form v₁, 0)) rfl hv hw hc₁ hvw hγ hτ₁.2 hsl
    (hs0.trans (congrArg (fun t => β - SliceDatum.Limit.term t) hk₀)) hs hA hφ hx ha0 ha has hκ.1 hq
    hqi hbs
  refine h5.elim fun k₁ h5 => h5.elim fun w₁ h5 => h5.elim fun W h5 => h5.elim fun s₁ h5 =>
    h5.elim fun p₁ h5 => ?_
  have hW : IsNearbyEnd (Y := Y) e (1 / 64) ρ A φ W (gaugeField (Y := Y) he u w₁ (x₀ ρ)) ∧
      ∀ s, windowFour (Y := Y) e (fun _ => W) s ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ) :=
    isNearbyEnd_of_borel (Y := Y) h5.2.1
  have h6 := h3 P v₁ ho hR' hσ hE hp hJ hk hv hw hc₁ hvw hγ hγc h5.1.1 h5.1.2 h5.2.2.2.1.1
    h5.2.2.2.1.2.1 h5.2.2.1 h5.2.2.2.1.2.2 hA hφ hW.1 hW.2 hnear hAN ha0 ha hai ha₀ hκ hq hqi hba
  exact ⟨h5.2.2.2.2.2.1, h6.2.1, fun p p₀ hp hp₀ => (h5.2.2.2.2.2.2 p (hp.trans
    (congrArg (fun t => ((l, t), ⇑(s.path κ))) hk₀))).trans (h6.2.2 p₁ p₀ h5.2.2.2.2.1 hp₀)⟩

end SeibergWitten.VortexSurface
