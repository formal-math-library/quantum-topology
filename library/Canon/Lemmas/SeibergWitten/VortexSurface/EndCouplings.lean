/-
Exact couplings along a curve that does not move are the static limits of coupled operators.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.StripOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCuts

/-!
# Exact couplings along a static curve

The limit of a holomorphic curve at an end of the time does not move. The modes of functions on its
wide strip act on the values at each time. So they are the static limits of coupled operators.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isStaticEnd`: **static couplings.**
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {X : WideCurve Y g}

/-- For narrow vortices the modes of both types of functions on the strip that are cut off are
smooth fields. -/
theorem IsWide.exists_isTestField_modes {K κ A r ℓ α β h κ₀ : ℝ} {p p₁ q q' : Fin g → Bool → ℝ}
    {τ : ℂ → ℝ} (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r) (hf : IsProfile κ₀ f)
    (hκ₀ : 0 < κ₀) (hη : IsEdgeCutoff p₁ q η) (hτ : ContDiff ℝ ∞ τ)
    (hτZ : Disjoint (tsupport τ) X.Z) : ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ a, IsStripTest α β a →
      IsTestField univ (X.mode he u κ₀ f ρ (cutStrip η τ a)) ∧
        IsTestField univ (X.comode he u κ₀ f ρ (cutStrip η τ a)) := by
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨ρ₀, h1⟩ := hX.isCurveSetting.exists_pathMean_strip_le hX.isTransverseSection hL hf hκ₀
    hX.weight hX.mem_of_weight_pos fun j t y h0 hj => hX.le_weight t y h0 j hj
  refine ⟨ρ₀, fun ρ hρ a ha => ?_⟩
  have h2 := isPlaneTest_cutStrip (a := a) (q' := q') hr hη.contDiff
    (fun j s hs => hη.eq_zero fun h => hs ⟨by linarith [(hX.hasBarriers.left j).2.1, h.1],
      by linarith [(hX.hasBarriers.right j).2.2.1, h.2]⟩) hτ hτZ ha.contDiff ha.hasCompactSupport
  exact ⟨(h1 ρ _ hρ h2 _ (.inl rfl)).1, (h1 ρ _ hρ h2 _ (.inr rfl)).1⟩

/-- **Static couplings.** If the curve does not move, exact couplings `P` and `P'` of functions on
its strip act on the values at each time. They are the static limits of coupled operators. -/
theorem IsWide.exists_isStaticEnd {Z : StripSize g}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X.IsStatic Z.c)
    (hXZ : X.Z = ∅) (hS : ∀ t, X.stripTerm Z t = X.stripTerm Z 0) (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) :
    ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι₀ : (Y → SpinorPair) → H}
      {P P' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}, ρ₀ ≤ ρ →
      (∀ V, IsTestField univ V → ι V =ᵐ[volume] fun t => ι₀ (V t)) →
      (∀ (x : ℝ) (V : Y → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
        ι₀ (x • V) = x • ι₀ V) →
      (∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
        P x = ι (X.mode he u (1 / 2) f ρ (cutStrip η (fun _ => 1) a)) ∧
          P' x = ι (X.comode he u (1 / 2) f ρ (cutStrip η (fun _ => 1) a))) →
      (∀ b x V, IsPlanePath b x → Continuous (cutStrip η (fun _ => 1) b) →
        HasCompactSupport (cutStrip η (fun _ => 1) b) → IsTestField univ V →
          ⟪ι V, P' x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
            X.comode he u (1 / 2) f ρ (cutStrip η (fun _ => 1) b) p.1 p.2⟫
              ∂(volume.prod (frameVolume e))) →
      (∀ x, ‖P' x‖ ≤ 8 * (Z.K + 1) * ‖x‖) →
      ∃ n n' : IntervalFunctions g Z.α Z.β →L[ℝ] H,
        (∀ x, P x = n.compLpL 2 volume (dilatedPath Z.c_pos x) ∧
          P' x = n'.compLpL 2 volume (dilatedPath Z.c_pos x)) ∧
        ∀ {R : PathOperator H} {β : H →L[ℝ] H} {A φ : Y → ℍ[ℝ]},
          IsPairOperator he u ι R (.const ℝ β) (fun _ => A) (fun _ => φ) →
            X.IsStaticEnd he u Z f η ρ A φ ι R ⟨X.stripTerm Z 0, β, n, n'⟩ := by
  obtain ⟨ρ₀, h1⟩ := hX.exists_isTestField_modes Z.r_pos hf (by norm_num) hη
    (contDiff_const (c := (1 : ℝ))) (by simp [hXZ])
  refine ⟨ρ₀, fun {ρ H _ _ _ ι ι₀ P P'} hρ hι hι₀ hP hPb hPn => ?_⟩
  obtain ⟨n, n', hn, hn'⟩ := hs.exists_couplings_eq Z.c_pos hX.isCurveSetting.isRetraction
    (fun _ => rfl) (h1 ρ hρ) hι hι₀ hP
  have h2 (x : SquarePaths (IntervalFunctions g Z.α Z.β)) :
      P x = n.compLpL 2 volume (dilatedPath Z.c_pos x) ∧
        P' x = n'.compLpL 2 volume (dilatedPath Z.c_pos x) := by
    rw [← hn, ← hn']
    exact ⟨congrArg P ((dilatedPath Z.c_pos).symm_apply_apply x).symm,
      congrArg P' ((dilatedPath Z.c_pos).symm_apply_apply x).symm⟩
  refine ⟨n, n', h2, fun {R β A φ} hR => ⟨hs, hS, hR, ?_, ?_, fun x => ?_⟩⟩
  · intro a x y ha hx _
    rw [← (h2 x).1, (hP a x ha hx).1]
    exact (norm_eq_zero.2 (sub_self _)).trans_le (zero_mul _).ge
  · intro b x V χ hx hb hbc hV _ _ _
    rw [← (h2 x).2, hPb b x V hx hb hbc hV, zero_mul, zero_mul]
    exact (abs_eq_zero.2 (sub_self _)).le
  · have h3 := hPn ((dilatedPath Z.c_pos).symm x)
    rwa [(h2 _).2, (dilatedPath Z.c_pos).apply_symm_apply, LinearIsometryEquiv.norm_map] at h3

end SeibergWitten.VortexSurface.WideCurve
