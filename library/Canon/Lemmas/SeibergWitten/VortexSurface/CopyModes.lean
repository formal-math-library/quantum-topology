/-
Modes along two curves that are exchanged, as couplings of paths.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.DenseTests
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.PairRanges
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCuts

/-!
# Couplings of two copies and their exchange

Functions on wide strips are coupled to fields along holomorphic curves by their modes, in two
copies of a manifold that are exchanged. At late scales the modes nearly commute with the exchange,
and so do these couplings.

## Main definition

* `SeibergWitten.VortexSurface.IsInnerCutoff`: cut-off functions between the edges of a strip.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.turnStrip_cutStrip`: functions on the strips.
* `SeibergWitten.VortexSurface.WideCurve.IsNearCoupling.apply_eq`: couplings without errors.
* `SeibergWitten.VortexSurface.holdsForStrips_isInnerCutoff`: the cut-off functions of wide strips.
* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.eventually_norm_pathCoupling_add_le`: **exact
  couplings nearly commute with the exchange.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g m : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {P P' : CurveCopy Y g}
  {B : Bool → Matrix (Fin g) (Fin g) ℝ} {η : Fin g → ℝ → ℝ} {τ τ' : ℂ → ℝ}

/-- **Exchanged functions that are cut off**: the exchange is a complex structure. -/
theorem CurveCopy.AreExchanged.turnStrip_cutStrip (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hB : P.Mixes B)
    (hη : ∀ {i j x}, B (decide (1 / 2 < x)) i j ≠ 0 → η i x = η j x)
    (hτ : ∀ z : ℂ, z.re ∉ Icc 0 1 → τ z = 1) (hτ' : ∀ z : ℂ, z.re ∉ Icc 0 1 → τ' z = 1)
    (a a' : ℂ → EuclideanSpace ℂ (Fin g)) :
    P.turnStrip B (cutStrip η τ (P.turnStrip B a a'))
      (cutStrip η τ' (P'.turnStrip (fun s => (B s)ᵀ) a' a)) = -cutStrip η τ a := by
  ext z i
  have h1 := hP.sq_add_sq₁ z.re
  have h2 : (P.cosine₁ z.re : ℂ) ^ 2 + (P.sine₁ z.re : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h3 := hP.unit_mul_self
  obtain ⟨h4, h5⟩ := h.strip_eq z.re
  have hcut (η τ) (b : ℂ → EuclideanSpace ℂ (Fin g)) (j) :
    cutStrip η τ b z j = (η j z.re * τ z : ℝ) * b z j := rfl
  have hturn (E : ExchangeSide Y g) (B) (b b' : ℂ → EuclideanSpace ℂ (Fin g)) (j) :
    E.turnStrip B b b' z j = (E.sine₁ z.re * E.unit) * b z j -
      E.cosine₁ z.re * ∑ k, B (decide (1 / 2 < z.re)) j k * b' z k := rfl
  have hneg : (-cutStrip η τ a) z i = -cutStrip η τ a z i := rfl
  rw [hneg, hturn, hcut, hcut, hturn]
  by_cases h6 : P.cosine₁ z.re = 0
  · rw [h6] at h2 ⊢
    push_cast at h2 ⊢
    linear_combination (η i z.re * τ z * a z i : ℂ) * (P.sine₁ z.re : ℂ) ^ 2 * h3 -
      (η i z.re * τ z * a z i : ℂ) * h2
  · have h7 : z.re ∉ Icc 0 1 := fun h7 => h6 (hP.cosine₁_eq_zero h7)
    have h8 : ∑ j, (B (decide (1 / 2 < z.re)) i j : ℂ) *
        cutStrip η τ' (P'.turnStrip (fun s => (B s)ᵀ) a' a) z j = η i z.re *
          (-(P.sine₁ z.re * P.unit) * ∑ j, B (decide (1 / 2 < z.re)) i j * a' z j +
            P.cosine₁ z.re * a z i) := by
      obtain ⟨A, hA⟩ : ∃ A, A = B (decide (1 / 2 < z.re)) := ⟨_, rfl⟩
      have h9 : ∑ j, (A i j : ℂ) * ∑ k, (Aᵀ j k : ℂ) * a z k = a z i := by
        refine congrArg (fun v : EuclideanSpace ℂ (Fin g) => v i)
          ((realMatrix_mul A Aᵀ (a z)).symm.trans ?_)
        rw [(Matrix.mem_orthogonalGroup_iff _ _).1 (hA ▸ hB.mem_orthogonalGroup _), realMatrix_one]
      have h10 (j : Fin g) : (A i j : ℂ) * cutStrip η τ' (P'.turnStrip (fun s => (B s)ᵀ) a' a) z j =
          η i z.re * (-(P.sine₁ z.re * P.unit) * (A i j * a' z j) +
            P.cosine₁ z.re * (A i j * ∑ k, (Aᵀ j k : ℂ) * a z k)) := by
        by_cases h10 : A i j = 0
        · simp [h10]
        · rw [hcut, hturn, hτ' z h7, ← hη (hA ▸ h10), h4, h5, h.unit_eq, ← hA]
          push_cast
          ring
      simp only [← hA, h10]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h9]
    rw [h8, hτ z h7]
    push_cast
    linear_combination (η i z.re * a z i : ℂ) * (P.sine₁ z.re : ℂ) ^ 2 * h3 -
      (η i z.re * a z i : ℂ) * h2

variable [CompactSpace Y] {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

omit [CompleteSpace H] in
/-- The distance of two test fields, as paths. -/
private theorem norm_add_eq {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V W : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hW : IsTestField univ W) :
    ‖ι V + ι W‖ = pathMean e fun t y => V t y + W t y := by
  have h1 := map_add_smul_of_inner he hι hV hW 1
  simp only [one_smul] at h1
  rw [← h1]
  refine norm_eq_pathMean_of_inner hι ?_
  simpa using hV.sub (hW.smul (-1))

/-! ### Modes -/

section Modes

variable [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {X : WideCurve Y g} {ρ : ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The modes are odd. -/
private theorem mode_neg (a : ℂ → EuclideanSpace ℂ (Fin g)) (t : ℝ) (y : Y) :
    X.mode he u (1 / 2) f ρ (-a) t y = -X.mode he u (1 / 2) f ρ a t y ∧
      X.comode he u (1 / 2) f ρ (-a) t y = -X.comode he u (1 / 2) f ρ a t y := by
  obtain ⟨T, T', hT⟩ := exists_linearMap_modes he u X.v (1 / 2) f X.σ X.d X.foot ρ t y
  simp only [WideCurve.mode, WideCurve.comode, (hT _).1, (hT _).2, spread, Pi.neg_apply, map_neg,
    smul_neg, and_self]

/-- The modes of functions on the strip are test fields. -/
private theorem exists_isTestField_modes
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hf : IsProfile (1 / 2) f) :
    ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
      (∀ j, IsPlaneTest (stripPart Z.r X.Z Z.q' j) fun z => a z j) →
        IsTestField univ (X.mode he u (1 / 2) f ρ a) ∧
          IsTestField univ (X.comode he u (1 / 2) f ρ a) := by
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨ρ₀, h⟩ := hX.isCurveSetting.exists_pathMean_strip_le hX.isTransverseSection hL hf
    (by norm_num) hX.weight hX.mem_of_weight_pos fun j t y h0 hj => hX.le_weight t y h0 j hj
  exact ⟨ρ₀, fun ρ a hρ ha => ⟨(h ρ a hρ ha _ (.inl rfl)).1, (h ρ a hρ ha _ (.inr rfl)).1⟩⟩

omit [T2Space Y] in
/-- **Couplings without errors are exact.** -/
theorem WideCurve.IsNearCoupling.apply_eq {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
    (h : X.IsNearCoupling he u Z f η τ 0 ρ A φ ι N N')
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hd : Dense {v | ∃ V, IsTestField univ V ∧ ι V = v}) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} {x : SquarePaths (IntervalFunctions g Z.α Z.β)}
    (ha : IsStripTest Z.α Z.β a) (hx : IsPlanePath a x) (hc : Continuous (cutStrip η τ a))
    (hV : IsTestField univ (X.comode he u (1 / 2) f ρ (cutStrip η τ a))) :
    N (dilatedPath Z.c_pos x) = ι (X.mode he u (1 / 2) f ρ (cutStrip η τ a)) ∧
      N' (dilatedPath Z.c_pos x) = ι (X.comode he u (1 / 2) f ρ (cutStrip η τ a)) := by
  refine ⟨?_, hd.eq_of_inner_right ℝ ?_⟩
  · obtain ⟨u, u', y, h1, h2, h3, -⟩ := ha.exists_path (by linarith)
    have h4 := h.norm_sub_le ha hx
      (isPlanePath_wideOperator hα hβ (S := X.S) (m := X.m) (c := X.c) h1 h2 h3)
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h4
  · rintro _ ⟨V, hV', rfl⟩
    have h1 := h.abs_inner_sub_le hx hc (ha.hasCompactSupport.mono fun z hz h0 => hz (PiLp.ext
      fun j => by simp [cutStrip, h0])) hV' (hasBoundedDerivs_const he contMDiff_const)
        (fun _ _ => ⟨zero_le_one, le_rfl⟩) fun _ _ _ => rfl
    rw [zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at h1
    rw [h1, hι _ _ hV' hV]

omit [T2Space Y] [CompleteSpace H] in
/-- The modes of exchanged functions, for one copy. -/
private theorem CurveCopy.AreExchanged.norm_add_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hB : P.Mixes B)
    (hη : ∀ {i j x}, B (decide (1 / 2 < x)) i j ≠ 0 → η i x = η j x)
    (hτ : ∀ z : ℂ, z.re ∉ Icc 0 1 → τ z = 1) (hτ' : ∀ z : ℂ, z.re ∉ Icc 0 1 → τ' z = 1)
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame)))
    {F : (ℂ → EuclideanSpace ℂ (Fin g)) → ℝ → Y → SpinorPair}
    (hF : ∀ a t y, F (-a) t y = -F a t y) {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : IsTestField univ (F (cutStrip η τ a))) {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W)
    {E : ℝ} (hE : pathMean P.frame (fun t y => W t y - F (P.turnStrip B
      (cutStrip η τ (P.turnStrip B a a')) (cutStrip η τ' (P'.turnStrip (fun s => (B s)ᵀ) a' a)))
        t y) ≤ E) : ‖ι (F (cutStrip η τ a)) + ι W‖ ≤ E := by
  rw [norm_add_eq P.isFrame hι ha hW]
  rw [h.turnStrip_cutStrip hP hB hη hτ hτ'] at hE
  simpa only [hF, sub_neg_eq_add, add_comm] using hE

variable {m' : ℕ} {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'}
  {J : (SquarePaths (IntervalFunctions g Z.α Z.β) × SquarePaths H) ×
      SquarePaths (IntervalFunctions g Z.α Z.β) × SquarePaths H' →
    (SquarePaths (IntervalFunctions g Z.α Z.β) × SquarePaths H) ×
      SquarePaths (IntervalFunctions g Z.α Z.β) × SquarePaths H'}
  {M : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
  {M' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H'}
  {F F' : (ℂ → EuclideanSpace ℂ (Fin g)) → ℝ → Y → SpinorPair}

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The exchange of couplings by the modes `F` and `F'` of one type. -/
private theorem CurveCopy.AreExchanged.exists_eq_and_norm_add_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hB : P.Mixes B) (hηB : ∀ {i j x}, B (decide (1 / 2 < x)) i j ≠ 0 → η i x = η j x)
    (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (hτ : ∀ z : ℂ, z.re ∉ Icc 0 1 → τ z = 1) (hτ' : ∀ z : ℂ, z.re ∉ Icc 0 1 → τ' z = 1)
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame)))
    (hι' : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι' V, ι' W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume P'.frame)))
    (hJ : ∀ {V V' U U' : ℝ → Y → SpinorPair} {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
      {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)}, IsTestField univ V →
      IsTestField univ V' → (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) → IsPlanePath a x →
      IsPlanePath a' x' → IsPlanePath (P.turnStrip B a a') y →
      IsPlanePath (P'.turnStrip (fun s => (B s)ᵀ) a' a) y' →
        J ((dilatedPath Z.c_pos x, ι V), dilatedPath Z.c_pos x', ι' V') =
          ((dilatedPath Z.c_pos y, ι U), dilatedPath Z.c_pos y', ι' U'))
    (hF : ∀ a t y, F (-a) t y = -F a t y) (hF' : ∀ a t y, F' (-a) t y = -F' a t y)
    (hFt : ∀ {a}, IsStripTest Z.α Z.β a → IsTestField univ (F (cutStrip η τ a)))
    (hFt' : ∀ {a}, IsStripTest Z.α Z.β a → IsTestField univ (F' (cutStrip η τ' a)))
    (hM : ∀ {a x}, IsStripTest Z.α Z.β a → IsPlanePath a x →
      M (dilatedPath Z.c_pos x) = ι (F (cutStrip η τ a)))
    (hM' : ∀ {a x}, IsStripTest Z.α Z.β a → IsPlanePath a x →
      M' (dilatedPath Z.c_pos x) = ι' (F' (cutStrip η τ' a))) {ε : ℝ}
    (h5 : ∀ {a a'} {x x' : SquarePaths (IntervalFunctions g Z.α Z.β)} {W : ℝ → Y → SpinorPair},
      IsStripTest Z.α Z.β a → IsStripTest Z.α Z.β a' → IsPlanePath a x → IsPlanePath a' x' →
      (∀ t, P.Turns P' B t (F (cutStrip η τ a) t) (F' (cutStrip η τ' a') t) (W t)) →
        pathMean P.frame (fun t y => W t y - F (P.turnStrip B (cutStrip η τ a) (cutStrip η τ' a'))
          t y) ≤ ε * (‖x‖ + ‖x'‖))
    (h6 : ∀ {a a'} {x x' : SquarePaths (IntervalFunctions g Z.α Z.β)} {W : ℝ → Y → SpinorPair},
      IsStripTest Z.α Z.β a → IsStripTest Z.α Z.β a' → IsPlanePath a x → IsPlanePath a' x' →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (F' (cutStrip η τ' a') t)
        (F (cutStrip η τ a) t) (W t)) → pathMean P'.frame (fun t y => W t y -
          F' (P'.turnStrip (fun s => (B s)ᵀ) (cutStrip η τ' a') (cutStrip η τ a)) t y) ≤
            ε * (‖x‖ + ‖x'‖))
    {a a' : ℂ → EuclideanSpace ℂ (Fin g)} {x x' : SquarePaths (IntervalFunctions g Z.α Z.β)}
    {V V' : ℝ → Y → SpinorPair} (ha : IsStripTest Z.α Z.β a) (ha' : IsStripTest Z.α Z.β a')
    (hx : IsPlanePath a x) (hx' : IsPlanePath a' x') (hV : IsTestField univ V)
    (hV' : IsTestField univ V') :
    let p := ((dilatedPath Z.c_pos x, ι V), dilatedPath Z.c_pos x', ι' V')
    ∃ (v : SquarePaths H) (v' : SquarePaths H'),
      J ((0, M (J p).1.1), 0, M' (J p).2.1) = ((0, v), 0, v') ∧
        ‖M p.1.1 + v‖ ≤ ε * (‖(J p).1.1‖ + ‖(J p).2.1‖) ∧
          ‖M' p.2.1 + v'‖ ≤ ε * (‖(J p).1.1‖ + ‖(J p).2.1‖) := by
  intro p
  have hB' := h.mixes_transpose hB
  obtain ⟨U, hU, hUt⟩ := h.exists_turns hP hP' hX hX' hB hV hV'
  obtain ⟨U', hU', hUt'⟩ := h.symm.exists_turns hP' hP hX' hX hB' hV' hV
  have e1 := (h.cutStrip_turnStrip hP hX hη hB ha ha').1
  have e2 := (h.symm.cutStrip_turnStrip hP' hX' hη hB' ha' ha).1
  obtain ⟨y, hy⟩ := exists_isPlanePath (α := Z.α) (β := Z.β) e1.contDiff.continuous
    e1.hasCompactSupport
  obtain ⟨y', hy'⟩ := exists_isPlanePath (α := Z.α) (β := Z.β) e2.contDiff.continuous
    e2.hasCompactSupport
  have e3 : J p = _ := hJ hV hV' hUt hUt' hx hx' hy hy'
  obtain ⟨W, hW, hWt⟩ := h.exists_turns hP hP' hX hX' hB (hFt e1) (hFt' e2)
  obtain ⟨W', hW', hWt'⟩ := h.symm.exists_turns hP' hP hX' hX hB' (hFt' e2) (hFt e1)
  rw [e3]
  dsimp only
  rw [hM e1 hy, hM' e2 hy', LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine ⟨ι W, ι' W', ?_, ?_, ?_⟩
  · have h0 : IsPlanePath (0 : ℂ → EuclideanSpace ℂ (Fin g))
        (0 : SquarePaths (IntervalFunctions g Z.α Z.β)) := by simpa using hx.smul 0
    have h1 (E : ExchangeSide Y g) (B) : E.turnStrip B 0 0 = 0 := by
      ext z i
      simp [ExchangeSide.turnStrip]
    have h2 := hJ (hFt e1) (hFt' e2) hWt hWt' h0 h0 (by rwa [h1]) (by rwa [h1])
    simpa only [map_zero] using h2
  · rw [hM ha hx]
    exact h.norm_add_le hP hB hηB hτ hτ' hι hF (hFt ha) hW (h5 e1 e2 hy hy' hWt)
  · rw [hM' ha' hx']
    have h1 := h6 e1 e2 hy hy' hWt'
    refine h.symm.norm_add_le hP' hB' (fun hij => (hηB hij).symm) hτ' hτ hι' hF' (a' := a)
      (hFt' ha') hW' ?_
    simpa only [Matrix.transpose_transpose] using h1

end Modes

section Hilbert

variable {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H} {n n' : SquarePaths H₁ →L[ℝ] SquarePaths H'}
  {J : WithLp 2 (WithLp 2 (H₁ × H) × WithLp 2 (H₁ × H')) →L[ℝ]
    WithLp 2 (WithLp 2 (H₁ × H) × WithLp 2 (H₁ × H'))}

/-- Couplings which nearly commute with a complex structure on the values of the paths. -/
private theorem norm_pathCoupling_add_le_of_dense (hJ : adjoint J = -J) (hJ1 : ∀ x, ‖J x‖ = ‖x‖)
    {ε : ℝ} (hε : 0 ≤ ε) {D₁ D₃ : Set (SquarePaths H₁)} {D₂ : Set (SquarePaths H)}
    {D₄ : Set (SquarePaths H')} (h₁ : Dense D₁) (h₂ : Dense D₂) (h₃ : Dense D₃) (h₄ : Dense D₄)
    (h : let T p := lpPairs H₁ H H₁ H' (J.compLpL 2 volume ((lpPairs H₁ H H₁ H').symm p))
      ∀ x ∈ D₁, ∀ y ∈ D₂, ∀ x' ∈ D₃, ∀ y' ∈ D₄, ∀ M, M = (N, n) ∨ M = (N', n') →
        let p := ((x, y), x', y')
        ∃ (v : SquarePaths H) (v' : SquarePaths H'),
          T ((0, M.1 (T p).1.1), 0, M.2 (T p).2.1) = ((0, v), 0, v') ∧
            ‖M.1 p.1.1 + v‖ ≤ ε * (‖(T p).1.1‖ + ‖(T p).2.1‖) ∧
              ‖M.2 p.2.1 + v'‖ ≤ ε * (‖(T p).1.1‖ + ‖(T p).2.1‖))
    (p : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H) × WithLp 2 (H₁ × H')))) :
    ‖greenSum (pathCoupling N N') (pathCoupling n n') p + J.compLpL 2 volume
      (greenSum (pathCoupling N N') (pathCoupling n n') (J.compLpL 2 volume p))‖ ≤
        8 * ε * ‖p‖ := by
  have hJ' : adjoint (J.compLpL 2 (volume : Measure ℝ)) = -J.compLpL 2 volume := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
    rw [neg_apply, ← neg_compLpL, ← hJ, inner_adjoint_compLpL]
  refine (norm_pathCoupling_add_le hJ' (ε := 2 * ε) (by positivity) (dense_lpPairs h₁ h₂ h₃ h₄)
    (fun p hp M hM => ?_) p).trans_eq (by ring)
  have h1 : ‖J.compLpL 2 volume p‖ ≤ ‖p‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [J.coeFn_compLpL (p := 2) p] with t ht
    rw [ht, hJ1]
  have h2 : (lpPairs H₁ H H₁ H').symm (((lpPairs H₁ H H₁ H' p).1.1, (lpPairs H₁ H H₁ H' p).1.2),
    (lpPairs H₁ H H₁ H' p).2.1, (lpPairs H₁ H H₁ H' p).2.2) = p :=
      (lpPairs H₁ H H₁ H').symm_apply_apply p
  obtain ⟨v, v', h3, h4, h5⟩ := h _ hp.1.1 _ hp.1.2 _ hp.2.1 _ hp.2.2 M hM
  simp only [h2] at h3 h4 h5
  have h6 : ε * (‖(lpPairs H₁ H H₁ H' (J.compLpL 2 volume p)).1.1‖ +
      ‖(lpPairs H₁ H H₁ H' (J.compLpL 2 volume p)).2.1‖) ≤ 2 * ε * ‖p‖ := by
    have h6 := norm_sq_lpPairs (J.compLpL 2 volume p)
    generalize lpPairs H₁ H H₁ H' (J.compLpL 2 volume p) = q at h6 ⊢
    have h7 : ‖q.1.1‖ ≤ ‖J.compLpL 2 volume p‖ := le_of_sq_le_sq (by
      linarith [sq_nonneg ‖q.1.2‖, sq_nonneg ‖q.2.1‖, sq_nonneg ‖q.2.2‖]) (norm_nonneg _)
    have h8 : ‖q.2.1‖ ≤ ‖J.compLpL 2 volume p‖ := le_of_sq_le_sq (by
      linarith [sq_nonneg ‖q.1.2‖, sq_nonneg ‖q.1.1‖, sq_nonneg ‖q.2.2‖]) (norm_nonneg _)
    rw [mul_comm 2 ε, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hε
  exact ⟨v, v', (ContinuousLinearEquiv.eq_symm_apply _).2 h3, h4.trans h6, h5.trans h6⟩

end Hilbert

/-- A cut-off function `τ` on the strip that is zero near the set `C`, which is between the edges,
and one behind the edges. -/
structure IsInnerCutoff (C : Set ℂ) (τ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ τ
  mem_Icc (z : ℂ) : τ z ∈ Icc (0 : ℝ) 1
  eq_one {z : ℂ} (hz : z.re ∉ Icc 0 1) : τ z = 1
  disjoint : Disjoint (tsupport τ) C
  exists_re_mem : ∃ δ > 0, ∀ z ∈ C, z.re ∈ Icc δ (1 - δ)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The cut-off functions of all wide strips are of this kind. -/
theorem holdsForStrips_isInnerCutoff (B : StripBounds) :
    HoldsForStrips (g := g) B fun _ _ τ C => IsInnerCutoff C τ := by
  refine ⟨0, fun _ _ _ => ⟨1, 0, 1, one_pos, one_pos, ?_⟩⟩
  intro Z _ _ _ _ _ _ _ Z₁ hZ₁ hre η _
  refine ⟨Z.ℓ, Z.ℓ_pos, fun τ hτ => ?_⟩
  obtain ⟨t, ht, h⟩ := hZ₁.isCompact.exists_thickening_subset_open
    (isClosed_tsupport τ).isOpen_compl fun z hz =>
      notMem_tsupport_iff_eventuallyEq.2 (hτ.eventually_eq_zero hz)
  have h1 {s : ℝ} {z : ℂ} (hz : z ∈ Metric.thickening s Z₁) :
      z.re ∈ Icc (Z.ℓ - s) (1 - (Z.ℓ - s)) := by
    obtain ⟨w, hw, h1⟩ := Metric.mem_thickening_iff.1 hz
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (z - w)).trans (dist_eq_norm z w ▸ h1.le))
    rw [Complex.sub_re] at h2
    exact ⟨by linarith [(hre w hw).1], by linarith [(hre w hw).2]⟩
  refine ⟨min t (Z.ℓ / 2), lt_min ht (half_pos Z.ℓ_pos), fun C hC => ⟨hτ.contDiff, hτ.mem_Icc,
    fun hz => hτ.eq_one fun h2 => hz ?_, disjoint_right.2 fun z hz =>
      h (Metric.thickening_mono (min_le_left _ _) _ (hC hz)), Z.ℓ / 2, half_pos Z.ℓ_pos,
        fun z hz => ?_⟩⟩
  · simpa using h1 h2
  · simpa [sub_half] using h1 (Metric.thickening_mono (min_le_right _ _) _ (hC hz))

section Exchange

variable [T2Space Y] {m' : ℕ} {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}

/-- **Exact couplings nearly commute with the exchange** of two copies, at late scales. -/
theorem CurveCopy.AreExchanged.eventually_norm_pathCoupling_add_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G') (hf : IsProfile (1 / 2) f)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : IsInnerCutoff P.curve.Z τ)
    (hτ' : IsInnerCutoff P'.curve.Z τ') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {B ι R b ι' R' b'}
      {J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
        WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
          WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
            WithLp 2 (IntervalFunctions g Z.α Z.β × H'))}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {n n' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H'},
      P.HasOperators Z P' B ρ ι R b ι' R' b' J C → adjoint J = -J →
      (∀ {i j x}, B (decide (1 / 2 < x)) i j ≠ 0 → η i x = η j x) →
      P.curve.IsNearCoupling P.isFrame P.field Z f η τ 0 ρ (P.form ρ) (P.spinor ρ) ι N N' →
      P'.curve.IsNearCoupling P'.isFrame P'.field Z f η τ' 0 ρ (P'.form ρ) (P'.spinor ρ) ι' n n' →
      let E := greenSum (pathCoupling N N') (pathCoupling n n')
      ∀ p, ‖E p + J.compLpL 2 volume (E (J.compLpL 2 volume p))‖ ≤ ε * ‖p‖ := by
  obtain ⟨ρ₁, h1⟩ := exists_isTestField_modes hX hf
  obtain ⟨ρ₂, h2⟩ := exists_isTestField_modes hX' hf
  have hε' : 0 < ε / 8 := by positivity
  -- functions that are cut off
  have hη0 (j : Fin g) (x : ℝ) (hx : x ∉ Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) :
      η j x = 0 := hη.eq_zero fun h5 => hx
    ⟨by linarith [(hX.hasBarriers.left j).2.1, h5.1, Z.r_pos],
      by linarith [(hX.hasBarriers.right j).2.2.1, h5.2, Z.r_pos]⟩
  have hηs (j : Fin g) (x : ℝ) (hx : x ∉ Icc Z.α Z.β) : η j x = 0 := hη0 j x fun h5 =>
    hx ⟨by linarith [(hX.hasBarriers.left j).1, h5.1, Z.r_pos],
      by linarith [(hX.hasBarriers.right j).2.2.2, h5.2, Z.r_pos]⟩
  have c1 {C τ} (hτ : IsInnerCutoff C τ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
      (ha : IsStripTest Z.α Z.β a) (j : Fin g) :
      IsPlaneTest (stripPart Z.r C Z.q' j) fun z => cutStrip η τ a z j :=
    isPlaneTest_cutStrip Z.r_pos hη.contDiff hη0 hτ.contDiff hτ.disjoint ha.contDiff
      ha.hasCompactSupport j
  have c2 {C τ} (hτ : IsInnerCutoff C τ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
      {x : SquarePaths (IntervalFunctions g Z.α Z.β)} (ha : IsStripTest Z.α Z.β a)
      (hx : IsPlanePath a x) : √(∫ z, ‖cutStrip η τ a z‖ ^ 2) ≤ ‖x‖ :=
    (Real.sqrt_le_left (norm_nonneg x)).2 (hx.integral_norm_cutStrip_sq_le hη.mem_Icc hηs hτ.mem_Icc
      (continuous_of_isPlaneTest (c1 hτ ha)).1 (continuous_of_isPlaneTest (c1 hτ ha)).2)
  have c3 {x y x' y' E : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hE : E ≤ ε / 8 * (x + y)) :
      E ≤ ε / 8 * (x' + y') := hE.trans (by gcongr)
  filter_upwards [eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₂,
    h.eventually_pathMean_mode_le hP hP' hf hX hX' hτ.exists_re_mem hε',
    h.symm.eventually_pathMean_mode_le hP' hP hf hX' hX hτ'.exists_re_mem hε']
    with ρ hρ₁ hρ₂ h3 h4
  intro H H' _ _ _ _ _ _ B ι R b ι' R' b' J C N N' n n' hQ hJ hηB hN hn E p
  have hB' := h.mixes_transpose hQ.mixes
  have hd := hQ.isPairOperator.dense_testFields hQ.inner_eq
  have hd' := hQ.isPairOperator'.dense_testFields hQ.inner_eq'
  have hD : Dense {v | ∃ (a : ℂ → EuclideanSpace ℂ (Fin g))
      (x : SquarePaths (IntervalFunctions g Z.α Z.β)), IsStripTest Z.α Z.β a ∧ IsPlanePath a x ∧
        dilatedPath Z.c_pos x = v} := by
    refine ((dilatedPath Z.c_pos).surjective.denseRange.dense_image (dilatedPath Z.c_pos).continuous
      dense_stripPath).mono ?_
    rintro _ ⟨x, ⟨a, ha, hx⟩, rfl⟩
    exact ⟨a, x, ha, hx, rfl⟩
  have hN' {a x} (ha : IsStripTest Z.α Z.β a) (hx : IsPlanePath a x) :=
    hN.apply_eq hQ.inner_eq hd hα hβ ha hx (continuous_of_isPlaneTest (c1 hτ ha)).1
      (h1 ρ _ hρ₁ (c1 hτ ha)).2
  have hn' {a x} (ha : IsStripTest Z.α Z.β a) (hx : IsPlanePath a x) :=
    hn.apply_eq hQ.inner_eq' hd' hα hβ ha hx (continuous_of_isPlaneTest (c1 hτ' ha)).1
      (h2 ρ _ hρ₂ (c1 hτ' ha)).2
  have hJ1 (x) : ‖J x‖ = ‖x‖ := by
    have h5 : J (J x) = -x := DFunLike.congr_fun hQ.isComplexFor.comp_self x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, hJ, neg_apply, h5,
      neg_neg]
  refine (norm_pathCoupling_add_le_of_dense hJ hJ1 hε'.le hD hd hD hd' ?_ p).trans_eq (by ring)
  rintro T _ ⟨a, x, ha, hx, rfl⟩ _ ⟨V, hV, rfl⟩ _ ⟨a', x', ha', hx', rfl⟩ _ ⟨V', hV', rfl⟩ M hM
  have hT {V V' U U' : ℝ → Y → SpinorPair} {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
      {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)} (hV : IsTestField univ V)
      (hV' : IsTestField univ V') (hU : ∀ t, P.Turns P' B t (V t) (V' t) (U t))
      (hU' : ∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t))
      (hx : IsPlanePath a x) (hx' : IsPlanePath a' x') (hy : IsPlanePath (P.turnStrip B a a') y)
      (hy' : IsPlanePath (P'.turnStrip (fun s => (B s)ᵀ) a' a) y') :
      T ((dilatedPath Z.c_pos x, ι V), dilatedPath Z.c_pos x', ι' V') =
        ((dilatedPath Z.c_pos y, ι U), dilatedPath Z.c_pos y', ι' U') :=
    (congrArg (lpPairs _ H _ H') (hQ.apply_eq hV hV' hU hU' hx hx' hy hy')).trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)
  rcases hM with rfl | rfl
  · exact h.exists_eq_and_norm_add_le hP hP' hX hX' hQ.mixes hηB hη (fun _ => hτ.eq_one)
      (fun _ => hτ'.eq_one) hQ.inner_eq hQ.inner_eq' hT (fun a t y => (mode_neg a t y).1)
      (fun a t y => (mode_neg a t y).1) (fun ha => (h1 ρ _ hρ₁ (c1 hτ ha)).1)
      (fun ha => (h2 ρ _ hρ₂ (c1 hτ' ha)).1) (fun ha hx => (hN' ha hx).1)
      (fun ha hx => (hn' ha hx).1) (fun ha ha' hx hx' hW => c3 (c2 hτ ha hx) (c2 hτ' ha' hx')
        ((h3 B hQ.mixes _ _ _ (c1 hτ ha) (c1 hτ' ha')).1 hW))
      (fun ha ha' hx hx' hW => c3 (c2 hτ ha hx) (c2 hτ' ha' hx')
        (((h4 _ hB' _ _ _ (c1 hτ' ha') (c1 hτ ha)).1 hW).trans_eq (by rw [add_comm])))
      ha ha' hx hx' hV hV'
  · exact h.exists_eq_and_norm_add_le hP hP' hX hX' hQ.mixes hηB hη (fun _ => hτ.eq_one)
      (fun _ => hτ'.eq_one) hQ.inner_eq hQ.inner_eq' hT (fun a t y => (mode_neg a t y).2)
      (fun a t y => (mode_neg a t y).2) (fun ha => (h1 ρ _ hρ₁ (c1 hτ ha)).2)
      (fun ha => (h2 ρ _ hρ₂ (c1 hτ' ha)).2) (fun ha hx => (hN' ha hx).2)
      (fun ha hx => (hn' ha hx).2) (fun ha ha' hx hx' hW => c3 (c2 hτ ha hx) (c2 hτ' ha' hx')
        ((h3 B hQ.mixes _ _ _ (c1 hτ ha) (c1 hτ' ha')).2 hW))
      (fun ha ha' hx hx' hW => c3 (c2 hτ ha hx) (c2 hτ' ha' hx')
        (((h4 _ hB' _ _ _ (c1 hτ' ha') (c1 hτ ha)).2 hW).trans_eq (by rw [add_comm])))
      ha ha' hx hx' hV hV'

end Exchange

end SeibergWitten.VortexSurface
