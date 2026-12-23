/-
Late solutions near a holomorphic curve are coupled to functions on its strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedComodes
import Canon.Lemmas.SeibergWitten.VortexSurface.EndCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.EndTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.ExactCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.LateOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.LineCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticPairs

/-!
# Couplings with the strip of a holomorphic curve

The linearised equations at a late solution near a holomorphic curve are coupled to the functions on
its wide strip by the modes of both types. At early and at late times we replace the modes by those
along the limits of the curve, which act on the values at each time. So the coupled operators have
static limits.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasLine.exists_couplings`: **couplings with the strip.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Filter Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set Topology
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Functions on the strip that are cut off in the time, as paths which take longer. -/
private theorem exists_isPlanePath_cutPath {d : ℕ} {α β c : ℝ} (hc : 0 < c) (θ : ℝ →ᵇ ℝ)
    {a : ℂ → EuclideanSpace ℂ (Fin d)} {x : SquarePaths (IntervalFunctions d α β)}
    (hx : IsPlanePath a x) : ∃ x', IsPlanePath (fun z => θ (c * z.im) • a z) x' ∧
      dilatedPath hc x' = cutPath θ 0 (dilatedPath hc x) := by
  obtain ⟨θ', hθ⟩ : ∃ θ' : ℝ →ᵇ ℝ, ∀ t, θ' t = θ (c * t) :=
    ⟨θ.compContinuous ⟨fun t => c * t, by fun_prop⟩, fun _ => rfl⟩
  refine ⟨cutPath θ' 0 x, ?_, dilatedPath_cutPath hc (fun t => ?_) (mul_zero c).symm x⟩
  · filter_upwards [hx, coeFn_cutPath θ' 0 x] with t h1 h2
    rw [h2, add_zero]
    filter_upwards [h1, Lp.coeFn_smul (θ' t) (x t)] with s h3 h4
    rw [h4, Pi.smul_apply, h3, hθ]
  · rw [hθ, mul_div_cancel₀ t hc.ne']

/-- Adjoints of operators on paths which take longer. -/
private theorem norm_adjoint_comp_dilatedPath {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {c : ℝ} (hc : 0 < c) (N : SquarePaths H →L[ℝ] SquarePaths H')
    (v : SquarePaths H') :
    ‖adjoint (N ∘L (dilatedPath (H := H) hc : SquarePaths H →L[ℝ] SquarePaths H)) v‖ =
      ‖adjoint N v‖ := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.adjoint_eq_symm]
  exact (dilatedPath hc).symm.norm_map _

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {τ : ℂ → ℝ} {X X' : WideCurve Y g} {ς ε : ℝ}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Paths of variations which are cut off in the time. -/
private theorem cutPath_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι₀ : (Y → SpinorPair) → H}
    (h₀ : ∀ V, IsTestField univ V → ι V =ᵐ[volume] fun t => ι₀ (V t))
    (h₁ : ∀ (x : ℝ) (V : Y → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      ι₀ (x • V) = x • ι₀ V) {θ : ℝ →ᵇ ℝ} {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V)
    (hθV : IsTestField univ fun t y => θ t • V t y) :
    ι (fun t y => θ t • V t y) = cutPath θ 0 (ι V) := by
  refine Lp.ext ?_
  filter_upwards [h₀ V hV, h₀ _ hθV, coeFn_cutPath θ 0 (ι V)] with t h2 h3 h4
  rw [h3, h4, add_zero, h2]
  exact h₁ (θ t) (V t) (hV.1.comp (contMDiff_const.prodMk contMDiff_id))

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Fields within a larger distance. -/
private theorem WideCurve.IsNear.of_le {κ δ δ' ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : X.IsNear he u κ f δ ρ A φ) (hδ : δ ≤ δ') : X.IsNear he u κ f δ' ρ A φ :=
  ⟨h.contMDiff_form, h.contMDiff_spinor, fun p hp =>
    ⟨(h.norm_sub_le p hp).1.trans hδ, (h.norm_sub_le p hp).2.trans hδ⟩⟩

/-- Couplings at one end. The exact couplings of a curve are near those of its limit, which act
on the values at each time. -/
private theorem WideCurve.IsEnd.exists_coupledEnd (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hς : |ς| = 1) (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (hτ : ∃ δ Z₁, Z₁.Finite ∧ IsPointCutoff δ Z₁ τ) (hτZ : Disjoint (tsupport τ) X.Z)
    (hZ : X.Z ⊆ {z | z.re ∈ Ioo 0 1}) (hε : 0 < ε) :
    ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ {ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {A' φ' : Y → ℍ[ℝ]} {H : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι₀ : (Y → SpinorPair) → H} {R : PathOperator H}
      {β : H →L[ℝ] H} {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H},
      ρ₀ ≤ ρ → X.IsNear he u (1 / 2) f δ ρ A φ →
      (∀ᶠ t in atTop, A (ς * t) = A' ∧ φ (ς * t) = φ') →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ V, IsTestField univ V → ι V =ᵐ[volume] fun t => ι₀ (V t)) →
      (∀ (x : ℝ) (V : Y → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
        ι₀ (x • V) = x • ι₀ V) →
      (∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
        N (dilatedPath Z.c_pos x) = ι (X.mode he u (1 / 2) f ρ (cutStrip η τ a))) →
      (∀ b x V, IsPlanePath b x → Continuous (cutStrip η τ b) → HasCompactSupport (cutStrip η τ b) →
        IsTestField univ V → ⟪ι V, N' (dilatedPath Z.c_pos x)⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
          X.comode he u (1 / 2) f ρ (cutStrip η τ b) p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A') (fun _ => φ') →
      ∃ s : CoupledEnd (IntervalFunctions g Z.α Z.β) H, s.β₁ = X'.stripTerm Z 0 ∧ s.β₂ = β ∧
        X'.IsStaticEnd he u Z f η ρ A' φ' ι R s ∧
        (∀ x : SquarePaths (IntervalFunctions g Z.α Z.β),
          ‖s.n'.compLpL 2 volume x‖ ≤ √(2 * Z.K) * ‖x‖) ∧
        ∀ᶠ r in atTop,
          (∀ (a : ℂ → EuclideanSpace ℂ (Fin g)) (x y : SquarePaths (IntervalFunctions g Z.α Z.β)),
            IsStripTest Z.α Z.β a → IsPlanePath a x → IsPlanePath (wideOperator X.S X.m X.c a) y →
            ‖s.n.compLpL 2 volume (cutPath (neckPath (-ς) r) 0 (dilatedPath Z.c_pos x)) -
              N (cutPath (neckPath (-ς) r) 0 (dilatedPath Z.c_pos x))‖ ≤ ε * (‖x‖ + ‖y‖)) ∧
          ∀ (V : ℝ → Y → SpinorPair) (χ : ℝ → Y → ℝ), IsTestField univ V → HasBoundedDerivs e χ →
            (∀ t y, χ t y ∈ Icc 0 1) → (∀ t y, 1 ≤ X.w t y → χ t y = 1) →
            ‖adjoint (s.n'.compLpL 2 volume) (cutPath (neckPath (-ς) r) 0 (ι V)) -
              adjoint N' (cutPath (neckPath (-ς) r) 0 (ι V))‖ ≤
                ε * (‖ι V‖ + ‖ι fun t y => χ t y • pathHessian he u (-1) A φ V t y‖) := by
  obtain ⟨δ₁, Z₁, hZ₁, hτ⟩ := hτ
  have hαβ : Z.α < Z.β := by linarith
  have h1 : Disjoint (tsupport fun _ : ℂ => (1 : ℝ)) X'.Z := by simp [h.eq_empty]
  have h2 (z : ℂ) : (fun _ : ℂ => (1 : ℝ)) z ∈ Icc (0 : ℝ) 1 := by simp
  have h3 : √(2 * Z.K) ≤ 8 * (Z.K + 1) :=
    Real.sqrt_le_iff.2 ⟨by linarith [Z.K_pos], by nlinarith [Z.K_pos]⟩
  obtain ⟨_, ρ₁, -, k1⟩ := h.isWide.exists_couplings Z.r_pos hf one_half_pos hη contDiff_const h2 h1
  obtain ⟨ρ₂, k2⟩ := h.isWide.exists_norm_le_of_comode_eq Z.r_pos hf one_half_pos hη contDiff_const
    h2 h1
  obtain ⟨ρ₃, k3⟩ := h.isWide.exists_isStaticEnd h.isStatic h.eq_empty h.stripTerm_eq hf hη
  obtain ⟨ρ₄, δ, hδ, k4⟩ := h.exists_norm_sub_le hX hα hβ hς hf one_half_pos hη hZ₁ hτ hτZ hε
  obtain ⟨ρ₅, δ', hδ', k5⟩ := h.exists_norm_adjoint_sub_le hX hαβ hς hf one_half_pos hη hZ₁ hτ hτZ
    hZ hε
  refine ⟨max 1 (max (max ρ₁ ρ₂) (max ρ₃ (max ρ₄ ρ₅))), min δ δ', lt_min hδ hδ', ?_⟩
  intro ρ A φ A' φ' H _ _ _ ι ι₀ R β N N' hρ hA hA' hι hι₀ hι₁ hN hN' hR
  simp only [max_le_iff] at hρ
  obtain ⟨P, P', -, -, k6, k7⟩ := k1 hρ.2.1.1 hι
  have k8 := k2 hρ.2.1.2 hι fun a x ha hx => (k6 a x ha hx).2
  obtain ⟨n, n', k9, k10⟩ := k3 hρ.2.2.1 hι₀ hι₁ k6 k7 fun x => (k8 x).trans
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg x))
  let S := SquarePaths (IntervalFunctions g Z.α Z.β)
  let D : S →L[ℝ] S := (dilatedPath (H := IntervalFunctions g Z.α Z.β) Z.c_pos : S →L[ℝ] S)
  have k11 := h.isNear hX hς hf one_half_pos (one_pos.trans_le hρ.1) hA hA'
  refine ⟨⟨X'.stripTerm Z 0, β, n, n'⟩, rfl, rfl, k10 hR, fun x => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (dilatedPath Z.c_pos).surjective x
    rw [← (k9 x).2, LinearIsometryEquiv.norm_map]
    exact k8 x
  filter_upwards [k4 hρ.2.2.2.1 (hA.of_le (min_le_left _ _)) (k11.of_le (min_le_left _ _))
      (hA'.mono fun t h => h.2) hι (N := N ∘L D) (N₁ := P) hN fun a x ha hx => (k6 a x ha hx).1,
    k5 hρ.2.2.2.2 (hA.of_le (min_le_right _ _)) (k11.of_le (min_le_right _ _)) hA' hι
      (N := N' ∘L D) (N₁ := P') hN' k7] with r h4 h5
  refine ⟨fun a x y ha hx hy => ?_, fun V χ hV hχ hχI hχ1 => ?_⟩
  · obtain ⟨x', hx', h6⟩ := exists_isPlanePath_cutPath Z.c_pos (neckPath (-ς) r) hx
    rw [← h6, ← (k9 x').1]
    exact h4 ha hx hx' hy
  · have h6 : IsTestField univ fun t y => neckPath (-ς) r t • V t y :=
      hV.of_eq_zero (ContMDiff.smul ((contDiff_neckPath (-ς) r).comp_contMDiff contMDiff_fst) hV.1)
        fun t y h => by rw [h, smul_zero]
    have h7 : N' ∘L D - P' = (N' - n'.compLpL 2 volume) ∘L D :=
      ContinuousLinearMap.ext fun x => congrArg (N' (D x) - ·) (k9 x).2
    have h8 := h5 hV hχ hχI hχ1
    rw [h7, norm_adjoint_comp_dilatedPath, map_sub, cutPath_eq hι₀ hι₁ hV h6] at h8
    rw [norm_sub_rev]
    exact h8

omit [T2Space Y] in
/-- Static limits of pair operators at a pair that does not move at an end. -/
private theorem isPairOperator_const {A φ : ℝ → Y → ℍ[ℝ]} {A' φ' : Y → ℍ[ℝ]} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι₀ : (Y → SpinorPair) → H} {R : PathOperator H}
    {b : ℝ →ᵇ H →L[ℝ] H} {β : H →L[ℝ] H} (hR : IsGreen R) (h : IsPairOperator he u ι R b A φ)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hι₀ : ∀ V, IsTestField univ V → ι V =ᵐ[volume] fun t => ι₀ (V t)) {l : Filter ℝ}
    (hl : l = atBot ∨ l = atTop) (hl' : ∀ᶠ t in l, A t = A' ∧ φ t = φ') (hb : Tendsto b l (𝓝 β)) :
    IsPairOperator he u ι R (.const ℝ β) (fun _ => A') fun _ => φ' := by
  have hl0 : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
  have hl1 : l.IsCountablyGenerated := by rcases hl with rfl | rfl <;> infer_instance
  obtain ⟨t₀, rfl, rfl⟩ := hl'.exists
  have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (t₀, y) :=
    contMDiff_const.prodMk contMDiff_id
  refine IsPairOperator.tendsto hι (fun V W => map_add_of_inner he hι) (fun c V hV => ?_) hu hu0
    (l := l) (fun r => ?_) hA hφ (A' := A t₀) (φ' := φ t₀) (hA.comp h1) (hφ.comp h1) ?_ ?_ hR h hb
  · refine Lp.ext ?_
    filter_upwards [hι₀ _ (isTestField_comp_add hV c), coeFn_cutPath 1 c (ι V),
      (measurePreserving_add_right volume c).quasiMeasurePreserving.ae (hι₀ V hV)] with t h2 h3 h4
    rw [h2]
    exact h4.symm.trans ((one_smul ℝ _).symm.trans h3.symm)
  · rcases hl with rfl | rfl
    · exact tendsto_atBot_add_left_of_ge' _ r
        (eventually_prod_principal_iff.2 (.of_forall fun _ _ h => h.2)) tendsto_fst
    · exact tendsto_atTop_add_left_of_le' _ (-r)
        (eventually_prod_principal_iff.2 (.of_forall fun _ _ h => h.1)) tendsto_fst
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => hl'.mono fun t h y => ?_
    rw [h.1, dist_self]
    exact hε
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => hl'.mono fun t h y => ?_
    rw [h.2, dist_self]
    exact hε

omit [T2Space Y] [CompactSpace Y] in
/-- Operators near exact couplings. -/
private theorem WideCurve.isNearCoupling {ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    {N N' M M' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
    (hN : ∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
      N (dilatedPath Z.c_pos x) = ι (X.mode he u (1 / 2) f ρ (cutStrip η τ a)))
    (hN' : ∀ b x V, IsPlanePath b x → Continuous (cutStrip η τ b) →
      HasCompactSupport (cutStrip η τ b) → IsTestField univ V →
        ⟪ι V, N' (dilatedPath Z.c_pos x)⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
          X.comode he u (1 / 2) f ρ (cutStrip η τ b) p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hM : ∀ (a : ℂ → EuclideanSpace ℂ (Fin g)) (x y : SquarePaths (IntervalFunctions g Z.α Z.β)),
      IsStripTest Z.α Z.β a → IsPlanePath a x → IsPlanePath (wideOperator X.S X.m X.c a) y →
        ‖M (dilatedPath Z.c_pos x) - N (dilatedPath Z.c_pos x)‖ ≤ ε * (‖x‖ + ‖y‖))
    (hM' : ∀ (V : ℝ → Y → SpinorPair) (χ : ℝ → Y → ℝ), IsTestField univ V → HasBoundedDerivs e χ →
      (∀ t y, χ t y ∈ Icc 0 1) → (∀ t y, 1 ≤ X.w t y → χ t y = 1) →
        ‖adjoint M' (ι V) - adjoint N' (ι V)‖ ≤
          ε * (‖ι V‖ + ‖ι fun t y => χ t y • pathHessian he u (-1) A φ V t y‖))
    (hK : ∀ x, ‖M' x‖ ≤ 8 * (Z.K + 1) * ‖x‖) : X.IsNearCoupling he u Z f η τ ε ρ A φ ι M M' where
  norm_sub_le ha hx hy := by
    rw [← hN _ _ ha hx]
    exact hM _ _ _ ha hx hy
  abs_inner_sub_le {b x V χ} hx hb hbc hV hχ hχI hχ1 := by
    rw [← hN' _ _ _ hx hb hbc hV, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_left N', ← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hM' V χ hV hχ hχI hχ1) (norm_nonneg x)
  norm_le := hK

variable {m n : ℕ} {θ : ℝ → Y → ℝ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
  {W : ℝ → Fin n → ℝ → Y → SpinorPair} {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
  {z : ℝ → ℝ → MonopoleFloer.Field Y}

/-- **Late solutions near a holomorphic curve are coupled to functions on its strip.** -/
theorem WideCurve.HasLine.exists_couplings (h : X.HasLine he u Z f θ G W A φ z)
    (hf : IsProfile (1 / 2) f) {Xs Xt : WideCurve Y g} (hs : X.IsEnd he u Z (-1) Xs)
    (ht : X.IsEnd he u Z 1 Xt) (hη : IsEdgeCutoff Z.p₁ Z.q η) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hτ : ∃ δ Z₁, Z₁.Finite ∧ IsPointCutoff δ Z₁ τ) (hτZ : Disjoint (tsupport τ) X.Z)
    (hZ : X.Z ⊆ {z | z.re ∈ Ioo 0 1}) (hε : 0 < ε) :
    ∀ᶠ ρ in atTop, X.HasCouplings he u Z f η τ ε ρ (A ρ) (φ ρ) Xs Xt := by
  have hτ' : ContDiff ℝ ∞ τ ∧ ∀ z, τ z ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨_, _, -, h1⟩ := hτ
    exact ⟨h1.contDiff, h1.mem_Icc⟩
  have hX := h.isWide
  obtain ⟨ρ₁, δ₁, hδ₁, k1⟩ := hs.exists_coupledEnd hX hα hβ (by simp) hf hη hτ hτZ hZ (half_pos hε)
  obtain ⟨ρ₂, δ₂, hδ₂, k2⟩ := ht.exists_coupledEnd hX hα hβ (by simp) hf hη hτ hτZ hZ (half_pos hε)
  obtain ⟨_, ρ₃, -, k3⟩ := hX.exists_couplings Z.r_pos hf one_half_pos hη hτ'.1 hτ'.2 hτZ
  obtain ⟨ρ₄, k4⟩ := hX.exists_norm_le_of_comode_eq Z.r_pos hf one_half_pos hη hτ'.1 hτ'.2 hτZ
  filter_upwards [h.eventually_isNear hδ₁, h.eventually_isNear hδ₂, h.eventually_exists_eq,
    eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₂, eventually_ge_atTop ρ₃,
    eventually_ge_atTop ρ₄] with ρ h1 h2 h3 hρ₁ hρ₂ hρ₃ hρ₄
  intro H _ _ _ ι ι₀ R b hι hι₀ hι₁ hR hG β β' hb hb'
  obtain ⟨T₁, h4⟩ := h3 (-1) (by simp)
  obtain ⟨T₂, h5⟩ := h3 1 (by simp)
  obtain ⟨N, N', -, -, h6, h7⟩ := k3 hρ₃ hι
  have h8 := k4 hρ₄ hι fun a x ha hx => (h6 a x ha hx).2
  obtain ⟨D, hD⟩ : ∃ D : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
      SquarePaths (IntervalFunctions g Z.α Z.β), ∀ x, D (dilatedPath Z.c_pos x) = x :=
    ⟨((dilatedPath (H := IntervalFunctions g Z.α Z.β) Z.c_pos).symm : _ →L[ℝ] _),
      (dilatedPath Z.c_pos).symm_apply_apply⟩
  have h9 (a : ℂ → EuclideanSpace ℂ (Fin g)) (x : SquarePaths (IntervalFunctions g Z.α Z.β))
      (ha : IsStripTest Z.α Z.β a) (hx : IsPlanePath a x) : (N ∘L D) (dilatedPath Z.c_pos x) =
        ι (X.mode he u (1 / 2) f ρ (cutStrip η τ a)) := (congrArg N (hD x)).trans (h6 a x ha hx).1
  have h10 (b : ℂ → EuclideanSpace ℂ (Fin g)) (x : SquarePaths (IntervalFunctions g Z.α Z.β))
      (V : ℝ → Y → SpinorPair) (hx : IsPlanePath b x) (hb : Continuous (cutStrip η τ b))
      (hbc : HasCompactSupport (cutStrip η τ b)) (hV : IsTestField univ V) :
      ⟪ι V, (N' ∘L D) (dilatedPath Z.c_pos x)⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
        X.comode he u (1 / 2) f ρ (cutStrip η τ b) p.1 p.2⟫ ∂(volume.prod (frameVolume e)) :=
    (congrArg (fun x => ⟪ι V, N' x⟫) (hD x)).trans (h7 b x V hx hb hbc hV)
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄, hs₅⟩ := k1 hρ₁ h1 (A' := A ρ (-1 * T₁)) (φ' := φ ρ (-1 * T₁))
    (eventually_atTop.2 ⟨T₁, h4⟩) hι hι₀ hι₁ h9 h10 (isPairOperator_const hG hR
      hX.isCurveSetting.contMDiff_field hX.isCurveSetting.field_ne_zero h1.contMDiff_form
        h1.contMDiff_spinor hι hι₀ (.inl rfl) (eventually_atBot.2 ⟨-T₁, fun t ht => by
          simpa using h4 (-t) (by linarith)⟩) hb)
  obtain ⟨t, ht₁, ht₂, ht₃, ht₄, ht₅⟩ := k2 hρ₂ h2 (A' := A ρ (1 * T₂)) (φ' := φ ρ (1 * T₂))
    (eventually_atTop.2 ⟨T₂, h5⟩) hι hι₀ hι₁ h9 h10 (isPairOperator_const hG hR
      hX.isCurveSetting.contMDiff_field hX.isCurveSetting.field_ne_zero h1.contMDiff_form
        h1.contMDiff_spinor hι hι₀ (.inr rfl) (eventually_atTop.2 ⟨T₂, fun t ht => by
          simpa using h5 t ht⟩) hb')
  have hαβ : Z.α < Z.β := by linarith
  have hZ : IsGreen Z.green := (isGreen_timeGreen (isSymmetric_intervalInverse hαβ subset_rfl)
    (isCompactOperator_intervalInverse Z.α Z.β)).dilated Z.c_pos
  rw [neg_neg] at hs₅
  obtain ⟨M, M', h11, h12, h13, h14⟩ := exists_static_ends (σ := 1) (R₁ := Z.green) (R₂ := R)
    (b₁ := X.stripTerm Z) (b₂ := b) (one_mul 1) hZ hG (by simpa using hs.tendsto_stripTerm_atBot)
    (by simpa using ht.tendsto_stripTerm_atTop) (by simpa using hb) (by simpa using hb') s.n s.n'
    t.n t.n' (N := N ∘L D) (N' := N' ∘L D) (ε := ε / 2)
    (𝒜 := {p | ∃ (a : ℂ → EuclideanSpace ℂ (Fin g))
      (x y : SquarePaths (IntervalFunctions g Z.α Z.β)), IsStripTest Z.α Z.β a ∧ IsPlanePath a x ∧
        IsPlanePath (wideOperator X.S X.m X.c a) y ∧
          p = (dilatedPath Z.c_pos x, dilatedPath Z.c_pos y)})
    (𝒱 := {p | ∃ (V : ℝ → Y → SpinorPair) (χ : ℝ → Y → ℝ), IsTestField univ V ∧
      HasBoundedDerivs e χ ∧ (∀ t y, χ t y ∈ Icc 0 1) ∧ (∀ t y, 1 ≤ X.w t y → χ t y = 1) ∧
        p = (ι V, ι fun t y => χ t y • pathHessian he u (-1) (A ρ) (φ ρ) V t y)}) (by
      filter_upwards [hs₅, ht₅] with r h11 h12
      rintro _ _ ⟨a, x, y, ha, hx, hy, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      simp only [LinearIsometryEquiv.norm_map]
      exact ⟨h11.1 a x y ha hx hy, h12.1 a x y ha hx hy⟩) (by
      filter_upwards [hs₅, ht₅] with r h11 h12
      rintro _ _ ⟨V, χ, hV, hχ, hχI, hχ1, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      exact ⟨h11.2 V χ hV hχ hχI hχ1, h12.2 V χ hV hχ hχI hχ1⟩)
  have h15 : 3 * √(2 * Z.K) ≤ 8 * (Z.K + 1) := by
    have h15 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Z.K by linarith [Z.K_pos])
    nlinarith [sq_nonneg (√(2 * Z.K) - 1), Z.K_pos]
  refine ⟨s, t, M, M', hs₂, ht₂, ?_, X.isNearCoupling h9 h10 (fun a x y ha hx hy => ?_)
    (fun V χ hV hχ hχI hχ1 => ?_) fun x => ?_, ?_, ?_, fun κ => ?_⟩
  · filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop T₂] with T h16 h17
    have h18 := h4 T h16
    have h19 := h5 T h17
    rw [neg_one_mul] at h18
    rw [one_mul] at h19
    rw [h18.1, h18.2, h19.1, h19.2]
    exact ⟨hs₃, ht₃⟩
  · refine (h11 _ _ ⟨a, x, y, ha, hx, hy, rfl⟩).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    ring
  · refine (h12 _ _ ⟨V, χ, hV, hχ, hχI, hχ1, rfl⟩).trans_eq ?_
    ring
  · refine (h13 x).trans ?_
    obtain ⟨x, rfl⟩ := (dilatedPath (H := IntervalFunctions g Z.α Z.β) Z.c_pos).surjective x
    have h16 := h8 x
    have h17 : (N' ∘L D) (dilatedPath Z.c_pos x) = N' x := congrArg N' (hD x)
    have h18 := hs₄ (dilatedPath Z.c_pos x)
    have h19 := ht₄ (dilatedPath Z.c_pos x)
    rw [LinearIsometryEquiv.norm_map] at h18 h19 ⊢
    rw [h17]
    nlinarith [norm_nonneg x]
  · rw [hs₁]
    exact hs.tendsto_stripTerm_atBot
  · rw [ht₁]
    exact ht.tendsto_stripTerm_atTop
  · rw [CoupledEnd.path_one, CoupledEnd.path_one, hs₁, hs₂, ht₁, ht₂]
    exact h14 κ

end SeibergWitten.VortexSurface
