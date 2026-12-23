/-
Exact static ends of lines, read in the gauge of the line.
-/
import Canon.Lemmas.MonopoleFloer.Signs.StaticEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.DeterminedPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticTurns

/-!
# Exact static ends

At its end a line of explicit pairs is near an exact static solution. The limits of its operators
lead from this solution to the explicit pair. The solution is determined by the first limit, up to
the gauge: if the limit is a gauge transform of a given one, then so is the solution. So there are
limits at the exact solution, too, with the couplings of the line.

## Main definition

* `SeibergWitten.VortexSurface.IsExactEnd`: the limits at an exact static solution.

## Main results

* `SeibergWitten.VortexSurface.IsLineEnd.exists_turns`: **the exact solution at the end of a line.**
* `SeibergWitten.VortexSurface.IsExactEnd.exists_gauged`: **the limits** at a gauge transform of an
  exact solution, with the couplings of the line.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot Set UniformSpace
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum SeibergWitten.VortexLine
open FloerAnalysis (IntervalFunctions)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- **The limits `s` at an exact static solution `x`**, in the gauge `γ`. The direction `v` of the
one-forms turns to `w`. Then the operators are coupled to the strip of the static curve `X`. -/
structure IsExactEnd {D : SliceDatum} {g : ℕ} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : D.Slice) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (η : Fin g → ℝ → ℝ)
    (ρ : ℝ) (γ : D.Slice → ℂ) (x : MonopoleFloer.Field D.Slice) (β : D.ZeroTerm)
    (v w : D.Slice → Fin 3 → ℝ)
    (s : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)))
    (X : WideCurve D.Slice g) : Prop where
  isPairOperator (θ : unitInterval) :
    IsPairOperator he u (fun V => D.oppositePath γ (turnBack (fun _ => v) w θ V))
      (oppositeOperator (D.green β)) (.const ℝ (s.terms θ)) (fun _ y => imQ (x.1 y)) fun _ => x.2
  isStaticEnd : X.IsStaticEnd he u Z f η ρ (fun y => imQ (x.1 y)) x.2
    (fun V => D.oppositePath γ (turnBack (fun _ => v) w 1 V)) (oppositeOperator (D.green β))
    s.toCoupledEnd

/-- The static pair near an explicit pair is smooth. -/
theorem IsNearbyEnd.isSmoothField {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {τ ρ : ℝ} {A φ : Y → ℍ[ℝ]}
    {V : Y → SpinorPair} {x : MonopoleFloer.Field Y} (h : IsNearbyEnd e τ ρ A φ V x)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    IsSmoothField x := by
  have h0 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have h1 := (contMDiff_sub_two_mul_star_fst (V := fun _ => V) (A := fun _ => A)
    (hA.comp contMDiff_snd) (h.contMDiff.comp contMDiff_snd)).comp h0
  have h2 := (contMDiff_add_snd (V := fun _ => V) (φ := fun _ => φ)
    (hφ.comp contMDiff_snd) (h.contMDiff.comp contMDiff_snd)).comp h0
  refine ⟨(imVecCLM.contMDiff.comp h1).congr fun y => ?_, h2.congr fun y => (h.spinor_eq y).symm⟩
  refine Eq.trans (funext fun k => ?_) (congrArg imVecCLM (h.form_eq y).symm)
  fin_cases k <;> rfl

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
  {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice)
include ho hγ

/-- After the turn of the gauge the limits of an explicit end move straight on. -/
private theorem eq_lineMap_of_isStaticPath {R : PathOperator (Completion (SmoothSection D.pairs))}
    (hR : DenseRange R) {A φ : D.Slice → ℍ[ℝ]} {V : D.Slice → SpinorPair} {θ : D.Slice → ℝ}
    {p : unitInterval → D.ZeroTerm} (h : IsStaticPath he u R (fun z => max (1 - 2 * z) 0)
      (fun z => min (2 - 2 * z) 1) γ A φ V θ p) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) {z₀ z : unitInterval} (hz₀ : (z₀ : ℝ) = 1 / 2)
    (hz : 1 / 2 ≤ (z : ℝ)) : p z = AffineMap.lineMap (p z₀) (p 1) (2 * z - 1 : ℝ) := by
  have h0 {z : unitInterval} (hz : 1 / 2 ≤ (z : ℝ)) : max (1 - 2 * (z : ℝ)) 0 = 0 :=
    max_eq_right (by linarith)
  have h1 := h.eq_add_smul hγ ho rfl hθ hR hA hφ hV (s := z) (s₀ := 1) (s₁ := z₀)
    ((h0 (by norm_num)).trans (h0 hz).symm) ((h0 hz₀.ge).trans (h0 hz).symm) (by norm_num)
    (by rw [hz₀]; norm_num)
  rw [h1, min_eq_left (by linarith), AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- A static limit determines its exact static pair, in each gauge. -/
private theorem eq_gaugeField_of_limit {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
    {v w : D.Slice → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c) (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y)
    {t : D.Limit} {k : D.turns} {x x₁ : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (hx₁ : IsSmoothField x₁) {w₁ : D.Slice → ℂ} (hw₁ : w₁ ∈ gaugeGroup D.Slice)
    (hk : ∀ y, γ y * w₁ y = (k.1 y : ℂ)) (h : IsPairOperator he u
      (fun V => D.oppositePath 1 (turnBack (fun _ => v) w ((0 : unitInterval) : ℝ) V))
      (oppositeOperator (D.green β)) (.const ℝ (β - t.term)) (fun _ y => imQ (x.1 y)) fun _ => x.2)
    (h₁ : IsPairOperator he u (D.oppositePath γ) (oppositeOperator (D.green β))
      (.const ℝ (β - Limit.term (k • t))) (fun _ y => imQ (x₁.1 y)) fun _ => x₁.2) :
    x₁ = gaugeField he u w₁ x := by
  obtain ⟨hu, hu0⟩ := contMDiff_of_areOpposite ho
  have h2 := h.carried ho hβ (turnValues_comp_opposite k t) hw₁ hk hv hw hc hvw hx
  have h3 : (fun V : ℝ → D.Slice → SpinorPair => D.oppositePath γ
      (turnBack (fun _ => v) w ((0 : unitInterval) : ℝ) V)) = D.oppositePath γ := funext fun V => by
    refine congrArg _ (funext₂ fun t y => ?_)
    rw [turnBack, Set.Icc.coe_zero, turnPath_zero]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp [formMul_apply]) rfl)
  rw [h3] at h2
  exact h₁.eq_pair (fun V V' hV hV' => SliceDatum.inner_oppositePath (he := he) hγ ho hV hV') hu hu0
    hx₁ (isSmoothField_gaugeField (contMDiff_direction he u hu hu0) hw₁ hx) h2

/-- **The own end of a line**: after the turn of the gauge, its exact static pair is that of the
reference end, turned by a gauge transformation. -/
theorem IsLineEnd.exists_turns {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {τ ρ : ℝ}
    {A φ : D.Slice → ℍ[ℝ]} {β : D.ZeroTerm} {v w : D.Slice → Fin 3 → ℝ}
    {s : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {X : WideCurve D.Slice g} (h : IsLineEnd he u Z f η τ ρ A φ β γ v w s X)
    (hβ : (D.line (.const ℝ β)).IsInvertible) {a : MonopoleFloer.Field D.Slice}
    (ha : D.perturbation = fun _ => a) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c) (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) {t : D.Limit}
    {k₀ : D.turns} (hs : s.start = β - Limit.term (k₀ • t)) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x)
    (h₀ : IsPairOperator he u
      (fun V => D.oppositePath 1 (turnBack (fun _ => v) w ((0 : unitInterval) : ℝ) V))
      (oppositeOperator (D.green β)) (.const ℝ (β - t.term)) (fun _ y => imQ (x.1 y))
        fun _ => x.2) :
    ∃ (v₁ m₁ : D.Slice → Fin 3 → ℝ) (V : D.Slice → SpinorPair) (w₁ : D.Slice → ℂ)
      (k : unitInterval → D.turns) (K : D.turns) (b : D.ZeroTerm) (p : Path s.start b)
      (p' : Path b s.β₂),
      (Continuous v₁ ∧ (∀ y, v₁ y ⬝ᵥ v₁ y = 1) ∧ IsUniformlyOnto he u (fun _ => v₁) (fun _ => m₁) τ
        ρ (fun _ _ => 1) (fun _ => A) fun _ => φ) ∧
      IsSlowlySmall he u (fun _ => v₁) (fun _ => m₁) τ ρ (fun _ _ => 1) (fun _ => V) ∧
      w₁ ∈ gaugeGroup D.Slice ∧ (∀ y, γ y * w₁ y = (K.1 y : ℂ)) ∧
      IsNearbyEnd e τ ρ A φ V (gaugeField he u w₁ x) ∧ s.terms = p.trans p' ∧ k 0 = 1 ∧
      Continuous (fun q : unitInterval × D.Slice => ((k q.1).1 q.2 : ℂ)) ∧
      (∀ z : unitInterval, (z : ℝ) ≤ 1 / 2 → p z = β - Limit.term (k z • k₀ • t)) ∧
      (∀ z : unitInterval, (z : ℝ) = 1 / 2 → k z * k₀ = K) ∧
      (∀ z : unitInterval, 1 / 2 ≤ (z : ℝ) →
        p z = AffineMap.lineMap (β - Limit.term (K • t)) b (2 * z - 1 : ℝ)) ∧
      ∀ z : unitInterval, IsPairOperator he u
        (fun V => D.oppositePath γ (turnBack (fun _ => v) w z V)) (oppositeOperator (D.green β))
          (.const ℝ (p' z)) (fun _ => A) fun _ => φ := by
  obtain ⟨hu, hu0⟩ := contMDiff_of_areOpposite ho
  refine h.exists_terms.elim fun v₁ h => h.elim fun m₁ h => h.elim fun b h => h.elim fun p h =>
    h.elim fun p' h => ?_
  have h1 := h.1
  have h2 := h.2.1
  have h4 := h.2.2.2
  refine h.2.2.1.elim fun V h3 => h3.elim fun θ h3 => h3.elim fun x₁ h3 => ?_
  obtain ⟨hθ, hV, hVs, h3⟩ := h3
  have hf : Continuous fun z : unitInterval => max (1 - 2 * (z : ℝ)) 0 := by fun_prop
  refine (h3.exists_turns hγ ho rfl hθ hβ ha hA hφ hV hf (by norm_num) (p.source.trans hs)).elim
    fun k hk => ?_
  obtain ⟨hk0, hk, h5⟩ := hk
  let z₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hx₁ := hV.isSmoothField hA hφ
  have hr {z : unitInterval} (hz : (z : ℝ) ≤ 1 / 2) : min (2 - 2 * (z : ℝ)) 1 = 1 :=
    min_eq_right (by linarith)
  let w₁ (y : D.Slice) : ℂ := (γ y)⁻¹ * ((k z₀ * k₀).1 y : ℂ)
  have hw₁ : w₁ ∈ gaugeGroup D.Slice :=
    mul_mem_gaugeGroup (inv_mem_gaugeGroup hγ) (coe_mem_gaugeGroup _)
  have hγ0 (y : D.Slice) : γ y ≠ 0 := norm_ne_zero_iff.1 (by simp [hγ.2 y])
  have hK (y : D.Slice) : γ y * w₁ y = ((k z₀ * k₀).1 y : ℂ) := mul_inv_cancel_left₀ (hγ0 y) _
  have hz₀ : max (1 - 2 * (z₀ : ℝ)) 0 = 0 := by norm_num [z₀]
  have hz₀' : min (2 - 2 * (z₀ : ℝ)) 1 = 1 := hr le_rfl
  have h8 := h3 z₀
  simp only [hz₀, hz₀', one_smul, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul,
    hV.form_eq, hV.spinor_eq] at h8
  have h10 : p z₀ = β - Limit.term ((k z₀ * k₀) • t) :=
    (h5 z₀ hz₀').trans (congrArg (fun t : D.Limit => β - t.term) (mul_smul _ _ _).symm)
  rw [h10] at h8
  have h9 := eq_gaugeField_of_limit ho hγ hβ hv hw hc hvw hx hx₁ hw₁ hK h₀ h8
  have h11 {z : unitInterval} (hz : (z : ℝ) = 1 / 2) : z = z₀ := Subtype.ext hz
  refine ⟨v₁, m₁, V, w₁, k, k z₀ * k₀, b, p, p', h2, hVs, hw₁, hK, h9 ▸ hV, h1, hk0, hk,
    fun z hz => h5 z (hr hz), fun z hz => by rw [h11 hz], fun z hz => ?_, h4⟩
  have h12 := eq_lineMap_of_isStaticPath ho hγ (denseRange_oppositeOperator (denseRange_green hβ))
    h3 hθ hA hφ hV.contMDiff (z₀ := z₀) rfl hz
  exact h12.trans (congrArg₂ (fun b b' => AffineMap.lineMap b b' (2 * z - 1 : ℝ)) h10 p.target)

omit hγ in
/-- **Limits at a gauge transform** of the exact solution `x`, in the gauge `γ`. They have the
couplings of other limits `s` in this gauge. -/
theorem IsExactEnd.exists_gauged {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {ρ : ℝ}
    {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible) {v w : D.Slice → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
    (hc : 0 < c) (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) {X X₀ : WideCurve D.Slice g}
    {a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (ha : IsExactEnd he u Z f η ρ 1 x β v w a X₀) {w₁ : D.Slice → ℂ} (hw₁ : w₁ ∈ gaugeGroup D.Slice)
    {k : D.turns} (hk : ∀ y, γ y * w₁ y = (k.1 y : ℂ)) {A φ : D.Slice → ℍ[ℝ]}
    {s : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (hs : X.IsStaticEnd he u Z f η ρ A φ (fun V => D.oppositePath γ (turnBack (fun _ => v) w 1 V))
      (oppositeOperator (D.green β)) s) (h₁ : a.β₁ = s.β₁) :
    ∃ s₁ : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)),
      IsExactEnd he u Z f η ρ γ (gaugeField he u w₁ x) β v w s₁ X ∧
        s₁.β₁ = s.β₁ ∧ s₁.n = s.n ∧ s₁.n' = s.n' ∧
          ∀ t : D.Limit, a.start = β - t.term → s₁.start = β - Limit.term (k • t) := by
  refine (exists_isTurnedEnd k β a).elim fun a' h => ?_
  have h1 (θ : unitInterval) := (ha.isPairOperator θ).carried ho hβ (h.1.comp_terms θ) hw₁ hk hv hw
    hc hvw hx
  refine ⟨{ a' with n := s.n, n' := s.n' }, ⟨h1, ?_⟩, h.1.β₁_eq.trans h₁, rfl, rfl, h.2⟩
  have h2 := h1 1
  rw [a'.terms.target] at h2
  exact {
    isStatic := hs.isStatic
    stripTerm_eq := fun t => (hs.stripTerm_eq t).trans (h.1.β₁_eq.trans h₁).symm
    isPairOperator := h2
    isNearCoupling := {
      norm_sub_le := hs.isNearCoupling.norm_sub_le
      abs_inner_sub_le := fun h1 h2 h3 h4 h5 h6 h7 =>
        (hs.isNearCoupling.abs_inner_sub_le h1 h2 h3 h4 h5 h6 h7).trans_eq (by simp)
      norm_le := hs.isNearCoupling.norm_le } }

end SeibergWitten.VortexSurface
