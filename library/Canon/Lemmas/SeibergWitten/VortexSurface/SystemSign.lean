/-
The sign of a system of linearised monopole equations over a cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MovedOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderChange
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionField
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedSystem

/-!
# The sign of a system

The linearised monopole equations over a cylinder are made complex linear at some times, and they
have further unknowns and equations, which are given by functions. If all equations of a signed
system are invertible in this way, then two of them have the sign of the system. The operators which
are complex linear at different times are joined by a segment, and the differences on it are limits
of operators of finite rank.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.line_sub_mem_approximable`: operators whose terms differ
  at bounded times.
* `FurtherProofs.MonopoleKnot.SliceDatum.sign_vortexLine_eq`: the sign of a system.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology UniformSpace
open SeibergWitten SeibergWitten.LargeField SeibergWitten.VortexSurface
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (approximable)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle Ψ.frame V} {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  (b c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
  [FiniteDimensional ℝ V'] {F' : MetricBundle Ψ.frame.cylinder V'}

/-- Operators whose terms differ at bounded times differ by a limit of operators of finite rank. -/
private theorem lineOperator_sub_mem_approximable [FiniteDimensional ℝ W]
    (hc : HasCompactSupport fun t => c t - b t) :
    F.lineOperator F' γ L L' c - F.lineOperator F' γ L L' b ∈
      approximable F'.jets (Lp W 2 Ψ.frame.cylinder.volume) := by
  have h1 : Tendsto (fun t => (c - b) (Ψ.sign * t)) (Bornology.cobounded ℝ) (𝓝 0) := by
    have h2 : Ψ.sign ≠ 0 := fun h => by simpa [h] using Ψ.sign_mul_self
    have h3 := hasCompactSupport_iff_eventuallyEq.1 hc
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h3
    exact (tendsto_const_nhds.congr' h3.symm).comp (tendsto_mul_left_cobounded h2)
  rw [IsOrderBornology.cobounded_eq, tendsto_sup] at h1
  have h2 : F.lineOperator F' γ L L' (c - b) - F.lineOperator F' γ L L' 0 =
      F.lineOperator F' γ L L' c - F.lineOperator F' γ L L' b := ContinuousLinearMap.ext fun G => by
    have h3 := lineOperator_sub_apply (F' := F') (γ := γ) (L := L) (L' := L') 0 (c - b) G
    rw [sub_zero] at h3
    exact h3.trans (lineOperator_sub_apply b c G).symm
  exact h2 ▸ sub_mem_approximable_of_mem_lineOperators (β₀ := 0) (β₁ := 0)
    ⟨0, tendsto_const_nhds, tendsto_const_nhds, rfl⟩ ⟨c - b, h1.1, h1.2, rfl⟩

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

attribute [local instance] normedSections innerSections

/-- **Operators whose terms differ at bounded times** differ by a limit of operators of finite
rank. -/
theorem line_sub_mem_approximable {b b' : ℝ →ᵇ D.ZeroTerm}
    (h : HasCompactSupport fun t => b' t - b t) : D.line b' - D.line b ∈
      approximable D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume) := by
  have h1 := MetricBundle.lineOperator_sub_mem_approximable
    (Ψ := D.metric.cylinderEnd 1 (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv.toContinuousLinearMap)
    (L' := slicePair.symm.toContinuousLinearEquiv.toContinuousLinearMap) b b' h
  exact h1

/-- Sums with multiples, in a module. -/
private theorem smul_add_smul {X : Type*} [AddCommGroup X] [Module ℝ X] {x y z : X} {t : ℝ}
    (h : x = y + t • z) (a : ℝ) : a • x = a • y + t • a • z := by
  rw [h, smul_add, smul_comm a t]

/-- Products with sums, as linear forms. -/
private theorem innerSL_comp_eq {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (L : E →L[ℝ] X) {x y z : X} {t : ℝ}
    (h : x = y + t • z) : innerSL ℝ x ∘L L = innerSL ℝ y ∘L L + t • innerSL ℝ z ∘L L := by
  rw [h, map_add, map_smul]
  rfl

/-- The square integrable field of a sum of functions. -/
private theorem quaternionLp_borderField_add_smul {r : ℝ} {φ h h' : ℝ → D.Slice → ℍ[ℝ]}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ p.1 p.2)
    (hh : IsTestField univ h) (hh' : IsTestField univ h') (t : ℝ) :
    D.quaternionLp (borderField r φ (h + t • h')) =
      D.quaternionLp (borderField r φ h) + t • D.quaternionLp (borderField r φ h') := by
  have h1 := (isTestField_borderField r hφ hh).isCompactPath
  have h2 := (isTestField_borderField r hφ hh').isCompactPath
  have h3 : IsCompactPath fun s y => t • borderField r φ h' s y :=
    h2.of_eq_zero (h2.1.const_smul t) fun s y h => by rw [h, smul_zero]
  have h4 (s : ℝ) (y : D.Slice) : borderField r φ (h + t • h') s y =
      borderField r φ h s y + t • borderField r φ h' s y :=
    WithLp.ofLp_injective 2 (Prod.ext (by
      simp only [borderField, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.fst_add, Prod.smul_fst, smul_add, smul_comm t]) (by simp [borderField]))
  exact (congrArg D.quaternionLp (funext₂ h4)).trans ((quaternionLp_add h1 h3).trans
    (congrArg (_ + ·) (quaternionLp_smul h2 t)))

/-- The unknown and the equation of a sum of functions. -/
private theorem border_add_smul {r : ℝ} {φ h h' : ℝ → D.Slice → ℍ[ℝ]}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ p.1 p.2)
    (hh : IsTestField univ h) (hh' : IsTestField univ h') (a t : ℝ) :
    let κ (h : ℝ → D.Slice → ℍ[ℝ]) : Lp PairSpace 2 D.metric.cylinder.volume :=
      a • D.quaternionLp (borderField r φ h)
    let π (h : ℝ → D.Slice → ℍ[ℝ]) := innerSL ℝ (κ h) ∘L D.spinc.pairs.jetValue
    κ (h + t • h') = κ h + t • κ h' ∧ π (h + t • h') = π h + t • π h' :=
  have h1 := smul_add_smul (quaternionLp_borderField_add_smul (r := r) hφ hh hh' t) a
  ⟨h1, innerSL_comp_eq _ h1⟩

/-- The ends of a segment. -/
private theorem segment_eq {X : Type*} [AddCommGroup X] [Module ℝ X] (x y : X) :
    x + (0 : ℝ) • (y - x) = x ∧ x + (1 : ℝ) • (y - x) = y := by
  simp

/-- A point of a segment. -/
private theorem mix_eq {X : Type*} [AddCommGroup X] [Module ℝ X] (x y : X) (a b t : ℝ) :
    x + ((1 - t) * a + t * b) • y = x + a • y + t • (x + b • y - (x + a • y)) := by
  module

/-- Segments which do not move. -/
private theorem mix_sub_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X] {x y p q : X} {a b : ℝ}
    (hp : p = x + a • y) (hq : q = x + b • y) (ha : a = 0) (hb : b = 0) (t : ℝ) :
    p + t • (q - p) - (p + (0 : ℝ) • (q - p)) = 0 := by
  simp [hp, hq, ha, hb]

variable {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : IsComplexField D.pairs slicePairSymbol (structureOf G))

/-- Operators which are made complex linear at other and other times. -/
private theorem exists_path_line {δ : ℝ} {θ θ' : ℝ → ℝ} (hθ : Continuous θ) (hθ' : Continuous θ')
    (hc : HasCompactSupport θ) (hc' : HasCompactSupport θ') (h : ∀ t, θ t ∈ Icc 0 1)
    (h' : ∀ t, θ' t ∈ Icc 0 1) (B : ℝ →ᵇ D.ZeroTerm) :
    ∃ L : ℝ → D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume,
      Continuous L ∧ (∀ t, L t - L 0 ∈ approximable D.spinc.pairs.jets
        (Lp PairSpace 2 D.metric.cylinder.volume)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        D.line (deformedPath hG δ (fun s => (1 - t) * θ s + t * θ' s) B) = L t) ∧
      L 0 = D.line (deformedPath hG δ θ B) ∧ L 1 = D.line (deformedPath hG δ θ' B) := by
  have h1 {θ : ℝ → ℝ} (h : ∀ t, θ t ∈ Icc 0 1) (t : ℝ) : |θ t| ≤ 1 :=
    abs_le.2 ⟨by linarith [(h t).1], (h t).2⟩
  let P := deformedPath hG δ θ B
  let P' := deformedPath hG δ θ' B
  have e1 (s : ℝ) : P s = B s + θ s • (deformedTerm hG δ (B s) - B s) :=
    deformedPath_apply hG hθ (h1 h) B s
  have e2 (s : ℝ) : P' s = B s + θ' s • (deformedTerm hG δ (B s) - B s) :=
    deformedPath_apply hG hθ' (h1 h') B s
  have e3 := segment_eq P P'
  refine ⟨fun t => D.line (P + t • (P' - P)), continuous_line.comp (by fun_prop), fun t => ?_,
    fun t ht => congrArg D.line (BoundedContinuousFunction.ext fun s => ?_),
    congrArg D.line e3.1, congrArg D.line e3.2⟩
  · refine line_sub_mem_approximable (.intro (hc.isCompact.union hc'.isCompact) fun s hs => ?_)
    exact mix_sub_eq_zero (e1 s) (e2 s) (image_eq_zero_of_notMem_tsupport fun h => hs (.inl h))
      (image_eq_zero_of_notMem_tsupport fun h => hs (.inr h)) t
  · have h2 (s : ℝ) : (1 - t) * θ s + t * θ' s ∈ Icc 0 1 :=
      convex_Icc 0 1 (h s) (h' s) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
    exact (deformedPath_apply hG (by fun_prop) (h1 h2) B s).trans ((mix_eq _ _ _ _ _).trans
      (congrArg₂ (fun p q => p + t • (q - p)) (e1 s) (e2 s)).symm)

/-- **The sign of a system** of linearised equations whose members are invertible. -/
theorem sign_vortexLine_eq {v : D.Slice → Fin 3 → ℝ} {r δ a s₀ K : ℝ}
    {z : ℝ → MonopoleFloer.Field D.Slice} {χ : ℝ → D.Slice → ℝ} {c F F' F₁ : FunctionBorder D.Slice}
    {ς : ℤ} {𝒮 : (ℝ → ℝ) → (b : FunctionBorder D.Slice) → Matrix (Fin b.n) (Fin b.m) ℝ → Prop}
    (hS : IsSignedSystem D.isLocalFrameOn D.field v r δ a s₀ K z χ c F F' F₁ ς 𝒮)
    {φ₀ : ℝ → D.Slice → ℍ[ℝ]}
    (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ₀ p.1 p.2)
    {B : ℝ →ᵇ D.ZeroTerm} (h : ∀ θ b X, 𝒮 θ b X →
      (D.vortexLine r a (deformedPath hG δ θ B) φ₀ b X).IsInvertible) :
    sign (D.vortexLine r a (deformedPath hG δ (timeSwitch (-(2 * s₀)) (-s₀)) B) φ₀
        ((translationBorder v χ).before F F' s₀ (2 * s₀)) 0)
      (D.vortexLine r a (deformedPath hG δ (timeSwitch (-(2 * s₀)) s₀) B) φ₀
        (F₁.after (c.double (-v)) F' s₀ (2 * s₀)) 0) = ς := by
  have h0 := hS.nonneg
  obtain ⟨h1, h2, h3⟩ := hS.isSwitch (hS.before (s := s₀) (s' := 2 * s₀) le_rfl (by linarith))
  obtain ⟨h1', h2', h3'⟩ := hS.isSwitch (hS.after (s := s₀) (s' := 2 * s₀) le_rfl (by linarith))
  obtain ⟨L, hL, hL', h4, h5, h6⟩ := exists_path_line hG (δ := δ) h1.continuous h1'.continuous h2
    h2' h3 h3' B
  let κ (h : ℝ → D.Slice → ℍ[ℝ]) : Lp PairSpace 2 D.metric.cylinder.volume :=
    a • D.quaternionLp (borderField r φ₀ h)
  let π (h : ℝ → D.Slice → ℍ[ℝ]) := innerSL ℝ (κ h) ∘L D.spinc.pairs.jetValue
  have h7 (A : ℝ →ᵇ D.ZeroTerm) (b : FunctionBorder D.Slice) (X : Matrix (Fin b.n) (Fin b.m) ℝ) :
      D.vortexLine r a A φ₀ b X = b.lift (D.line A) κ π X := rfl
  rw [h7, h7, ← h5, ← h6]
  refine hS.sign_eq hL.continuousOn (fun t _ => hL' t)
    (fun h h' t hh hh' => border_add_smul hφ₀ hh hh' a t) fun t ht b X hX => ?_
  rw [← h4 t ht, ← h7]
  simp only [neg_mul] at hX
  exact h _ b X hX

end FurtherProofs.MonopoleKnot.SliceDatum
