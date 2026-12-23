/-
The signs of flow lines of data that are near given ones.
-/
import Canon.Lemmas.MonopoleFloer.Stable.Basic
import Canon.Lemmas.MonopoleFloer.Stable.NearDerivatives
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.SystemSign
import Canon.Lemmas.SeibergWitten.VortexSurface.VelocityIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexLineBounds
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Signs of nearby flow lines

A flow line of the monopole equations has a signed system of unknowns and equations. The
perturbation changes a little, and a flow line of the new equations is near the given one, up to
gauge transformations. Then the system gives invertible operators for it, too, with the same sign.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_hasSignedOperators`: lines of nearby data have the
  same signs.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.InstantonKnot (IsComplexField)
open SeibergWitten SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Bounds for the derivative of a perturbation hold at gauge transforms. -/
private theorem fieldNorm_fieldDerivative_gaugeField_le
    {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hp : IsTame D.isLocalFrameOn D.field p) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) {ε : ℝ} (h : ∀ k, IsSmoothField k →
      fieldNorm D.frame 0 (fieldDerivative p ![k] x) ≤ ε * fieldNorm D.frame 0 k)
    {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) {k : MonopoleFloer.Field D.Slice}
    (hk : IsSmoothField k) : fieldNorm D.frame 0 (fieldDerivative p ![k]
      (gaugeField D.isLocalFrameOn D.field g x)) ≤ ε * fieldNorm D.frame 0 k := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  refine fieldNorm_fieldDerivative_le_of_gaugeField (he := D.isLocalFrameOn) hp D.contMDiff_field
    D.field_ne_zero (inv_mem_gaugeGroup hg) (isSmoothField_gaugeField hn hg hx) (fun k hk => ?_) hk
  rw [gaugeField_inv_gaugeField D.field_ne_zero hg]
  exact h k hk

/-- **Nearby systems** of linearised equations are invertible. -/
private theorem exists_isInvertible_of_near
    {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
      WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
    (hG : IsComplexField D.pairs slicePairSymbol (structureOf G))
    {v : D.Slice → Fin 3 → ℝ} (hv : D.IsTurnStructure G v) (hD : D.HasRegularLines)
    {r δ a s₀ K M ε : ℝ} (ha : a ≠ 0) {z z' : ℝ → MonopoleFloer.Field D.Slice}
    {χ : ℝ → D.Slice → ℝ} {c F F' F₁ : FunctionBorder D.Slice} {ς : ℤ}
    {𝒮 : (ℝ → ℝ) → (b : FunctionBorder D.Slice) → Matrix (Fin b.n) (Fin b.m) ℝ → Prop}
    (hS : IsSignedSystem D.isLocalFrameOn D.field v r δ a s₀ K z χ c F F' F₁ ς 𝒮)
    (hz : IsSmoothFamily z) (hM : ∀ t p, ‖(z t).2 p‖ ≤ M) {x y : D.Monopole}
    (hz' : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z')
    (h1 : D.flow x.1 y.1 = 1) {g : ℝ → D.Slice → ℂ} (hg : ∀ t, g t ∈ gaugeGroup D.Slice)
    (hgs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × D.Slice => g p.1 p.2)
    {γ : ℝ → D.Slice → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => γ p.1 p.2)
    (hgγ : ∀ t y, g 0 y = g t y * Complex.exp (γ t y * Complex.I))
    (hε : ∀ t p, |deriv (fun s => γ s p) t| ≤ ε ∧
      ‖(gaugeField D.isLocalFrameOn D.field (g t) (z' t) - z t).1 p‖ ≤ ε ∧
      ‖(gaugeField D.isLocalFrameOn D.field (g t) (z' t) - z t).2 p‖ ≤ ε)
    (hK : 400 * (2 * |K| + |M|) * ε ≤ 1) {w : MonopoleFloer.Field D.Slice}
    (hw : IsTame D.isLocalFrameOn D.field (D.perturbation - fun _ => w))
    (hq : ∀ t h, IsSmoothField h → fieldNorm D.frame 0
      (fieldDerivative (D.perturbation - fun _ => w) ![h] (z' t)) ≤ ε * fieldNorm D.frame 0 h)
    (hs : IsSmoothFamily fun t => gaugeField D.isLocalFrameOn D.field (g 0) (z' t))
    {B : ℝ →ᵇ D.ZeroTerm} (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice hs t)) :
    ∃ C, ∀ θ b X, 𝒮 θ b X →
      (D.vortexLine r a (deformedPath hG δ θ B) (fun t => (z t).2) b X).IsInvertible ∧
        ∀ J, ‖J‖ ≤ C * ‖D.vortexLine r a (deformedPath hG δ θ B) (fun t => (z t).2) b X J‖ := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 (Classical.arbitrary D.Slice)).1
  obtain ⟨hv1, hv2⟩ := hv.contMDiff_and_dotProduct_self hG
  let x' : D.Monopole := ⟨gaugeField D.isLocalFrameOn D.field (g 0) x.1, x.2.gaugeField (hg 0)⟩
  let y' : D.Monopole := ⟨gaugeField D.isLocalFrameOn D.field (g 0) y.1, y.2.gaugeField (hg 0)⟩
  have h2 : IsFlowLine D.isLocalFrameOn D.field D.perturbation x'.1 y'.1
      fun t => gaugeField D.isLocalFrameOn D.field (g 0) (z' t) :=
    IsFlowLine.gaugeField D.contMDiff_field D.field_ne_zero D.isTame hz' x.2.smooth y.2.smooth
      (hg 0)
  have h3 : D.flow x'.1 y'.1 = 1 :=
    (flow_gaugeField_gaugeField (hg 0) x.2.smooth y.2.smooth).trans h1
  have hK' := abs_nonneg K
  have hM' := abs_nonneg M
  have h4 : 400 * |K| * ε ≤ 1 := by nlinarith
  obtain ⟨C, hC⟩ := exists_isInvertible_vortexLine hG hv hD h2 h3 hB (K := 2 * |K| + |M|) hz.2
    (fun t p => (hM t p).trans ((le_abs_self M).trans (by linarith))) ha
    (fun t k hk => fieldNorm_fieldDerivative_gaugeField_le hw (isSmoothField_slice hz'.smooth t)
      (hq t) (hg 0) hk) (by nlinarith)
  refine ⟨C, fun θ b X hX => ?_⟩
  obtain ⟨h5, h6, h7⟩ := hS.isSwitch hX
  obtain ⟨h8, h9, h10, -⟩ := hS.isBounded hX
  have h12 : K ≤ 2 * |K| + |M| := by linarith [le_abs_self K]
  refine hC h5 h6 h7 (h8.trans h12) h9 (h10.mono subset_rfl h12) ?_
  refine (((hS.isBorderedOnto hX).mono (le_abs_self K)).near D.contMDiff_field D.field_ne_zero
    hv1 hv2 hz hz'.smooth hz.2 h5 h7 (fun i => (h10 _ (.inl ⟨i, rfl⟩)).1)
      (fun i => (h10 _ (.inr ⟨i, rfl⟩)).1) hg hgs hγ hgγ hε h4).mono (by linarith)

/-- **Flow lines of nearby data** have the same signs. -/
theorem exists_hasSignedOperators {w : MonopoleFloer.Field D.Slice}
    (hw : D.perturbation = fun _ => w) {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hx : IsSmoothField x)
    (hy : IsSmoothField y) {v : D.Slice → Fin 3 → ℝ} {r δ a s₀ K : ℝ} {χ : ℝ → D.Slice → ℝ}
    {c F F' F₁ : FunctionBorder D.Slice} {ς : ℤ}
    {𝒮 : (ℝ → ℝ) → (b : FunctionBorder D.Slice) → Matrix (Fin b.n) (Fin b.m) ℝ → Prop} (ha : a ≠ 0)
    (hS : IsSignedSystem D.isLocalFrameOn D.field v r δ a s₀ K z χ c F F' F₁ ς 𝒮) :
    ∃ ε > 0, ∀ {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
      (hq : IsTame D.isLocalFrameOn D.field q), (D.perturb hq).HasRegularLines →
      ∀ {x' y' : (D.perturb hq).Monopole} {z' : ℝ → MonopoleFloer.Field D.Slice},
        IsFlowLine D.isLocalFrameOn D.field q x'.1 y'.1 z' → (D.perturb hq).flow x'.1 y'.1 = 1 →
        IsNearPath D.isLocalFrameOn D.field ε z z' →
        (∀ t h, IsSmoothField h → fieldNorm D.frame 0
          (fieldDerivative (q - fun _ => w) ![h] (z' t)) ≤ ε * fieldNorm D.frame 0 h) →
        ∀ {G} (hG : IsComplexField (D.perturb hq).pairs slicePairSymbol (structureOf G)),
          (D.perturb hq).IsTurnStructure G v → ∃ g ∈ gaugeGroup D.Slice,
            HasSignedOperators hG v r δ a s₀ (fun t => (z t).2) χ c F F' F₁ ς fun t =>
              gaugeField D.isLocalFrameOn D.field g (z' t) := by
  have hφ₀ := hz.smooth.2
  obtain ⟨M, hM⟩ := exists_norm_le_of_eventually hφ₀.continuous hx.2.continuous hy.2.continuous
    (hz.tendsto_atBot.2 [] 1 one_pos) (hz.tendsto_atTop.2 [] 1 one_pos)
  have h0 := hS.nonneg
  have hχ : IsTestField univ fun t y => χ t y • imQ (v y) := by
    refine ((hS.isBounded (hS.before (s := s₀) (s' := 2 * s₀) le_rfl (by linarith))).2.2.1 _
      (.inr ⟨Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)), ?_⟩)).1
    exact (Fin.append_left _ _ _).trans
      (Fin.append_left (translationBorder v χ).equation (F.move (-s₀)).equation (0 : Fin 1))
  obtain ⟨C, hC, h1⟩ := exists_integral_inner_borderField_le D.isLocalFrameOn r
    (φ₀ := fun t => (z t).2) hφ₀ hχ
  obtain ⟨ε, hε, h2, h3⟩ : ∃ ε > 0, 400 * (2 * |K| + |M|) * ε ≤ 1 ∧ C * ε <
      ∫ p : ℝ × D.Slice, ⟪extendedSection (0, timeDeriv 1 z p.1) p.2,
        borderField r (fun t => (z t).2) (fun t y => χ t y • imQ (v y)) p.1 p.2⟫
          ∂(volume.prod (frameVolume D.frame)) := by
    have h4 (A : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A * ε < c :=
      nhdsWithin_le_nhds ((tendsto_const_nhds.mul tendsto_id).eventually_lt_const (by simpa))
    obtain ⟨ε, h5, h6, h7⟩ := ((h4 (400 * (2 * |K| + |M|)) one_pos).and
      ((h4 C hS.integral_pos).and self_mem_nhdsWithin)).exists
    exact ⟨ε, h7, h5.le, h6⟩
  refine ⟨ε, hε, fun {q} hq hR {x' y' z'} hz' hf hn hd {G} hG hv => ?_⟩
  obtain ⟨g, hgs, hg⟩ := hn
  obtain ⟨γ, hγ, hgγ, hγ'⟩ := exists_eq_mul_exp hgs fun t y => (hg t).1.2 y
  have h4 (t : ℝ) (p : D.Slice) : |deriv (fun s => γ s p) t| ≤ ε ∧
      ‖(gaugeField D.isLocalFrameOn D.field (g t) (z' t) - z t).1 p‖ ≤ ε ∧
      ‖(gaugeField D.isLocalFrameOn D.field (g t) (z' t) - z t).2 p‖ ≤ ε :=
    ⟨(hγ' t p).trans ((hg t).2 p).1.le, ((hg t).2 p).2.1.le, ((hg t).2 p).2.2.le⟩
  refine ⟨g 0, (hg 0).1, fun hs B hB => ?_⟩
  have hw' : IsTame D.isLocalFrameOn D.field (q - fun _ => w) := by
    have h5 := isTame_add D.contMDiff_field D.field_ne_zero hq (D.isTame.smul (-1))
    rwa [neg_one_smul, hw, ← sub_eq_add_neg] at h5
  obtain ⟨K', hK'⟩ := exists_isInvertible_of_near (D := D.perturb hq) hG hv hR ha hS hz.smooth hM
    hz' hf (fun t => (hg t).1) hgs hγ hgγ h4 h2 hw' hd hs hB
  refine ⟨K', fun s s' hs hs' => ⟨hK' _ _ _ (hS.after hs hs'), fun h => hK' _ _ _ (hS.before hs h)⟩,
    sign_vortexLine_eq (D := D.perturb hq) hG hS hφ₀ fun θ b X h => (hK' θ b X h).1, ?_⟩
  have h5 := isSmoothFamily_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hz'.smooth
    hgs fun t y => (hg t).1.2 y
  have h6 := h1 z (fun t => gaugeField D.isLocalFrameOn D.field (g 0) (z' t))
    (fun k t y => (gaugeField D.isLocalFrameOn D.field (g t) (z' t) - z t).1 y k) γ ε hz.smooth hs
    (fun k => contMDiff_pi_space.1 (h5.1.sub hz.smooth.1) k) hγ (fun t y k => ?_) fun t y =>
      ⟨fun k => (norm_le_pi_norm _ k).trans (h4 t y).2.1, (h4 t y).1⟩
  · linarith
  · refine ((gaugeField_mul_exp (he := D.isLocalFrameOn) D.field_ne_zero (hg t).1
      (IsSmoothFunctionFamily.contMDiff hγ t) (hgγ t) (z' t) y).1 k).trans ?_
    exact congrArg (· - _) (add_sub_cancel _ _).symm

end FurtherProofs.MonopoleKnot.SliceDatum
