/-
The circle of a straight wave that may turn at its ends, and the step from one level of such a wave.
-/
import Canon.Lemmas.LowDimensionalTopology.Seifert.PathHeights
import Canon.Lemmas.LowDimensionalTopology.Seifert.WaveTurnLine
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Band
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.IndexTwoWaves
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Step
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Switch
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.SwitchModel

/-!
# The circle of a straight wave with turns

A straight wave along the meridian may turn at an end in the strip beside it. Closed by one arc of
the least bottom circle it gives a circle with fewer crossings that is homotopic in the level to
the polygon of heights of constant slope with the floors of the wave. If these keep one unit level
in a part, the polygon is a band line, and the switch lowers the crossings of the bottom circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_circle_of_straightWave`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_step_of_keptBand`
-/

open Set Function Topology Complex MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Translated sides of a straight wave in one family are one side. -/
theorem LevelFrame.IsStraightWave.eq_of_waveHeights {M : Type*} [TopologicalSpace M]
    {L A A' D D' : Set M} {α β : Fin 3 → ℤ} {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}
    {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {k P α₀ : ℤ} {s : ℤ → ℝ}
    (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hinj : InjOn γ (Ioo a b)) {N : ℕ}
    (hN : (N : ℤ) = P) {i i' : ℕ} (h0 : 0 < i) (h1 : i < 2 * N) (h0' : 0 < i') (h1' : i' < 2 * N)
    (hpar : i % 2 = i' % 2) (z : ℤ)
    (e : waveHeights c a b P s i' = waveHeights c a b P s i + z) : i = i' := by
  subst hN
  have hs := h.straight
  rw [waveHeights_of_mem h0' (by omega), waveHeights_of_mem h0 (by omega)] at e
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (i' : ℤ) = i + 2 * w := ⟨((i' : ℤ) - i) / 2, by omega⟩
  have hmem : ∀ j : ℕ, 0 < j → j < 2 * N → s j ∈ Ioo a b := fun j g0 g1 =>
    ⟨h.le_left.trans_lt (hs.first.symm.trans_lt (hs.lt_of_lt le_rfl (by omega) (by omega))),
      ((hs.lt_of_lt (by omega) (by omega) le_rfl).trans_eq hs.last).trans_le h.right_le⟩
  have hc : c (s i') = c (s i) + (w + z * I) := by
    have hi' : ((i' : ℕ) : ℝ) = i + 2 * w := by exact_mod_cast hw
    refine Complex.ext ?_ (by simp [e])
    simp only [add_re, intCast_re, mul_re, I_re, I_im, intCast_im, mul_zero, zero_mul, sub_zero,
      add_zero, hs.re_eq _ (Int.natCast_nonneg i') (by omega),
      hs.re_eq _ (Int.natCast_nonneg i) (by omega)]
    push_cast
    linarith
  obtain ⟨hn, hl⟩ := h.isReturn.lift _ (hmem i h0 h1)
  have h2 := (h.isReturn.lift _ (hmem i' h0' h1')).2
  have he := hinj (hmem i' h0' h1') (hmem i h0 h1) (Subtype.ext (by
    show (γ (s i') : M) = γ (s i)
    rw [← h2, ← hl, hc, F.chart_add_lattice hn]))
  rcases lt_trichotomy i i' with g | g | g
  · exact absurd he.symm (hs.lt_of_lt (by omega) (by omega) (by omega)).ne
  · exact g
  · exact absurd he (hs.lt_of_lt (by omega) (by omega) (by omega)).ne

namespace LevelBlocks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

/-- **The circle of a straight wave.** Closed by the arc of the bottom circle on the side given
by `below`, the wave is homotopic to a circle with fewer crossings and to the polygon of heights
of constant slope with the floors `n`. -/
theorem exists_circle_of_straightWave (X : LevelBlocks o L A A') (hE : IsSideDisc L A E)
    (hDF : X.IsFramed D F) (Φ : LevelFrame L A A' D F X.α X.β)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    {γ : C(ℝ, L)} {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} (hw : Φ.IsWave E γ a b c) {k : ℤ} {s : ℤ → ℝ}
    (hs : Φ.IsStraightWave γ a a₁ b₁ b c k (X.β 0) (X.α 0) s) {S T : Set (ℝ × ℝ)} {N : ℕ}
    (hS : IsStripRel S) (hT : IsStripRel T) (hN : (N : ℤ) = X.β 0)
    (hy : IsStripPath S T N (waveHeights c a b (X.β 0) s)) (below : Bool) {n : ℤ → ℤ}
    (hn : IsWaveFloors c b k (X.β 0) (X.α 0) s below n) :
    ∃ (h : ℤ → ℝ) (γ' γ₁ : ℝ → L), (∀ m, h (m + 2) = h m + X.α 0 / X.β 0) ∧
      (∀ m, ∀ z : ℤ, h m ≠ z) ∧ (∀ m, n m = ⌊h m⌋) ∧
      (∀ t, (γ₁ t : M) = Φ.chart (heightLine (X.β 0) h t)) ∧
      Continuous γ' ∧ Periodic γ' 1 ∧ (∀ s t, γ' s = γ' t → ∃ j : ℤ, t = s + j) ∧
      Surface.LoopHomotopic γ' γ₁ ∧
      (Subtype.val '' range γ' ∩ E).encard < (D ∩ E ∩ L).encard := by
  have hP := X.two_le 0
  have hret := hw.isReturn
  have hγc := hw.taut.isCrossingCircle
  have hinj : InjOn γ (Ioo a b) := fun u hu t ht e =>
    hw.injOn a ⟨hu.1.le, hu.2.trans hw.short⟩ ⟨ht.1.le, ht.2.trans hw.short⟩
      (congrArg Subtype.val e)
  -- the heights
  obtain ⟨h, hh, hh', hnat⟩ := hy.exists_linear_heights hS hT (by omega) hN (Q := X.α 0)
    (by
      simp [waveHeights, show 2 * N ≠ 0 by omega, show ((2 * N : ℕ) : ℤ) = 2 * X.β 0 by omega,
        hs.right_im])
    (fun i i' h0 h1 h0' h1' hpar z e => hs.eq_of_waveHeights hinj hN h0 h1 h0' h1' hpar z e)
    hn.period (k := k) (fun l h0 h1 => by
      rw [waveHeights_of_mem h0 (by omega)]
      exact hn.inside l (by omega) (by omega)) below (by
      simpa [waveHeights, show 2 * N ≠ 0 by omega, show ((2 * N : ℕ) : ℤ) = 2 * X.β 0 by omega]
        using hn.last)
  -- its closure
  have hne : γ a ≠ γ b := fun e => hret.lt.ne (hw.injOn a ⟨le_rfl, by linarith⟩
    ⟨hret.lt.le, hw.short⟩ (congrArg Subtype.val e))
  obtain ⟨g, hline, θ, u, w, hθ, hθp, hθi, hθD, huw, hwu, hu, hw', hmem, hclose⟩ :=
    hret.exists_closure_of_segment X.hasPlaneCharts γ.continuous hw.left_mem hw.right_mem hne
      (p := X.β 0) (q := X.α 0) hs.rise (hP.trans (le_abs_self _))
      (R := fun g => IsPeriodicHomotopy spots (X.β 0 + X.α 0 * I) g (heightLine (X.β 0) h))
      fun r t₁ t₂ htrim ht₁ ht₂ => by
        obtain ⟨φ, ψ, hφψ, hlt, hφ, hψ, hoff, hhom⟩ := hs.exists_turn_line hw.taut hP hinj htrim
          ht₁ ht₂ below (heights_add_period (by omega) hh) hh'
          (fun l h0 h1 => by rw [← hnat, hn.inside l h0 h1]) (by rw [← hnat, hn.last])
        exact ⟨1, φ, ψ, .inl rfl, hφψ, hlt, hφ, hψ, hoff, hhom⟩
  obtain ⟨γ', hγ'c, hγ'p, hγ'i, hγ'h, hless⟩ := X.exists_circle_of_closure hE hDF hleast
    γ.continuous hγc.periodic hγc.injOn (by
      rw [← Set.preimage_image_eq (range γ) Subtype.val_injective, ← range_comp]
      show Subtype.val ⁻¹' range (fun t => (γ t : M)) = _
      rw [hw.range_eq]
      ext x
      simp)
    hθ hθp hθi hθD hret.lt hw.short.le hw.notMem huw hwu hu hw'
  exact ⟨h, γ', fun t => ⟨Φ.chart (heightLine (X.β 0) h t),
    (Φ.chart_mem (heightLine_notMem_spots hh' t)).1⟩, hh, hh', hnat, fun _ => rfl, hγ'c, hγ'p,
    hγ'i, (hγ'h.trans hclose).trans (Φ.loopHomotopic_chart hline (fun _ => rfl) fun _ => rfl),
    hless⟩

/-- **The step at a kept level.** A straight wave whose floors keep one unit level in a part
lowers the crossings of the bottom circle. -/
theorem exists_step_of_keptBand (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hE : IsSideDisc L A E) (hDF : X.IsFramed D F) (Φ : LevelFrame L A A' D F X.α X.β)
    (hΦ : X.IsModelFrame Φ)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    {γ : C(ℝ, L)} {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} (hw : Φ.IsWave E γ a b c) {k : ℤ} {s : ℤ → ℝ}
    (hs : Φ.IsStraightWave γ a a₁ b₁ b c k (X.β 0) (X.α 0) s) {S T : Set (ℝ × ℝ)} {N : ℕ}
    (hS : IsStripRel S) (hT : IsStripRel T) (hN : (N : ℤ) = X.β 0)
    (hy : IsStripPath S T N (waveHeights c a b (X.β 0) s)) (below : Bool) {n : ℤ → ℤ}
    (hn : IsWaveFloors c b k (X.β 0) (X.α 0) s below n) {i : Fin 3} (hi : i ≠ 0) {d : ℤ}
    (hd : X.α i + X.β i * d = 1 ∨ X.α i + X.β i * d = -1)
    (hlev : ∀ m, stripPart m = i → n (m + 1) = n m + d) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
  obtain ⟨h, γ', γ₁, hh, hh', hnat, hγ₁, hγ'c, hγ'p, hγ'i, hhom, hlt⟩ :=
    X.exists_circle_of_straightWave hE hDF Φ hleast hw hs hS hT hN hy below hn
  have hband : IsBandLine i d (X.β 0 + X.α 0 * I) (heightLine (X.β 0) h) :=
    isBandLine_heightLine (by have := X.two_le 0; omega) (X.blocks.isCoprime 0).symm hh hh'
      fun m hm => by rw [← hnat, ← hnat, hlev m hm]
  exact X.exists_step_of_bandLine ⟨2, X.isOfType⟩ Φ hi (X.exists_model_bandLine hX Φ hΦ hi hd)
    hγ'c hγ'p hγ'i hband hγ₁ hhom hlt

end LevelBlocks

end Manifold3.SeifertIsotopy

end
