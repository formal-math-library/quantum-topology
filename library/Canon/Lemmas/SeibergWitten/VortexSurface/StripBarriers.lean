/-
The walls of several strips as walls of one wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeWalls
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSheets

/-!
# The barriers of several strips

Disjoint strips with walls are one wide strip: the walls behind their left edges belong to its left
side, those behind their right edges to its right side.

## Main results

* `SeibergWitten.VortexSurface.AreStrips.exists_isSlowWall`: the walls of strips are walls of a wide
  strip.
-/

open Complex FloerAnalysis MeasureTheory FurtherProofs.InstantonKnot SeibergWitten.DiscSurface Set
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A wall behind the left edge of a strip. -/
private theorem exists_leftWall {K κ r α x x₀ x₁ M : ℝ} {B : Set ℝ} {m c : ℂ → ℝ} (hK : 0 ≤ K)
    (hκ : 0 ≤ κ) (hr : r ∈ Ioc 0 1) (hm : ContDiff ℝ ∞ m) (hc : ContDiff ℝ ∞ c)
    (hB : MeasurableSet B) (hBr : volume B ≤ ENNReal.ofReal (K * r))
    (hS : ∀ z : ℂ, (z.re ∈ Icc 0 1 → m z = 0 ∧ c z = 0) ∧
      (z.re ∈ B → -(K / r) ≤ m z ∧ |c z| ≤ K / r ∧ |fderiv ℝ m z I| ≤ κ * (K / r + |m z|) ∧
        |fderiv ℝ c z I| ≤ κ * K / r) ∧
      (z.re ∉ B → z.re ∉ Icc 0 1 → r⁻¹ ≤ m z ∧ c z = 0 ∧ |fderiv ℝ m z I| ≤ κ * m z ∧
        fderiv ℝ c z I = 0))
    (h : IsBarrier α r univ B m x₀ x₁) (hx : x₀ < x ∧ x ≤ 0)
    (hM : ∀ z : ℂ, z.re ∈ Ioo (x₁ - 2 * r) 1 → |m z| ≤ M ∧ |c z| ≤ M)
    (hm' : ∀ z : ℂ, z.re ∈ Ioc (x₁ - 2 * r) x → m z = m z.re) :
    ∃ G G' N N' : ℝ × ℝ →ᵇ ℝ, IsEdgeWall K κ r x₀ x₁ (B ∩ Iio 0) G G' N N' ∧
      (∀ z : ℂ, z.re ∈ Ioo (x₁ - r) 1 → G (z.re, z.im) = m z ∧ N (z.re, z.im) = c z) ∧
      α ≤ ∫ x in x₁..x₀, G (x, 0) ∧ ∀ t, Real.log r⁻¹ ≤ ∫ x in x₁..0, G (x, t) := by
  obtain ⟨G, G', N, N', h1, h2⟩ := exists_isEdgeWall hK hκ hr one_pos h.le (hx.1.trans_le hx.2)
    hB hBr h.disjoint hm.contDiffOn hc.contDiffOn fun z hz => ⟨(hM z hz).1, (hM z hz).2,
      fun h0 => (hS z).1 ⟨h0, hz.2.le⟩, fun h0 => hm' z ⟨hz.1, h0.trans hx.1.le⟩,
      fun h3 _ => (hS z).2.1 h3, fun h3 h4 => (hS z).2.2 h3 fun h5 => h5.1.not_gt h4⟩
  have h3 (t x : ℝ) (hx : x ∈ Icc x₁ 0) : m (x + t * I) = G (x, t) := by
    have h4 := (h2 (x + t * I) (by simpa using ⟨by linarith [hx.1, hr.1], by linarith [hx.2]⟩)).1
    simpa using h4.symm
  refine ⟨G, G', N, N', h1, h2, (h.le_integral 0 trivial).trans_eq
    (intervalIntegral.integral_congr fun x hx => ?_), fun t =>
      (h.log_le_integral (t * I) trivial).trans_eq
        (intervalIntegral.integral_congr fun x hx => ?_)⟩
  · rw [uIcc_of_le h.le] at hx
    exact h3 0 x ⟨hx.1, hx.2.trans h.nonpos⟩
  · rw [uIcc_of_le (h.le.trans h.nonpos)] at hx
    simpa using h3 t x hx

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {K κ h r : ℝ} {τ : Fin g ≃ Fin g} {p : Fin g → ℂ} {x q q' : Fin g → Bool → ℝ}
  {F : Fin g → ℂ → ℝ × Y} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B : Fin g → Set ℝ} {m c : Fin g → ℂ → ℝ}
  {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ}

/-- **The walls of strips** are walls of a wide strip. Behind the barriers they are constant. -/
theorem AreStrips.exists_isSlowWall (hF : AreStrips he v K κ h r τ p x q q' F E B m c A A' C)
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : r ∈ Ioc 0 1) :
    ∃ (D : Fin g → Set ℝ) (W W' V V' : Fin g → ℝ × ℝ →ᵇ ℝ),
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo (q' (τ i) false - r) 0 →
        W (τ i) (z.re, z.im) = m i z ∧ V (τ i) (z.re, z.im) = c i z) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (q' i true + r) →
        W i (z.re, z.im) = -m i z ∧ V i (z.re, z.im) = c i z) ∧
      (∀ i s t, let s' := max (q' i false - r) (min s (q' i true + r))
        W i (s, t) = W i (s', t) ∧ V i (s, t) = V i (s', t)) ∧
      ∀ α β : ℝ, (∀ i, α ≤ q' i false - r ∧ q' i true + r ≤ β) →
        HasBarriers r α β h W V x q q' ∧ ∀ i, IsHighWall r α β (D i) (W i) (q i) (q' i) ∧
          IsSlowWall (2 * K) (3 * κ) r α β (D i) (W i) (W' i) (V i) (V' i) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hS (i : Fin g) : ∃ S, IsWalled K κ 1 r 1 (p i) univ (B i) (m i) (c i) S := by
    obtain ⟨-, -, S, -, -, -, hS, -⟩ := (hF.isWalledStrip i).isWallOperator.exists_factors
    exact ⟨S, hS⟩
  choose S hS using hS
  have hm (i : Fin g) : ContDiff ℝ ∞ (m i) := contDiffOn_univ.1 (hS i).contDiffOn_mass
  have hc (i : Fin g) : ContDiff ℝ ∞ (c i) := contDiffOn_univ.1 (hS i).contDiffOn_shear
  have hq (i : Fin g) : q' (τ i) false ≤ 0 ∧ 1 ≤ q' i true := by
    have h1 := (hF.isWalledStrip i).left
    have h2 := (hF.isWalledStrip i).right
    exact ⟨h1.le.trans h1.nonpos, by linarith [h2.le.trans h2.nonpos]⟩
  have hL (i : Fin g) := exists_leftWall hK hκ hr (hm i) (hc i) (hS i).measurableSet
    (hS i).volume_le (fun z => ⟨fun h0 => ⟨((hS i).page z trivial h0).1,
      ((hS i).page z trivial h0).2.1⟩, (hS i).layer z trivial, (hS i).mass z trivial⟩)
    (hF.isWalledStrip i).left (M := M) ⟨(hF.lt_place (τ i)).1, (hF.lt_place (τ i)).2.1⟩
    (fun z hz => hM i z ⟨hz.1, by linarith [hz.2, hr.1, (hq i).2]⟩)
    fun z hz => (hF.left i z hz).1
  -- the right edges, in a mirror
  have hf {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun z => f (1 - conj z)) ∧
      ∀ z, fderiv ℝ (fun z => f (1 - conj z)) z I = fderiv ℝ f (1 - conj z) I := by
    refine ⟨hf.comp (contDiff_const.sub conjCLE.contDiff), fun z => ?_⟩
    have h1 : HasFDerivAt (fun z : ℂ => 1 - conj z) (-(conjCLE : ℂ →L[ℝ] ℂ)) z :=
      conjCLE.hasFDerivAt.const_sub 1
    have h2 := (hf.differentiable (by simp) (1 - conj z)).hasFDerivAt.comp z h1
    exact (DFunLike.congr_fun h2.fderiv I).trans (by simp)
  have hre (z : ℂ) : (1 - conj z).re = 1 - z.re := by simp
  have hR (i : Fin g) := exists_leftWall hK hκ hr (hf (hm i)).1 (hf (hc i)).1
    ((hS i).measurableSet.preimage (measurable_const.sub measurable_id))
    (((volume.measurePreserving_sub_left (1 : ℝ)).measure_preimage
      (hS i).measurableSet.nullMeasurableSet).trans_le (hS i).volume_le) (fun z => by
        have h1 : z.re ∈ Icc 0 1 ↔ (1 - conj z).re ∈ Icc 0 1 := by
          rw [hre]
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        have h2 : z.re ∈ (fun x => 1 - x) ⁻¹' B i ↔ (1 - conj z).re ∈ B i := by rw [hre]; rfl
        rw [(hf (hm i)).2, (hf (hc i)).2, h1]
        exact ⟨fun h0 => ⟨((hS i).page _ trivial h0).1, ((hS i).page _ trivial h0).2.1⟩,
          fun h0 => (hS i).layer _ trivial (h2.1 h0), fun h0 => (hS i).mass _ trivial (mt h2.2 h0)⟩)
    (hF.isWalledStrip i).right (M := M) (x := 1 - x i true)
    ⟨by linarith [(hF.lt_place i).2.2.2], by linarith [(hF.lt_place i).2.2.1]⟩
    (fun z hz => hM i _ (by
      rw [hre]
      constructor <;> linarith [hz.1, hz.2, hr.1, (hq i).1]))
    fun z hz => ((hF.right i (1 - conj z) (by
      rw [hre]
      constructor <;> linarith [hz.1, hz.2])).1).trans (by rw [hre]; simp)
  choose G G' N N' hL h1 h2 h3 using fun i => τ.apply_symm_apply i ▸ hL (τ.symm i)
  choose O O' R R' hR h4 h5 h6 using hR
  refine ⟨_, fun i => G i - fromRight (O i), fun i => G' i - fromRight (O' i),
    fun i => N i + fromRight (R i), fun i => N' i + fromRight (R' i),
    fun i z hz => ?_, fun i z hz => ?_, fun i s t => ?_, fun α β hαβ =>
      ⟨hasBarriers_of_isEdgeWall hL hR hF.lt_place hαβ h2 h5, fun i =>
        ⟨(hL i).isHighWall (hR i) (h3 i) (h6 i), (hL i).isSlowWall hK hκ hr.1 (hR i)⟩⟩⟩
  · obtain ⟨h7, h8⟩ := h1 (τ i) z ⟨hz.1, by linarith [hz.2]⟩
    obtain ⟨h9, -, h10, -⟩ := (hR (τ i)).page (x := 1 - z.re) (by linarith [hz.2]) z.im
    rw [τ.symm_apply_apply] at h7 h8
    exact ⟨(congrArg₂ (· - ·) h7 h9).trans (sub_zero _),
      (congrArg₂ (· + ·) h8 h10).trans (add_zero _)⟩
  · obtain ⟨h7, h8⟩ := h4 i (1 - conj z) (by
      rw [hre]
      constructor <;> linarith [hz.1, hz.2])
    obtain ⟨h9, -, h10, -⟩ := (hL i).page (x := z.re) (by linarith [hz.1]) z.im
    have h11 : (1 - conj z).im = z.im := by simp
    have h12 : 1 - conj (1 - conj z) = z := by simp
    rw [hre, h11, h12] at h7 h8
    exact ⟨(congrArg₂ (· - ·) h9 h7).trans (zero_sub _),
      (congrArg₂ (· + ·) h10 h8).trans (zero_add _)⟩
  · have h7 := (hL i).apply_eq hr.1 (hR i) s t
    rwa [sub_sub_cancel] at h7

end SeibergWitten.VortexSurface
