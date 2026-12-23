import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.SeibergWitten.DiscSurface.BarrierCutoff
import Canon.Lemmas.SeibergWitten.DiscSurface.LocalWalls
import Canon.Lemmas.SeibergWitten.VortexSurface.StripFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.WallChart

/-!
# Strips as a wide strip

A holomorphic curve consists of `g` strips with walls behind their edges. In a frame that exchanges
the strips near the left edge they are one wide strip for functions with values in `ℂ^g`.

## Main results

* `SeibergWitten.VortexSurface.AreStrips.exists_isAtlas`: **strips are a wide strip.**
-/

open Complex FloerAnalysis MeasureTheory FurtherProofs.InstantonKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold Quaternion

open private contMDiffOn from Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ} {τ : Fin g ≃ Fin g} {p : Fin g → ℂ} {ℓ K₀ : ℝ} {a : Fin g → Bool → ℂ}
  {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- Linear maps of the components. -/
private def diagMap (S : Fin g → ℂ →L[ℝ] ℂ) :
    EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
  LinearMap.toContinuousLinearMap
    { toFun b := WithLp.toLp 2 fun i => S i (b i)
      map_add' b b' := by ext i; simp
      map_smul' x b := PiLp.ext fun i => (S i).map_smul x (b i) }

private theorem diagMap_apply (S : Fin g → ℂ →L[ℝ] ℂ) (b : EuclideanSpace ℂ (Fin g)) (i : Fin g) :
    diagMap S b i = S i (b i) := rfl

private theorem norm_diagMap_le {S : Fin g → ℂ →L[ℝ] ℂ} {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ i, ‖S i‖ ≤ κ)
    (b : EuclideanSpace ℂ (Fin g)) : ‖diagMap S b‖ ≤ κ * ‖b‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagMap_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((S i).le_of_opNorm_le (h i) _) 2

/-- The potential of the strips in the frame. -/
private theorem IsPageFrame.exists_potential (hG : IsPageFrame τ p ℓ K₀ a G) (hK₀ : 0 ≤ K₀) {κ : ℝ}
    (hκ : 0 ≤ κ) {C : Fin g → ℂ → ℂ →L[ℝ] ℂ} (hC : ∀ i, Continuous (C i))
    (hCκ : ∀ i z, z.re ∈ Icc 0 1 → ‖C i z‖ ≤ κ)
    (S₀ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) :
    ∃ S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g),
      ‖S₁ - S₀‖ ≤ K₀ ^ 2 * κ ∧ ∀ z : ℂ, z.re ∈ Icc 0 1 → ∀ b i, G z.re (S₁ (z.re, z.im) b) i =
        G z.re (S₀ (z.re, z.im) b) i - C i z (G z.re b i) := by
  have hinv (s : ℝ) : (G s).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (G s : _ →ₗ[ℝ] _) (hG.bijective s)).toContinuousLinearEquiv, rfl⟩
  let P (s : ℝ) : ℝ := max 0 (min s 1)
  have hP : Continuous P := by fun_prop
  have hP' (s : ℝ) : P s ∈ Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let D (q : ℝ × ℝ) : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
    -(G (P q.1)).inverse.comp ((diagMap fun i => C i (P q.1 + q.2 * I)).comp (G (P q.1)))
  have hGc := hG.contDiff.continuous
  have hD : Continuous D := by
    have h1 : Continuous fun q : ℝ × ℝ => (G (P q.1)).inverse :=
      continuous_iff_continuousAt.2 fun q =>
        ((hinv (P q.1)).contDiffAt_map_inverse (n := 0)).continuousAt.comp
          (f := fun q : ℝ × ℝ => G (P q.1)) (hGc.comp (hP.comp continuous_fst)).continuousAt
    have h2 : Continuous fun q : ℝ × ℝ => diagMap fun i => C i (P q.1 + q.2 * I) :=
      continuous_clm_apply.2 fun b => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        ((hC i).comp (by fun_prop)).clm_apply continuous_const)
    exact (h1.clm_comp (h2.clm_comp (hGc.comp (hP.comp continuous_fst)))).neg
  have hDn (q : ℝ × ℝ) : ‖D q‖ ≤ K₀ ^ 2 * κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    have h1 := (hG.norm_le (P q.1) ((G (P q.1)).inverse
      (diagMap (fun i => C i (P q.1 + q.2 * I)) (G (P q.1) b)))).1
    rw [(hinv _).self_apply_inverse] at h1
    have h2 := norm_diagMap_le hκ (fun i => hCκ i (P q.1 + q.2 * I) (by simpa using hP' q.1))
      (G (P q.1) b)
    have h3 := (hG.norm_le (P q.1) b).2
    calc ‖D q b‖ = ‖(G (P q.1)).inverse (diagMap (fun i => C i (P q.1 + q.2 * I)) (G (P q.1) b))‖ :=
          norm_neg _
      _ ≤ K₀ * (κ * (K₀ * ‖b‖)) := h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 hκ)) hK₀)
      _ = K₀ ^ 2 * κ * ‖b‖ := by ring
  refine ⟨S₀ + .ofNormedAddCommGroup D hD _ hDn, ?_, fun z hz b i => ?_⟩
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun q => ?_
    change ‖S₀ q + D q - S₀ q‖ ≤ _
    rw [add_sub_cancel_left]
    exact hDn q
  · have h1 : P z.re = z.re := by simp only [P, min_eq_left hz.2, max_eq_right hz.1]
    have h2 : D (z.re, z.im) b = -(G z.re).inverse (diagMap (fun i => C i z) (G z.re b)) := by
      simp only [D, h1, re_add_im]
      rfl
    change G z.re (S₀ (z.re, z.im) b + D (z.re, z.im) b) i = _
    rw [h2, map_add, map_neg, (hinv _).self_apply_inverse, sub_eq_add_neg]
    rfl

/-- The factors at the edges. -/
private theorem IsPageFrame.factor (hG : IsPageFrame τ p ℓ K₀ a G) (hℓ : 0 ≤ ℓ) (i : Fin g)
    (s : Bool) : a i s ≠ 0 ∧ ‖a i s‖ ≤ K₀ ∧ ‖a i s‖⁻¹ ≤ K₀ ∧
      (if s then p i else 1) * conj (a i s) = a i s := by
  obtain ⟨t, b, hb, hGb⟩ : ∃ (t : ℝ) (b : EuclideanSpace ℂ (Fin g)), ‖b‖ = 1 ∧
      ‖G t b‖ = ‖a i s‖ := by
    cases s
    · refine ⟨0, .single (τ i) 1, by simp, .trans (congrArg norm (a₂ := .single i (a i false))
        (PiLp.ext fun j => ?_)) (by simp)⟩
      rw [hG.left 0 hℓ]
      by_cases h : j = i <;> simp [h]
    · refine ⟨1, .single i 1, by simp, .trans (congrArg norm (a₂ := .single i (a i true))
        (PiLp.ext fun j => ?_)) (by simp)⟩
      rw [hG.right 1 (by linarith)]
      by_cases h : j = i <;> simp [h]
  obtain ⟨h1, h2⟩ := hG.norm_le t b
  rw [hb, hGb] at h1 h2
  have h3 : 0 < ‖a i s‖ := (norm_nonneg _).lt_of_ne' fun h => by
    rw [h, mul_zero] at h1
    linarith
  refine ⟨norm_pos_iff.1 h3, by simpa using h2, (inv_le_iff_one_le_mul₀ h3).2 h1, ?_⟩
  cases s
  · simpa using hG.conj_left i
  · simpa using hG.conj_right i

/-- The frame near the edges. -/
private theorem IsPageFrame.eq_mul (hG : IsPageFrame τ p ℓ K₀ a G) {r : ℝ} {q : Fin g → Bool → ℝ}
    {i : Fin g} {s : Bool} {z : ℂ} (hz : z ∈ sheetPart r ℓ q i s) :
    deriv G z.re = 0 ∧ ∀ b, G z.re b (stripIndex τ i s) = a (stripIndex τ i s) s * b i := by
  cases s
  · refine ⟨?_, fun b => by simpa [stripIndex] using hG.left z.re hz.2.le b (τ.symm i)⟩
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => G z.re), deriv_const]
    filter_upwards [Iio_mem_nhds hz.2] with t ht
    refine ContinuousLinearMap.ext fun b => PiLp.ext fun j => ?_
    rw [hG.left t ht.le, hG.left z.re hz.2.le]
  · refine ⟨?_, fun b => by simpa [stripIndex] using hG.right z.re hz.1.le b i⟩
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => G z.re), deriv_const]
    filter_upwards [Ioi_mem_nhds hz.1] with t ht
    refine ContinuousLinearMap.ext fun b => PiLp.ext fun j => ?_
    rw [hG.right t ht.le, hG.right z.re hz.1.le]

/-- The terms of a sheet and of a wall. -/
private theorem term_sub_wallField {W V : Fin g → ℝ × ℝ →ᵇ ℝ} {S : ℂ →L[ℝ] ℂ} {m c : ℝ} {α ρ : ℂ}
    {i : Fin g} {s : Bool} {q : ℝ × ℝ} (hα : α ≠ 0) (hρ : ρ * conj α = α)
    (hW : W i q = if s then -m else m) (hV : V i q = c) (b : EuclideanSpace ℂ (Fin g)) :
    (-(ContinuousLinearMap.mul ℝ ℂ α⁻¹).comp (S.comp (.mul ℝ ℂ α))) (b i) - wallField W V q b i =
      -(α⁻¹ * (S (α * b i) - (c * (α * b i - ρ * conj (α * b i)) +
        (if s then 1 else -1) * m * I * (ρ * conj (α * b i))))) := by
  have h1 : b i - conj (b i) = 2 * (b i).im * I := by
    apply Complex.ext <;> simp
    ring
  have h2 : ρ * conj (α * b i) = α * conj (b i) := by rw [map_mul, ← mul_assoc, hρ]
  rw [wallField_apply, wallMap_apply, hW, hV, h2, ← mul_sub, h1, neg_apply]
  change -(α⁻¹ * S (α * b i)) - _ = _
  cases s
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {K κ h r : ℝ} {x q q' : Fin g → Bool → ℝ} {F : Fin g → ℂ → ℝ × Y}
  {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B : Fin g → Set ℝ} {m c : Fin g → ℂ → ℝ}
  {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ}

namespace AreStrips

/-- The places where the strips end. -/
private theorem lt_edge (hF : AreStrips he v K κ h r τ p x q q' F E B m c A A' C) (i : Fin g) :
    q' i false < 0 ∧ 1 < q' i true := by
  have h1 := (hF.isWalledStrip (τ.symm i)).left.le
  have h2 := (hF.isWalledStrip i).right.le
  obtain ⟨h3, h4, h5, h6⟩ := hF.lt_place i
  rw [τ.apply_symm_apply] at h1
  exact ⟨by linarith, by linarith⟩

/-- The sheets are parts of the strips. -/
private theorem mem_strip (hF : AreStrips he v K κ h r τ p x q q' F E B m c A A' C) (hr : 0 < r)
    (hℓ : ℓ ≤ 1 / 2) {i : Fin g} {s : Bool} {z : ℂ} (hz : z ∈ sheetPart r ℓ q' i s) :
    z.re ∈ Ioo (q' (τ (stripIndex τ i s)) false - r) (q' (stripIndex τ i s) true + r) := by
  cases s
  · have h1 := (hF.lt_edge (τ.symm i)).2
    simp only [stripIndex, Bool.false_eq_true, if_false, τ.apply_symm_apply]
    exact ⟨hz.1, by linarith [hz.2]⟩
  · have h1 := (hF.lt_edge (τ i)).1
    simp only [stripIndex, if_true]
    exact ⟨by linarith [hz.1], hz.2⟩

/-- **Strips are a wide strip.** The frame `G` over the page has the potential `S₀`, and the
operators of the strips are small beside it. The constant does not depend on the setting. -/
theorem exists_isAtlas [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (hF : AreStrips he v K κ h r τ p x q q' F E B m c A A' C) (hK : 1 ≤ K) (hκ : 0 ≤ κ)
    (hr : r ∈ Ioc 0 1) (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hK₀ : 1 ≤ K₀) (hG : IsPageFrame τ p ℓ K₀ a G)
    {S₀ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hS₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t b, G s (S₀ (s, t) b) = -(I • deriv G s b))
    {W V : Fin g → ℝ × ℝ →ᵇ ℝ}
    (hWl : ∀ i, ∀ z : ℂ, z.re ∈ Ioo (q' (τ i) false - r) 0 →
      W (τ i) (z.re, z.im) = m i z ∧ V (τ i) (z.re, z.im) = c i z)
    (hWr : ∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (q' i true + r) →
      W i (z.re, z.im) = -m i z ∧ V i (z.re, z.im) = c i z) :
    ∃ S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g),
      ‖S₁ - S₀‖ ≤ K₀ ^ 2 * κ ∧
      (∀ z : ℂ, z.re ∈ Icc 0 1 → ∀ b i,
        G z.re (S₁ (z.re, z.im) b) i = -(I * deriv G z.re b i) - C i z (G z.re b i)) ∧
      ∀ {u : (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)} {σ P P' : ℝ → Y → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      IsCurveSetting he u v Ω σ P P' d foot R →
      (∀ i z, z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r) →
        F i z ∈ interior Ω ∧ σ (F i z).1 (F i z).2 = 0) →
      ∃ (π : ℝ × Y → ℂ) (L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
        (k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (M N : Fin g → ℂ → ℂ) (S : Fin g → ℂ → ℂ →L[ℝ] ℂ),
        (stripSheets τ a F (fun i z => (derivMap e σ (F i z)).comp (E i z)) k' N S).IsAtlas he u v Ω
          σ P P' d foot (4 * K₀ ^ 2 * K ^ 6) r ℓ ∅ x q' π L L' S₁ W V ∧
        (∀ y, (π y).re ∈ Icc 0 1 → ∃ i, F i (π y) = y) ∧
        (∀ i z, z.re ∈ Icc 0 1 → π (F i z) = z ∧ ∀ b : EuclideanSpace ℂ (Fin g),
          L (F i z) b = derivMap e σ (F i z) (E i z (G z.re b i)) ∧
            L' (F i z) b = k' i z (G z.re b i)) ∧
        ∀ i z, z.re ∈ Ioo (q' (τ i) false - r) (q' i true + r) → ‖M i z - 1‖ ≤ 1 / 8 ∧
          (z.re ∈ Iic (x (τ i) false) ∪ Icc 0 1 ∪ Ici (x i true) → M i z = 1 ∧ N i z = 1) ∧
          (∀ b, A i z b = M i z * (I * b) ∧ A' i z b = -(M i z * (N i z * b)) ∧
            C i z b = M i z * S i z b) ∧
          ∀ (b : ℂ) (h : ℍ[ℝ]), mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F i) z (1 : ℂ) =
            tangentVector e (F i z) h → h * k' i z b =
              -(imQ (v (F i z).1 (F i z).2) * derivMap e σ (F i z) (E i z (M i z * b))) := by
  have hC (i : Fin g) := (hF.isWalledStrip i).isWallOperator.contDiffOn.2.2.1
  have hCκ (i : Fin g) (z : ℂ) (hz : z.re ∈ Icc 0 1) : ‖C i z‖ ≤ κ := by
    obtain ⟨M, N, S, -, -, -, hw, h1⟩ := (hF.isWalledStrip i).isWallOperator.exists_factors
    obtain ⟨-, -, -, h2, h3⟩ := h1 z trivial
    exact (ContinuousLinearMap.ext fun b => by rw [(h3 b).2.2, (h2 hz).1, one_mul] :
      C i z = S z) ▸ (hw.page z trivial hz).2.2
  obtain ⟨S₁, hS₁, hS₁'⟩ := hG.exists_potential (by linarith) hκ
    (fun i => (contDiffOn_univ.1 (hC i)).continuous) hCκ S₀
  have hS₁' (z : ℂ) (hz : z.re ∈ Icc 0 1) (b : EuclideanSpace ℂ (Fin g)) (i : Fin g) :
      G z.re (S₁ (z.re, z.im) b) i = -(I * deriv G z.re b i) - C i z (G z.re b i) := by
    rw [hS₁' z hz, hS₀ z.re hz]
    rfl
  refine ⟨S₁, hS₁, hS₁', fun {u Ω σ P P' d foot R} hs h0 => ?_⟩
  -- the strips
  let U (i : Fin g) : Set ℂ := {z | z.re ∈ Ioo (q' (τ i) false - r) (q' i true + r)}
  have hU (i : Fin g) : IsOpen (U i) := isOpen_Ioo.preimage continuous_re
  have hU' (i : Fin g) {z : ℂ} (hz : z ∈ U i) :
      z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r) :=
    ⟨by linarith [hz.1, hr.1], by linarith [hz.2, hr.1]⟩
  have hI (i : Fin g) {z : ℂ} (hz : z.re ∈ Icc 0 1) : z ∈ U i :=
    ⟨by linarith [hz.1, (hF.lt_edge (τ i)).1, hr.1], by linarith [hz.2, (hF.lt_edge i).2, hr.1]⟩
  have hinj {i j : Fin g} {z z' : ℂ} (hz : z ∈ U i) (hz' : z' ∈ U j) (h : F i z = F j z') :
      i = j ∧ z = z' := hF.eq_of_eq i j z z' (hU' i hz) (hU' j hz') h
  have key (i : Fin g) := (hF.isWalledStrip i).isSurfaceChart.exists_isCurveChart_of_wall hs hK
    (hU i) (fun z hz => by
      change z.re ∈ Ioo _ (1 - (1 - q' i true) + 2 * r)
      rw [sub_sub_cancel]
      exact hU' i hz) (fun z hz => h0 i z (hU' i hz)) (hV₀ := Subset.refl (U i))
    (hw := by
      obtain ⟨_, _, _, -, -, -, hw, -⟩ := (hF.isWalledStrip i).isWallOperator.exists_factors
      exact (hF.isWalledStrip i).isWallOperator.congr (subset_univ _) (hU i) le_rfl hκ hr.1
        hw.measurableSet hw.volume_le (fun _ _ => Iff.rfl) fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
  choose k' M N S hk hS hw hfac using key
  have hN (i : Fin g) : ContinuousOn (N i) (U i) := by
    obtain ⟨hA, hA', -⟩ := (hF.isWalledStrip i).isWallOperator.contDiffOn
    have h1 (z : ℂ) (hz : z ∈ U i) : A i z 1 ≠ 0 ∧ N i z = -(A' i z 1) * I / A i z 1 := by
      obtain ⟨h2, -, -, -, h3⟩ := hfac i z hz
      have h4 : M i z ≠ 0 := fun h0 => by norm_num [h0] at h2
      have h5 : A i z 1 ≠ 0 := by
        rw [(h3 1).1.1]
        exact mul_ne_zero h4 (mul_ne_zero I_ne_zero one_ne_zero)
      refine ⟨h5, (eq_div_iff h5).2 ?_⟩
      rw [(h3 1).1.1, (h3 1).1.2.1]
      ring
    have h2 {D : ℂ → ℂ →L[ℝ] ℂ} (hD : ContDiffOn ℝ ∞ D univ) :
        ContinuousOn (fun z => D z 1) (U i) :=
      (hD.continuousOn.mono (subset_univ _)).clm_apply continuousOn_const
    exact (((h2 hA').neg.mul (continuousOn_const (c := I))).div (h2 hA) fun z hz =>
      (h1 z hz).1).congr fun z hz => (h1 z hz).2
  have hCS (i : Fin g) {z : ℂ} (hz : z ∈ U i) (h : M i z = 1) (b : ℂ) : C i z b = S i z b := by
    rw [((hfac i z hz).2.2.2.2 b).1.2.2, h, one_mul]
  -- the points over the page
  have hpt (y : ℝ × Y) : ∃ (w : ℂ) (Λ Λ' : EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]),
      (∀ i z, z.re ∈ Icc 0 1 → F i z = y → w = z ∧ ∀ b : EuclideanSpace ℂ (Fin g),
        Λ b = derivMap e σ (F i z) (E i z (b i)) ∧ Λ' b = k' i z (b i)) ∧
      (w.re ∈ Icc 0 1 → ∃ i, F i w = y) := by
    by_cases h1 : ∃ i z, z.re ∈ Icc 0 1 ∧ F i z = y
    · obtain ⟨i, z, hz, rfl⟩ := h1
      let pr : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ :=
        (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
      refine ⟨z, ((derivMap e σ (F i z)).comp (E i z)).comp pr, (k' i z).comp pr,
        fun j z' hz' h => ?_, fun _ => ⟨i, rfl⟩⟩
      obtain ⟨rfl, rfl⟩ := hinj (hI j hz') (hI i hz) h
      exact ⟨rfl, fun b => ⟨rfl, rfl⟩⟩
    · exact ⟨2, 0, 0, fun i z hz h2 => absurd ⟨i, z, hz, h2⟩ h1, fun h => absurd h.2 (by norm_num)⟩
  choose π Λ Λ' hπ hπ' using hpt
  -- functions over the page
  let Z : Set ℂ := {z | z ∉ (∅ : Set ℂ) ∧ z.re ∈ Ioo (ℓ / 2) (1 - ℓ / 2)}
  have hZ : IsOpen Z := isClosed_empty.isOpen_compl.inter (isOpen_Ioo.preimage continuous_re)
  have hZI {z : ℂ} (hz : z ∈ Z) : z.re ∈ Icc 0 1 :=
    ⟨by linarith [hz.2.1, hℓ.1], by linarith [hz.2.2, hℓ.1]⟩
  have hFc (i : Fin g) : ContinuousOn (F i) (U i) :=
    (contMDiffOn (hF.isWalledStrip i).isSurfaceChart).continuousOn.mono fun z hz => by
      change z.re ∈ Ioo _ (1 - (1 - q' i true) + 2 * r)
      rw [sub_sub_cancel]
      exact hU' i hz
  obtain ⟨hl, hl'⟩ := hs.isStripLift (W := fun _ => Z) (U := U) (F := F) (π := π) (L := Λ)
    (L' := Λ') (A := fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) (A' := fun _ => .id ℝ _)
    (C := fun z => -diagMap fun i => C i z) hk (fun i z hz => hI i (hZI hz))
    (fun i => (hFc i).mono fun z hz => hI i (hZI hz))
    (fun i z hz => have h1 := h0 i z (hU' i (hI i (hZI hz)))
      ⟨h1.1, h1.2, (hπ _ i z (hZI hz) rfl).1⟩)
    (fun i j z hz h => (hinj (hI i (hZI hz.1)) (hI j (hZI hz.1)) h).1)
    (fun i t y _ hy => (hπ' (t, y) (hZI hy)).imp fun j h => ⟨hy, h⟩)
    (fun i z hz b => (hπ _ i z (hZI hz) rfl).2 b) fun i z hz b => by
      have h1 := (hfac i z (hI i (hZI hz))).2.2.2.1 (hZI hz)
      refine ⟨?_, ?_, ?_⟩
      · simp
      · simp [h1.2]
      · simp [diagMap_apply, hCS i (hI i (hZI hz)) h1.1]
  have hG' : ContDiff ℝ ∞ fun z : ℂ => G z.re := hG.contDiff.comp reCLM.contDiff
  have hlift := hl.comp_frame (M := K₀) (by positivity) hZ hG'.contDiffOn (fun z _ =>
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun b => (hG.norm_le z.re b).2)
    (A₁ := fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) (A₁' := fun _ => .id ℝ _)
    (C₁ := fun z => S₁ (z.re, z.im)) fun z hz b => by
      have h1 := ((hG.contDiff.differentiable (by simp) z.re).hasDerivAt.hasFDerivAt.comp z
        reCLM.hasFDerivAt).fderiv
      refine ⟨?_, rfl, PiLp.ext fun i => ?_⟩
      · simp [hG.smul_I]
      · rw [hS₁' z (hZI hz), show fderiv ℝ (fun z : ℂ => G z.re) z = _ from h1]
        simp [diagMap_apply]
        ring
  have hK1 : 4 * K₀ ^ 2 * K ^ 6 = K₀ ^ 2 * (4 * K ^ 6) := by ring
  have hside (i : Fin g) (z : ℂ) (hz : z ∈ U i)
      (h : z.re ∈ Iic (x (τ i) false) ∪ Icc 0 1 ∪ Ici (x i true)) : M i z = 1 ∧ N i z = 1 := by
    obtain ⟨-, -, -, h1, h2⟩ := hfac i z hz
    have h3 (h3 : A i z 1 = I * 1 ∧ A' i z 1 = -1) : M i z = 1 ∧ N i z = 1 := by
      have h4 : M i z = 1 := mul_right_cancel₀ I_ne_zero (by simpa [h3.1] using (h2 1).1.1.symm)
      exact ⟨h4, by simpa [h4, h3.2] using (h2 1).1.2.1.symm⟩
    obtain (h4 | h4) | h4 := h
    · have h5 := (hF.left i z ⟨(hU' i hz).1, h4⟩).2 1
      exact h3 ⟨h5.1, h5.2.1⟩
    · exact h1 h4
    · have h5 := (hF.right i z ⟨h4, (hU' i hz).2⟩).2 1
      exact h3 ⟨h5.1, h5.2.1⟩
  have hwall (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ U i) (h : if s then 1 < z.re else z.re < 0)
      (b : ℂ) : let ρ : ℂ := if s then p i else 1
      let w := c i z * (b - ρ * conj b) + (if s then 1 else -1) * m i z * I * (ρ * conj b)
      ‖S i z b - w‖ ≤ K * ‖b‖ ∧ ((if s then x i true ≤ z.re else z.re ≤ x (τ i) false) →
        N i z = 1 ∧ S i z b = w) := by
    cases s
    · refine ⟨(congrArg norm ?_).trans_le ((hw i).left z hz h b), fun h1 => ?_⟩
      · simp
        ring
      · have h2 := hside i z hz (.inl (.inl h1))
        refine ⟨h2.2, ?_⟩
        rw [← hCS i hz h2.1, ((hF.left i z ⟨(hU' i hz).1, h1⟩).2 b).2.2]
        simp
        ring
    · refine ⟨(congrArg norm ?_).trans_le ((hw i).right z hz h b), fun h1 => ?_⟩
      · simp
        ring
      · have h2 := hside i z hz (.inr h1)
        refine ⟨h2.2, ?_⟩
        rw [← hCS i hz h2.1, ((hF.right i z ⟨h1, (hU' i hz).2⟩).2 b).2.2]
        simp
  refine ⟨π, fun y => (Λ y).comp (G (π y).re), fun y => (Λ' y).comp (G (π y).re), k', M, N, S, ?_,
    hπ', fun i z hz => ?_, fun i z hz => ⟨(hfac i z hz).1, hside i z hz,
      fun b => ((hfac i z hz).2.2.2.2 b).1, fun b => ((hfac i z hz).2.2.2.2 b).2 hz⟩⟩
  · exact {
      exists_isStripLift := ⟨_, hlift⟩
      integral_le := fun {f} hf => by
        have hf' := isPlaneTest_frame hZ (G := fun _ => .id ℝ _) contDiffOn_const hf
        have h1 := hl' _ (isPlaneTest_frame hZ hG'.contDiffOn hf)
        obtain ⟨w, h2, -, h3, -⟩ := hlift.exists_conormal f hf'
        have h4 := hlift.curveIntegral_le w h2.1.continuous f hf' (.inr h3)
        rw [hK1]
        refine ⟨?_, (hs.curveIntegral_congr fun t y h0 => by rw [h3 t y h0]).trans_le h4⟩
        rw [mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (sq_nonneg K₀))
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
          ((((hG'.continuous.clm_apply hf.contDiff.continuous).norm.pow
            2).integrable_of_hasCompactSupport (hf.hasCompactSupport.mono fun z hz hz' =>
              hz (by simp [hz']))).const_mul _) (.of_forall fun z => ?_)
        exact (pow_le_pow_left₀ (norm_nonneg _) (hG.norm_le z.re (f z)).1 2).trans_eq
          (mul_pow _ _ 2)
      exists_isCurveChart := fun i s => by
        obtain ⟨h1, h2, h3, -⟩ := hG.factor hℓ.1.le (stripIndex τ i s) s
        refine ⟨U (stripIndex τ i s), fun z hz => hF.mem_strip hr.1 hℓ.2 hz, ?_⟩
        rw [hK1]
        refine (hk (stripIndex τ i s)).comp_const (by positivity) h1 ⟨h2, h3⟩ fun z hz b =>
          ⟨?_, ?_, ?_⟩
        · simp
          ring
        · simp [stripSheets]
          ring
        · simp [stripSheets, h1]
      continuousOn := fun i s => by
        have h1 : sheetPart r ℓ q' i s ⊆ U (stripIndex τ i s) := fun z hz =>
          hF.mem_strip hr.1 hℓ.2 hz
        exact ⟨(hFc _).mono h1, (hN _).mono h1, (continuousOn_const.clm_comp
          (((hS _).continuousOn.mono h1).clm_comp continuousOn_const)).neg⟩
      mem_interior := fun i s z hz => h0 _ z (hU' _ (hF.mem_strip hr.1 hℓ.2 hz))
      eq_of_eq := fun i i' s s' z z' hz hz' h => by
        obtain ⟨h1, rfl⟩ := hinj (hF.mem_strip hr.1 hℓ.2 hz) (hF.mem_strip hr.1 hℓ.2 hz') h
        obtain rfl := eq_of_mem_sheetPart hℓ.2 hz hz'
        cases s <;> simpa [stripIndex] using h1
      page := fun i s z hz h => by
        obtain ⟨h1, h2⟩ := hπ _ (stripIndex τ i s) z (Ioo_subset_Icc_self h) rfl
        refine ⟨h1, fun b => ?_⟩
        change Λ (F (stripIndex τ i s) z) (G (π (F (stripIndex τ i s) z)).re b) = _ ∧
          Λ' (F (stripIndex τ i s) z) (G (π (F (stripIndex τ i s) z)).re b) = _
        rw [h1, (h2 _).1, (h2 _).2, (hG.eq_mul hz).2]
        exact ⟨rfl, rfl⟩
      notMem := fun i s z hz h h1 => by
        obtain ⟨j, hj⟩ := hπ' _ (Ioo_subset_Icc_self h1)
        have h2 := (hinj (hI j (Ioo_subset_Icc_self h1)) (hF.mem_strip hr.1 hℓ.2 hz) hj).2
        exact h (h2 ▸ h1)
      exists_point := fun i s t y _ _ h => by
        obtain ⟨j, hj⟩ := hπ' (t, y) (Ioo_subset_Icc_self h)
        cases s
        · exact ⟨τ j, by simpa [stripSheets, stripIndex] using hj⟩
        · exact ⟨j, hj⟩
      term_eq := fun i s z hz h => by
        have hz' : z ∈ U (stripIndex τ i s) := hF.mem_strip hr.1 hℓ.2 hz
        have h1 := (hfac _ z hz').2.2.2.1 h
        obtain ⟨h2, h3⟩ := hG.eq_mul hz
        obtain ⟨h4, -⟩ := hG.factor hℓ.1.le (stripIndex τ i s) s
        refine ⟨h1.2, fun b => mul_left_cancel₀ h4 ?_⟩
        rw [← h3, hS₁' z h, h2, h3, hCS _ hz' h1.1]
        simp [stripSheets, h4]
      norm_sub_le := fun i s z hz h => by
        have hz' : z ∈ U (stripIndex τ i s) := hF.mem_strip hr.1 hℓ.2 hz
        obtain ⟨h1, -, -, h2⟩ := hG.factor hℓ.1.le (stripIndex τ i s) s
        have h3 : if s then 1 < z.re else z.re < 0 := by
          cases s
          · exact not_le.1 fun h3 => h ⟨h3, by linarith [hz.2, hℓ.2]⟩
          · exact not_le.1 fun h3 => h ⟨by linarith [hz.1, hℓ.2], h3⟩
        have h4 : W i (z.re, z.im) = (if s then -m (stripIndex τ i s) z else
            m (stripIndex τ i s) z) ∧ V i (z.re, z.im) = c (stripIndex τ i s) z := by
          cases s
          · have h4 := hWl (τ.symm i) z
            rw [τ.apply_symm_apply] at h4
            exact h4 ⟨hz.1, h3⟩
          · exact hWr i z ⟨h3, hz.2⟩
        refine ⟨(hfac _ z hz').2.1, fun b => ?_⟩
        have h5 := term_sub_wallField (S := S (stripIndex τ i s) z) h1 h2 h4.1 h4.2 b
        obtain ⟨h6, h7⟩ := hwall _ s z hz' h3 (a (stripIndex τ i s) s * b i)
        refine ⟨(congrArg norm h5).trans_le ?_, fun h8 => ?_⟩
        · rw [norm_neg, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 h1)]
          refine h6.trans ?_
          rw [norm_mul, mul_left_comm]
          have h9 : K ≤ 4 * K₀ ^ 2 * K ^ 6 := by
            nlinarith [le_self_pow₀ hK (n := 6) (by norm_num), one_le_pow₀ hK₀ (n := 2)]
          gcongr
        · obtain ⟨h9, h10⟩ := h7 (by
            have h9 := hF.lt_place i
            cases s
            · simp only [stripIndex, Bool.false_eq_true, if_false, τ.apply_symm_apply]
              exact le_of_not_ge fun h => h8 ⟨h, by linarith [hz.2, hℓ.2]⟩
            · exact le_of_not_ge fun h => h8 ⟨by linarith [hz.1, hℓ.2], h⟩)
          refine ⟨h9, sub_eq_zero.1 (h5.trans ?_)⟩
          rw [h10, sub_self, mul_zero, neg_zero] }
  · obtain ⟨h1, h2⟩ := hπ _ i z hz rfl
    refine ⟨h1, fun b => ?_⟩
    change Λ (F i z) (G (π (F i z)).re b) = _ ∧ Λ' (F i z) (G (π (F i z)).re b) = _
    rw [h1]
    exact h2 _

end AreStrips

end SeibergWitten.VortexSurface
