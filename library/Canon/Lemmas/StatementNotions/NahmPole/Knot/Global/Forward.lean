/-
The forward estimate of the conjugated linearisation in a window.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Bounds
import Canon.Lemmas.Gauge.NahmPole.Forward.Estimate

/-!
# The forward estimate in a window

The bound that a window gives for test fields holds, by density, for the fields of the weighted
class supported in it, so the conjugated linearisation and the values `y u` bound an element of
`y^λ H¹₀` on every compact subset of the window.

## Main results

* `KapustinWitten.HasForwardBound.exists_bound_weighted`: the bound on the weighted class.
* `KapustinWitten.IsShiftedLinearisationOn.hasLocalEstimate_of_window`: the local estimate.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- The normal coordinate, linear in the coordinates. -/
private abbrev yMap : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- **The bound on the weighted class.**  Test fields are dense among the fields that vanish
outside a compact subset of `O` and have finite weighted norms of first order. -/
theorem HasForwardBound.exists_bound_weighted {O : Set Coord} {a : Fin 4 → Coord → X →L[ℝ] X}
    {β : Coord → X →L[ℝ] X} {ν B : ℝ} (h : HasForwardBound O a β ν) (hO : IsOpen O)
    (ha : ∀ μ, ContinuousOn (a μ) (O ∩ {z | 0 < z 3}))
    (hβ : ContinuousOn β (O ∩ {z | 0 < z 3}))
    (hB : ∀ z ∈ O ∩ {z | 0 < z 3}, (∀ μ, ‖a μ z‖ ≤ B) ∧ z 3 * ‖β z‖ ≤ B ∧ z 3 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K₀ : Set Coord) (v : Coord → X) (w : Fin 4 → Coord → X),
      IsCompact K₀ → K₀ ⊆ O → MemLp (weighted yMap (-ν) v) 2 volume →
      (∀ μ, MemLp (weighted yMap (1 - ν) (w μ)) 2 volume) →
      (∀ x ∉ K₀, v x = 0) → (∀ μ, ∀ x ∉ K₀, w μ x = 0) →
      (∀ μ, ∀ ψ : Coord → X, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ {z | 0 < z 3} →
        ∫ x, ⟪fderiv ℝ ψ x (Pi.single μ 1), v x⟫ = -∫ x, ⟪ψ x, w μ x⟫) →
      (∫ x, ‖weighted yMap (-ν) v x‖ ^ 2) + ∑ μ, ∫ x, ‖weighted yMap (1 - ν) (w μ) x‖ ^ 2 ≤
        C * ((∫ x, ‖weighted yMap (1 - ν) (fun z => (∑ μ, a μ z (w μ z)) + β z (v z)) x‖ ^ 2) +
          ∫ x, ‖weighted yMap (1 - ν) v x‖ ^ 2) := by
  obtain ⟨C, hC⟩ := h
  set R := O ∩ {z : Coord | 0 < z 3}
  have hR : IsOpen R := hO.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hT : ∀ k : Coord → X →L[ℝ] X, ContinuousOn k R → (∀ z ∈ R, ‖k z‖ ≤ |B|) →
      ∃ T : Lp X 2 (volume : Measure Coord) →L[ℝ] Lp X 2 (volume : Measure Coord),
        ∀ u, T u =ᵐ[volume] fun z => R.indicator k z (u z) := fun k hk hb =>
    exists_clm_Lp_of_bound ((aestronglyMeasurable_indicator_iff hR.measurableSet).2
      (hk.aestronglyMeasurable hR.measurableSet)) (C := |B|) (Eventually.of_forall fun z => by
        by_cases hz : z ∈ R
        · rw [indicator_of_mem hz]; exact hb z hz
        · simp [indicator_of_notMem hz])
  choose Ta hTa using fun μ => hT (a μ) (ha μ) fun z hz => ((hB z hz).1 μ).trans (le_abs_self _)
  obtain ⟨Tβ, hTβ⟩ := hT (fun z => z 3 • β z)
    ((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn.smul hβ) fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg hz.2.le]; exact (hB z hz).2.1.trans (le_abs_self _)
  obtain ⟨Ty, hTy⟩ := hT (fun z => z 3 • ContinuousLinearMap.id ℝ X)
    ((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn.smul continuousOn_const)
    fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg hz.2.le]
      exact (mul_le_of_le_one_right hz.2.le ContinuousLinearMap.norm_id_le).trans
        ((hB z hz).2.2.trans (le_abs_self _))
  -- the images of a field and of its derivatives under these operators
  have himg : ∀ (p : Coord → X) (q : Fin 4 → Coord → X) (P : Lp X 2 (volume : Measure Coord))
      (Q : Fin 4 → Lp X 2 (volume : Measure Coord)), (∀ x ∉ O, p x = 0) →
      (∀ μ, ∀ x ∉ O, q μ x = 0) → P =ᵐ[volume] weighted yMap (-ν) p →
      (∀ μ, Q μ =ᵐ[volume] weighted yMap (1 - ν) (q μ)) →
      ‖(∑ μ, Ta μ (Q μ)) + Tβ P‖ ^ 2 =
          ∫ x, ‖weighted yMap (1 - ν) (fun z => (∑ μ, a μ z (q μ z)) + β z (p z)) x‖ ^ 2 ∧
        ‖Ty P‖ ^ 2 = ∫ x, ‖weighted yMap (1 - ν) p x‖ ^ 2 := by
    intro p q P Q hp hq hP hQ
    have hy : ∀ x : Coord, 0 < x 3 → x 3 ^ (1 - ν) = x 3 * x 3 ^ (-ν) := fun x hx => by
      rw [show 1 - ν = 1 + -ν by ring, Real.rpow_add hx, Real.rpow_one]
    constructor <;> rw [norm_sq_eq_integral] <;> refine integral_congr_ae ?_
    · filter_upwards [Lp.coeFn_add (∑ μ, Ta μ (Q μ)) (Tβ P),
        Lp.coeFn_finsetSum Finset.univ fun μ => Ta μ (Q μ), eventually_all.2 fun μ => hTa μ (Q μ),
        hTβ P, eventually_all.2 hQ, hP] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.add_apply, h2, h4, Finset.sum_apply]
      simp only [h3, h5, h6]
      by_cases hx : x ∈ R
      · simp [weighted, indicator_of_mem hx, show 0 < x 3 from hx.2, Finset.smul_sum, smul_smul,
          hy x hx.2, mul_comm (x 3) (x 3 ^ (-ν))]
      · by_cases hx3 : 0 < x 3
        · have hxO : x ∉ O := fun h' => hx ⟨h', hx3⟩
          simp [indicator_of_notMem hx, weighted_eq_zero yMap (1 - ν)
            (u := fun z => (∑ μ, a μ z (q μ z)) + β z (p z))
            (show (∑ μ, a μ x (q μ x)) + β x (p x) = 0 by simp [hp x hxO, hq _ x hxO])]
        · simp [indicator_of_notMem hx, weighted_of_not_pos (t := yMap) _ _ hx3]
    · filter_upwards [hTy P, hP] with x h1 h2
      rw [h1, h2]
      by_cases hx : x ∈ R
      · simp [weighted, indicator_of_mem hx, show 0 < x 3 from hx.2, smul_smul, hy x hx.2,
          mul_comm (x 3) (x 3 ^ (-ν))]
      · by_cases hx3 : 0 < x 3
        · simp [indicator_of_notMem hx,
            weighted_eq_zero yMap _ (hp x fun h' => hx ⟨h', hx3⟩)]
        · simp [indicator_of_notMem hx, weighted_of_not_pos (t := yMap) _ _ hx3]
  refine ⟨max C 0, le_max_right _ _, fun K₀ v w hK₀ hK₀O hv hw hv0 hw0 hd => ?_⟩
  obtain ⟨φ, hφ, hφc, hφO, hφv, hφw⟩ := exists_seq_tendsto_weighted yMap
    (fun μ : Fin 4 => Pi.single μ 1) (1 - ν) hK₀ hO hK₀O (u := v) (g := w)
    (by rwa [show 1 - ν - 1 = -ν by ring]) hw hv0 hw0 hd
  rw [show 1 - ν - 1 = -ν by ring] at hφv
  have hz : ∀ n, ∀ x ∉ tsupport (φ n), φ n x = 0 ∧ ∀ u, fderiv ℝ (φ n) x u = 0 := fun n x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fun u => by simp [fderiv_of_notMem_tsupport ℝ hx]⟩
  have hmem : ∀ (n : ℕ) (r : ℝ) (k : Coord → X), Continuous k →
      (∀ x ∉ tsupport (φ n), k x = 0) → MemLp (weighted yMap r k) 2 volume := fun n r k hk hk0 => by
    obtain ⟨M', -, hM'⟩ := exists_weighted_bound (μ := (volume : Measure Coord)) (F := X)
      (t := yMap) (hφc n).isCompact (fun x hx => (hφO n hx).2) r
    exact (hM' k (hk.memLp_of_hasCompactSupport
      (HasCompactSupport.intro (hφc n).isCompact hk0)) hk0).1
  have mp := fun n => hmem n (-ν) _ (hφ n).continuous fun x hx => (hz n x hx).1
  have mq := fun n μ => hmem n (1 - ν) (fun y => fderiv ℝ (φ n) y (Pi.single μ 1))
    (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const) fun x hx => (hz n x hx).2 _
  set P := fun n => (mp n).toLp _
  set Q := fun n μ => (mq n μ).toLp _
  have hlim : ∀ (k : ℕ → Coord → X) (k' : Coord → X) (r : ℝ)
      (hk : ∀ n, MemLp (weighted yMap r (k n)) 2 volume) 
      (hk' : MemLp (weighted yMap r k') 2 volume),
      Tendsto (fun n => ∫ x, ‖weighted yMap r (fun y => k n y - k' y) x‖ ^ 2) atTop (𝓝 0) →
      Tendsto (fun n => (hk n).toLp _) atTop (𝓝 (hk'.toLp _)) := by
    intro k k' r hk hk' ht
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have e : ∀ n, ‖(hk n).toLp _ - hk'.toLp _‖ =
        Real.sqrt (∫ x, ‖weighted yMap r (fun y => k n y - k' y) x‖ ^ 2) := fun n => by
      rw [← Real.sqrt_sq (norm_nonneg ((hk n).toLp _ - hk'.toLp _)), norm_sq_eq_integral]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hk n).toLp _) (hk'.toLp _), (hk n).coeFn_toLp,
        hk'.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, weighted_sub]
    simpa [e] using ht.sqrt
  have lP := hlim φ v _ mp hv hφv
  have lQ := fun μ => hlim (fun n y => fderiv ℝ (φ n) y (Pi.single μ 1)) (w μ) _
    (fun n => mq n μ) (hw μ) (hφw μ)
  have hle : ∀ n, ‖P n‖ ^ 2 + ∑ μ, ‖Q n μ‖ ^ 2 ≤
      max C 0 * (‖(∑ μ, Ta μ (Q n μ)) + Tβ (P n)‖ ^ 2 + ‖Ty (P n)‖ ^ 2) := fun n => by
    obtain ⟨e1, e2⟩ := himg (φ n) (fun μ y => fderiv ℝ (φ n) y (Pi.single μ 1)) (P n) (Q n)
      (fun x hx => (hz n x fun h' => hx (hφO n h').1).1)
      (fun μ x hx => (hz n x fun h' => hx (hφO n h').1).2 _) (mp n).coeFn_toLp
      fun μ => (mq n μ).coeFn_toLp
    rw [e1, e2]
    have hw' : ∀ (r : ℝ) (k : Coord → X), (∀ x ∉ tsupport (φ n), k x = 0) → ∀ x,
        ‖weighted yMap r k x‖ ^ 2 = (x 3 ^ r * ‖k x‖) ^ 2 := fun r k hk x => by
      by_cases hx : x ∈ tsupport (φ n)
      · rw [norm_weighted (t := yMap) _ _ (hφO n hx).2]
        rfl
      · simp [weighted_eq_zero yMap r (hk x hx), hk x hx]
    have hn : ∀ (m : MemLp (weighted yMap (-ν) (φ n)) 2 volume), ‖m.toLp _‖ ^ 2 =
        ∫ x, (x 3 ^ (-ν) * ‖φ n x‖) ^ 2 := fun m => by
      rw [norm_sq_eq_integral]
      refine integral_congr_ae (m.coeFn_toLp.mono fun x hx => ?_)
      simp only [hx, hw' _ (φ n) fun x hx => (hz n x hx).1]
    have hn' : ∀ μ, ‖Q n μ‖ ^ 2 =
        ∫ x, (x 3 ^ (1 - ν) * ‖fderiv ℝ (φ n) x (Pi.single μ 1)‖) ^ 2 := fun μ => by
      rw [norm_sq_eq_integral]
      refine integral_congr_ae ((mq n μ).coeFn_toLp.mono fun x hx => ?_)
      simp only [show (Q n μ : Coord → X) x = _ from hx,
        hw' _ (fun y => fderiv ℝ (φ n) y (Pi.single μ 1)) fun x hx => (hz n x hx).2 _]
    rw [hn (mp n), Finset.sum_congr rfl fun μ _ => hn' μ,
      integral_congr_ae (ae_of_all _ (hw' (1 - ν)
        (fun z => (∑ μ, a μ z (fderiv ℝ (φ n) z (Pi.single μ 1))) + β z (φ n z))
        fun x hx => by simp [(hz n x hx).1, (hz n x hx).2])),
      integral_congr_ae (ae_of_all _ (hw' (1 - ν) (φ n) fun x hx => (hz n x hx).1))]
    exact (hC (φ n) (hφ n) (hφc n) (hφO n)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have key := le_of_tendsto_of_tendsto'
    ((lP.norm.pow 2).add (tendsto_finsetSum _ fun μ _ => (lQ μ).norm.pow 2))
    (((((tendsto_finsetSum _ fun μ _ => ((Ta μ).continuous.tendsto _).comp (lQ μ)).add
      ((Tβ.continuous.tendsto _).comp lP)).norm.pow 2).add
        (((Ty.continuous.tendsto _).comp lP).norm.pow 2)).const_mul _) hle
  obtain ⟨e1, e2⟩ := himg v w (hv.toLp _) (fun μ => (hw μ).toLp _)
    (fun x hx => hv0 x fun h' => hx (hK₀O h')) (fun μ x hx => hw0 μ x fun h' => hx (hK₀O h'))
    hv.coeFn_toLp fun μ => (hw μ).coeFn_toLp
  have hn : ∀ (u : Coord → X) (m : MemLp u 2 volume), ‖m.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 :=
    fun u m => by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (m.coeFn_toLp.fun_comp (‖·‖ ^ 2))
  rw [e1, e2, hn _ hv, Finset.sum_congr rfl fun μ _ => hn _ (hw μ)] at key
  exact key

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {f : W → ℝ} {c : Fin 𝒰.size}
  {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}

omit [FiniteDimensional ℝ 𝔸] [FiniteDimensional ℝ X] in
/-- **The conjugated system on a cut-off reading.** -/
theorem IsShiftedLinearisationOn.norm_system_le
    {N : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] X}
    {M : Coord → X →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} {a : Fin 4 → Coord → X →L[ℝ] X}
    {b : Coord → X →L[ℝ] X} {I : Coord → Target 𝔸 →L[ℝ] X}
    (hT : IsShiftedLinearisationOn g F f T) (h : IsBlockSystem g F c N M a b I)
    (u : EdgeSobolev 𝒰 lam) (χ : Coord → ℝ) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c),
      z 3 ^ (1 - lam) * ‖∑ μ, a μ z (u.cutDeriv N c χ μ z) +
          (b z + ∑ μ, chartGrad (𝒰.chart c) f z μ • a μ z) (u.cutReading N c χ z)‖ ≤
        |χ z| * ‖I z‖ * ‖(T u).rep c z‖ + (∑ μ, |fderiv ℝ χ z (Pi.single μ 1)| * ‖a μ z‖) *
          ‖N z‖ * (z 3 * ‖((u.rep c z).1.1, (u.rep c z).2.1)‖) := by
  filter_upwards [hT u c, u.pairs_mem_fieldValues c,
    ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hTz ⟨hp, hq⟩ hz
  have hz3 : 0 < z 3 := hz.2
  set θ := chartGrad (𝒰.chart c) f z
  set p := u.pairs c z
  set r := z 3 ^ (1 - lam)
  have hs := h.system z hz p hp (fun μ => u.pairDerivs c μ z + θ μ • p) fun μ =>
    (fieldValues G).add_mem (hq μ) ((fieldValues G).smul_mem _ hp)
  have e1 : r • ((∑ μ, a μ z (u.cutDeriv N c χ μ z)) +
      (b z + ∑ μ, θ μ • a μ z) (u.cutReading N c χ z)) = χ z • I z ((T u).rep c z) +
        ∑ μ, (fderiv ℝ χ z (Pi.single μ 1) * r) • a μ z (N z p) := by
    rw [hTz, map_smul, smul_comm (χ z)]
    rw [show (shiftJet θ (unweight lam (z 3) (u.rep c z).1),
        shiftJet θ (unweight lam (z 3) (u.rep c z).2)) =
      ((p.1, fun μ => (u.pairDerivs c μ z + θ μ • p).1),
        (p.2, fun μ => (u.pairDerivs c μ z + θ μ • p).2)) from rfl, ← hs]
    simp only [EdgeSobolev.cutDeriv, EdgeSobolev.cutReading, indicator_of_mem hz, map_add, map_smul,
      _root_.add_apply, _root_.sum_apply, _root_.smul_apply, Finset.sum_add_distrib,
      smul_add, Finset.smul_sum, smul_smul, mul_comm (fderiv ℝ χ z _) r]
    module
  have hP : ‖p‖ = z 3 ^ lam * ‖((u.rep c z).1.1, (u.rep c z).2.1)‖ := by
    rw [show p = z 3 ^ lam • ((u.rep c z).1.1, (u.rep c z).2.1) from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz3 _)]
  have hy : r * z 3 ^ lam = z 3 := by
    rw [← Real.rpow_add hz3, sub_add_cancel, Real.rpow_one]
  have hr : 0 < r := Real.rpow_pos_of_pos hz3 _
  calc r * ‖(∑ μ, a μ z (u.cutDeriv N c χ μ z)) +
        (b z + ∑ μ, θ μ • a μ z) (u.cutReading N c χ z)‖
      = ‖χ z • I z ((T u).rep c z) +
          ∑ μ, (fderiv ℝ χ z (Pi.single μ 1) * r) • a μ z (N z p)‖ := by
        rw [← e1, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ |χ z| * ‖I z‖ * ‖(T u).rep c z‖ +
          ∑ μ, |fderiv ℝ χ z (Pi.single μ 1)| * ‖a μ z‖ * ‖N z‖ * (r * ‖p‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun μ _ => ?_)))
        · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((I z).le_opNorm _) (abs_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
          calc _ ≤ |fderiv ℝ χ z (Pi.single μ 1)| * r * (‖a μ z‖ * (‖N z‖ * ‖p‖)) := by
                gcongr
                exact ((a μ z).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left ((N z).le_opNorm _) (norm_nonneg _))
            _ = _ := by ring
    _ = _ := by rw [hP, ← mul_assoc r, hy, Finset.sum_mul, Finset.sum_mul]

/-- **The forward estimate from a bound on test fields.** -/
theorem IsShiftedLinearisationOn.hasLocalEstimate_of_forwardBound
    {N : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] X}
    {M : Coord → X →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} {a : Fin 4 → Coord → X →L[ℝ] X}
    {b : Coord → X →L[ℝ] X} {I : Coord → Target 𝔸 →L[ℝ] X}
    (hT : IsShiftedLinearisationOn g F f T) (h : IsBlockSystem g F c N M a b I) {O : Set Coord}
    (hO : IsOpen O) (hreg : 𝒰.region c = O ∩ {z | 0 < z 3})
    (hfwd : HasForwardBound O a (fun z => b z + ∑ ν, chartGrad (𝒰.chart c) f z ν • a ν z) lam)
    (hβc : ContinuousOn (fun z => b z + ∑ ν, chartGrad (𝒰.chart c) f z ν • a ν z)
      (O ∩ {z | 0 < z 3}))
    {B : ℝ} (hBR : ∀ z ∈ O ∩ {z | 0 < z 3}, ‖N z‖ ≤ B ∧ ‖M z‖ ≤ B ∧ ‖I z‖ ≤ B ∧
      ∀ μ : Fin 4, ‖a μ z‖ ≤ B ∧ ‖fderiv ℝ N z (Pi.single μ 1)‖ ≤ B)
    (hBy : ∀ z ∈ O ∩ {z | 0 < z 3},
      z 3 * ‖b z + ∑ ν, chartGrad (𝒰.chart c) f z ν • a ν z‖ ≤ B ∧ z 3 ≤ B)
    {A : Set Coord} (hA : IsCompact A) (hAO : A ⊆ O) :
    EdgeSobolev.HasLocalEstimate T c A := by
  obtain ⟨C₂, hC₂, hest⟩ := hfwd.exists_bound_weighted (B := B) hO
    (fun μ => hreg ▸ (h.contDiffOn_symbol μ).continuousOn) hβc
    fun z hz => ⟨fun μ => ((hBR z hz).2.2.2 μ).1, hBy z hz⟩
  obtain ⟨χ, hχ, hχc, hχO, -, Wχ, hWχ, hAW, hχ1⟩ := DiracSystem.exists_cutoff hA hO hAO
  obtain ⟨θ, hθ, hθc, hθO, -, Wθ, -, hLW, hθ1⟩ := DiracSystem.exists_cutoff hχc.isCompact hO hχO
  have hχU : tsupport χ ∩ {z | 0 < z 3} ⊆ 𝒰.region c := fun z hz => hreg ▸ ⟨hχO hz.1, hz.2⟩
  obtain ⟨C₀, hC₀, hrep⟩ := IsBlockSystem.exists_integral_rep_le (lam := lam) h hA
    (fun z hz => eventually_of_mem (hWχ.mem_nhds (hAW hz)) hχ1)
    fun z hz => ⟨(hBR z (hreg ▸ hz.2)).2.1, fun μ => ((hBR z (hreg ▸ hz.2)).2.2.2 μ).2⟩
  obtain ⟨M₀, hM₀⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  choose M₁ hM₁ using fun μ : Fin 4 =>
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const :
      Continuous fun z => fderiv ℝ χ z (Pi.single μ 1)).bounded_above_of_compact_support
    (hχc.fderiv_apply ℝ (Pi.single μ 1))
  set C₁ := |M₀| * |B| + (∑ μ, |M₁ μ| * |B|) * |B| with hC₁
  refine ⟨C₀ * (C₂ * (2 * C₁ ^ 2 + 1 * (|M₀| * |B|) ^ 2)), by positivity, θ, hθ, hθc,
    fun z hz => hreg ▸ ⟨hθO hz.1, hz.2⟩, fun w => ?_⟩
  obtain ⟨hv, hw⟩ := w.memLp_weighted_cutReading c h.contDiffOn hχ hχc
    fun z hz => ⟨(hBR z (hreg ▸ hz.2)).1, fun μ => ((hBR z (hreg ▸ hz.2)).2.2.2 μ).2⟩
  set v := w.cutReading N c χ with hvdef
  set d := w.cutDeriv N c χ with hddef
  have hgrad : IsWeakGradientOn {z : Coord | 0 < z 3} v d :=
    w.isWeakGradientOn_cutReading c h.contDiffOn hχ hχU
  have hwl := fun μ => locallyIntegrableOn_of_memLp_weighted (hw μ)
  have hvl := locallyIntegrableOn_of_memLp_weighted hv
  have h0 : ∀ z ∉ tsupport χ, v z = 0 ∧ ∀ μ, d μ z = 0 := fun z hz =>
    ⟨by simp [hvdef, EdgeSobolev.cutReading, image_eq_zero_of_notMem_tsupport hz], fun μ => by
      simp [hddef, EdgeSobolev.cutDeriv, image_eq_zero_of_notMem_tsupport hz,
        fderiv_of_notMem_tsupport ℝ hz]⟩
  have hkey := hest (tsupport χ) v d hχc.isCompact hχO hv hw (fun z hz => (h0 z hz).1)
    (fun μ z hz => (h0 z hz).2 μ)
    fun μ ψ hψ hψc hψs => hgrad.integral_inner hvl hwl hψ hψc hψs μ
  refine (hrep w hv hw).trans ?_
  rw [mul_assoc C₀]
  refine mul_le_mul_of_nonneg_left (hkey.trans ?_) hC₀
  rw [mul_assoc C₂]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  set q := fun z => ‖(T w).rep c z‖
  set k := fun z => θ z * z 3 * ‖((w.rep c z).1.1, (w.rep c z).2.1)‖
  have hm := (𝒰.isOpen_region c).measurableSet
  obtain ⟨S, hS⟩ := (hθ.continuous.mul
    (continuous_apply (A := fun _ : Fin 4 => ℝ) 3)).bounded_above_of_compact_support hθc.mul_right
  have iT : IntegrableOn (fun z => q z ^ 2) (𝒰.region c) :=
    (Lp.memLp ((T w).1 c)).norm.integrable_sq
  have iK : IntegrableOn (fun z => k z ^ 2) (𝒰.region c) := by
    refine (MemLp.of_le_mul (c := |S|) ((w.memLp_rep c).norm) ?_ ?_).integrable_sq
    · exact
        ((hθ.continuous.mul (continuous_apply (A := fun _ : Fin 4 => ℝ) 3)).aestronglyMeasurable)
        |>.mul
        ((((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
          |>.comp_aestronglyMeasurable (w.memLp_rep c).aestronglyMeasurable).norm)
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_norm, norm_norm]
      exact mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (hS z)).trans (le_abs_self _))
        (norm_prod_le_iff.2 ⟨(norm_fst_le (w.rep c z).1).trans (norm_fst_le (w.rep c z)),
          (norm_fst_le (w.rep c z).2).trans (norm_snd_le (w.rep c z))⟩) (norm_nonneg _)
        (abs_nonneg _)
  set Q := ∫ z in 𝒰.region c, q z ^ 2
  set K := ∫ z in 𝒰.region c, k z ^ 2
  have hQ : 0 ≤ Q := integral_nonneg fun z => sq_nonneg _
  have hk' : ∀ z ∈ tsupport χ, z 3 * ‖((w.rep c z).1.1, (w.rep c z).2.1)‖ = k z := fun z hs => by
    simp [k, hθ1 z (hLW hs)]
  -- a weighted function on the region bounded by `q` and `k`
  have hcomp : ∀ (h : Coord → X) (D : ℝ) (j : Coord → ℝ),
      IntegrableOn j (𝒰.region c) → (∀ z, z ∉ 𝒰.region c → h z = 0) → (∀ z, 0 ≤ j z) →
      (∀ᵐ z ∂volume.restrict (𝒰.region c), (z 3 ^ (1 - lam) * ‖h z‖) ^ 2 ≤ D * j z) →
      ∫ z, ‖weighted yMap (1 - lam) h z‖ ^ 2 ≤ D * ∫ z in 𝒰.region c, j z := by
    intro h D j hj h0' hj0 hle
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝒰.region c)
      fun z hz => by simp [weighted_eq_zero yMap (1 - lam) (h0' z hz)]]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) (hj.const_mul D) ?_
    filter_upwards [hle, ae_restrict_mem hm] with z hz hzc
    rw [norm_weighted (t := yMap) _ _ hzc.2]
    exact hz
  have hout : ∀ z, z ∉ 𝒰.region c → v z = 0 ∧ ∀ μ, d μ z = 0 := fun z hz =>
    ⟨indicator_of_notMem hz _, fun μ => indicator_of_notMem hz _⟩
  have h1 : ∫ z, ‖weighted yMap (1 - lam) (fun z => (∑ μ, a μ z (d μ z)) +
      (b z + ∑ ν, chartGrad (𝒰.chart c) f z ν • a ν z) (v z)) z‖ ^ 2 ≤
      2 * C₁ ^ 2 * (Q + K) := by
    rw [← integral_add iT iK]
    refine hcomp _ _ _ (iT.add iK) (fun z hz => by simp [(hout z hz).1, (hout z hz).2])
      (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    filter_upwards [hT.norm_system_le h w χ, ae_restrict_mem hm] with z hle hz
    by_cases hs : z ∈ tsupport χ
    · obtain ⟨hBN, -, hBI, hBa⟩ := hBR z (hreg ▸ hz)
      rw [hk' z hs] at hle
      have hk0 : 0 ≤ k z := hk' z hs ▸ mul_nonneg hz.2.le (norm_nonneg _)
      have hq0 : 0 ≤ q z := norm_nonneg _
      have e1 : |χ z| * ‖I z‖ ≤ |M₀| * |B| := mul_le_mul
        (((Real.norm_eq_abs _).symm.le.trans (hM₀ z)).trans (le_abs_self _))
        (hBI.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
      have e2 : (∑ μ, |fderiv ℝ χ z (Pi.single μ 1)| * ‖a μ z‖) * ‖N z‖ ≤
          (∑ μ, |M₁ μ| * |B|) * |B| :=
        mul_le_mul (Finset.sum_le_sum fun μ _ => mul_le_mul
          (((Real.norm_eq_abs _).symm.le.trans (hM₁ μ z)).trans (le_abs_self _))
          ((hBa μ).1.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
          (hBN.trans (le_abs_self _)) (norm_nonneg _) (by positivity)
      have hA0 : 0 ≤ |M₀| * |B| := by positivity
      have hB0 : 0 ≤ (∑ μ, |M₁ μ| * |B|) * |B| := by positivity
      have e3 : z 3 ^ (1 - lam) *
          ‖(∑ μ, a μ z (d μ z)) + (b z + ∑ ν, chartGrad (𝒰.chart c) f z ν • a ν z) (v z)‖ ≤
            C₁ * (q z + k z) := by
        refine hle.trans ?_
        rw [hC₁]
        nlinarith [mul_le_mul_of_nonneg_right e1 hq0, mul_le_mul_of_nonneg_right e2 hk0,
          mul_nonneg hA0 hk0, mul_nonneg hB0 hq0]
      refine (pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg hz.2.le _) (norm_nonneg _)) e3 2).trans ?_
      nlinarith [mul_nonneg (sq_nonneg C₁) (sq_nonneg (q z - k z))]
    · rw [show (∑ μ, a μ z (d μ z)) + (b z + ∑ ν, chartGrad (𝒰.chart c) f z ν • a ν z) (v z) = 0 by
        simp [(h0 z hs).1, (h0 z hs).2]]
      simp only [norm_zero, mul_zero, zero_pow two_ne_zero]
      positivity
  have h2 : ∫ z, ‖weighted yMap (1 - lam) v z‖ ^ 2 ≤ (|M₀| * |B|) ^ 2 * K := by
    refine hcomp _ _ _ iK (fun z hz => (hout z hz).1) (fun z => sq_nonneg _) ?_
    filter_upwards [ae_restrict_mem hm] with z hz
    rw [← mul_pow]
    by_cases hs : z ∈ tsupport χ
    · have hz3 : 0 < z 3 := hz.2
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [hvdef, EdgeSobolev.cutReading, indicator_of_mem hz, norm_smul,
        show w.pairs c z = z 3 ^ lam • ((w.rep c z).1.1, (w.rep c z).2.1) from rfl, map_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz3 _),
        ← hk' z hs]
      calc z 3 ^ (1 - lam) * (|χ z| * (z 3 ^ lam * ‖N z ((w.rep c z).1.1, (w.rep c z).2.1)‖))
          = z 3 * (|χ z| * ‖N z ((w.rep c z).1.1, (w.rep c z).2.1)‖) := by
            rw [show z 3 ^ (1 - lam) = z 3 * (z 3 ^ lam)⁻¹ by
              rw [Real.rpow_sub hz3, Real.rpow_one, div_eq_mul_inv]]
            field_simp
        _ ≤ z 3 * (|M₀| * (|B| * ‖((w.rep c z).1.1, (w.rep c z).2.1)‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul
              (((Real.norm_eq_abs _).symm.le.trans (hM₀ z)).trans (le_abs_self _)) ?_
              (norm_nonneg _) (abs_nonneg _)) hz3.le
            exact ((N z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              ((hBR z (hreg ▸ hz)).1.trans (le_abs_self _)) (norm_nonneg _))
        _ = _ := by ring
    · rw [(h0 z hs).1, norm_zero, mul_zero, zero_pow two_ne_zero]
      positivity
  refine (add_le_add h1 h2).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}

/-- **The forward estimate in a window.** -/
theorem IsShiftedLinearisationOn.hasLocalEstimate_of_window (hf : IsInteriorSmooth f)
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ x, proj (inc x) = x)
    (hlie : ∀ x ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        x * y - y * x ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hT : IsShiftedLinearisationOn g F f T) {O : Set Coord}
    (hwin : IsWindow g o F f inc proj lam (𝒰.chart c) (𝒰.triv c) O)
    (hreg : 𝒰.region c = O ∩ {z | 0 < z 3}) {A : Set Coord} (hA : IsCompact A) (hAO : A ⊆ O) :
    EdgeSobolev.HasLocalEstimate T c A := by
  obtain ⟨⟨hφ, hi, hO⟩, L, hL, hOL, hLd, e, u', v', he, ⟨Bz, hBz⟩, hfwd, -⟩ := hwin
  set R := O ∩ {z : Coord | 0 < z 3}
  have hRd : R ⊆ domain (𝒰.chart c) ∩ {z | 0 < z 3} := fun z hz =>
    ⟨hLd ⟨hOL hz.1, le_of_lt (a := (0 : ℝ)) hz.2⟩, hz.2⟩
  obtain ⟨B₁, hB₁⟩ := he.exists_bound inc proj hL hLd
  obtain ⟨B₂, hB₂⟩ := hL.exists_bound_of_continuousOn
    (continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn
  set B := max B₁ (max B₂ Bz)
  refine hT.hasLocalEstimate_of_forwardBound (he.isBlockSystem (c := c) F hinc hproj hlie) hO hreg
    hfwd ?_ (B := B) (fun z hz => ?_) (fun z hz => ⟨?_, ?_⟩) hA hAO
  · exact (((he.contDiffOn_frameZero (inc := inc) (proj := proj) F hφ hi).continuousOn).mono
      hRd).add
      (continuousOn_finsetSum _ fun μ _ =>
        ((hf.contDiffOn_chartGrad hφ.1 μ).continuousOn.mono hRd).smul
          ((he.contDiffOn_frameSymbol (V := V) μ).continuousOn.mono
            (hRd.trans inter_subset_left)))
  · have hle : B₁ ≤ B := le_max_left _ _
    obtain ⟨h1, h2, h3, h4⟩ := hB₁ z ⟨hOL hz.1, hz.2⟩
    exact ⟨h1.trans hle, h2.trans hle, h3.trans hle, fun μ =>
      ⟨(h4 μ).1.trans hle, (h4 μ).2.trans hle⟩⟩
  · exact (hBz z hz.1 hz.2).trans (le_max_of_le_right (le_max_right _ _))
  · exact ((le_abs_self _).trans (hB₂ z (hOL hz.1))).trans (le_max_of_le_right (le_max_left _ _))

end KapustinWitten

end
