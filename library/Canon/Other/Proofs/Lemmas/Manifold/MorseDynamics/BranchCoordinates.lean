import Canon.Other.Proofs.Lemmas.Analysis.AlexanderFamily
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BasinChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Axis
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinates along a branch from a source to a saddle of index one

The linear saddle commutes with the changes of coordinates `(a, w) ↦ (a α (a w), β (a w) w)`, and
the radial flow with the linear maps. Using both, the change from coordinates at the saddle to
coordinates on the basin of the source is the inversion `(a, w) ↦ (1 / a, w)` of the axial
coordinate.

## Main definitions

* `MorseDynamics.axisInv`: the inversion of the axial coordinate.

## Main results

* `exists_branchCoordinates`: the coordinates.
-/

noncomputable section

open Set Function Filter Real Metric MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- Space of dimension `n + 1`. -/
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

namespace MorseDynamics

/-- The axial coordinate inverted, the others kept. -/
def axisInv (y : Space n) : Space n := EuclideanSpace.single 0 (y 0)⁻¹ + perp y

/-- The part off the first axis, coordinatewise. -/
theorem perp_apply_succ (y : Space n) (i : Fin n) : perp y i.succ = y i.succ := by
  simp [perp, Fin.succ_ne_zero]

/-- The linear flow of index one, split along the axis. -/
theorem linFlow_one_split (t : ℝ) (y : Space n) :
    linFlow 1 t y = EuclideanSpace.single 0 (exp (-t) * y 0) + exp t • perp y := by
  ext l
  refine Fin.cases ?_ (fun i => ?_) l
  · simp [linFlow_apply, morseSign, perp_apply_zero]
  · simp [linFlow_apply, morseSign, perp_apply_succ, Fin.succ_ne_zero]

/-- The axial coordinate of the linear flow of index one. -/
theorem linFlow_one_zero (t : ℝ) (y : Space n) : linFlow 1 t y 0 = exp (-t) * y 0 := by
  simp [linFlow_apply, morseSign]

/-- The part off the axis of the linear flow of index one. -/
theorem perp_linFlow_one (t : ℝ) (y : Space n) : perp (linFlow 1 t y) = exp t • perp y := by
  rw [linFlow_one_split, perp_single_add]

/-- Each coordinate is at most the axial one or the part off the axis. -/
theorem mem_coordBox_of_axis {r : ℝ} {y : Space n} (h0 : |y 0| ≤ r) (h : ‖perp y‖ ≤ r) :
    y ∈ coordBox r := fun l => by
  refine Fin.cases h0 (fun i => ?_) l
  rw [← perp_apply_succ]
  exact (PiLp.norm_apply_le (perp y) _).trans h

/-- The linear field of index one, coordinatewise. -/
theorem saddleField_apply (y : Space n) (l : Fin (n + 1)) :
    saddleField y l = morseSign 1 l * y l := by
  refine Fin.cases ?_ (fun i => ?_) l
  · simp [saddleField, morseSign]; ring
  · simp [saddleField, morseSign, Fin.succ_ne_zero]

end MorseDynamics

open MorseDynamics

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]
  [T2Space M] {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M} {p q : M}

/-- A map into space which is smooth on a neighbourhood of the origin, changed away from a smaller
one to be smooth everywhere and as close to a given value as there. -/
private theorem exists_smooth_near {G : Space n → Space n} {O : Set (Space n)} (hO : IsOpen O)
    (h0 : (0 : Space n) ∈ O) (hG : ContDiffOn ℝ ∞ G O) (v : Space n) :
    ∃ G' : Space n → Space n, ContDiff ℝ ∞ G' ∧ G' =ᶠ[𝓝 0] G ∧
      ∀ ε, 0 < ε → (∀ u ∈ O, |G u 0 - v 0| < ε) → ∀ u, |G' u 0 - v 0| < ε := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hO 0 h0
  let χ : ContDiffBump (0 : Space n) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨fun u => v + χ u • (G u - v), contDiff_iff_contDiffAt.2 fun u => ?_, ?_,
    fun ε hε hb u => ?_⟩
  · by_cases hu : u ∈ O
    · exact contDiffAt_const.add
        (χ.contDiffAt.smul ((hG.contDiffAt (hO.mem_nhds hu)).sub contDiffAt_const))
    · have : u ∉ tsupport χ := fun h => hu (hsub (by
        rw [χ.tsupport_eq] at h
        exact closedBall_subset_ball (show δ / 2 < δ by linarith) h))
      refine contDiffAt_const (c := v) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with w hw
      simp [hw]
  · filter_upwards [χ.eventuallyEq_one] with u hu
    simp only [hu, Pi.one_apply, one_smul, add_sub_cancel]
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, add_sub_cancel_left]
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    by_cases hu : u ∈ O
    · exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt (hb u hu)
    · rw [χ.zero_of_le_dist (not_lt.1 fun h => hu (hsub (mem_ball.2
        (h.trans (show δ / 2 < δ by linarith))))), zero_mul]
      exact hε

/-- Coordinates on the basin of a source `p` and at a saddle `q` of index one on a branch from `p`
in which the change of coordinates is the inversion of the axial coordinate. -/
theorem exists_branchCoordinates (hF : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 (n + 1)) M))
    {E : Space n → M} (hE : IsBasinMap φ p E) (hq : IsLinearZero X q 1) (hpq : p ≠ q) {x : M}
    (hxp : Tendsto (fun t => φ t x) atBot (𝓝 p)) (hxq : Tendsto (fun t => φ t x) atTop (𝓝 q)) :
    ∃ (E' : Space n → M) (f : OpenPartialHomeomorph M (Space n)) (r : ℝ),
      IsBasinMap φ p E' ∧ IsLinearChart X q 1 f ∧ 0 < r ∧ coordBox r ⊆ f.target ∧
        ∀ y ∈ coordBox r, 0 < y 0 → f.symm y = E' (axisInv y) := by
  have hnM : Nonempty M := ⟨p⟩
  obtain ⟨f₀, hf₀⟩ := hq.exists_chart
  obtain ⟨R, hR, hsubR⟩ := exists_coordBox_subset
    (f₀.open_target.mem_nhds (hf₀.map_center ▸ f₀.map_source hf₀.mem_source))
  -- a point of the branch on the axis
  obtain ⟨T, hTs, hTb, hT0⟩ := (hf₀.tendsto_atTop_iff hF hX (half_pos hR)
    (fun y hy => hsubR fun l => (hy l).trans (by linarith))).1 hxq
  set c := f₀ (φ T x) 0 with hc
  set z₀ : Space n := EuclideanSpace.single 0 c with hz₀
  have hfx : f₀ (φ T x) = z₀ := by
    ext l
    refine Fin.cases ?_ (fun i => ?_) l
    · simp [hz₀, hc]
    · simpa [hz₀, Fin.succ_ne_zero] using hT0 i.succ (by simp [morseSign])
  have hxT : f₀.symm z₀ = φ T x := by rw [← hfx, f₀.left_inv hTs]
  have hcR : |c| ≤ R / 2 := hTb 0
  have hTp : Tendsto (fun t => φ t (φ T x)) atBot (𝓝 p) := (hF.tendsto_atBot_iff_flow T).2 hxp
  have hc0 : c ≠ 0 := fun h => by
    have h0 : φ T x = q := by
      rw [← hxT, hz₀, h, show (EuclideanSpace.single 0 (0 : ℝ) : Space n) = 0 by ext l; simp,
        ← hf₀.map_center, f₀.left_inv hf₀.mem_source]
    rw [h0] at hTp
    refine hpq (tendsto_nhds_unique hTp ?_)
    simp [hf₀.flow_center hF hX]
  have hz₀box : z₀ ∈ coordBox (R / 2) := hfx ▸ hTb
  have hz₀t : z₀ ∈ f₀.target := hfx ▸ f₀.map_source hTs
  -- the change to the coordinates on the basin
  set Φ : Space n → Space n := invFun E ∘ f₀.symm
  set O : Set (Space n) := f₀.target ∩ f₀.symm ⁻¹' range E
  have hO : IsOpen O := f₀.isOpen_inter_preimage_symm hE.isOpen_range
  have hz₀O : z₀ ∈ O := ⟨hz₀t, show f₀.symm z₀ ∈ range E from hxT ▸ hE.mem_range_iff.2 hTp⟩
  have hΦl : ∀ z ∈ O, IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ Φ z := fun z hz =>
    (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hf₀.mem_atlas hz.1).comp (𝓡 (n + 1)) (Space n)
      (hE.isLocalDiffeomorphAt_invFun hz.2)
  have hΦs : ContDiffOn ℝ ∞ Φ O := fun z hz =>
    (contMDiffAt_iff_contDiffAt.1 (hΦl z hz).contMDiffAt).contDiffWithinAt
  set D : Space n →L[ℝ] Space n := fderiv ℝ Φ z₀
  have hD : Bijective D := by
    have h := bijective_differential (hΦl z₀ hz₀O) (by simp)
    rwa [differential, mfderiv_eq_fderiv] at h
  have hΦd : HasFDerivAt Φ D z₀ :=
    ((hΦs.contDiffAt (hO.mem_nhds hz₀O)).differentiableAt (by simp)).hasFDerivAt
  have hDz : D (-c • EuclideanSpace.single 0 1) = Φ z₀ := by
    have hcurve : HasDerivAt (fun s => linFlow 1 s z₀) (-c • EuclideanSpace.single 0 1) 0 := by
      refine (hasDerivAt_linFlow (i := 1) z₀ 0).congr_deriv ?_
      ext l
      refine Fin.cases ?_ (fun i => ?_) l
      · simp [hz₀, morseSign]
      · simp [hz₀, morseSign, Fin.succ_ne_zero]
    have h1 := hΦd.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
    have h2 : HasDerivAt (fun s => exp s • Φ z₀) (Φ z₀) 0 := by
      simpa using (Real.hasDerivAt_exp 0).smul_const (Φ z₀)
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |exp (-s) * c| < R := by
      refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
      simp only [neg_zero, exp_zero, one_mul]
      linarith
    filter_upwards [hev] with s hs
    have hb : linFlow 1 s z₀ ∈ coordBox R := mem_coordBox_of_axis
      (by rw [linFlow_one_zero]; simpa [hz₀] using hs.le)
      (by rw [perp_linFlow_one]; simp [hz₀, hR.le])
    have h := hf₀.flow_symm hF hX hsubR (fun l => (hz₀box l).trans (by linarith)) hb
    simp only [comp_apply, Φ]
    rw [← h, hE.invFun_flow hz₀O.2]
  let L₀ : Space n →L[ℝ] Space n := perpMap +
    (EuclideanSpace.proj (0 : Fin (n + 1)) : Space n →L[ℝ] ℝ).smulRight
      (-c • EuclideanSpace.single 0 1)
  have hL₀ : Injective L₀ := (injective_iff_map_eq_zero L₀).2 fun v hv => by
    ext l
    have h := congrArg (fun w : Space n => w l) hv
    refine Fin.cases (fun h => ?_) (fun i h => ?_) l h
    · simpa [L₀, perp_apply_zero, hc0] using h
    · simpa [L₀, perp_apply_succ, Fin.succ_ne_zero] using h
  obtain ⟨A, hA⟩ : ∃ A : Space n ≃L[ℝ] Space n, ∀ v, A v = D (L₀ v) :=
    ⟨(LinearEquiv.ofBijective (D.comp L₀).toLinearMap
      ⟨hD.1.comp hL₀, hD.2.comp
        (LinearMap.surjective_of_injective (f := L₀.toLinearMap) hL₀)⟩).toContinuousLinearEquiv,
      fun v => rfl⟩
  have hAe : A.symm (Φ z₀) = EuclideanSpace.single 0 1 := by
    rw [A.symm_apply_eq, hA, ← hDz]
    congr 1
    simp [L₀]
  -- the slice
  set G : Space n → Space n := fun u => A.symm (Φ (z₀ + perp u))
  set O₁ : Set (Space n) := {u | z₀ + perp u ∈ O}
  have hO₁ : IsOpen O₁ := hO.preimage (continuous_const.add continuous_perp)
  have h0O₁ : (0 : Space n) ∈ O₁ := by simpa [O₁] using hz₀O
  have hGs : ContDiffOn ℝ ∞ G O₁ := A.symm.contDiff.comp_contDiffOn
    (hΦs.comp (contDiff_const.add perpMap.contDiff).contDiffOn fun u hu => hu)
  set O₂ := O₁ ∩ G ⁻¹' {z | |z 0 - 1| < 1 / 2}
  have hO₂ : IsOpen O₂ := hGs.continuousOn.isOpen_inter_preimage hO₁
    (isOpen_lt (by fun_prop) continuous_const)
  have hG0 : G 0 = EuclideanSpace.single 0 1 := by simp [G, hAe]
  have h0O₂ : (0 : Space n) ∈ O₂ := ⟨h0O₁, by simp [hG0]⟩
  obtain ⟨G', hG', hG'G, hG'b⟩ := exists_smooth_near hO₂ h0O₂ (hGs.mono inter_subset_left)
    (EuclideanSpace.single 0 1)
  have hpos : ∀ u, 0 < G' u 0 := fun u => by
    have := hG'b (1 / 2) (by norm_num) (fun u hu => by simpa using hu.2) u
    simp only [PiLp.single_apply, if_pos] at this
    linarith [(abs_lt.1 this).1]
  set k : Space n → Space n := fun u => perp (G' u)
  have hk : ContDiff ℝ ∞ k := perpMap.contDiff.comp hG'
  have hk0 : k 0 = 0 := by simp [k, hG'G.eq_of_nhds, hG0]
  have hkd : fderiv ℝ k 0 = perpMap := by
    have h1 : HasFDerivAt (fun u : Space n => z₀ + perp u) perpMap 0 :=
      perpMap.hasFDerivAt.const_add z₀
    have h3 : HasFDerivAt G ((A.symm : Space n →L[ℝ] Space n).comp (D.comp perpMap)) 0 :=
      (A.symm : Space n →L[ℝ] Space n).hasFDerivAt.comp (0 : Space n)
        ((by simpa using hΦd : HasFDerivAt Φ D (z₀ + perp (0 : Space n))).comp (0 : Space n) h1)
    refine ((perpMap.hasFDerivAt.comp (0 : Space n)
      (h3.congr_of_eventuallyEq hG'G))).fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    have e : A.symm (D (perp v)) = perp v := by
      rw [A.symm_apply_eq, hA]
      simp [L₀, perp_apply_zero]
    change perp (A.symm (D (perp v))) = perp v
    rw [e, perp_perp]
  -- the new coordinates at the saddle
  set arg : Space n → Space n := fun y => (y 0 / c) • perp y
  have harg : ContDiff ℝ ∞ arg :=
    ((contDiff_euclidean.1 contDiff_id 0).div_const c).smul perpMap.contDiff
  set J : Space n → (Space n →L[ℝ] Space n) := fun y => ∫ s in (0 : ℝ)..1, fderiv ℝ k (s • arg y)
  have hJ : ContDiff ℝ ∞ J := contDiff_integral_zero_one
    ((hk.fderiv_right (m := ∞) (by simp)).comp
      ((contDiff_snd (𝕜 := ℝ) (E := Space n) (F := ℝ)).smul (harg.comp contDiff_fst)))
  set Ψ : Space n → Space n := fun y =>
    EuclideanSpace.single 0 (y 0 / (c * G' (arg y) 0)) + perp (J y (perp y))
  have hΨ : ContDiff ℝ ∞ Ψ := by
    refine ContDiff.add ?_ (perpMap.contDiff.comp (hJ.clm_apply perpMap.contDiff))
    have h0 : ContDiff ℝ ∞ fun y : Space n => y 0 := contDiff_euclidean.1 contDiff_id 0
    have h1 : ContDiff ℝ ∞ fun y : Space n => c * G' (arg y) 0 :=
      contDiff_const.mul (contDiff_euclidean.1 (hG'.comp harg) 0)
    convert (h0.div h1 fun y => mul_ne_zero hc0 (hpos _).ne').smul (contDiff_const
      (c := (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) : Space n))) using 1
    exact funext fun y => (smul_single_one _).symm
  have hΨlin : ∀ t y, Ψ (linFlow 1 t y) = linFlow 1 t (Ψ y) := fun t y => by
    have ha : arg (linFlow 1 t y) = arg y := by
      simp only [arg, linFlow_one_zero, perp_linFlow_one, smul_smul]
      congr 1
      rw [exp_neg]
      field_simp
    have hJa : J (linFlow 1 t y) = J y := by simp only [J, ha]
    simp only [Ψ, ha, hJa, perp_linFlow_one, linFlow_one_zero, map_smul, perp_smul]
    rw [linFlow_one_split]
    simp [perp_add, perp_apply_zero, mul_div_assoc]
  have hΨd : HasFDerivAt Ψ ((EuclideanSpace.proj (0 : Fin (n + 1)) : Space n →L[ℝ] ℝ).smulRight
      (c⁻¹ • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) + perpMap) 0 := by
    have hp0 : HasFDerivAt (fun y : Space n => y 0)
        (EuclideanSpace.proj (0 : Fin (n + 1)) : Space n →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj (0 : Fin (n + 1)) : Space n →L[ℝ] ℝ).hasFDerivAt
    have hh : HasFDerivAt (fun y => (c * G' (arg y) 0)⁻¹)
        (fderiv ℝ (fun y => (c * G' (arg y) 0)⁻¹) 0) 0 :=
      (((contDiff_const.mul (contDiff_euclidean.1 (hG'.comp harg) 0)).inv
        fun y => mul_ne_zero hc0 (hpos _).ne').differentiable (by simp) 0).hasFDerivAt
    have hG'0 : G' (arg 0) 0 = 1 := by simp [arg, hG'G.eq_of_nhds, hG0]
    have hJ0 : J 0 = perpMap := by simp [J, arg, hkd]
    have h1 := (hp0.mul hh).smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    have h2 := perpMap.hasFDerivAt.comp (0 : Space n)
      (((hJ.differentiable (by simp) 0).hasFDerivAt).clm_apply (perpMap.hasFDerivAt (x := 0)))
    refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [Ψ, smul_single_one, div_eq_mul_inv]
    · ext v : 1
      simp [hG'0, hJ0, smul_smul, mul_comm]
  have hΨl : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ Ψ 0 := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hΨ.contMDiff.contMDiffOn
      (mem_univ _) ?_
    rw [mfderiv_eq_fderiv, hΨd.fderiv]
    set B : Space n →L[ℝ] Space n :=
      (EuclideanSpace.proj (0 : Fin (n + 1)) : Space n →L[ℝ] ℝ).smulRight
      (c⁻¹ • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) + perpMap with hB
    have hinj : Injective B := (injective_iff_map_eq_zero B).2 fun v hv => by
      ext l
      have h := congrArg (fun w : Space n => w l) hv
      refine Fin.cases (fun h => ?_) (fun i h => ?_) l h
      · simpa [hB, perp_apply_zero, hc0] using h
      · simpa [hB, perp_apply_succ, Fin.succ_ne_zero] using h
    exact ⟨hinj, LinearMap.surjective_of_injective (f := B.toLinearMap) hinj⟩
  obtain ⟨P, h0P, hPeq⟩ := hΨl
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  set f := f₀.trans P.toOpenPartialHomeomorph
  have hfat : f ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M :=
    f.mem_maximalAtlas_of_contMDiffOn
      (P.contMDiffOn_toFun.comp ((contMDiffOn_of_mem_maximalAtlas hf₀.mem_atlas).mono
        inter_subset_left) fun x hx => hx.2)
      ((contMDiffOn_symm_of_mem_maximalAtlas hf₀.mem_atlas).comp
        (P.contMDiffOn_invFun.mono inter_subset_left) fun x hx => hx.2)
  have hP0 : P.toOpenPartialHomeomorph 0 = 0 := (hPeq h0P).symm.trans hΨ0
  have hf : IsLinearChart X q 1 f := by
    refine ⟨hfat, ⟨hf₀.mem_source, show f₀ q ∈ P.source by rw [hf₀.map_center]; exact h0P⟩, ?_,
      fun x hx l => ?_⟩
    · change P.toOpenPartialHomeomorph (f₀ q) = 0
      rw [hf₀.map_center, hP0]
    · have hev : f =ᶠ[𝓝 x] Ψ ∘ f₀ := by
        filter_upwards [f.open_source.mem_nhds hx] with z hz
        exact (hPeq hz.2).symm
      have hΨy : HasFDerivAt Ψ (fderiv ℝ Ψ (f₀ x)) (f₀ x) :=
        (hΨ.differentiable (by simp) _).hasFDerivAt
      have hcomm : fderiv ℝ Ψ (f₀ x) (saddleField (f₀ x)) = saddleField (Ψ (f₀ x)) := by
        have hv : ∀ y : Space n, HasDerivAt (fun s => linFlow 1 s y) (saddleField y) 0 := fun y =>
          (hasDerivAt_linFlow (i := 1) y 0).congr_deriv <| by
            ext l
            simp [saddleField_apply]
        refine (hΨy.comp_hasDerivAt_of_eq (0 : ℝ) (hv _) (by simp)).unique ?_
        exact (hv (Ψ (f₀ x))).congr_of_eventuallyEq (Eventually.of_forall fun s => hΨlin s _)
      have hv : differential (𝓡 (n + 1)) (𝓡 (n + 1)) f₀ x (X x) = saddleField (f₀ x) := by
        ext l
        rw [hf₀.differential_apply x hx.1 l, saddleField_apply]
      rw [differential, hev.mfderiv_eq, mfderiv_comp x hΨy.differentiableAt.mdifferentiableAt
        (hf₀.mdifferentiable.mdifferentiableAt hx.1), mfderiv_eq_fderiv, hev.eq_of_nhds]
      change fderiv ℝ Ψ (f₀ x) (differential (𝓡 (n + 1)) (𝓡 (n + 1)) f₀ x (X x)) l = _
      rw [hv, hcomm, saddleField_apply]
      rfl
  -- where the inverse chart is read on the basin
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1
    (hG'G.and (hO₁.mem_nhds h0O₁))
  set W : Set (Space n) := {y | (∀ l, |y l| < R) ∧ ‖arg y‖ < min ρ (R / 2)}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun l => isOpen_lt
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.abs) continuous_const).inter
      (isOpen_lt harg.continuous.norm continuous_const)
  have hfs : f.symm (0 : Space n) = q := by
    rw [← hf.map_center, f.left_inv hf.mem_source]
  have h0W : P.toOpenPartialHomeomorph.symm 0 ∈ W := by
    rw [show P.toOpenPartialHomeomorph.symm 0 = (0 : Space n) by
      conv_lhs => rw [← hP0]
      exact P.toOpenPartialHomeomorph.left_inv h0P]
    exact ⟨fun l => by simpa using hR, by simp [arg, hρ, hR]⟩
  obtain ⟨r, hr, hrsub⟩ := exists_coordBox_subset
    (Filter.inter_mem (f.open_target.mem_nhds (hf.map_center ▸ f.map_source hf.mem_source))
      ((P.toOpenPartialHomeomorph.continuousAt_symm
        (hP0 ▸ P.toOpenPartialHomeomorph.map_source h0P)).preimage_mem_nhds (hW.mem_nhds h0W)))
  refine ⟨E ∘ A, f, r, hE.comp_linearEquiv A, hf, hr, fun y hy => (hrsub hy).1,
    fun y' hy' hpos' => ?_⟩
  obtain ⟨hyt, hyW⟩ := hrsub hy'
  set y := P.toOpenPartialHomeomorph.symm y'
  have hyΨ : Ψ y = y' := by
    rw [hPeq (P.toOpenPartialHomeomorph.map_target hyt.1)]
    exact P.toOpenPartialHomeomorph.right_inv hyt.1
  obtain ⟨hyR, hyarg⟩ := hyW
  rw [lt_min_iff] at hyarg
  obtain ⟨hGG', hargO⟩ := hρs (y := arg y) (by rw [dist_zero_right]; exact hyarg.1)
  have hargperp : perp (arg y) = arg y := by simp [arg, perp_smul]
  have hy0 : 0 < y 0 / c := by
    have : y 0 / (c * G' (arg y) 0) = y' 0 := by rw [← hyΨ]; simp [Ψ, perp_apply_zero]
    rw [← div_div] at this
    exact (div_pos_iff_of_pos_right (hpos _)).1 (this ▸ hpos')
  set h := y 0 / c
  have hlinY : linFlow 1 (-Real.log h) (z₀ + arg y) = y := by
    rw [linFlow_one_split, neg_neg, exp_log hy0, exp_neg, exp_log hy0]
    have e0 : (z₀ + arg y) 0 = c := by simp [hz₀, arg, perp_apply_zero]
    have e1 : perp (z₀ + arg y) = arg y := by rw [perp_add, hargperp]; simp [hz₀]
    rw [e0, e1, div_mul_cancel₀ _ hc0, smul_smul, inv_mul_cancel₀ hy0.ne', one_smul,
      ← smul_single_one, smul_single_add_perp]
  have hbase : z₀ + arg y ∈ coordBox R := fun l => by
    rw [PiLp.add_apply]
    refine (abs_add_le _ _).trans ?_
    linarith [hz₀box l, (PiLp.norm_apply_le (arg y) l).trans_lt hyarg.2,
      Real.norm_eq_abs (arg y l)]
  have hflow := hf₀.flow_symm hF hX hsubR hbase (t := -Real.log h)
    (hlinY.symm ▸ fun l => (hyR l).le)
  rw [hlinY] at hflow
  have hbO : z₀ + arg y ∈ O := by rw [← hargperp]; exact hargO
  obtain ⟨u, hu⟩ := hbO.2
  have hG'u : A (G' (arg y)) = u := by
    rw [hGG']
    simp only [G, A.apply_symm_apply, hargperp, Φ, comp_apply, ← hu, hE.invFun_apply]
  have hinv : h⁻¹ • G' (arg y) = axisInv y' := by
    have hkl : k (arg y) = h • J y (perp y) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => k (s • arg y)) (fderiv ℝ k (s • arg y) (arg y)) s :=
        fun s _ => (hk.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
          (by simpa using (hasDerivAt_id s).smul_const (arg y))
      have hc' : Continuous fun s : ℝ => fderiv ℝ k (s • arg y) :=
        (hk.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc'.clm_apply continuous_const).intervalIntegrable _ _)
      rw [one_smul, zero_smul, hk0, sub_zero] at hi
      rw [← hi, ← ContinuousLinearMap.intervalIntegral_apply (hc'.intervalIntegrable _ _)]
      exact (J y).map_smul h (perp y)
    have hsplit : G' (arg y) = EuclideanSpace.single 0 (G' (arg y) 0) + k (arg y) := by
      rw [← smul_single_one, smul_single_add_perp]
    have hp' : perp y' = perp (J y (perp y)) := by rw [← hyΨ]; simp [Ψ, perp_add]
    have h0' : y' 0 = y 0 / (c * G' (arg y) 0) := by rw [← hyΨ]; simp [Ψ, perp_apply_zero]
    have hkp : perp (k (arg y)) = k (arg y) := perp_perp _
    rw [axisInv, hp', h0']
    conv_lhs => rw [hsplit, hkl, smul_add, smul_smul, inv_mul_cancel₀ hy0.ne', one_smul]
    congr 1
    · ext l
      refine Fin.cases ?_ (fun i => ?_) l
      · simp [h]
        field_simp
      · simp [Fin.succ_ne_zero]
    · rw [hkl, perp_smul] at hkp
      exact (smul_right_injective (Space n) hy0.ne' hkp).symm
  calc f.symm y' = f₀.symm y := rfl
    _ = φ (-Real.log h) (f₀.symm (z₀ + arg y)) := hflow.symm
    _ = φ (-Real.log h) (E u) := by rw [hu]
    _ = E (h⁻¹ • u) := by rw [← hE.map_exp_smul, exp_neg, exp_log hy0]
    _ = E (A (axisInv y')) := by rw [← hinv, map_smul, hG'u]

end Canon
