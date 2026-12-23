/-
The motion of one embedded square while a cube is squeezed into a small ball and tilted, for the
locality of skein categories.
-/
import Canon.Lemmas.RibbonGraph.Surface.CubeMap
import Canon.Lemmas.RibbonGraph.Surface.CubeTilt
import Canon.Lemmas.RibbonGraph.Surface.SquareTube

/-!
# The motion of one coupon in a cube

An embedded cube is squeezed in itself into a small ball about its centre, and the ball is then
turned until its third direction points upwards in the surface. A coupon in the cube may on the
way pass through places where it points downwards in the surface. So it is first contracted into
itself, then turned about its centre while the cube moves, so that it stays upward, then turned
back and finally expanded again. All this happens in a given open set around the coupon.

## Main definitions

* `RibbonGraphB.heightCovector`: the differential of the height along a cube.
* `RibbonGraphB.moveTime`, `RibbonGraphB.shrinkTime`: the schedule of the motion.
* `RibbonGraphB.mainSqueeze`: the squeeze of the cube at a time.
* `RibbonGraphB.middleMap`: the squeeze and the tilt on the middle of the cube.

## Main statements

* `RibbonGraphB.exists_squareMotion`: the motion.
-/

open Set Filter TopologicalSpace
open scoped ContDiff Quaternion Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*}

/-- The differential of the height along `ε` at `x`, as the vector of its values on the three
coordinate directions. -/
def heightCovector (ε : ℝ × ℝ × ℝ → M × ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (fderiv ℝ (fun y => (ε y).2) x (1, 0, 0), fderiv ℝ (fun y => (ε y).2) x (0, 1, 0),
    fderiv ℝ (fun y => (ε y).2) x (0, 0, 1))

/-- The pairing with the vector of the differential is the differential. -/
theorem pairing_heightCovector (ε : ℝ × ℝ × ℝ → M × ℝ) (x v : ℝ × ℝ × ℝ) :
    pairing (heightCovector ε x) v = fderiv ℝ (fun y => (ε y).2) x v := by
  conv_rhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ))
    + v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add, map_add, map_smul, map_smul,
    map_smul]
  simp only [pairing, heightCovector, smul_eq_mul]
  ring

variable [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M} {ε : ℝ × ℝ × ℝ → M × ℝ}

/-- The differential of the height along a cube depends continuously on the point. -/
theorem IsSurfaceCube.continuous_heightCovector (hε : IsSurfaceCube U ε) :
    Continuous (heightCovector ε) :=
  have h := hε.2.1.continuous_fderiv (by simp)
  ((h.clm_apply continuous_const).prodMk
    ((h.clm_apply continuous_const).prodMk (h.clm_apply continuous_const)))

/-- The differential of the height along a cube is nonzero on the closed cube. -/
theorem IsSurfaceCube.heightCovector_ne_zero (hε : IsSurfaceCube U ε) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : heightCovector ε x ≠ 0 := by
  intro h
  have hp := (hε.2.2.2 x hx).2.2
  simp only [heightCovector, Prod.mk_eq_zero] at h
  simp only [det3, spaceDeriv, h.1, h.2.1, h.2.2] at hp
  simp at hp

/-- The time of the squeeze and of the turn at the time `t` of the whole motion. -/
def moveTime (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1)

/-- How far the coupons are shrunk at the time `t` of the whole motion. -/
def shrinkTime (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t) * (1 - Real.smoothTransition (4 * t - 3))

/-- The squeeze of the cube towards `x₀` at the time `t`, affine on the middle box of margin
`δ`. It reaches the fraction `sf` when half of the time of the covectors has passed. -/
def mainSqueeze (δ : ℝ) (x₀ : ℝ × ℝ × ℝ) (sf t : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  boxSqueeze (δ / 2) (δ, δ, δ) (1 - δ, 1 - δ, 1 - δ) x₀
    (sf * Real.smoothTransition (2 * turnTime (moveTime t)))

/-- The squeeze followed by the turn, at the time `σ` of the covectors, as an affine map. -/
def middleMap (g : ℍ[ℝ]) (sf σ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cubeCentre + (1 - sf * Real.smoothTransition (2 * σ)) •
    quatTurn (tiltQuat g (2 * σ - 1)) (y - cubeCentre)

/-- The time of the squeeze is smooth. -/
theorem contDiff_moveTime : ContDiff ℝ ∞ moveTime :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The time of shrinking is smooth. -/
theorem contDiff_shrinkTime : ContDiff ℝ ∞ shrinkTime :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The time of the covectors is smooth. -/
theorem contDiff_turnTime : ContDiff ℝ ∞ turnTime :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul Real.smoothTransition.contDiff)

/-- The time of the squeeze lies in `[0, 1]`. -/
theorem moveTime_mem (t : ℝ) : moveTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The time of the covectors starts at `0`. -/
theorem turnTime_zero : turnTime 0 = 0 := by
  simp [turnTime]

/-- The time of the covectors ends at `1`. -/
theorem turnTime_one : turnTime 1 = 1 := by
  rw [turnTime, Real.smoothTransition.one]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- The time of shrinking lies in `[0, 1]`. -/
theorem shrinkTime_mem (t : ℝ) : shrinkTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)),
    mul_le_one₀ (Real.smoothTransition.le_one _) (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (sub_le_self _ (Real.smoothTransition.nonneg _))⟩

/-- The fraction of the squeeze stays below one. -/
theorem squeezeFraction_mem {sf : ℝ} (hsf : sf ∈ Ico (0 : ℝ) 1) (σ : ℝ) :
    sf * Real.smoothTransition σ ∈ Ico (0 : ℝ) 1 :=
  ⟨mul_nonneg hsf.1 (Real.smoothTransition.nonneg _),
    lt_of_le_of_lt (mul_le_of_le_one_right hsf.1 (Real.smoothTransition.le_one _)) hsf.2⟩

/-- The squeeze of the cube is smooth in the time and the point. -/
theorem contDiff_mainSqueeze (δ : ℝ) (x₀ : ℝ × ℝ × ℝ) (sf : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => mainSqueeze δ x₀ sf z.1 z.2 :=
  (contDiff_boxSqueeze (δ / 2) _ _ x₀).comp ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul
      (contDiff_turnTime.comp (contDiff_moveTime.comp contDiff_fst))))).prodMk contDiff_snd)

/-- The squeeze of the cube at one time is smooth. -/
theorem contDiff_mainSqueeze_right (δ : ℝ) (x₀ : ℝ × ℝ × ℝ) (sf t : ℝ) :
    ContDiff ℝ ∞ (mainSqueeze δ x₀ sf t) :=
  (contDiff_boxSqueeze_right (δ / 2) (δ, δ, δ) (1 - δ, 1 - δ, 1 - δ) x₀ _ :)

/-- On the middle box the turn after the squeeze is affine. -/
theorem cubeTilt_mainSqueeze_eq (g : ℍ[ℝ]) {δ sf : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hsf : sf ∈ Ico (7 / 8 : ℝ) 1) (t : ℝ) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ)) :
    cubeTilt g (turnTime (moveTime t)) (mainSqueeze δ cubeCentre sf t y) =
      middleMap g sf (turnTime (moveTime t)) y := by
  set σ := turnTime (moveTime t) with hσ
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hy
  have hs := squeezeFraction_mem (sf := sf) ⟨by linarith [hsf.1], hsf.2⟩ (2 * σ)
  have hsq : mainSqueeze δ cubeCentre sf t y =
      cubeCentre + (1 - sf * Real.smoothTransition (2 * σ)) • (y - cubeCentre) :=
    boxSqueeze_eq (half_pos hδ) (a := (δ, δ, δ)) (b := (1 - δ, 1 - δ, 1 - δ)) (c := cubeCentre)
      (by simp only [cubeCentre]; refine ⟨?_, ?_, ?_⟩ <;> linarith)
      (by simp only [cubeCentre]; refine ⟨?_, ?_, ?_⟩ <;> linarith) hs ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
  rw [hsq, middleMap]
  rcases le_or_gt σ (1 / 2) with h | h
  · rw [cubeTilt_of_le_half g h, tiltQuat_of_nonpos g (by linarith), quatTurn_one]
    rfl
  · rw [Real.smoothTransition.one_of_one_le (x := 2 * σ) (by linarith), mul_one,
      cubeTilt_apply g σ (pairing_homothety_le ⟨hsf.1, hsf.2.le⟩ ?_).le, quatTurn_smul]
    simp only at a1 a2 a3 b1 b2 b3
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] <;> linarith

/-- The affine maps keep the closed cube. -/
theorem middleMap_mem (g : ℍ[ℝ]) (hg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0)
    {sf : ℝ} (hsf : sf ∈ Ico (7 / 8 : ℝ) 1) (σ : ℝ) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : middleMap g sf σ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have hs := squeezeFraction_mem (sf := sf) ⟨by linarith [hsf.1], hsf.2⟩ (2 * σ)
  rcases le_or_gt σ (1 / 2) with h | h
  · rw [middleMap, tiltQuat_of_nonpos g (by linarith), quatTurn_one]
    have hconv : Convex ℝ (Icc (0 : ℝ × ℝ × ℝ) 1) := by
      rw [Icc_prod_eq, Icc_prod_eq]
      exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
    refine hconv.add_smul_sub_mem ?_ hy ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [cubeCentre]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> norm_num
  · rw [middleMap, Real.smoothTransition.one_of_one_le (x := 2 * σ) (by linarith), mul_one,
      ← quatTurn_smul]
    have hp := pairing_homothety_le (sf := sf) ⟨hsf.1, hsf.2.le⟩ hy
    rw [← pairing_quatTurn_self (tiltQuat_ne_zero hg (2 * σ - 1))] at hp
    obtain ⟨h1, h2, h3⟩ := abs_lt_of_pairing_lt (ρ := 1 / 8)
      (v := quatTurn (tiltQuat g (2 * σ - 1)) ((1 - sf) • (y - cubeCentre))) (by norm_num)
      (hp.trans_eq (by norm_num))
    generalize quatTurn (tiltQuat g (2 * σ - 1)) ((1 - sf) • (y - cubeCentre)) = w at h1 h2 h3 ⊢
    simp only [abs_lt] at h1 h2 h3
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [cubeCentre] <;> linarith

/-- At the end the affine map is the tilted homothety. -/
theorem middleMap_one (g : ℍ[ℝ]) (sf : ℝ) (y : ℝ × ℝ × ℝ) :
    middleMap g sf 1 y = tiltedHomothety g sf y := by
  rw [middleMap, tiltedHomothety, Real.smoothTransition.one_of_one_le (by norm_num),
    tiltQuat_of_one_le g (by norm_num), mul_one, quatTurn_smul]

/-- At the start the affine map is the identity. -/
theorem middleMap_zero (g : ℍ[ℝ]) (sf : ℝ) (y : ℝ × ℝ × ℝ) : middleMap g sf 0 y = y := by
  rw [middleMap, tiltQuat_of_nonpos g (by norm_num), quatTurn_one]
  simp

/-- A scalar factor comes out of the pairing. -/
theorem pairing_smul_right (w u : ℝ × ℝ × ℝ) (c : ℝ) : pairing w (c • u) = c * pairing w u := by
  simp [pairing]
  ring

/-- The derivative of the height along a contracted and turned square carried by an affine map. -/
theorem fderiv_height_turned_square (hε : IsSurfaceCube U ε) {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ContDiff ℝ ∞ κ) (b G : ℍ[ℝ]) (a m : ℝ) (p₀ : ℝ × ℝ × ℝ) {f : ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (heq : ∀ p ∈ unitSquare, f p = (ε (cubeCentre + (1 - a) •
      quatTurn b (p₀ + quatTurn G (κ (squareContract m p) - p₀) - cubeCentre))).2)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ f q (0, 1) = (1 - a) * (1 - m) * pairing
      (heightCovector ε (cubeCentre + (1 - a) •
        quatTurn b (p₀ + quatTurn G (κ (squareContract m q) - p₀) - cubeCentre)))
      (quatTurn b (quatTurn G (fderiv ℝ κ (squareContract m q) (0, 1)))) := by
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => cubeCentre + (1 - a) •
    quatTurn b (p₀ + quatTurn G (κ (squareContract m p) - p₀) - cubeCentre) with hFdef
  have hF : ∀ p, HasFDerivAt F ((1 - a) • (quatTurnCLM b).comp ((quatTurnCLM G).comp
      ((fderiv ℝ κ (squareContract m p)).comp ((1 - m) • ContinuousLinearMap.id ℝ (ℝ × ℝ)))))
      p := fun p => by
    have hc : HasFDerivAt (squareContract m) ((1 - m) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      (((hasFDerivAt_id p).sub_const _).const_smul (1 - m)).const_add _
    exact (((quatTurnCLM b).hasFDerivAt.comp p ((((quatTurnCLM G).hasFDerivAt.comp p
      ((((hκ.differentiable (by simp)) _).hasFDerivAt.comp p hc).sub_const p₀)).const_add
        p₀).sub_const cubeCentre)).const_smul (1 - a)).const_add cubeCentre
  have hd : Differentiable ℝ fun p => (ε (F p)).2 :=
    (hε.2.1.differentiable (by simp)).comp fun p => (hF p).differentiableAt
  have hcomp : fderiv ℝ (fun p => (ε (F p)).2) q =
      (fderiv ℝ (fun x => (ε x).2) (F q)).comp (fderiv ℝ F q) :=
    fderiv_comp (g := fun x => (ε x).2) q (hε.2.1.differentiable (by simp)).differentiableAt
      (hF q).differentiableAt
  rw [fderiv_eq_of_eqOn_unitSquare hf hd heq hq, hcomp, ContinuousLinearMap.comp_apply,
    (hF q).fderiv, ← pairing_heightCovector]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    quatTurnCLM_apply, map_smul, smul_smul, pairing_smul_right, hFdef]

/-- Near the centre of a coupon the turns that keep its second direction upward at the moving
centre keep the second directions upward. -/
theorem eventually_upward_near (hε : IsSurfaceCube U ε) {g : ℍ[ℝ]}
    (hg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0) (sf : ℝ)
    {H : ℝ × ℝ → ℍ[ℝ]} (hH : ContDiff ℝ ∞ H) (hne : ∀ p, H p ≠ 0) (p₀ v : ℝ × ℝ × ℝ)
    (hup : ∀ τ, 0 < pairing (heightCovector ε (middleMap g sf (turnTime τ) p₀))
      (quatTurn (tiltQuat g (2 * turnTime τ - 1)) (quatTurn (H (0, τ)) v))) :
    ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (0, v), ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < pairing (heightCovector ε (middleMap g sf (turnTime τ) (p₀ + quatTurn (H (0, τ)) z.1)))
        (quatTurn (tiltQuat g (2 * turnTime τ - 1)) (quatTurn (H (0, τ)) z.2)) := by
  have hturn : ∀ {α : Type} [TopologicalSpace α] {f : α → ℍ[ℝ]} {w : α → ℝ × ℝ × ℝ},
      Continuous f → Continuous w → (∀ x, f x ≠ 0) → Continuous fun x => quatTurn (f x) (w x) :=
    fun {α} _ {f w} hf hw hne' => continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => quatTurn z.1 z.2)
        (f := fun x => (f x, w x)) (contDiffAt_quatTurn (p := (_, _)) (hne' x)).continuousAt
        (hf.prodMk hw).continuousAt
  have hσ : Continuous fun w : ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) × ℝ => 2 * turnTime w.2 :=
    continuous_const.mul (contDiff_turnTime.continuous.comp continuous_snd)
  have hQ : Continuous fun w : ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) × ℝ =>
      tiltQuat g (2 * turnTime w.2 - 1) :=
    (contDiff_tiltQuat g).continuous.comp (hσ.sub continuous_const)
  have hH' : Continuous fun w : ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) × ℝ => H (0, w.2) :=
    hH.continuous.comp (continuous_const.prodMk continuous_snd)
  have hpt : Continuous fun w : ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) × ℝ =>
      middleMap g sf (turnTime w.2) (p₀ + quatTurn (H (0, w.2)) w.1.1) :=
    continuous_const.add ((continuous_const.sub (continuous_const.mul
      (Real.smoothTransition.continuous.comp hσ))).smul (hturn hQ
        ((continuous_const.add (hturn hH' (continuous_fst.comp continuous_fst)
          fun _ => hne _)).sub continuous_const) fun _ => tiltQuat_ne_zero hg _))
  have hvec := hturn hQ (hturn hH' (continuous_snd.comp continuous_fst) fun _ => hne _)
    fun _ => tiltQuat_ne_zero hg _
  have hp : Continuous fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => pairing z.1 z.2 := by
    unfold pairing
    fun_prop
  have hall := hp.comp ((hε.continuous_heightCovector.comp hpt).prodMk hvec)
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ =>
    (hall.continuousAt (x := ((0, v), τ))).eventually_const_lt ?_
  show 0 < pairing (heightCovector ε (middleMap g sf (turnTime τ) (p₀ + quatTurn (H (0, τ)) 0)))
    (quatTurn (tiltQuat g (2 * turnTime τ - 1)) (quatTurn (H (0, τ)) v))
  rw [← quatTurnCLM_apply (H (0, τ)) 0, map_zero, add_zero]
  exact hup τ

/-- **The motion of one coupon.** Let an embedded square be upward in the surface before and
after the squeeze and the tilt of the cube. Then a smooth family of maps, supported in a given
open set around it, keeps it upward during them and is trivial at both ends. -/
theorem exists_squareMotion (hε : IsSurfaceCube U ε) {δ sf : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hsf : sf ∈ Ico (7 / 8 : ℝ) 1) {g : ℍ[ℝ]}
    (hg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0) {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ContDiff ℝ ∞ κ) (himm : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q))
    (hinj : InjOn κ unitSquare) {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hsub : κ '' unitSquare ⊆ O) (hOmid : O ⊆ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ))
    (hstart : ∀ q ∈ unitSquare, 0 < pairing (heightCovector ε (κ q)) (fderiv ℝ κ q (0, 1)))
    (hfinish : ∀ q ∈ unitSquare, 0 < pairing (heightCovector ε (tiltedHomothety g sf (κ q)))
      (quatTurn g (fderiv ℝ κ q (0, 1)))) :
    ∃ (h : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ => h w.1 w.2) ∧ IsCompact K ∧ K ⊆ O ∧
      κ '' unitSquare ⊆ K ∧ (∀ t, ∀ x ∉ K, h t x = x) ∧ h 0 = id ∧ h 1 = id ∧
      (∀ t, Function.Injective (h t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (h t) x (1, 0, 0)) (fderiv ℝ (h t) x (0, 1, 0))
        (fderiv ℝ (h t) x (0, 0, 1))) ∧
      ∀ t, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (ε (cubeTilt g (turnTime (moveTime t))
        (mainSqueeze δ cubeCentre sf t (h t (κ p))))).2) q (0, 1) := by
  set qc : ℝ × ℝ := ((1 : ℝ) / 2, (1 : ℝ) / 2) with hqc
  have hqcm : qc ∈ unitSquare := by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [hqc]
  set p₀ := κ qc with hp₀
  set v := fderiv ℝ κ qc (0, 1) with hv
  have hv0 : v ≠ 0 := fun e => by
    simpa using himm qc hqcm (e.trans (map_zero (fderiv ℝ κ qc)).symm)
  have hp₀O : p₀ ∈ O := hsub ⟨qc, hqcm, rfl⟩
  have hmid01 : Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) ⊆ Icc 0 1 :=
    Icc_subset_Icc ⟨hδ.le, hδ.le, hδ.le⟩ ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
  -- the covectors along the motion of the centre
  set n : ℝ → ℝ × ℝ × ℝ := fun σ =>
    quatTurn (star (tiltQuat g (2 * σ - 1))) (heightCovector ε (middleMap g sf σ p₀)) with hn
  have hbc : Continuous fun σ : ℝ => tiltQuat g (2 * σ - 1) :=
    (contDiff_tiltQuat g).continuous.comp (by fun_prop)
  have hnc : Continuous n := by
    have hm : Continuous fun σ => middleMap g sf σ p₀ := by
      refine continuous_const.add ((continuous_const.sub (continuous_const.mul
        (Real.smoothTransition.continuous.comp (by fun_prop)))).smul ?_)
      exact continuous_iff_continuousAt.2 fun σ => ContinuousAt.comp
        (g := fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => quatTurn z.1 z.2)
        (f := fun σ => (tiltQuat g (2 * σ - 1), p₀ - cubeCentre))
        (contDiffAt_quatTurn (p := (_, _)) (tiltQuat_ne_zero hg _)).continuousAt
        (hbc.prodMk continuous_const).continuousAt
    exact continuous_iff_continuousAt.2 fun σ => ContinuousAt.comp
      (g := fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => quatTurn z.1 z.2)
      (f := fun σ => (star (tiltQuat g (2 * σ - 1)), heightCovector ε (middleMap g sf σ p₀)))
      (contDiffAt_quatTurn (p := (_, _)) (star_ne_zero.2 (tiltQuat_ne_zero hg _))).continuousAt
      ((continuous_star.comp hbc).prodMk
        (hε.continuous_heightCovector.comp hm)).continuousAt
  have hnne : ∀ σ, n σ ≠ 0 := fun σ e => by
    refine hε.heightCovector_ne_zero (middleMap_mem g hg hsf σ (hmid01 (hOmid hp₀O))) ?_
    have h := quatTurn_star_quatTurn (star_ne_zero.2 (tiltQuat_ne_zero hg (2 * σ - 1)))
      (heightCovector ε (middleMap g sf σ p₀))
    rw [star_star, show quatTurn (star (tiltQuat g (2 * σ - 1)))
      (heightCovector ε (middleMap g sf σ p₀)) = 0 from e, ← quatTurnCLM_apply, map_zero] at h
    exact h.symm
  have hn0 : 0 < pairing (n 0) v := by
    simp only [hn, ← pairing_quatTurn, middleMap_zero]
    rw [tiltQuat_of_nonpos g (by norm_num), quatTurn_one]
    exact hstart qc hqcm
  have hn1 : 0 < pairing (n 1) v := by
    simp only [hn, ← pairing_quatTurn, middleMap_one]
    rw [tiltQuat_of_one_le g (by norm_num)]
    exact hfinish qc hqcm
  obtain ⟨H, hH, hne, h0, h1, h2, hconst, hup⟩ :=
    exists_turn_keeping hv0 hnc.continuousOn (fun σ _ => hnne σ) hn0 hn1
  simp only [hn, ← pairing_quatTurn] at hup
  -- the supports
  obtain ⟨S, K, hS, hKc, hKO, hκK, hSfix, hS0, hSdiff, hSκ⟩ :=
    exists_squareShrink hκ himm hinj hO hsub
  obtain ⟨ρ, hρ, hρO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hp₀O)
  -- how far the square is shrunk
  have hev : ∀ᶠ q in 𝓝 qc, (∀ τ ∈ Icc (0 : ℝ) 1,
      0 < pairing (heightCovector ε (middleMap g sf (turnTime τ)
          (p₀ + quatTurn (H (0, τ)) (κ q - p₀))))
        (quatTurn (tiltQuat g (2 * turnTime τ - 1))
          (quatTurn (H (0, τ)) (fderiv ℝ κ q (0, 1))))) ∧
      pairing (κ q - p₀) (κ q - p₀) < ρ ^ 2 / 4 := by
    refine Filter.Eventually.and ?_ ?_
    · have hc : Continuous fun q => ((κ q - p₀, fderiv ℝ κ q (0, 1)) :
          (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) :=
        (hκ.continuous.sub continuous_const).prodMk
          ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const)
      have ht := hc.tendsto qc
      rw [show ((κ qc - p₀, fderiv ℝ κ qc (0, 1)) : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) = (0, v) by
        rw [hp₀, sub_self, hv]] at ht
      exact ht.eventually (eventually_upward_near hε hg sf hH hne p₀ v hup)
    · have hc : Continuous fun q => pairing (κ q - p₀) (κ q - p₀) := by
        have := hκ.continuous
        unfold pairing
        fun_prop
      refine (hc.tendsto qc).eventually_lt_const ?_
      simp [hp₀, pairing]
      positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set m₀ : ℝ := min (1 / 2) r with hm₀
  have hm0 : 0 < m₀ := lt_min (by norm_num) hr
  have hμ : 1 - m₀ ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left (1 / 2 : ℝ) r], by linarith⟩
  have hsmall : ∀ q ∈ unitSquare, dist (squareContract (1 - m₀) q) qc < r := fun q hq => by
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
    rw [dist_eq_norm, squareContract, hqc, add_sub_cancel_left, norm_smul, sub_sub_cancel,
      Real.norm_eq_abs, abs_of_pos hm0]
    have hn : ‖q - ((1 : ℝ) / 2, (1 : ℝ) / 2)‖ ≤ 1 / 2 := by
      refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs, abs_le] <;>
        constructor <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> linarith
    nlinarith [min_le_right (1 / 2 : ℝ) r]
  -- the motion
  set β : ℝ → ℝ := fun p => Real.smoothTransition ((ρ ^ 2 - p) / (ρ ^ 2 - ρ ^ 2 / 4)) with hβ
  have hβc : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  set F : ℝ → ℝ → ℍ[ℝ] := fun t p => H (4 * t - 2, moveTime t * β p) with hF
  set h : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x =>
    radialTurn (F t) p₀ (S ((1 - m₀) * shrinkTime t) x) with hh
  have hμs : ∀ t, (1 - m₀) * shrinkTime t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg hμ.1 (shrinkTime_mem t).1,
      lt_of_le_of_lt (mul_le_of_le_one_right hμ.1 (shrinkTime_mem t).2) hμ.2⟩
  have hsm : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ × ℝ => h w.1 w.2 :=
    contDiff_radialTurn (P := ℝ × ℝ × ℝ × ℝ) (F := fun w => F w.1)
      (hH.comp (((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).sub contDiff_const).prodMk
        ((contDiff_moveTime.comp (contDiff_fst.comp contDiff_fst)).mul (hβc.comp contDiff_snd))))
      (fun _ _ => hne _) p₀
      (hS.comp ((contDiff_const.mul (contDiff_shrinkTime.comp contDiff_fst)).prodMk contDiff_snd))
  have hfix : ∀ t, ∀ x ∉ K ∪ Metric.closedBall p₀ ρ, h t x = x := fun t x hx => by
    simp only [mem_union, not_or] at hx
    simp only [hh, hSfix _ x hx.1]
    refine radialTurn_eq_self (h0 _ _ ?_)
    rw [hβ]
    simp only
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (sq_le_pairing_sub hρ hx.2)) (by nlinarith)), mul_zero]
  have hend : ∀ t, shrinkTime t = 0 → (∀ p, F t p = 1) → h t = id := fun t hs h1' => by
    funext x
    simp only [hh, hs, mul_zero, hS0, id_eq]
    exact radialTurn_eq_self (h1' _)
  have hinjh : ∀ t, Function.Injective (h t) := fun t =>
    (radialTurn_injective fun _ => hne _).comp (hSdiff _ (hμs t)).1
  have hKO' : K ∪ Metric.closedBall p₀ ρ ⊆ O := union_subset hKO hρO
  refine ⟨h, K ∪ Metric.closedBall p₀ ρ, hsm, hKc.union (isCompact_closedBall _ _), hKO',
    hκK.trans subset_union_left, hfix, hend 0 (by simp [shrinkTime]) fun p => ?_,
    hend 1 ?_ fun p => ?_, hinjh, fun t x => ?_, fun t q hq => ?_⟩
  · exact h0 _ _ (by simp [moveTime, Real.smoothTransition.zero_of_nonpos])
  · rw [shrinkTime, Real.smoothTransition.one_of_one_le (x := 4 * 1 - 3) (by norm_num), sub_self,
      mul_zero]
  · exact h2 _ _ (by norm_num)
  · have hdet := det3_fderiv_radialTurn_pos (c := p₀)
      (F := fun s p => H (4 * t - 2, s * (moveTime t * β p)))
      (hH.comp (contDiff_const.prodMk
        (contDiff_fst.mul (contDiff_const.mul (hβc.comp contDiff_snd)))))
      (fun _ _ => hne _) (fun p => h0 _ _ (by simp)) (S ((1 - m₀) * shrinkTime t) x) 1
    simp only [one_mul] at hdet
    have hC : DifferentiableAt ℝ (radialTurn (F t) p₀) (S ((1 - m₀) * shrinkTime t) x) :=
      ((contDiff_radialTurn (P := ℝ × ℝ × ℝ) (F := fun _ => F t)
        (hH.comp (contDiff_const.prodMk (contDiff_const.mul (hβc.comp contDiff_snd))))
        (fun _ _ => hne _) p₀ contDiff_id).differentiable (by simp)).differentiableAt
    have hP : DifferentiableAt ℝ (S ((1 - m₀) * shrinkTime t)) x :=
      ((hS.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
    rw [show h t = radialTurn (F t) p₀ ∘ S ((1 - m₀) * shrinkTime t) from rfl, fderiv_comp x hC hP]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos hdet ((hSdiff _ (hμs t)).2 x)
  set m := (1 - m₀) * shrinkTime t with hm
  have hshrink : 1 / 4 ≤ t → t ≤ 3 / 4 → ∀ p ∈ unitSquare,
      dist (squareContract m p) qc < r := fun h4 h34 p hp => by
    rw [hm, shrinkTime, Real.smoothTransition.one_of_one_le (x := 4 * t) (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one, mul_one]
    exact hsmall p hp
  have hplateau : 1 / 4 ≤ t → t ≤ 3 / 4 → ∀ p ∈ unitSquare,
      β (pairing (κ (squareContract m p) - p₀) (κ (squareContract m p) - p₀)) = 1 :=
    fun h4 h34 p hp => Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by nlinarith)]
      linarith [(hball (hshrink h4 h34 p hp)).2])
  -- where the turn takes one value the moved square is turned rigidly
  have key : ∀ G,
      (∀ p ∈ unitSquare,
        F t (pairing (κ (squareContract m p) - p₀) (κ (squareContract m p) - p₀)) = G) →
      0 < pairing (heightCovector ε (middleMap g sf (turnTime (moveTime t))
          (p₀ + quatTurn G (κ (squareContract m q) - p₀))))
        (quatTurn (tiltQuat g (2 * turnTime (moveTime t) - 1))
          (quatTurn G (fderiv ℝ κ (squareContract m q) (0, 1)))) →
      0 < fderiv ℝ (fun p => (ε (cubeTilt g (turnTime (moveTime t))
        (mainSqueeze δ cubeCentre sf t (h t (κ p))))).2) q (0, 1) := by
    intro G hG hpos
    have hdiff : Differentiable ℝ fun p => (ε (cubeTilt g (turnTime (moveTime t))
        (mainSqueeze δ cubeCentre sf t (h t (κ p))))).2 :=
      ((hε.2.1.comp (contDiff_cubeTilt hg contDiff_const
        ((contDiff_mainSqueeze δ cubeCentre sf).comp (contDiff_const.prodMk
          (hsm.comp (contDiff_const.prodMk hκ)))))).differentiable (by simp))
    rw [fderiv_height_turned_square hε hκ (tiltQuat g (2 * turnTime (moveTime t) - 1)) G
      (sf * Real.smoothTransition (2 * turnTime (moveTime t))) m p₀ hdiff (fun p hp => ?_) hq]
    · refine mul_pos (mul_pos ?_ (sub_pos.2 (hμs t).2)) hpos
      exact sub_pos.2 (squeezeFraction_mem ⟨by linarith [hsf.1], hsf.2⟩ _).2
    · have hmem : h t (κ p) ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
        refine hOmid (hKO' (by_contra fun hout => ?_))
        rw [hinjh t (hfix t _ hout)] at hout
        exact hout (Or.inl (hκK ⟨p, hp, rfl⟩))
      have hval : h t (κ p) = p₀ + quatTurn G (κ (squareContract m p) - p₀) := by
        simp only [hh]
        rw [hSκ _ (hμs t) p hp, radialTurn, hG p hp]
      rw [cubeTilt_mainSqueeze_eq g hδ hδ4 hsf t hmem, hval]
      rfl
  have hq' : squareContract m q ∈ unitSquare :=
    squareContract_mem ⟨(hμs t).1, (hμs t).2.le⟩ hq
  rcases le_or_gt t (1 / 4) with h4 | h4
  · -- shrinking at the start
    have hτ : moveTime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    refine key 1 (fun p _ => h0 _ _ (by rw [hτ, zero_mul])) ?_
    rw [hτ, turnTime_zero, middleMap_zero, tiltQuat_of_nonpos g (by norm_num), quatTurn_one,
      quatTurn_one, quatTurn_one, add_sub_cancel]
    exact hstart _ hq'
  rcases le_or_gt t (1 / 2) with h2' | h2'
  · -- the squeeze and the tilt, with the turn
    refine key (H (0, moveTime t)) (fun p hp => ?_) ?_
    · simp only [hF]
      rw [hplateau h4.le (by linarith) p hp, mul_one]
      exact hconst _ _ (by linarith)
    · exact (hball (hshrink h4.le (by linarith) q hq)).1 _ (moveTime_mem t)
  · -- undoing the turn and the shrinking
    have hτ : moveTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    refine key 1 (fun p hp => ?_) ?_
    · simp only [hF]
      rcases le_or_gt t (3 / 4) with h34 | h34
      · rw [hplateau (by linarith) h34 p hp, hτ, mul_one]
        exact h1 _ _ le_rfl
      · exact h2 _ _ (by linarith)
    · rw [hτ, turnTime_one, middleMap_one, tiltQuat_of_one_le g (by norm_num), quatTurn_one,
        quatTurn_one, add_sub_cancel]
      exact hfinish _ hq'

end RibbonGraphB

end
