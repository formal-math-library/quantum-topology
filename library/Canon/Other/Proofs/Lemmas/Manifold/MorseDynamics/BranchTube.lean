import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.TubeModification

/-!
# A chart about an arc from a source through a saddle of index one

Along the branch from a source `p` into a saddle `q` of index one and part of the other branch of
`q`, there is one chart in which `p` is at `-1` and `q` at `0` of the first axis and the field is
`(s (s² - 1) / (s² + 1), w)`.

## Main results

* `exists_branchTube`: the chart, reaching beyond `q` to a value below that at `p`.
-/

noncomputable section

open Set Function Filter Real Metric
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

variable {n : ℕ}

/-- Space of dimension `n + 1`. -/
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The axial coordinate on the basin of the source. -/
private def sourceCoord (s : ℝ) : ℝ := s - s⁻¹

/-- The axial coordinate at the saddle. -/
private def saddleCoord (s : ℝ) : ℝ := s / (s ^ 2 - 1)

/-- A change of the axial coordinate alone. -/
private def axisMap (g : ℝ → ℝ) (y : Space n) : Space n :=
  EuclideanSpace.single 0 (g (y 0)) + perp y

/-- The axial coordinate after the change. -/
private theorem axisMap_apply_zero (g : ℝ → ℝ) (y : Space n) : axisMap g y 0 = g (y 0) := by
  simp [axisMap, perp_apply_zero]

/-- The part off the axis is kept. -/
private theorem perp_axisMap (g : ℝ → ℝ) (y : Space n) : perp (axisMap g y) = perp y := by
  simp [axisMap, perp_add]

/-- The change on the axis. -/
private theorem axisMap_single (g : ℝ → ℝ) (s : ℝ) :
    axisMap g (EuclideanSpace.single 0 s : Space n) = EuclideanSpace.single 0 (g s) := by
  simp [axisMap]

/-- The change of the axial coordinate is smooth, with the expected derivative. -/
private theorem axisMap_contDiffAt_fderiv {g : ℝ → ℝ} {g' : ℝ} {y : Space n}
    (hg : HasDerivAt g g' (y 0)) (hs : ContDiffAt ℝ ∞ g (y 0)) : ContDiffAt ℝ ∞ (axisMap g) y ∧
      ∀ v, fderiv ℝ (axisMap g) y v = EuclideanSpace.single 0 (g' * v 0) + perp v := by
  have hc : ContDiffAt ℝ ∞ (axisMap g) y := by
    refine ContDiffAt.add ?_ perpMap.contDiff.contDiffAt
    exact (((hs.comp y ((contDiff_euclidean.1 contDiff_id 0).contDiffAt (x := y))).smul
      contDiffAt_const)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (smul_single_one _).symm)
  refine ⟨hc, fun v => ?_⟩
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h0 : HasDerivAt (fun t : ℝ => (y + t • v) 0) (v 0) 0 :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) : Space n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hl
  refine (((hc.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by simp)).unique ?_
  have h1 := ((hg.comp_of_eq (0 : ℝ) h0 (by simp)).smul_const
    (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))).add (hasDerivAt_perp hl)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp [axisMap, smul_single_one]
  · simp [smul_single_one]

/-- A change of the axial coordinate with nonzero derivative is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_axisMap {g g' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hg : ∀ s ∈ I, HasDerivAt g (g' s) s) (hs : ∀ s ∈ I, ContDiffAt ℝ ∞ g s)
    (hne : ∀ s ∈ I, g' s ≠ 0) {y : Space n} (hy : y 0 ∈ I) :
    IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (axisMap g : Space n → Space n) y := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv
    (hI.preimage (by fun_prop : Continuous fun z : Space n => z 0))
    (fun z hz => (axisMap_contDiffAt_fderiv (hg _ hz) (hs _ hz)).1.contMDiffAt.contMDiffWithinAt)
    hy ?_
  rw [mfderiv_eq_fderiv]
  have hd := (axisMap_contDiffAt_fderiv (hg _ hy) (hs _ hy)).2
  have hinj : Injective (fderiv ℝ (axisMap g) y) := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [hd] at hv
    ext l
    have h := congrArg (fun w : Space n => w l) hv
    refine Fin.cases (fun h => ?_) (fun i h => ?_) l h
    · simpa [perp_apply_zero, hne _ hy] using h
    · simpa [perp_apply_succ, Fin.succ_ne_zero] using h
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (axisMap g) y).toLinearMap) hinj⟩

/-- The derivative and smoothness of the coordinate on the basin. -/
private theorem sourceCoord_hasDerivAt {s : ℝ} (h : s < 0) :
    HasDerivAt sourceCoord (1 + (s ^ 2)⁻¹) s ∧ ContDiffAt ℝ ∞ sourceCoord s := by
  refine ⟨?_, contDiffAt_id.sub (contDiffAt_inv ℝ h.ne)⟩
  exact ((hasDerivAt_id' s).fun_sub (hasDerivAt_inv h.ne)).congr_deriv (by ring)

/-- The derivative and smoothness of the coordinate at the saddle. -/
private theorem saddleCoord_hasDerivAt {s : ℝ} (h : s ∈ Ioo (-1) 1) :
    HasDerivAt saddleCoord (-(s ^ 2 + 1) / (s ^ 2 - 1) ^ 2) s ∧
      ContDiffAt ℝ ∞ saddleCoord s := by
  have hne : s ^ 2 - 1 ≠ 0 := by nlinarith [h.1, h.2]
  refine ⟨?_, contDiffAt_id.div ((contDiffAt_id.pow 2).sub contDiffAt_const) hne⟩
  refine ((hasDerivAt_id' s).fun_div ((hasDerivAt_pow 2 s).sub_const 1) hne).congr_deriv ?_
  ring

/-- The coordinate at the saddle is negative beyond it. -/
private theorem saddleCoord_neg {s : ℝ} (h : s ∈ Ioo 0 1) : saddleCoord s < 0 :=
  div_neg_of_pos_of_neg h.1 (by nlinarith [h.1, h.2])

/-- The coordinate at the saddle is positive before it. -/
private theorem saddleCoord_pos {s : ℝ} (h : s ∈ Ioo (-1) 0) : 0 < saddleCoord s :=
  div_pos_of_neg_of_neg h.2 (by nlinarith [h.1, h.2])

/-- The coordinate at the saddle decreases. -/
private theorem strictAntiOn_saddleCoord : StrictAntiOn saddleCoord (Ioo (-1) 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun s hs => (saddleCoord_hasDerivAt hs).1.continuousAt.continuousWithinAt) fun s hs => by
      rw [interior_Ioo] at hs
      rw [(saddleCoord_hasDerivAt hs).1.deriv]
      have := mul_pos (show 0 < 1 - s by linarith [hs.2]) (show 0 < 1 + s by linarith [hs.1])
      exact div_neg_of_neg_of_pos (by nlinarith) (pow_two_pos_of_ne_zero (by nlinarith))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M}

/-- A map that carries a curve to an orbit carries its velocity to the field. -/
private theorem differential_eq_of_curve (hF : IsFlowOf φ X) {Ψ : Space n → M} {z : Space n}
    (hΨ : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) Ψ z) {c : ℝ → Space n} {v : Space n}
    (hc : HasDerivAt c v 0) (hc0 : c 0 = z) (h : ∀ᶠ t in 𝓝 0, Ψ (c t) = φ t (Ψ z)) :
    differential (𝓡 (n + 1)) (𝓡 (n + 1)) Ψ z v = X (Ψ z) := by
  subst hc0
  have h1 := hΨ.hasMFDerivAt.comp (0 : ℝ) hc.hasFDerivAt.hasMFDerivAt
  have h2 := (hF.isIntegralCurve (Ψ (c 0)) 0).congr_of_eventuallyEq h
  have h3 := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) (1 : ℝ)
  change mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Ψ (c 0) ((1 : ℝ) • v) =
    (1 : ℝ) • X (φ 0 (Ψ (c 0))) at h3
  simp only [one_smul, hF.map_zero] at h3
  exact h3

/-- A map read through a change of the axial coordinate carries the tube field to the field when
it carries a curve with the changed velocity to an orbit. -/
private theorem differential_comp_axisMap (hF : IsFlowOf φ X) {Θ F : Space n → M} {g : ℝ → ℝ}
    {g' : ℝ} {y : Space n} (hΘ : Θ =ᶠ[𝓝 y] F ∘ axisMap g) (hg : HasDerivAt g g' (y 0))
    (hs : ContDiffAt ℝ ∞ g (y 0))
    (hFd : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) F (axisMap g y))
    {c : ℝ → Space n} {v : Space n}
    (hc : HasDerivAt c v 0) (hc0 : c 0 = axisMap g y)
    (h : ∀ᶠ t in 𝓝 0, F (c t) = φ t (F (axisMap g y)))
    (hv : v = EuclideanSpace.single 0 (g' * tubeSpeed (y 0)) + perp y) :
    differential (𝓡 (n + 1)) (𝓡 (n + 1)) Θ y (tubeField y) = X (Θ y) := by
  obtain ⟨hd₁, hd₂⟩ := axisMap_contDiffAt_fderiv hg hs
  rw [differential, hΘ.mfderiv_eq, mfderiv_comp y hFd
    (hd₁.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hΘ.eq_of_nhds]
  change differential (𝓡 (n + 1)) (𝓡 (n + 1)) F _ (fderiv ℝ (axisMap g) y _) = _
  rw [hd₂]
  refine Eq.trans ?_ (differential_eq_of_curve hF hFd hc hc0 h)
  simp [hv, tubeField, perp_add, perp_apply_zero]

/-- The speed in the coordinate on the basin is radial. -/
private theorem sourceCoord_speed {s : ℝ} (hs : s ≠ 0) :
    (1 + (s ^ 2)⁻¹) * tubeSpeed s = sourceCoord s := by
  rw [tubeSpeed, sourceCoord]
  field_simp

/-- The speed in the coordinate at the saddle is linear. -/
private theorem saddleCoord_speed {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    -(s ^ 2 + 1) / (s ^ 2 - 1) ^ 2 * tubeSpeed s = -saddleCoord s := by
  have : s ^ 2 - 1 ≠ 0 := by nlinarith [hs.1, hs.2]
  rw [tubeSpeed, saddleCoord]
  field_simp

/-- The velocity of the linear flow after a change of the axial coordinate. -/
private theorem velocity_axisMap (g : ℝ → ℝ) (y : Space n) :
    (WithLp.toLp 2 fun l => morseSign 1 l * linFlow 1 0 (axisMap g y) l : Space n) =
      EuclideanSpace.single 0 (-g (y 0)) + perp y := by
  ext l
  refine Fin.cases ?_ (fun i => ?_) l
  · simp [axisMap, morseSign, perp_apply_zero]
  · simp [axisMap, morseSign, Fin.succ_ne_zero]

variable [T2Space M] {f : M → ℝ} {p p' q x x' : M}

/-- A chart about the branch from a source `p` to a saddle `q` of index one and a piece of the
other branch, which comes from a source `p'` with a lower value, down to a value below that at
`p`. -/
theorem exists_branchTube (hF : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 (n + 1)) M))
    (hf : Continuous f) (hp : IsLinearZero X p 0) (hq : IsLinearZero X q 1) (hpq : p ≠ q)
    (hp'q : p' ≠ q) (hxp : Tendsto (fun t => φ t x) atBot (𝓝 p))
    (hxq : Tendsto (fun t => φ t x) atTop (𝓝 q))
    (hx'p : Tendsto (fun t => φ t x') atBot (𝓝 p'))
    (hx'q : Tendsto (fun t => φ t x') atTop (𝓝 q)) (hval : f p' < f p) :
    ∃ (e : OpenPartialHomeomorph M (Space n)) (a d : ℝ),
      e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M ∧ 0 < a ∧ a < d ∧ d < 1 ∧
        (∀ s ∈ Icc (-3) d, (EuclideanSpace.single 0 s : Space n) ∈ e.target) ∧
        e.symm (EuclideanSpace.single 0 (-1)) = p ∧ e.symm 0 = q ∧
        f (e.symm (EuclideanSpace.single 0 a)) < f p ∧ (∀ y ∈ e.target, y 0 < 1) ∧
        ∀ y ∈ e.target,
          differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm y (tubeField y) = X (e.symm y) := by
  have hnM : Nonempty M := ⟨p⟩
  obtain ⟨χ₀, hχ₀⟩ := hp.exists_chart
  obtain ⟨E₀, hE₀, -⟩ := hχ₀.exists_isBasinMap hF hX
  obtain ⟨E, χ, r, hE, hχ, hr, hbox, hsw⟩ := exists_branchCoordinates hF hX hE₀ hq hpq hxp hxq
  have hpp' : p' ≠ p := fun e => hval.ne (congrArg f e)
  -- the other branch
  obtain ⟨T', hT's, hT'b, hT'0⟩ := (hχ.tendsto_atTop_iff hF hX hr hbox).1 hx'q
  set c₀ := χ (φ T' x') 0
  have hc₀eq : χ (φ T' x') = EuclideanSpace.single 0 c₀ := by
    ext l
    refine Fin.cases ?_ (fun i => ?_) l
    · simp [c₀]
    · simpa [Fin.succ_ne_zero] using hT'0 i.succ (by simp [morseSign])
  set z₀ : Space n := EuclideanSpace.single 0 c₀
  have hz₀box : z₀ ∈ coordBox r := hc₀eq ▸ hT'b
  have hc₀r : |c₀| ≤ r := hT'b 0
  set γ : ℝ → M := fun t => φ t (χ.symm z₀)
  have hγp : Tendsto γ atBot (𝓝 p') := by
    simp only [γ, ← hc₀eq, χ.left_inv hT's]
    exact (hF.tendsto_atBot_iff_flow T').2 hx'p
  have hfix : χ.symm (0 : Space n) = q := by rw [← hχ.map_center, χ.left_inv hχ.mem_source]
  have hc₀ : c₀ < 0 := by
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with h | h
    · refine hp'q (tendsto_nhds_unique hγp ?_)
      have hz : z₀ = 0 := by ext l; simp [z₀, ← h]
      simp [γ, hz, hfix, hχ.flow_center hF hX]
    · refine hpp' (tendsto_nhds_unique hγp ?_)
      refine hE.mem_range_iff.1 ⟨_, (hsw z₀ hz₀box ?_).symm⟩
      simpa [z₀] using h
  -- how far the chart reaches
  have hev : ∀ᶠ t in atBot, f (γ t) < f p :=
    ((hf.tendsto p').comp hγp).eventually (eventually_lt_nhds hval)
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 hev
  set k := |c₀| * exp (-T₀)
  have hk : 0 < k := mul_pos (abs_pos.2 hc₀.ne) (exp_pos _)
  set a := 1 - 1 / (4 * k + 4)
  have h4k : 1 / (4 * k + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ha : 3 / 4 ≤ a := by linarith
  have ha1 : a < 1 := by linarith [show (0:ℝ) < 1 / (4 * k + 4) by positivity]
  have hak : saddleCoord a ≤ -k := by
    have h1 : (1 - a) * (4 * k + 4) = 1 := by simp [a]; field_simp
    rw [saddleCoord, div_le_iff_of_neg (by nlinarith)]
    nlinarith
  set d := (1 + a) / 2 with hd
  set e₁ := (1 + d) / 2 with he₁
  set e₂ := (1 + e₁) / 2 with he₂
  have hd1 : d < 1 := by linarith
  have hde : d < e₁ := by linarith
  have hee : e₁ < e₂ := by linarith
  have he21 : e₂ < 1 := by linarith
  have he2 : 0 < e₂ := by linarith
  set A := -saddleCoord e₂ + 1 with hA
  have hA0 : 0 < A := by linarith [saddleCoord_neg ⟨he2, he21⟩]
  set T := min 0 (Real.log (r / A))
  have hT : T ≤ 0 := min_le_left _ _
  have hTA : exp T * A ≤ r := by
    rw [← le_div_iff₀ hA0]
    exact (exp_le_exp.2 (min_le_right _ _)).trans (exp_log (by positivity)).le
  set δ₀ := r * exp T
  have hδ₀ : 0 < δ₀ := by positivity
  have hδ₀r : δ₀ ≤ r := mul_le_of_le_one_right hr.le (exp_le_one_iff.2 hT)
  -- the inverse chart continued along the other branch
  set O : Set (Space n) := {z | |z 0| < A ∧ ‖perp z‖ < δ₀} with hO_def
  have hO : IsOpen O := (isOpen_lt (by fun_prop : Continuous fun z : Space n => |z 0|)
    continuous_const).inter
    (isOpen_lt continuous_perp.norm continuous_const)
  have hOb : ∀ z ∈ O, linFlow 1 (-T) z ∈ coordBox r := fun z hz => by
    refine mem_coordBox_of_axis ?_ ?_
    · rw [linFlow_one_zero, neg_neg, abs_mul, abs_exp]
      exact (mul_le_mul_of_nonneg_left hz.1.le (exp_pos _).le).trans hTA
    · rw [perp_linFlow_one, norm_smul, Real.norm_eq_abs, abs_exp, exp_neg,
        inv_mul_le_iff₀ (exp_pos _), mul_comm]
      exact hz.2.le
  set Ψ : Space n → M := fun z => φ T (χ.symm (linFlow 1 (-T) z)) with hΨ_def
  have hΨbox : ∀ z ∈ O, z ∈ coordBox r → Ψ z = χ.symm z := fun z hz hzb => by
    have h := hχ.flow_symm hF hX hbox hzb (hOb z hz)
    simp only [Ψ, ← h, hF.apply_neg]
  have hΨl : ∀ z ∈ O, IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ Ψ z := fun z hz => by
    have hc : ∀ u, ContDiff ℝ ∞ fun w : Space n => linFlow 1 u w := fun u =>
      (contDiff_linFlow (i := 1)).comp (contDiff_const.prodMk contDiff_id)
    let L : Space n ≃ₘ⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ Space n :=
      { toFun := linFlow 1 (-T)
        invFun := linFlow 1 T
        left_inv := fun u => by simp [← linFlow_add]
        right_inv := fun u => by simp [← linFlow_add]
        contMDiff_toFun := (hc _).contMDiff
        contMDiff_invFun := (hc _).contMDiff }
    have hlin : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (linFlow 1 (-T)) z :=
      L.isLocalDiffeomorph z
    exact (hlin.comp (𝓡 (n + 1)) M (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hχ.mem_atlas
      (hbox (hOb z hz)))).comp (𝓡 (n + 1)) M (hF.isLocalDiffeomorph_time T _)
  have hΨi : InjOn Ψ O := fun u hu v hv h => by
    have h1 := χ.symm.injOn (hbox (hOb u hu)) (hbox (hOb v hv))
      ((hF.timeDiffeo T).injective h)
    simpa [← linFlow_add] using congrArg (linFlow 1 T) h1
  have hΨflow : ∀ z ∈ O, ∀ᶠ t in 𝓝 (0 : ℝ), Ψ (linFlow 1 t z) = φ t (Ψ z) := fun z hz => by
    have hcont : Continuous fun t => linFlow 1 t z :=
      (contDiff_linFlow (i := 1)).continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [hcont.continuousAt.eventually_mem (hO.mem_nhds (show linFlow 1 0 z ∈ O by
      simpa using hz))] with t ht
    have e : linFlow 1 (-T) (linFlow 1 t z) = linFlow 1 t (linFlow 1 (-T) z) := by
      rw [← linFlow_add, ← linFlow_add, add_comm (-T) t]
    have h := hχ.flow_symm hF hX hbox (hOb z hz) (e ▸ hOb _ ht)
    simp only [Ψ, e, ← h, ← hF.map_add, add_comm]
  -- the parametrisation
  set Θ : Space n → M := fun y =>
    if y 0 < 0 then E (axisMap sourceCoord y) else Ψ (axisMap saddleCoord y) with hΘ_def
  set U₀ : Set (Space n) := {y | y 0 < e₂ ∧ ‖perp y‖ < δ₀}
  have hU₀ : IsOpen U₀ := (isOpen_lt (by fun_prop : Continuous fun z : Space n => z 0)
    continuous_const).inter
    (isOpen_lt continuous_perp.norm continuous_const)
  set N : Set (Space n) := {y | y 0 ∈ Ioo (-1) e₂ ∧ axisMap saddleCoord y ∈ O ∧
    (y 0 < 0 → saddleCoord (y 0) < r)}
  have hsc : ContinuousOn saddleCoord (Ioo (-1) e₂) := fun s hs =>
    (saddleCoord_hasDerivAt ⟨hs.1, hs.2.trans he21⟩).1.continuousAt.continuousWithinAt
  have hN : ∀ y ∈ U₀, 0 ≤ y 0 → N ∈ 𝓝 y := fun y hy h0 => by
    have hs : y 0 ∈ Ioo (-1) e₂ := ⟨by linarith, hy.1⟩
    have hcy : ContinuousAt (fun z : Space n => saddleCoord (z 0)) y :=
      (hsc.continuousAt (isOpen_Ioo.mem_nhds hs)).comp (f := fun z : Space n => z 0)
        (by fun_prop)
    have hneg : saddleCoord (y 0) ≤ 0 := by
      rcases h0.eq_or_lt with h | h
      · simp [saddleCoord, ← h]
      · exact (saddleCoord_neg ⟨h, hy.1.trans he21⟩).le
    have habs : |saddleCoord (y 0)| < A := by
      rw [abs_of_nonpos hneg]
      linarith [strictAntiOn_saddleCoord ⟨hs.1, hs.2.trans he21⟩ ⟨by linarith, he21⟩ hy.1]
    filter_upwards [(by fun_prop : Continuous fun z : Space n => z 0).continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds hs), hcy.abs.eventually_lt continuousAt_const habs,
      hcy.eventually_lt continuousAt_const (hneg.trans_lt hr),
      continuous_perp.norm.continuousAt.eventually_lt continuousAt_const hy.2] with z h1 h2 h3 h4
    exact ⟨h1, ⟨by rw [axisMap_apply_zero]; exact h2, by rw [perp_axisMap]; exact h4⟩,
      fun _ => h3⟩
  have hΘN : ∀ y ∈ N, Θ y = Ψ (axisMap saddleCoord y) := fun y ⟨hs, hO', hr'⟩ => by
    by_cases h : y 0 < 0
    · simp only [Θ, if_pos h]
      have hpos := saddleCoord_pos ⟨hs.1, h⟩
      have hb : axisMap saddleCoord y ∈ coordBox r := mem_coordBox_of_axis
        (by rw [axisMap_apply_zero, abs_of_pos hpos]; exact (hr' h).le) (hO'.2.le.trans hδ₀r)
      rw [hΨbox _ hO' hb, hsw _ hb (by rwa [axisMap_apply_zero])]
      congr 1
      rw [axisInv, axisMap_apply_zero, perp_axisMap, axisMap]
      congr 2
      rw [sourceCoord, saddleCoord, inv_div, sub_div, sq, mul_div_assoc, div_self h.ne, mul_one,
        one_div]
    · simp only [Θ, if_neg h]
  have hΘneg : ∀ y : Space n, y 0 < 0 → Θ =ᶠ[𝓝 y] E ∘ axisMap sourceCoord := fun y hy => by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun z : Space n => z 0)
      continuous_const).mem_nhds hy] with z hz
    exact if_pos hz
  have hΘnn : ∀ y ∈ U₀, 0 ≤ y 0 → Θ =ᶠ[𝓝 y] Ψ ∘ axisMap saddleCoord := fun y hy h0 => by
    filter_upwards [hN y hy h0] with z hz
    exact hΘN z hz
  have hPO : ∀ y ∈ U₀, 0 ≤ y 0 → axisMap saddleCoord y ∈ O := fun y hy h0 =>
    (mem_of_mem_nhds (hN y hy h0)).2.1
  have hPs : ∀ y : Space n, y 0 < 0 →
      IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (axisMap sourceCoord : Space n → Space n) y :=
    fun y hy => isLocalDiffeomorphAt_axisMap isOpen_Iio (fun s hs => (sourceCoord_hasDerivAt hs).1)
      (fun s hs => (sourceCoord_hasDerivAt hs).2) (fun s _ => by positivity) hy
  have hPq : ∀ y ∈ U₀, 0 ≤ y 0 →
      IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (axisMap saddleCoord : Space n → Space n) y :=
    fun y hy h0 => isLocalDiffeomorphAt_axisMap isOpen_Ioo
      (fun s hs => (saddleCoord_hasDerivAt hs).1)
      (fun s hs => (saddleCoord_hasDerivAt hs).2)
      (fun s hs => by
        have := mul_pos (show 0 < 1 - s by linarith [hs.2]) (show 0 < 1 + s by linarith [hs.1])
        exact div_ne_zero (by nlinarith) (pow_ne_zero _ (by nlinarith)))
      (show y 0 ∈ Ioo (-1) 1 from ⟨by linarith, hy.1.trans he21⟩)
  have hΘl : ∀ y ∈ U₀, IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ Θ y := fun y hy => by
    rcases lt_or_ge (y 0) 0 with h | h
    · exact ((hPs y h).comp (𝓡 (n + 1)) M (hE.isLocalDiffeomorph _)).congr_of_eventuallyEq
        (hΘneg y h)
    · exact ((hPq y hy h).comp (𝓡 (n + 1)) M (hΨl _ (hPO y hy h))).congr_of_eventuallyEq
        (hΘnn y hy h)
  -- the points of the axis
  set ι : ℝ → Space n := fun s => EuclideanSpace.single 0 s with hι
  have hsingle0 : (EuclideanSpace.single 0 0 : Space n) = 0 := by ext l; simp
  have hιU : ∀ s, s < e₂ → ι s ∈ U₀ := fun s hs => ⟨by simpa [ι] using hs, by simpa [ι] using hδ₀⟩
  have hΘs : ∀ s, s < 0 → Θ (ι s) = E (ι (sourceCoord s)) := fun s hs => by
    simp [Θ, ι, hs, axisMap_single]
  have hΘq : ∀ s, 0 ≤ s → Θ (ι s) = Ψ (ι (saddleCoord s)) := fun s hs => by
    simp [Θ, ι, not_lt.2 hs, axisMap_single]
  have hΘ0 : Θ 0 = q := by
    have h0 : (0 : Space n) = ι 0 := hsingle0.symm
    rw [h0, hΘq 0 le_rfl]
    simp [ι, saddleCoord, Ψ, hsingle0, show linFlow 1 (-T) (0 : Space n) = 0 by ext l; simp, hfix,
      hχ.flow_center hF hX]
  have hΘγ : ∀ s ∈ Ioo 0 e₂, Θ (ι s) = γ (Real.log (c₀ / saddleCoord s)) := fun s hs => by
    have hneg := saddleCoord_neg ⟨hs.1, hs.2.trans he21⟩
    have hO' : ι (saddleCoord s) ∈ O := by
      have := hPO (ι s) (hιU s hs.2) (by simpa [ι] using hs.1.le)
      rwa [axisMap_single] at this
    set t := Real.log (c₀ / saddleCoord s)
    have e : linFlow 1 (t - T) z₀ = linFlow 1 (-T) (ι (saddleCoord s)) := by
      rw [linFlow_one_split, linFlow_one_split]
      simp only [z₀, ι, perp_single, smul_zero, add_zero, PiLp.single_apply, if_pos]
      rw [neg_sub, sub_eq_add_neg, exp_add, neg_neg, exp_neg,
        exp_log (div_pos_of_neg_of_neg hc₀ hneg)]
      congr 1
      field_simp [hc₀.ne, hneg.ne]
    have h := hχ.flow_symm hF hX hbox hz₀box (e ▸ hOb _ hO')
    rw [hΘq s hs.1.le]
    simp only [Ψ, γ, ← e, ← h, ← hF.map_add, add_sub_cancel]
  have hlim : ∀ s ∈ Ioo 0 e₂, Tendsto (fun t => φ t (Θ (ι s))) atBot (𝓝 p') := fun s hs => by
    rw [hΘγ s hs]
    exact ((hF.tendsto_atBot_iff_flow _).2 hγp : Tendsto (fun t => φ t (φ _ (χ.symm z₀))) _ _)
  have hlims : ∀ s, s < 0 → Tendsto (fun t => φ t (Θ (ι s))) atBot (𝓝 p) := fun s hs =>
    hE.mem_range_iff.1 ⟨_, (hΘs s hs).symm⟩
  have hlim0 : Tendsto (fun t => φ t (Θ (ι 0))) atBot (𝓝 q) := by
    simp [show ι 0 = (0 : Space n) by simp [ι], hΘ0, hq.exists_chart.choose_spec.flow_center hF hX]
  set S : Set (Space n) := ι '' Icc (-4) e₁
  have hSU : S ⊆ U₀ := by
    rintro _ ⟨s, hs, rfl⟩
    exact hιU s (hs.2.trans_lt hee)
  have hinj : InjOn Θ S := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩ h
    have hlimeq : ∀ {P Q : M}, Tendsto (fun t => φ t (Θ (ι s))) atBot (𝓝 P) →
        Tendsto (fun t => φ t (Θ (ι u))) atBot (𝓝 Q) → P = Q := fun hP hQ =>
      tendsto_nhds_unique (h ▸ hP) hQ
    have hse : s < e₂ := hs.2.trans_lt hee
    have hue : u < e₂ := hu.2.trans_lt hee
    rcases lt_trichotomy s 0 with hs0 | hs0 | hs0 <;>
      rcases lt_trichotomy u 0 with hu0 | hu0 | hu0
    · have := hE.injective ((hΘs s hs0).symm.trans (h.trans (hΘs u hu0)))
      have e : sourceCoord s = sourceCoord u := by
        simpa [ι] using congrArg (fun w : Space n => w 0) this
      have hmono : StrictMonoOn sourceCoord (Iio 0) :=
        strictMonoOn_of_deriv_pos (convex_Iio _)
          (fun r hr => (sourceCoord_hasDerivAt hr).1.continuousAt.continuousWithinAt) fun r hr => by
            rw [interior_Iio] at hr
            rw [(sourceCoord_hasDerivAt hr).1.deriv]
            positivity
      rw [hmono.injOn hs0 hu0 e]
    · exact absurd (hlimeq (hlims s hs0) (hu0 ▸ hlim0)) hpq
    · exact absurd (hlimeq (hlims s hs0) (hlim u ⟨hu0, hue⟩)) hpp'.symm
    · exact absurd (hlimeq (hs0 ▸ hlim0) (hlims u hu0)) hpq.symm
    · rw [hs0, hu0]
    · exact absurd (hlimeq (hs0 ▸ hlim0) (hlim u ⟨hu0, hue⟩)) hp'q.symm
    · exact absurd (hlimeq (hlim s ⟨hs0, hse⟩) (hlims u hu0)) hpp'
    · exact absurd (hlimeq (hlim s ⟨hs0, hse⟩) (hu0 ▸ hlim0)) hp'q
    · have hO' : ∀ v, 0 < v → v < e₂ → ι (saddleCoord v) ∈ O := fun v hv hve => by
        have := hPO (ι v) (hιU v hve) (by simpa [ι] using hv.le)
        rwa [axisMap_single] at this
      have := hΨi (hO' s hs0 hse) (hO' u hu0 hue)
        ((hΘq s hs0.le).symm.trans (h.trans (hΘq u hu0.le)))
      have e : saddleCoord s = saddleCoord u := by
        simpa [ι] using congrArg (fun w : Space n => w 0) this
      rw [strictAntiOn_saddleCoord.injOn ⟨by linarith, hse.trans he21⟩
        ⟨by linarith, hue.trans he21⟩ e]
  obtain ⟨W, hW, hSW, hWi⟩ := hinj.exists_isOpen_superset
    (isCompact_Icc.image continuous_single_zero)
    (fun y hy => (hΘl y (hSU hy)).contMDiffAt.continuousAt)
    fun y hy => by
      obtain ⟨P, hyP, hPeq⟩ := hΘl y (hSU hy)
      exact ⟨P.source, P.open_source.mem_nhds hyP, (P.toPartialEquiv.injOn).congr hPeq.symm⟩
  set U := U₀ ∩ W
  have hU : IsOpen U := hU₀.inter hW
  let D := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn
    (I := 𝓡 (n + 1)) (J := 𝓡 (n + 1)) (n := ∞) (fun y : U => hΘl y y.2.1)
    (hWi.mono inter_subset_right) hU
  set e := D.symm.toOpenPartialHomeomorph
  have hsymm : ∀ y, e.symm y = Θ y := fun y => rfl
  have hι' : ∀ s ∈ Icc (-3) d, ι s ∈ U := fun s hs =>
    ⟨hιU s (by linarith [hs.2]), hSW ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩⟩
  refine ⟨e, a, d, ?_, by linarith, by linarith, hd1, fun s hs => hι' s hs, ?_, ?_, ?_,
    fun y hy => (show y ∈ U from hy).1.1.trans he21, fun y hy => ?_⟩
  · exact e.mem_maximalAtlas_of_contMDiffOn D.symm.contMDiffOn_toFun D.symm.contMDiffOn_invFun
  · rw [hsymm, hΘs (-1) (by norm_num)]
    simp [ι, sourceCoord, hsingle0, hE.map_zero]
  · rw [hsymm, hΘ0]
  · rw [hsymm, hΘγ a ⟨by linarith, by linarith⟩]
    refine hT₀ _ ?_
    have hneg := saddleCoord_neg ⟨show 0 < a by linarith, ha1⟩
    rw [Real.log_le_iff_le_exp (div_pos_of_neg_of_neg hc₀ hneg), div_le_iff_of_neg hneg]
    have : exp T₀ * k = -c₀ := by
      simp only [k, abs_of_neg hc₀, exp_neg]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hak (exp_pos T₀).le]
  · change differential (𝓡 (n + 1)) (𝓡 (n + 1)) Θ y (tubeField y) = X (Θ y)
    have hyU : y ∈ U₀ := (show y ∈ U from hy).1
    rcases lt_or_ge (y 0) 0 with h | h
    · refine differential_comp_axisMap hF (hΘneg y h) (sourceCoord_hasDerivAt h).1
        (sourceCoord_hasDerivAt h).2
        ((hE.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp))
        ((Real.hasDerivAt_exp 0).smul_const (axisMap sourceCoord y)) (by simp)
        (Eventually.of_forall fun t => hE.map_exp_smul t _) ?_
      rw [Real.exp_zero, one_smul, sourceCoord_speed h.ne]
      rfl
    · have hs : y 0 ∈ Ioo (-1) 1 := ⟨by linarith, hyU.1.trans he21⟩
      refine differential_comp_axisMap hF (hΘnn y hyU h) (saddleCoord_hasDerivAt hs).1
        (saddleCoord_hasDerivAt hs).2
        ((hΨl _ (hPO y hyU h)).contMDiffAt.mdifferentiableAt (by simp))
        (hasDerivAt_linFlow (i := 1) _ 0) (linFlow_zero _) (hΨflow _ (hPO y hyU h)) ?_
      rw [saddleCoord_speed hs]
      exact velocity_axisMap _ _

end Canon
