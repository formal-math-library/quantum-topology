/-
Germs of bands changed in a coordinate window along the axis of a chart.
-/
import Canon.Lemmas.Skein.FlatChart
import Canon.Lemmas.Skein.GermLinkClass

/-!
# Bands changed in an axial window

Let the core of the band `h i₀` run, at the parameters `m + x`, `|x| < l`, along the first axis in
the coordinates of an injective chart `ψ : ℝ³ → M`.  A lift `G : ℝ × ℝ → ℝ³` of another band with
the same core, which is the old band for `r ≤ |x| < l`, gives a new germ of bands
(`Skein.AxisWindow.windowBand`), and a smooth family of such lifts a family of germs.  Along the
axis a lift is a germ exactly when its normal part (`Skein.AxisWindow.axisNormal`), the last two
coordinates of its transverse derivative, does not vanish.

## Main results

* `Skein.AxisWindow.isBandGerm_windowBand`: the changed band is a germ.
* `Skein.AxisWindow.linkClass_windowBand_eq`: lifts joined by a family with normal parts not
  vanishing give one class.
* `Skein.AxisWindow.axisNormal_shiftNormal`: adding a transverse field adds to the normal part.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.AxisWindow

open StripSurgery

/-! ### Normal parts along the axis -/

/-- The last two coordinates of the transverse derivative of `G` at the point `(x, 0)`. -/
def axisNormal (G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (x : ℝ) : ℝ × ℝ :=
  (fderiv ℝ G (x, 0) (0, 1) 1, fderiv ℝ G (x, 0) (0, 1) 2)

/-- The lift `G` with the transverse field `(0, δ x)` added. -/
def shiftNormal (G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (δ : ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  G p + p.2 • !₂[0, (δ p.1).1, (δ p.1).2]

/-- The vector turned by the angle `θ`, from the first axis towards the second. -/
def turnVec (θ : ℝ) (N : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * N.1 - Real.sin θ * N.2, Real.sin θ * N.1 + Real.cos θ * N.2)

theorem turnVec_zero (N : ℝ × ℝ) : turnVec 0 N = N := by
  simp [turnVec]

theorem turnVec_int_mul_two_pi (k : ℤ) (N : ℝ × ℝ) : turnVec (k * (2 * Real.pi)) N = N := by
  have h := Real.sin_int_mul_pi (2 * k)
  rw [show ((2 * k : ℤ) : ℝ) * Real.pi = k * (2 * Real.pi) by push_cast; ring] at h
  simp [turnVec, Real.cos_int_mul_two_pi k, h]

/-- Turning and scaling do not make a vector vanish. -/
theorem turnVec_ne_zero (θ : ℝ) {N : ℝ × ℝ} (hN : N ≠ 0) : turnVec θ N ≠ 0 := by
  intro h
  apply hN
  obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 h
  have hcs := Real.cos_sq_add_sin_sq θ
  refine Prod.ext ?_ ?_
  · change N.1 = 0
    linear_combination Real.cos θ * e1 + Real.sin θ * e2 - N.1 * hcs
  · change N.2 = 0
    linear_combination -Real.sin θ * e1 + Real.cos θ * e2 - N.2 * hcs

variable {G G' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The transverse derivative as a derivative of a curve. -/
theorem hasDerivAt_transverse (hG : ContDiff ℝ ∞ G) (x : ℝ) :
    HasDerivAt (fun s => G (x, s)) (fderiv ℝ G (x, 0) (0, 1)) 0 :=
  (hG.differentiable (by simp) (x, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ)))

/-- The normal part is smooth. -/
theorem contDiff_axisNormal (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (axisNormal G) := by
  have h : ContDiff ℝ ∞ fun x : ℝ => fderiv ℝ G (x, 0) (0, 1) :=
    ((hG.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  exact (contDiff_euclidean.1 h 1).prodMk (contDiff_euclidean.1 h 2)

/-- A transverse field added is smooth. -/
theorem contDiff_shiftNormal (hG : ContDiff ℝ ∞ G) {δ : ℝ → ℝ × ℝ} (hδ : ContDiff ℝ ∞ δ) :
    ContDiff ℝ ∞ (shiftNormal G δ) := by
  refine hG.add (contDiff_snd.smul ?_)
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const
  · exact (hδ.comp contDiff_fst).fst
  · exact (hδ.comp contDiff_fst).snd

/-- A transverse field does not move the axis. -/
theorem shiftNormal_axis (G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (δ : ℝ → ℝ × ℝ) (x : ℝ) :
    shiftNormal G δ (x, 0) = G (x, 0) := by
  simp [shiftNormal]

/-- Where the field vanishes the lift is not changed. -/
theorem shiftNormal_of_eq_zero (G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) {δ : ℝ → ℝ × ℝ} {x : ℝ}
    (h : δ x = 0) (s : ℝ) : shiftNormal G δ (x, s) = G (x, s) := by
  have e : (!₂[(0 : ℝ), (δ x).1, (δ x).2] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext k
    fin_cases k <;> simp [h]
  simp [shiftNormal, e]

/-- A transverse field adds to the normal part. -/
theorem axisNormal_shiftNormal (hG : ContDiff ℝ ∞ G) {δ : ℝ → ℝ × ℝ} (hδ : ContDiff ℝ ∞ δ)
    (x : ℝ) : axisNormal (shiftNormal G δ) x = axisNormal G x + δ x := by
  have h1 := hasDerivAt_transverse (contDiff_shiftNormal hG hδ) x
  have h2 := (hasDerivAt_transverse hG x).add ((hasDerivAt_id' (0 : ℝ)).smul_const
    (!₂[0, (δ x).1, (δ x).2] : EuclideanSpace ℝ (Fin 3)))
  have e := h1.unique h2
  refine Prod.ext ?_ ?_
  · simpa [axisNormal] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
  · simpa [axisNormal] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e

/-- The normal part of a combination of two lifts. -/
theorem axisNormal_add_smul_sub (hG : ContDiff ℝ ∞ G) (hG' : ContDiff ℝ ∞ G') {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    axisNormal (fun p => G p + v p.1 • (G' p - G p)) x =
      axisNormal G x + v x • (axisNormal G' x - axisNormal G x) := by
  have hsum : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p + v p.1 • (G' p - G p) :=
    hG.add ((hv.comp contDiff_fst).smul (hG'.sub hG))
  have h1 := hasDerivAt_transverse hsum x
  have h2 := (hasDerivAt_transverse hG x).add
    (((hasDerivAt_transverse hG' x).sub (hasDerivAt_transverse hG x)).const_smul (v x))
  have e := h1.unique h2
  refine Prod.ext ?_ ?_
  · simpa [axisNormal] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) e
  · simpa [axisNormal] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) e

/-- A lift of the axis whose normal part does not vanish is immersed along it. -/
theorem injective_fderiv_of_axis (hG : ContDiff ℝ ∞ G) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    {l x : ℝ} (hx : |x| < l) (haxis : ∀ y, |y| < l → G (y, 0) = !₂[κ y, 0, 0])
    (hκ' : deriv κ x ≠ 0) (hN : axisNormal G x ≠ 0) :
    Function.Injective (fderiv ℝ G (x, 0)) := by
  have h1 : HasDerivAt (fun y => G (y, 0)) (fderiv ℝ G (x, 0) (1, 0)) x :=
    (hG.differentiable (by simp) (x, 0)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))
  have hκd : HasDerivAt κ (deriv κ x) x := (hκ.differentiable (by simp) x).hasDerivAt
  have hev : (fun y => G (y, 0)) =ᶠ[𝓝 x]
      fun y => κ y • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    rw [haxis y hy]
    ext k
    fin_cases k <;> simp
  have e := h1.unique ((hκd.smul_const _).congr_of_eventuallyEq hev)
  rw [injective_iff_map_eq_zero]
  rintro ⟨v₁, v₂⟩ hv
  have hsplit : ((v₁, v₂) : ℝ × ℝ) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hsplit, map_add, map_smul, map_smul, e] at hv
  have c0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
  have c1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
  have c2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply,
    smul_eq_mul] at c0 c1 c2
  have hv2 : v₂ = 0 := by
    by_contra h2
    apply hN
    refine Prod.ext ?_ ?_
    · change fderiv ℝ G (x, 0) (0, 1) 1 = 0
      simpa [h2] using c1
    · change fderiv ℝ G (x, 0) (0, 1) 2 = 0
      simpa [h2] using c2
  subst hv2
  have hv1 : v₁ = 0 := by simpa [hκ'] using c0
  rw [hv1]
  rfl

/-! ### The window coordinate of unit speed -/

theorem coord_one (m τ : ℝ) : coord m 1 τ = τ - m - round (τ - m) := by
  simp [coord]

/-- The coordinates at two speeds. -/
theorem coord_eq_div (m c τ : ℝ) : coord m c τ = coord m 1 τ / c := by
  simp [coord]

theorem abs_coord_one_le (m τ : ℝ) : |coord m 1 τ| ≤ 1 / 2 := by
  rw [coord_one]
  exact abs_sub_round (τ - m)

/-- Inside the window the coordinate is a translation near the point. -/
theorem eventually_coord_one_eq {m τ : ℝ} (h : |coord m 1 τ| < 1 / 2) :
    ∀ᶠ τ' in 𝓝 τ, coord m 1 τ' = τ' - (m + round (τ - m)) := by
  rw [coord_one] at h
  have hev : ∀ᶠ x in 𝓝 (τ - m), round x = round (τ - m) := eventually_round_eq h
  have hcont : ContinuousAt (fun τ' : ℝ => τ' - m) τ := by fun_prop
  filter_upwards [hcont.eventually hev] with τ' hτ'
  rw [coord_one, hτ']
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {h : Fin n → ℝ × ℝ → M} {i₀ : Fin n} {m r l : ℝ}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {o : Manifold.Orientation I M}

/-- The band `h i₀` replaced by `ψ ∘ G` at the parameters within `r` of `m` modulo one. -/
def windowBand (h : Fin n → ℝ × ℝ → M) (i₀ : Fin n) (m r : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n)
    (p : ℝ × ℝ) : M :=
  open Classical in
  if i = i₀ ∧ |coord m 1 p.1| ≤ r then ψ (G (coord m 1 p.1, p.2)) else h i p

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
theorem windowBand_of_ne {i : Fin n} (hi : i ≠ i₀) : windowBand h i₀ m r ψ G i = h i :=
  funext fun _ => if_neg fun hh => hi hh.1

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
theorem windowBand_of_gt {i : Fin n} {τ : ℝ} (hτ : r < |coord m 1 τ|) (s : ℝ) :
    windowBand h i₀ m r ψ G i (τ, s) = h i (τ, s) :=
  if_neg fun hh => (not_le.2 hτ) hh.2

omit [IsManifold I ∞ M] in
/-- Near a parameter of the window the band read from the middle is the band. -/
theorem apply_middle (hh : IsBandGerm I h) (i : Fin n) (τ s : ℝ) :
    h i (m + coord m 1 τ, s) = h i (τ, s) := by
  rw [coord_one, show m + (τ - m - (round (τ - m) : ℝ)) = τ + ((-round (τ - m) : ℤ) : ℝ) by
    push_cast; ring]
  exact apply_add_int_of_periodic (hh.2.1 i) _ τ s

omit [IsManifold I ∞ M] in
/-- For a lift agreeing with the band outside `r`, the window band is the image of the lift on
the whole window. -/
theorem windowBand_of_lt (hh : IsBandGerm I h)
    (hagree : ∀ x, r ≤ |x| → |x| < l → ∀ s, ψ (G (x, s)) = h i₀ (m + x, s)) {τ : ℝ}
    (hτ : |coord m 1 τ| < l) (s : ℝ) :
    windowBand h i₀ m r ψ G i₀ (τ, s) = ψ (G (coord m 1 τ, s)) := by
  by_cases hr : |coord m 1 τ| ≤ r
  · exact if_pos ⟨rfl, hr⟩
  · rw [windowBand_of_gt (not_le.1 hr), hagree _ (not_le.1 hr).le hτ s, apply_middle hh]

omit [IsManifold I ∞ M] in
/-- A lift of the band itself changes nothing. -/
theorem windowBand_self (hh : IsBandGerm I h)
    (hlift : ∀ x, |x| ≤ r → ∀ s, ψ (G (x, s)) = h i₀ (m + x, s)) :
    windowBand h i₀ m r ψ G = h := by
  funext i p
  unfold windowBand
  split_ifs with hc
  · obtain ⟨rfl, hc⟩ := hc
    rw [hlift _ hc, apply_middle hh]
  · rfl

omit [IsManifold I ∞ M] in
/-- A smooth family of lifts gives a smooth family of bands. -/
theorem contMDiff_windowBand (hh : IsBandGerm I h)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hrl : r < l) (hl : l ≤ 1 / 2)
    {Γ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Γ q.1 q.2)
    (hagree : ∀ u x, r ≤ |x| → |x| < l → ∀ s, ψ (Γ u (x, s)) = h i₀ (m + x, s)) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => windowBand h i₀ m r ψ (Γ q.1) i q.2 := by
  have hhi : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => h i q.2 :=
    (hh.1 i).comp contDiff_snd.contMDiff
  by_cases hi : i = i₀
  · subst hi
    have hcont : Continuous fun q : ℝ × ℝ × ℝ => |coord m 1 q.2.1| :=
      (continuous_abs_coord m).comp (continuous_fst.comp continuous_snd)
    intro q₀
    by_cases hq : |coord m 1 q₀.2.1| < l
    · have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀,
          coord m 1 q.2.1 = q.2.1 - (m + round (q₀.2.1 - m)) :=
        ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) q₀)).eventually
          (eventually_coord_one_eq (hq.trans_le hl))
      have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
          Γ q.1 (q.2.1 - (m + round (q₀.2.1 - m)), q.2.2) :=
        hΓ.comp (contDiff_fst.prodMk ((contDiff_snd.fst.sub contDiff_const).prodMk
          contDiff_snd.snd))
      refine ((hψ.comp hsm.contMDiff) q₀).congr_of_eventuallyEq ?_
      filter_upwards [hev, hcont.continuousAt.eventually (gt_mem_nhds hq)] with q h1 h2
      rw [show q.2 = (q.2.1, q.2.2) from rfl,
        windowBand_of_lt hh (hagree q.1) h2, h1]
      rfl
    · refine (hhi q₀).congr_of_eventuallyEq ?_
      filter_upwards [hcont.continuousAt.eventually
        (lt_mem_nhds (lt_of_lt_of_le hrl (not_lt.1 hq)))] with q h1
      rw [show q.2 = (q.2.1, q.2.2) from rfl, windowBand_of_gt h1]
  · simp only [windowBand_of_ne hi]
    exact hhi

omit [IsManifold I ∞ M] in
/-- Near a parameter inside the window the band is the translated lift. -/
theorem windowBand_eventuallyEq (hh : IsBandGerm I h) (hl : l ≤ 1 / 2)
    (hagree : ∀ x, r ≤ |x| → |x| < l → ∀ s, ψ (G (x, s)) = h i₀ (m + x, s)) {τ s : ℝ}
    (hτ : |coord m 1 τ| < l) :
    windowBand h i₀ m r ψ G i₀ =ᶠ[𝓝 (τ, s)]
      fun q : ℝ × ℝ => ψ (G ((q.1 - (m + round (τ - m))) / 1, 1 * q.2)) := by
  have hc : ContinuousAt (fun q : ℝ × ℝ => q.1) (τ, s) := by fun_prop
  filter_upwards [hc.eventually (eventually_coord_one_eq (hτ.trans_le hl)),
    ((continuous_abs_coord m).comp continuous_fst).continuousAt.eventually
      (gt_mem_nhds hτ)] with q h1 h2
  rw [show q = (q.1, q.2) from rfl, windowBand_of_lt hh hagree h2, h1]
  simp

/-- **A band changed in a window is a germ**, when the new lift has the same core and is immersed
along it. -/
theorem isBandGerm_windowBand (hh : IsBandGerm I h)
    (hψo : IsOrientedBall o ψ) (hrl : r < l) (hl : l ≤ 1 / 2) (hG : ContDiff ℝ ∞ G)
    (hagree : ∀ x, r ≤ |x| → |x| < l → ∀ s, ψ (G (x, s)) = h i₀ (m + x, s))
    (hcore : ∀ x, |x| ≤ r → ψ (G (x, 0)) = h i₀ (m + x, 0))
    (hinj : ∀ x, |x| ≤ r → Function.Injective (fderiv ℝ G (x, 0))) :
    IsBandGerm I (windowBand h i₀ m r ψ G) := by
  have hcore' : ∀ i τ, windowBand h i₀ m r ψ G i (τ, 0) = h i (τ, 0) := by
    intro i τ
    unfold windowBand
    split_ifs with hc
    · obtain ⟨rfl, hc⟩ := hc
      rw [hcore _ hc, apply_middle hh]
    · rfl
  refine ⟨fun i => ?_, fun i τ s => ?_, fun i τ => ?_, fun i j τ τ' he => ?_, fun i τ => ?_⟩
  · have h1 := contMDiff_windowBand hh hψo.1 hrl hl (Γ := fun _ => G)
      (hG.comp contDiff_snd) (fun _ => hagree) i
    exact h1.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contMDiff
  · unfold windowBand
    simp only [coord_add_one, hh.2.1]
  · by_cases hc : i = i₀ ∧ |coord m 1 τ| ≤ r
    · obtain ⟨rfl, hτ⟩ := hc
      rw [(windowBand_eventuallyEq hh hl hagree (hτ.trans_lt hrl)).mfderiv_eq]
      have hp : (((τ, (0 : ℝ)) : ℝ × ℝ).1 - (m + round (τ - m))) / 1 = coord m 1 τ := by
        rw [coord_one]
        ring
      have h1 := injective_fderiv_comp_affine (S := G) (a := m + round (τ - m)) (c := 1) (e := 1)
        one_ne_zero one_ne_zero (p := (τ, 0)) ((hG.differentiable (by simp)).differentiableAt)
        (by rw [hp]; simpa using hinj _ hτ)
      exact injective_mfderiv_comp_of_isOrientedBall hψo h1.1 h1.2
    · have hev : windowBand h i₀ m r ψ G i =ᶠ[𝓝 ((τ, 0) : ℝ × ℝ)] h i := by
        by_cases hi : i = i₀
        · subst hi
          filter_upwards [((continuous_abs_coord m).comp continuous_fst).continuousAt.eventually
            (lt_mem_nhds (not_le.1 fun hle => hc ⟨rfl, hle⟩))] with q hq
          exact windowBand_of_gt hq q.2
        · rw [windowBand_of_ne hi]
      rw [hev.mfderiv_eq]
      exact hh.2.2.1 i τ
  · rw [hcore', hcore'] at he
    exact hh.2.2.2.1 i j τ τ' he
  · rw [hcore']
    exact hh.2.2.2.2 i τ

/-- **Lifts joined through lifts with normal parts not vanishing give one class.** -/
theorem linkClass_windowBand_eq [T2Space M] (hh : IsBandGerm I h) (hψo : IsOrientedBall o ψ)
    (hrl : r < l) (hl : l ≤ 1 / 2) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκ' : ∀ x, |x| < l → 0 < deriv κ x)
    (hcore : ∀ x, |x| < l → ψ !₂[κ x, 0, 0] = h i₀ (m + x, 0))
    {Γ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Γ q.1 q.2)
    (haxis : ∀ u x, |x| < l → Γ u (x, 0) = !₂[κ x, 0, 0])
    (hagree : ∀ u x, r ≤ |x| → |x| < l → ∀ s, ψ (Γ u (x, s)) = h i₀ (m + x, s))
    (hN : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, |x| ≤ r → axisNormal (Γ u) x ≠ 0)
    (h0 : IsBandGerm I (windowBand h i₀ m r ψ (Γ 0)))
    (h1 : IsBandGerm I (windowBand h i₀ m r ψ (Γ 1))) :
    h0.linkClass = h1.linkClass := by
  have hΓu : ∀ u, ContDiff ℝ ∞ (Γ u) := fun u =>
    hΓ.comp ((contDiff_const (c := u)).prodMk contDiff_id)
  exact IsBandGerm.linkClass_eq_of_family (Φ := fun u => windowBand h i₀ m r ψ (Γ u))
    (contMDiff_windowBand hh hψo.1 hrl hl hΓ hagree) fun u hu =>
      isBandGerm_windowBand hh hψo hrl hl (hΓu u) (hagree u)
        (fun x hx => by rw [haxis u x (hx.trans_lt hrl), hcore x (hx.trans_lt hrl)])
        fun x hx => injective_fderiv_of_axis (hΓu u) hκ (hx.trans_lt hrl) (haxis u)
          (hκ' x (hx.trans_lt hrl)).ne' (hN u hu x hx)

end Skein.AxisWindow

end
