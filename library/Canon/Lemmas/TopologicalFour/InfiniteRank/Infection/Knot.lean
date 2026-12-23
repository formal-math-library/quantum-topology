/-
The knot obtained by infection along an unknotted axis, with its zero-framed tube.
-/
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.Solvable.FramingLift
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.AxisChart

/-!
# The infected knot

Let `R` be a knot that misses the axis and `T₁` a tube of it that stays where `|w| < r |z| / 2`.
The map of the complement of the axis onto the tube `T₂` of `J` carries `R` to a knot and `T₁` to
a tube of it.  If both tubes are zero-framed, so is the image: a circle-valued map of the
complement of `R` continues over the exterior of `J` by a power of one of the complement of `J`.

## Main results

* `TopologicalFour.InfiniteRank.Infection.infectLink`,
  `TopologicalFour.InfiniteRank.Infection.infectTube`: the knot and its tube.
* `TopologicalFour.InfiniteRank.Infection.isZeroFramed_infectTube`: the framing.
-/

open Set Metric Function Filter Topology Knot Knot.SphereTube
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteRank.Infection

open CappedTube (Sphere₃ linkPoint)

variable {r : ℝ} {R J : Link (𝓡 3) Sphere₃ 1}

/-- The image of a knot off the axis. -/
def infectLink (T₂ : Tube J) (hr : r ≠ 0) (R : Link (𝓡 3) Sphere₃ 1)
    (hR : ∀ t, zCoord (R 0 t).1 ≠ 0) : Link (𝓡 3) Sphere₃ 1 where
  isManifold := R.isManifold
  t2Space := R.t2Space
  toFun _ t := infect T₂ r (R 0 t)
  contMDiff' _ t := (contMDiffAt_infect T₂ hr (hR t)).comp t (R.contMDiff 0 t)
  periodic' _ t := congrArg (infect T₂ r) (R.periodic 0 t)
  mfderiv_ne_zero' _ t := by
    intro h
    refine R.mfderiv_ne_zero 0 t (ContinuousLinearMap.ext fun v => ?_)
    have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => infect T₂ r (R 0 s)) t =
        (mfderiv (𝓡 3) (𝓡 3) (infect T₂ r) (R 0 t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (R 0) t) :=
      mfderiv_comp t ((contMDiffAt_infect T₂ hr (hR t)).mdifferentiableAt (by simp))
        ((R.contMDiff 0).mdifferentiable (by simp) t)
    rw [hc] at h
    refine mfderiv_infect_injective T₂ hr (hR t) ?_
    exact (DFunLike.congr_fun h v).trans (map_zero _).symm
  injective' i j s t h := ⟨Subsingleton.elim _ _,
    (R.injective (i := 0) (j := 0) (injOn_infect T₂ hr (hR s) (hR t) h)).2⟩

/-- The infected knot is the image of the knot. -/
theorem infectLink_apply (T₂ : Tube J) (hr : r ≠ 0) (hR : ∀ t, zCoord (R 0 t).1 ≠ 0) (i : Fin 1)
    (t : ℝ) : infectLink T₂ hr R hR i t = infect T₂ r (R 0 t) := rfl

/-- A tube of `R` that stays where `|w| < r |z| / 2` in the coordinates of the axis. -/
def IsNarrow (T₁ : Tube R) (r : ℝ) : Prop :=
  ∀ p, ‖wCoord (T₁ 0 p).1‖ < r / 2 * ‖zCoord (T₁ 0 p).1‖

/-- A narrow tube misses the axis. -/
theorem IsNarrow.zCoord_ne_zero {T₁ : Tube R} (h : IsNarrow T₁ r) (p : ℝ × ℂ) :
    zCoord (T₁ 0 p).1 ≠ 0 := fun e => by
  have := h p
  rw [e, norm_zero, mul_zero] at this
  exact this.not_ge (norm_nonneg _)

/-- The core of a narrow tube misses the axis. -/
theorem IsNarrow.knot {T₁ : Tube R} (h : IsNarrow T₁ r) (t : ℝ) : zCoord (R 0 t).1 ≠ 0 := by
  rw [← T₁.core 0 t]
  exact h.zCoord_ne_zero _

/-- A narrow tube lies in the coordinates with disc coordinate of modulus less than a half. -/
theorem IsNarrow.exists_axisChart_eq {T₁ : Tube R} (h : IsNarrow T₁ r) (hr : 0 < r) (p : ℝ × ℂ) :
    ∃ q : ℝ × ℂ, axisChart r q = T₁ 0 p ∧ ‖q.2‖ < 1 / 2 := by
  refine ⟨_, axisChart_arg hr.ne' (h.zCoord_ne_zero p), ?_⟩
  have hz := norm_pos_iff.2 (h.zCoord_ne_zero p)
  show ‖r⁻¹ • ‖zCoord (T₁ 0 p).1‖⁻¹ • wCoord (T₁ 0 p).1‖ < _
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
    abs_of_pos (inv_pos.2 hz), inv_mul_lt_iff₀ hr, inv_mul_lt_iff₀ hz]
  linarith [h p]

/-- The image of a narrow tube. -/
def infectTube (T₂ : Tube J) (hr : r ≠ 0) (T₁ : Tube R) (h : IsNarrow T₁ r) :
    Tube (infectLink T₂ hr R h.knot) where
  toFun i p := infect T₂ r (T₁ i p)
  contMDiff' i p := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (contMDiffAt_infect T₂ hr (h.zCoord_ne_zero p)).comp p (T₁.contMDiff 0 p)
  periodic' i t w := congrArg (infect T₂ r) (T₁.periodic i t w)
  mfderiv_injective' i p := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hc : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun q => infect T₂ r (T₁ 0 q)) p =
        (mfderiv (𝓡 3) (𝓡 3) (infect T₂ r) (T₁ 0 p)).comp
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T₁ 0) p) :=
      mfderiv_comp p ((contMDiffAt_infect T₂ hr (h.zCoord_ne_zero p)).mdifferentiableAt (by simp))
        ((T₁.contMDiff 0).mdifferentiable (by simp) p)
    rw [hc]
    exact fun u v e => T₁.mfderiv_injective 0 p (mfderiv_infect_injective T₂ hr
      (h.zCoord_ne_zero p) e)
  injective' i j s t w w' e := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact T₁.injective (injOn_infect T₂ hr (h.zCoord_ne_zero _) (h.zCoord_ne_zero _) e)
  core' i t := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrArg (infect T₂ r) (T₁.core 0 t)

/-- The tube of the infected knot is the image of the tube. -/
theorem infectTube_apply (T₂ : Tube J) (hr : r ≠ 0) (T₁ : Tube R) (h : IsNarrow T₁ r)
    (p : ℝ × ℂ) : infectTube T₂ hr T₁ h 0 p = infect T₂ r (T₁ 0 p) := rfl

/-- The coordinates of the complement of the axis as a tube of the great circle. -/
def axisTube (hr : r ≠ 0) : Tube greatCircle := (SphereTube.tube 0).scale r hr

/-- The tube of the great circle has the coordinates as its parametrization. -/
theorem axisTube_apply (hr : r ≠ 0) (p : ℝ × ℂ) : axisTube hr 0 p = axisChart r p := by
  show tubeMap 0 (p.1, (r : ℂ) * p.2) = tubeMap 0 (p.1, r • p.2)
  rw [Complex.real_smul]

/-- The boundary of the solid torus about the axis, by the parameters of the axis. -/
theorem linkPoint_eq_axisChart (hr : 0 < r) (t θ : ℝ) :
    linkPoint (Circle.exp θ) (r⁻¹ • Complex.exp (t * Complex.I)) =
      axisChart r (t, Complex.exp (θ * Complex.I)) := by
  have hn : ‖r⁻¹ • Complex.exp (t * Complex.I)‖ = r⁻¹ := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr)]
  have hs : Real.sqrt (1 + r⁻¹ ^ 2) = r⁻¹ * rho (t, r • Complex.exp (θ * Complex.I)) := by
    rw [rho, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hr,
      ← Real.sqrt_sq (inv_pos.2 hr).le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_pos.2 hr).le]
    congr 1
    field_simp
    ring
  refine CappedTube.coord_ext ?_ ?_
  · rw [CappedTube.zCoord_linkPoint, zCoord_axisChart, hn, hs, mul_inv, inv_inv, smul_smul,
      mul_right_comm, mul_inv_cancel₀ hr.ne', one_mul, Complex.real_smul]
  · rw [CappedTube.wCoord_linkPoint, wCoord_axisChart, hn, hs, mul_inv, inv_inv, smul_smul,
      Circle.coe_exp, mul_comm r]

/-- A circle-valued map of the complement of a zero-framed knot does not wind along the
parallel. -/
theorem periodic_lift_of_isZeroFramed {K : Link (𝓡 3) Sphere₃ 1} (T : Tube K)
    (hz : T.IsZeroFramed) (u : C(↥(range (K 0))ᶜ, Circle)) (F : C(ℝ × ℝ, ℝ))
    (hF : ∀ t s : ℝ, Circle.exp (F (t, s)) = u ⟨T 0 (t, Complex.exp (s * Complex.I)),
      T.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩) (t s : ℝ) :
    F (t + 2 * Real.pi, s) = F (t, s) := by
  obtain ⟨a, b, ha, hb⟩ := T.exists_periods_lift 0 u F hF
  obtain ⟨hp, -⟩ := T.winding_eq_of_lift 0 u F hF (a := a) (b := b) (by simpa using ha 0 0)
    (by simpa using hb 0 0)
  let Φ := Abelianization.lift ((Circle.fundamentalGroupEquiv
    (u (T.framingBase 0))).toMonoidHom.comp (FundamentalGroup.map u (T.framingBase 0)))
  have h1 : Φ (T.parallelHomology 0) = 1 := by rw [hz 0, map_one]
  simp only [Φ, Tube.parallelHomology, Abelianization.lift_apply_of, MonoidHom.coe_comp,
    comp_apply, MulEquiv.coe_toMonoidHom, hp] at h1
  have ha0 : a = 0 := by simpa using congrArg Multiplicative.toAdd h1
  simpa [ha0] using ha t s

/-- Near the axis a circle-valued map of the complement of `R` lifts along the boundary of the
solid torus, without winding along its meridian. -/
theorem exists_axis_lift (hr : 0 < r) {T₁ : Tube R} (h : IsNarrow T₁ r)
    (u : C(↥(range (R 0))ᶜ, Circle)) :
    ∃ (G : C(ℝ × ℝ, ℝ)) (d : ℤ), (∀ t θ, G (t + 2 * Real.pi, θ) = G (t, θ)) ∧
      (∀ t θ, G (t, θ + 2 * Real.pi) = G (t, θ) + d * (2 * Real.pi)) ∧
      ∀ t θ : ℝ, ∀ hx : axisChart r (t, Complex.exp (θ * Complex.I)) ∈ (range (R 0))ᶜ,
        Circle.exp (G (t, θ)) = u ⟨_, hx⟩ := by
  let c : ℂ → ℂ := fun ζ => (max 1 (r * ‖ζ‖))⁻¹ • ζ
  have hcc : Continuous c := by
    have hm : Continuous fun ζ : ℂ => max 1 (r * ‖ζ‖) := by fun_prop
    exact (hm.inv₀ fun ζ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id
  have hcn : ∀ ζ, r * ‖c ζ‖ ≤ 1 := fun ζ => by
    show r * ‖(max 1 (r * ‖ζ‖))⁻¹ • ζ‖ ≤ 1
    have hm : 0 < max 1 (r * ‖ζ‖) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm), mul_left_comm,
      inv_mul_le_iff₀ hm, mul_one]
    exact le_max_right _ _
  have key : ∀ (φ : Circle) (z : ℂ), r * ‖z‖ ≤ 1 → linkPoint φ z ∈ (range (R 0))ᶜ := by
    rintro φ z hz ⟨t, ht⟩
    have h1 := h (t, 0)
    rw [T₁.core, ht, CappedTube.zCoord_linkPoint, CappedTube.wCoord_linkPoint, norm_smul,
      norm_smul, Circle.norm_coe, mul_one] at h1
    have hpos : 0 < ‖(Real.sqrt (1 + ‖z‖ ^ 2))⁻¹‖ := by
      rw [Real.norm_eq_abs]; positivity
    nlinarith [norm_nonneg z]
  have hmem : ∀ p : ℝ × ℂ, linkPoint (Circle.exp p.1) (c p.2) ∈ (range (R 0))ᶜ := fun p =>
    key _ _ (hcn _)
  let g : C(ℝ × ℂ, Circle) := ⟨fun p => u ⟨_, hmem p⟩,
    u.continuous.comp (Continuous.subtype_mk (CappedTube.continuous_linkPoint'
      (Circle.exp.continuous.comp continuous_fst) (hcc.comp continuous_snd)) _)⟩
  obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_map_eq_one g (0, 0) fun α => by
    rw [Subsingleton.elim α 1, map_one]
  obtain ⟨d, hd⟩ := SumTubes.exists_forall_eq_add_int_mul_two_pi
    (f := fun p : ℝ × ℂ => F (p.1 + 2 * Real.pi, p.2)) (g := F) (by fun_prop) F.continuous
    fun p => by
      rw [hF, hF]
      refine congrArg u (Subtype.ext (congrArg (fun φ => linkPoint φ (c p.2)) ?_))
      exact Circle.exp_add_two_pi p.1
  refine ⟨⟨fun p => F (p.2, r⁻¹ • Complex.exp (p.1 * Complex.I)),
    F.continuous.comp (continuous_snd.prodMk (by fun_prop))⟩, d,
    fun t θ => ?_, fun t θ => hd (θ, _), fun t θ hx => ?_⟩
  · show F (θ, _) = F (θ, _)
    congr 3
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · refine (hF _).trans (congrArg u (Subtype.ext ?_))
    show linkPoint (Circle.exp θ) (c (r⁻¹ • Complex.exp (t * Complex.I))) = _
    have hc1 : c (r⁻¹ • Complex.exp (t * Complex.I)) = r⁻¹ • Complex.exp (t * Complex.I) := by
      show (max 1 (r * ‖r⁻¹ • Complex.exp (t * Complex.I)‖))⁻¹ • _ = _
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr), mul_inv_cancel₀ hr.ne', max_self, inv_one, one_smul]
    rw [hc1, linkPoint_eq_axisChart hr]

/-- A doubly periodic function on the plane descends to the torus. -/
theorem exists_torus_descend (H : C(ℝ × ℝ, ℝ)) (h1 : ∀ t s, H (t + 2 * Real.pi, s) = H (t, s))
    (h2 : ∀ t s, H (t, s + 2 * Real.pi) = H (t, s)) :
    ∃ H' : C(Circle × Circle, ℝ), ∀ t s, H' (Circle.exp t, Circle.exp s) = H (t, s) := by
  have hq : IsQuotientMap (Prod.map Circle.exp Circle.exp) :=
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap
      isLocalHomeomorph_circleExp.isOpenMap).isQuotientMap
      (Circle.exp.continuous.prodMap Circle.exp.continuous)
      (Surjective.prodMap (fun z => ⟨_, Circle.exp_arg z⟩) fun z => ⟨_, Circle.exp_arg z⟩)
  have hf : ∀ p q : ℝ × ℝ, Prod.map Circle.exp Circle.exp p = Prod.map Circle.exp Circle.exp q →
      H p = H q := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 e1
    obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 e2
    exact (Periodic.int_mul (f := fun x => H (x, s' + n * (2 * Real.pi))) (fun x => h1 x _)
      m t').trans (Periodic.int_mul (f := fun x => H (t', x)) (fun x => h2 t' x) n s')
  let q : C(ℝ × ℝ, Circle × Circle) :=
    ⟨Prod.map Circle.exp Circle.exp, Circle.exp.continuous.prodMap Circle.exp.continuous⟩
  refine ⟨IsQuotientMap.lift (f := q) hq H hf, fun t s => ?_⟩
  exact DFunLike.congr_fun (IsQuotientMap.lift_comp (f := q) hq H hf) (t, s)

/-- **The image tube is zero-framed.** -/
theorem isZeroFramed_infectTube (T₂ : Tube J) (hr : 0 < r) (T₁ : Tube R) (h : IsNarrow T₁ r)
    (hz₁ : T₁.IsZeroFramed) (hz₂ : T₂.IsZeroFramed) :
    (infectTube T₂ hr.ne' T₁ h).IsZeroFramed := by
  classical
  set L := infectLink T₂ hr.ne' R h.knot with hL
  set T := infectTube T₂ hr.ne' T₁ h with hT
  obtain ⟨u, F, hF, hFm⟩ := T₁.exists_circleMap_lift
  have hFp := periodic_lift_of_isZeroFramed T₁ hz₁ u F hF
  obtain ⟨v, G, hG, hGm⟩ := T₂.exists_circleMap_lift
  obtain ⟨b, hb, hGb⟩ : ∃ b : ℤ, b * b = 1 ∧
      ∀ t s, G (t, s + 2 * Real.pi) = G (t, s) + b * (2 * Real.pi) := by
    rcases hGm with hm | hm
    · exact ⟨1, one_mul 1, fun t s => by rw [hm]; simp⟩
    · exact ⟨-1, by norm_num, fun t s => by rw [hm]; push_cast; ring⟩
  have hGp := periodic_lift_of_isZeroFramed T₂ hz₂ v G hG
  obtain ⟨A, d, hAp, hAd, hA⟩ := exists_axis_lift hr h u
  obtain ⟨H, hH⟩ := exists_torus_descend
    ⟨fun p => A p - ((d * b : ℤ) : ℝ) * G p, by fun_prop⟩
    (fun t s => by show A _ - _ * G _ = A _ - _ * G _; rw [hAp, hGp])
    (fun t s => by
      show A _ - _ * G _ = A _ - _ * G _
      rw [hAd, hGb]
      have hbb : (b : ℝ) * b = 1 := by exact_mod_cast hb
      push_cast
      linear_combination -(d : ℝ) * (2 * Real.pi) * hbb)
  obtain ⟨E, hE⟩ := ContinuousMap.exists_extension T₂.isClosedEmbedding_framingTorus H
  have hLin : ∀ x, x ∈ range (L 0) → ∃ q : ℝ × ℂ, ‖q.2‖ < 1 / 2 ∧ x = T₂ 0 q := by
    rintro x ⟨t, rfl⟩
    obtain ⟨q, hq, hq'⟩ := h.exists_axisChart_eq hr (t, 0)
    refine ⟨q, hq', ?_⟩
    rw [← infect_axisChart T₂ hr.ne' q, hq, T₁.core]
    rfl
  have hextJ : ∀ x ∈ T₂.exterior, x ∉ range (J 0) := fun x hx ⟨t, ht⟩ => by
    rw [← ht, ← T₂.core 0 t] at hx
    have := T₂.apply_mem_exterior_iff.1 hx
    rw [norm_zero] at this
    exact absurd this (by norm_num)
  have hin : ∀ p, axisTube hr.ne' 0 p ∈ range (R 0) → T₂ 0 p ∈ range (L 0) := by
    rintro p ⟨t, ht⟩
    refine ⟨t, ?_⟩
    show infect T₂ r (R 0 t) = _
    rw [ht, axisTube_apply, infect_axisChart T₂ hr.ne']
  let X := ↥(range (L 0))ᶜ
  let σ := T₂.solidTorusMap 0
  have hσ : IsClosedEmbedding σ := T₂.isClosedEmbedding_solidTorusMap 0
  let U := (axisTube (r := r) hr.ne').solidTorusMap 0
  have hUσ : ∀ q, σ q ∉ range (L 0) → U q ∉ range (R 0) := fun q hq e => hq (hin _ e)
  let f₁ : {x : X // x.1 ∈ range σ} → Circle := fun x =>
    u ⟨U (hσ.isEmbedding.toHomeomorph.symm ⟨x.1.1, x.2⟩), hUσ _ (by
      rw [show σ (hσ.isEmbedding.toHomeomorph.symm ⟨x.1.1, x.2⟩) = x.1.1 from
        congrArg Subtype.val (hσ.isEmbedding.toHomeomorph.apply_symm_apply ⟨x.1.1, x.2⟩)]
      exact x.1.2)⟩
  have hf₁ : Continuous f₁ :=
    u.continuous.comp (Continuous.subtype_mk (((axisTube hr.ne').continuous_solidTorusMap 0).comp
      (hσ.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) _)
  let f₂ : {x : X // x.1 ∈ T₂.exterior} → Circle := fun x =>
    (v ⟨x.1.1, hextJ _ x.2⟩) ^ (d * b) * Circle.exp (E ⟨x.1.1, x.2⟩)
  have hf₂ : Continuous f₂ := by
    refine ((continuous_zpow (d * b)).comp (v.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).mul
      (Circle.exp.continuous.comp (E.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))
  have hagree : ∀ (x : X) (h₁ : x.1 ∈ range σ) (h₂ : x.1 ∈ T₂.exterior),
      f₁ ⟨x, h₁⟩ = f₂ ⟨x, h₂⟩ := by
    rintro ⟨x, hx⟩ h₁ h₂
    obtain ⟨⟨w, φ⟩, e : σ (w, φ) = x⟩ := h₁
    subst e
    have hw : ‖(w : ℂ)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 w.2) (T₂.apply_mem_exterior_iff.1 h₂)
    obtain ⟨θ, hθ⟩ := CappedTube.exists_eq_exp_of_norm_eq_one hw
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = φ := ⟨_, Circle.exp_arg φ⟩
    have e₀ : hσ.isEmbedding.toHomeomorph.symm ⟨σ (w, Circle.exp t), ⟨_, rfl⟩⟩ =
        (w, Circle.exp t) := hσ.isEmbedding.toHomeomorph.symm_apply_apply _
    have hxT : σ (w, Circle.exp t) = T₂ 0 (t, Complex.exp (θ * Complex.I)) :=
      (T₂.solidTorusMap_exp 0 w t).trans (by rw [hθ])
    have hxU : U (w, Circle.exp t) = axisChart r (t, Complex.exp (θ * Complex.I)) := by
      rw [← axisTube_apply hr.ne', ← hθ]
      exact (axisTube hr.ne').solidTorusMap_exp 0 w t
    have hm : axisChart r (t, Complex.exp (θ * Complex.I)) ∈ (range (R 0))ᶜ := by
      rw [← hxU]
      exact hUσ _ hx
    have l₁ : f₁ ⟨⟨σ (w, Circle.exp t), hx⟩, ⟨_, rfl⟩⟩ = Circle.exp (A (t, θ)) := by
      rw [hA t θ hm]
      exact congrArg u (Subtype.ext ((congrArg U e₀).trans hxU))
    have hV : v ⟨σ (w, Circle.exp t), hextJ _ h₂⟩ = Circle.exp (G (t, θ)) := by
      rw [hG]
      exact congrArg v (Subtype.ext hxT)
    have hEv : E ⟨σ (w, Circle.exp t), h₂⟩ = A (t, θ) - ((d * b : ℤ) : ℝ) * G (t, θ) := by
      rw [show (⟨σ (w, Circle.exp t), h₂⟩ : T₂.exterior) =
          T₂.framingTorus (Circle.exp t, Circle.exp θ) from Subtype.ext (hxT.trans
            ((T₂.framingTorus_exp t (Circle.exp θ)).trans
              (congrArg (fun z => T₂ 0 (t, z)) (Circle.coe_exp θ))).symm),
        show E (T₂.framingTorus (Circle.exp t, Circle.exp θ)) = H (Circle.exp t, Circle.exp θ)
          from DFunLike.congr_fun hE _, hH]
      rfl
    rw [l₁]
    show _ = _ ^ _ * Circle.exp _
    rw [hV, hEv, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul]
    congr 1
    ring
  let f : X → Circle := fun x =>
    if h₁ : x.1 ∈ range σ then f₁ ⟨x, h₁⟩ else
      if h₂ : x.1 ∈ T₂.exterior then f₂ ⟨x, h₂⟩ else 1
  have hcov : ∀ x : X, x.1 ∈ range σ ∨ x.1 ∈ T₂.exterior := fun x => by
    have hx : x.1 ∈ T₂.exterior ∪ T₂.closedTube := by
      rw [T₂.exterior_union_closedTube]; trivial
    rcases hx with hx | hx
    · exact Or.inr hx
    · rw [← T₂.iUnion_range_solidTorusMap] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [Subsingleton.elim i 0] at hi
      exact Or.inl hi
  have hfc : Continuous f := by
    have hc₁ : ContinuousOn f {x : X | x.1 ∈ range σ} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hf₁.congr fun x => ?_
      show f₁ _ = dite _ _ _
      rw [dif_pos (show x.1.1 ∈ range σ from x.2)]
    have hc₂ : ContinuousOn f {x : X | x.1 ∈ T₂.exterior} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hf₂.congr fun x => ?_
      show f₂ _ = dite _ _ _
      split_ifs with h₁ h₂
      · exact (hagree x.1 h₁ x.2).symm
      · rfl
      · exact absurd x.2 h₂
    rw [continuousOn_univ.symm]
    exact (hc₁.union_of_isClosed hc₂ (hσ.isClosed_range.preimage continuous_subtype_val)
      (T₂.isClosed_exterior.preimage continuous_subtype_val)).mono fun x _ => hcov x
  refine T.isZeroFramed_of_lift ⟨f, hfc⟩ F (fun t s => ?_) (by simpa using hFp 0 0) ?_
  · obtain ⟨q, hq, hq'⟩ := h.exists_axisChart_eq hr (t, Complex.exp (s * Complex.I))
    let w : closedBall (0 : ℂ) 1 := ⟨q.2, mem_closedBall_zero_iff.2 (by linarith)⟩
    have hx : T 0 (t, Complex.exp (s * Complex.I)) = σ (w, Circle.exp q.1) := by
      rw [hT, infectTube_apply, ← hq, infect_axisChart T₂ hr.ne']
      exact (T₂.solidTorusMap_exp 0 w q.1).symm
    have h₁ : T 0 (t, Complex.exp (s * Complex.I)) ∈ range σ := ⟨_, hx.symm⟩
    rw [hF]
    show _ = dite _ _ _
    rw [dif_pos h₁]
    refine congrArg u (Subtype.ext ?_)
    show _ = U _
    have e₀ : hσ.isEmbedding.toHomeomorph.symm ⟨_, h₁⟩ = (w, Circle.exp q.1) := by
      apply hσ.isEmbedding.toHomeomorph.injective
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext hx
    rw [e₀]
    show _ = (axisTube hr.ne').solidTorusMap 0 (w, Circle.exp q.1)
    rw [(axisTube hr.ne').solidTorusMap_exp 0 w q.1, axisTube_apply]
    exact hq.symm
  · rcases hFm with hm | hm
    · have := hm 0 0
      rw [zero_add] at this
      linarith [Real.pi_pos]
    · have := hm 0 0
      rw [zero_add] at this
      linarith [Real.pi_pos]

end TopologicalFour.InfiniteRank.Infection
