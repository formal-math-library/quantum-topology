/-
The Seifert fibration of Seifert blocks.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.Projection
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The Seifert fibration of Seifert blocks

The circles `φ ↦ pants (φ, z)` of Seifert blocks with positive multiplicities extend over the
three solid tori.  The base is the Riemann sphere: the disc of the pants is stretched onto the
plane, and the cores of the solid tori lie over `∞` and two finite points.  The cores are fibres
of the multiplicities of the blocks, all other fibres are regular.

## Main results

* `Manifold3.SeifertBlocks.exists_seifertFibration_tubes`: the fibration and four disjoint tubes.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Metric
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInvHomeomorph sphereInv_coe_of_ne
  sphereInv_zero)
open scoped Manifold ContDiff
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The stretch of the open disc of radius `4` onto the plane. -/
def stretch (z : ℂ) : ℂ := z / ((4 - ‖z‖ : ℝ) : ℂ)

/-- The stretch multiplies a point by a positive number. -/
theorem norm_stretch {z : ℂ} (hz : ‖z‖ < 4) : ‖stretch z‖ = ‖z‖ / (4 - ‖z‖) := by
  rw [stretch, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- The stretch is injective on the disc. -/
theorem stretch_inj {z z' : ℂ} (hz : ‖z‖ < 4) (hz' : ‖z'‖ < 4) (h : stretch z = stretch z') :
    z = z' := by
  have hn := congrArg norm h
  rw [norm_stretch hz, norm_stretch hz', div_eq_div_iff (by linarith) (by linarith)] at hn
  have he : ‖z‖ = ‖z'‖ := by linarith
  rw [stretch, stretch, he] at h
  exact (div_left_inj' (Complex.ofReal_ne_zero.2 (by linarith))).1 h

/-- The stretch is onto. -/
theorem exists_stretch_eq (v : ℂ) : ∃ z : ℂ, ‖z‖ < 4 ∧ stretch z = v := by
  have h0 : (0 : ℝ) < 1 + ‖v‖ := by positivity
  have hn : ‖((4 / (1 + ‖v‖) : ℝ) : ℂ) * v‖ = 4 / (1 + ‖v‖) * ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨((4 / (1 + ‖v‖) : ℝ) : ℂ) * v, ?_, ?_⟩
  · rw [hn, div_mul_eq_mul_div, div_lt_iff₀ h0]
    linarith
  · have h4 : 4 - 4 / (1 + ‖v‖) * ‖v‖ = 4 / (1 + ‖v‖) := by field_simp; ring
    rw [stretch, hn, h4, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by positivity))]

/-- The stretch is continuous on the disc. -/
theorem continuousOn_stretch : ContinuousOn stretch (ball 0 4) :=
  continuousOn_id.div (Complex.continuous_ofReal.comp (continuous_const.sub continuous_norm)
    |>.continuousOn) fun z hz => by
    exact Complex.ofReal_ne_zero.2 (sub_pos.2 (mem_ball_zero_iff.1 hz)).ne'

/-- The radial profiles of the three ends, as functions of `r = e^u`. -/
def endProfile : Fin 3 → ℝ → ℝ :=
  ![fun r => (4 - 4 * √((1 + r ^ 2) / (1 + 7 * r ^ 2))) / (4 * √((1 + r ^ 2) / (1 + 7 * r ^ 2))),
    fun r => r / (2 * √(2 * (1 + r ^ 2))), fun r => r / (2 * √(2 * (1 + r ^ 2)))]

/-- The point of the sphere with the coordinate `w` about the `i`-th end. -/
def endPoint : Fin 3 → ℂ → OnePoint ℂ :=
  ![fun w => sphereInv (w : OnePoint ℂ), fun w => ((stretch w : ℂ) : OnePoint ℂ),
    fun w => ((stretch (((3 / 4 : ℝ) : ℂ) + w) : ℂ) : OnePoint ℂ)]

/-- The profiles vanish at zero. -/
theorem endProfile_zero (i : Fin 3) : endProfile i 0 = 0 := by
  fin_cases i <;> simp [endProfile]

/-- The profiles are continuous. -/
theorem continuous_endProfile (i : Fin 3) : Continuous (endProfile i) := by
  have hinner : Continuous fun r : ℝ => r / (2 * √(2 * (1 + r ^ 2))) :=
    continuous_id.div (by fun_prop) fun r => by positivity
  have hq : Continuous fun r : ℝ => (1 + r ^ 2) / (1 + 7 * r ^ 2) :=
    (by fun_prop : Continuous fun r : ℝ => 1 + r ^ 2).div (by fun_prop) fun r => by positivity
  fin_cases i
  · refine Continuous.div ?_ ?_ (fun r => by positivity) <;> fun_prop
  · exact hinner
  · exact hinner

/-- The inner profiles stay below `3/8`; all profiles are non-negative at non-negative numbers. -/
theorem endProfile_mem (i : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ endProfile i r ∧ (i ≠ 0 → endProfile i r < 3 / 8) := by
  have hi : 0 ≤ r / (2 * √(2 * (1 + r ^ 2))) ∧ r / (2 * √(2 * (1 + r ^ 2))) < 3 / 8 := by
    refine ⟨by positivity, ?_⟩
    have h2 : 4 / 3 * r < √(2 * (1 + r ^ 2)) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  fin_cases i
  · refine ⟨?_, fun h => absurd rfl h⟩
    show 0 ≤ (4 - _) / _
    refine div_nonneg ?_ (by positivity)
    have : √((1 + r ^ 2) / (1 + 7 * r ^ 2)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by positivity)]
      nlinarith
    linarith
  · exact ⟨hi.1, fun _ => hi.2⟩
  · exact ⟨hi.1, fun _ => hi.2⟩

/-- The profiles are injective on the non-negative numbers. -/
theorem endProfile_inj (i : Fin 3) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : endProfile i r = endProfile i r') : r = r' := by
  refine (sq_eq_sq₀ hr hr').1 ?_
  have hinner : r / (2 * √(2 * (1 + r ^ 2))) = r' / (2 * √(2 * (1 + r' ^ 2))) →
      r ^ 2 = r' ^ 2 := fun h => by
    have h2 := congrArg (fun x => x ^ 2) h
    simp only [div_pow, mul_pow, Real.sq_sqrt (show 0 ≤ 2 * (1 + r ^ 2) by positivity),
      Real.sq_sqrt (show 0 ≤ 2 * (1 + r' ^ 2) by positivity)] at h2
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    nlinarith
  fin_cases i
  · have key : ∀ a c : ℝ, 0 < a → 0 < c → (4 - 4 * a) / (4 * a) = (4 - 4 * c) / (4 * c) → a = c :=
      fun a c ha hc h => by
        rw [div_eq_div_iff (by linarith) (by linarith)] at h
        nlinarith
    have h2 := congrArg (fun x => x ^ 2) (key _ _ (by positivity) (by positivity) h)
    simp only [Real.sq_sqrt (show 0 ≤ (1 + r ^ 2) / (1 + 7 * r ^ 2) by positivity),
      Real.sq_sqrt (show 0 ≤ (1 + r' ^ 2) / (1 + 7 * r' ^ 2) by positivity)] at h2
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    nlinarith
  · exact hinner h
  · exact hinner h

/-- The circles of the blocks in the coordinate about their end. -/
theorem endPoint_ring (i : Fin 3) (u χ : ℝ) :
    ((stretch (ring i u χ) : ℂ) : OnePoint ℂ) = endPoint i
      ((endProfile i (Real.exp u) : ℂ) * ((Circle.exp χ)⁻¹ : Circle)) := by
  have he : ((Circle.exp χ)⁻¹ : Circle) = Circle.exp (-χ) := (Circle.exp_neg χ).symm
  fin_cases i
  · obtain ⟨h1, h2⟩ := outerRadius_mem u
    set R := outerRadius u with hR
    have hp : endProfile 0 (Real.exp u) = (4 - R) / R := rfl
    have hn : ‖(R : ℂ) * Complex.exp ((χ : ℂ) * Complex.I)‖ = R :=
      norm_mul_exp (by linarith) χ
    show ((stretch ((R : ℂ) * Complex.exp ((χ : ℂ) * Complex.I)) : ℂ) : OnePoint ℂ) =
      sphereInv ((((endProfile 0 (Real.exp u) : ℝ) : ℂ) * ((Circle.exp χ)⁻¹ : Circle) : ℂ) :
        OnePoint ℂ)
    rw [hp, sphereInv_coe_of_ne (mul_ne_zero (Complex.ofReal_ne_zero.2
      (div_ne_zero (by linarith) (by linarith))) (Circle.coe_ne_zero _)), stretch, hn, mul_inv,
      Circle.coe_inv, inv_inv, Circle.coe_exp, Complex.ofReal_div, inv_div, div_mul_eq_mul_div]
  · show ((stretch _ : ℂ) : OnePoint ℂ) = ((stretch _ : ℂ) : OnePoint ℂ)
    rw [he, Circle.coe_exp, Complex.ofReal_neg]
    rfl
  · show ((stretch _ : ℂ) : OnePoint ℂ) = ((stretch (_ + _) : ℂ) : OnePoint ℂ)
    rw [he, Circle.coe_exp, Complex.ofReal_neg]
    rfl

/-- The coordinate about an end of the point over `ζ`, for the multiplicity `n`. -/
def endCoord (i : Fin 3) (n : ℕ) (ζ : ℂ) : ℂ :=
  (endProfile i (‖ζ‖ ^ (n : ℝ)⁻¹) : ℂ) * ((dir ζ)⁻¹ : Circle)

/-- The norm of the coordinate about an end. -/
theorem norm_endCoord (i : Fin 3) (n : ℕ) (ζ : ℂ) :
    ‖endCoord i n ζ‖ = endProfile i (‖ζ‖ ^ (n : ℝ)⁻¹) := by
  rw [endCoord, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (endProfile_mem i (by positivity)).1]

/-- The coordinate about an end is continuous. -/
theorem continuous_endCoord (i : Fin 3) {n : ℕ} (hn : n ≠ 0) :
    Continuous (endCoord i n) := by
  have hc : Continuous fun ζ : ℂ => endProfile i (‖ζ‖ ^ (n : ℝ)⁻¹) :=
    (continuous_endProfile i).comp
      (continuous_norm.rpow_const fun _ => Or.inr (by positivity))
  refine continuous_iff_continuousAt.2 fun ζ => ?_
  rcases eq_or_ne ζ 0 with rfl | hζ
  · have h0 : endCoord i n 0 = 0 := by
      simp [endCoord, endProfile_zero, Real.zero_rpow (show ((n : ℝ))⁻¹ ≠ 0 by positivity)]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun w => (norm_endCoord i n w).le) ?_
    simpa [endProfile_zero, Real.zero_rpow (show ((n : ℝ))⁻¹ ≠ 0 by positivity)] using
      hc.tendsto 0
  · exact (Complex.continuous_ofReal.continuousAt.comp hc.continuousAt).mul
      (continuous_circleCoe.continuousAt.comp
        ((continuousAt_id (x := ζ)).congr (Eventually.of_forall fun _ => rfl) |> fun _ =>
          (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hζ)).inv))

/-- The coordinate about an end is injective. -/
theorem endCoord_inj (i : Fin 3) {n : ℕ} (hn : n ≠ 0) : Function.Injective (endCoord i n) := by
  intro ζ ζ' h
  have h1 := congrArg norm h
  rw [norm_endCoord, norm_endCoord] at h1
  have h2 : ‖ζ‖ = ‖ζ'‖ := by
    have := congrArg (fun x : ℝ => x ^ n) (endProfile_inj i (by positivity) (by positivity) h1)
    simpa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn] using this
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simpa [eq_comm] using h2
  have hζ' : ζ' ≠ 0 := norm_pos_iff.1 (h2 ▸ norm_pos_iff.2 hζ)
  have hp : endProfile i (‖ζ‖ ^ (n : ℝ)⁻¹) ≠ 0 := fun h0 => by
    have h3 := endProfile_inj i (by positivity) le_rfl (h0.trans (endProfile_zero i).symm)
    exact hζ (norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) (by positivity)).1 h3))
  simp only [endCoord, h2] at h
  have h4 := inv_inj.1 (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h2 ▸ hp)) h))
  rw [← Jordan.norm_mul_dir hζ, ← Jordan.norm_mul_dir hζ', h2, h4]

/-- The points about an end, as maps of the plane of their coordinate. -/
theorem endPoint_continuous_inj (i : Fin 3) {n : ℕ} (hn : n ≠ 0) :
    Continuous (endPoint i ∘ endCoord i n) ∧
      Function.Injective (endPoint i ∘ endCoord i n) := by
  have h34 : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hsm : i ≠ 0 → ∀ ζ, ‖endCoord i n ζ‖ < 3 / 8 := fun hi ζ => by
    rw [norm_endCoord]
    exact (endProfile_mem i (by positivity)).2 hi
  have hc := continuous_endCoord i hn
  have hi' := endCoord_inj i hn
  fin_cases i
  · exact ⟨sphereInvHomeomorph.continuous.comp (OnePoint.continuous_coe.comp hc),
      sphereInvHomeomorph.injective.comp (OnePoint.coe_injective.comp hi')⟩
  · have hb : ∀ ζ, ‖endCoord 1 n ζ‖ < 4 := fun ζ => (hsm (by decide) ζ).trans (by norm_num)
    exact ⟨OnePoint.continuous_coe.comp (continuousOn_stretch.comp_continuous hc
        fun ζ => mem_ball_zero_iff.2 (hb ζ)),
      fun ζ ζ' h => hi' (stretch_inj (hb ζ) (hb ζ') (OnePoint.coe_injective h))⟩
  · have hb : ∀ ζ, ‖((3 / 4 : ℝ) : ℂ) + endCoord 2 n ζ‖ < 4 := fun ζ =>
      (norm_add_le _ _).trans_lt (by
        have h2 : ‖endCoord 2 n ζ‖ < 3 / 8 := hsm (by decide) ζ
        linarith [h34, h2])
    exact ⟨OnePoint.continuous_coe.comp (continuousOn_stretch.comp_continuous
        (continuous_const.add hc) fun ζ => mem_ball_zero_iff.2 (hb ζ)),
      fun ζ ζ' h => hi' (add_left_cancel
        (stretch_inj (hb ζ) (hb ζ') (OnePoint.coe_injective h)))⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ}

open Classical in
/-- The projection of the blocks to the sphere. -/
def baseMap (B : SeifertBlocks o α β a b) (x : M) : OnePoint ℂ :=
  if h : ∃ φ, ∃ z ∈ domain, B.pants (φ, z) = x then (stretch h.choose_spec.choose : ℂ)
  else endPoint ((B.cover x).resolve_left h).choose 0

variable (B : SeifertBlocks o α β a b)

omit [T2Space M] [CompactSpace M] in
/-- The projection in the pants. -/
theorem baseMap_pants (φ : ℝ) {z : ℂ} (hz : z ∈ domain) :
    B.baseMap (B.pants (φ, z)) = (stretch z : ℂ) := by
  have h : ∃ φ', ∃ z' ∈ domain, B.pants (φ', z') = B.pants (φ, z) := ⟨φ, z, hz, rfl⟩
  rw [baseMap, dif_pos h]
  obtain ⟨hz', he⟩ := h.choose_spec.choose_spec
  rw [((B.pants_eq_iff _ _ _ _ hz' hz).1 he).1]

omit [T2Space M] [CompactSpace M] in
/-- The projection on the cores. -/
theorem baseMap_core (i : Fin 3) (t : ℝ) : B.baseMap (B.torus i (t, 0)) = endPoint i 0 := by
  have h : ¬∃ φ, ∃ z ∈ domain, B.pants (φ, z) = B.torus i (t, 0) :=
    fun ⟨φ, z, hz, he⟩ => B.torus_zero_ne i t φ z hz he.symm
  rw [baseMap, dif_neg h]
  obtain ⟨t', ht⟩ := ((B.cover (B.torus i (t, 0))).resolve_left h).choose_spec
  rw [((B.torus_eq_iff _ _ _ _ _ _).1 ht).1]

/-- The map of the open solid torus onto the `i`-th solid torus. -/
def openTorus (i : Fin 3) (x : ℂ × Circle) : M :=
  B.torus i (Complex.arg (x.2 : ℂ), x.1)

omit [T2Space M] [CompactSpace M] in
/-- It reads the real coordinate modulo the period. -/
theorem openTorus_exp (i : Fin 3) (w : ℂ) (t : ℝ) :
    B.openTorus i (w, Circle.exp t) = B.torus i (t, w) := by
  refine (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (Circle.exp_arg (Circle.exp t))
  exact ⟨m, by rw [hm]; ring⟩

omit [T2Space M] [CompactSpace M] in
/-- It is an open embedding. -/
theorem isOpenEmbedding_openTorus (i : Fin 3) : IsOpenEmbedding (B.openTorus i) := by
  refine isOpenEmbedding_of_injective ?_ fun x y h => ?_
  · have hq : IsOpenQuotientMap (Prod.map (id : ℂ → ℂ) Circle.exp) :=
      IsOpenQuotientMap.id.prodMap
        ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    refine hq.isQuotientMap.continuous_iff.2 ?_
    refine ((B.contMDiff_torus i).continuous.comp continuous_swap).congr fun x => ?_
    exact (B.openTorus_exp i x.1 x.2).symm
  · obtain ⟨-, hw, m, hm⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 h
    refine Prod.ext hw ?_
    rw [← Circle.exp_arg x.2, ← Circle.exp_arg y.2, Circle.exp_eq_exp]
    exact ⟨m, by linarith⟩

/-- A disc of the pants times the circle. -/
def openPants (z : ℂ) (ρ : ℝ) (x : ℂ × Circle) : M :=
  B.pants (Complex.arg (x.2 : ℂ), discMap z ρ x.1)

omit [T2Space M] [CompactSpace M] in
/-- It is an open embedding. -/
theorem isOpenEmbedding_openPants {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hsub : ball z ρ ⊆ domain) :
    IsOpenEmbedding (B.openPants z ρ) := by
  have hmem : ∀ w, discMap z ρ w ∈ domain := fun w => hsub (discMap_mem_ball z hρ w)
  refine isOpenEmbedding_of_injective ?_ fun x y h => ?_
  · have hq : IsOpenQuotientMap (Prod.map (id : ℂ → ℂ) Circle.exp) :=
      IsOpenQuotientMap.id.prodMap
        ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    refine hq.isQuotientMap.continuous_iff.2 ?_
    refine Continuous.congr (f := fun x : ℂ × ℝ => B.pants (x.2, discMap z ρ x.1)) ?_ fun x => ?_
    · exact B.contMDiffOn_pants.continuousOn.comp_continuous (continuous_snd.prodMk
        ((isOpenEmbedding_discMap z hρ).continuous.comp continuous_fst))
        fun x => ⟨mem_univ _, hmem _⟩
    · refine (B.pants_eq_iff _ _ _ _ (hmem _) (hmem _)).2 ⟨rfl, ?_⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
        (Circle.exp_arg (Circle.exp x.2)).symm
      exact ⟨m, by simp only [Prod.map_snd]; linarith⟩
  · obtain ⟨hw, m, hm⟩ := (B.pants_eq_iff _ _ _ _ (hmem _) (hmem _)).1 h
    refine Prod.ext ((isOpenEmbedding_discMap z hρ).injective hw) ?_
    rw [← Circle.exp_arg x.2, ← Circle.exp_arg y.2, Circle.exp_eq_exp]
    exact ⟨m, by linarith⟩

omit [T2Space M] [CompactSpace M] in
/-- The open solid tori lie over the ends. -/
theorem isTubeOver_openTorus (i : Fin 3) {n : ℕ} (hn : (n : ℤ) = β i) (hn0 : n ≠ 0) :
    IsTubeOver B.baseMap (-b i) n (B.openTorus i) (endPoint i ∘ endCoord i n) := by
  have hd : (α i : ℝ) * b i - (β i : ℝ) * a i = 1 := by exact_mod_cast B.det i
  obtain ⟨hjc, hji⟩ := endPoint_continuous_inj i hn0
  have hz0 : endCoord i n 0 = 0 := by
    simp [endCoord, endProfile_zero, Real.zero_rpow (show ((n : ℝ))⁻¹ ≠ 0 by positivity)]
  have hproj : ∀ (u θ t : ℝ),
      endPoint i (endCoord i n (tubeProj (-b i) n
        (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I), Circle.exp t))) =
      ((stretch (ring i u ((β i : ℝ) * θ + (b i : ℝ) * t)) : ℂ) : OnePoint ℂ) := by
    intro u θ t
    set χ : ℝ := (β i : ℝ) * θ + (b i : ℝ) * t with hχ
    have hp : tubeProj (-b i) n (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I), Circle.exp t) =
        ((Real.exp (n * u) : ℝ) : ℂ) * (Circle.exp χ : ℂ) := by
      rw [tubeProj, neg_neg, ← Circle.exp_zsmul, zsmul_eq_mul, Circle.coe_exp, Circle.coe_exp,
        ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
        hχ, ← hn]
      congr 1
      push_cast
      ring
    have hnorm : ‖tubeProj (-b i) n (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I), Circle.exp t)‖
        = Real.exp (n * u) := by
      rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Circle.norm_coe, mul_one]
    rw [endPoint_ring, endCoord, hnorm]
    congr 2
    · rw [← Real.exp_mul]
      congr 2
      field_simp
    · refine congrArg (fun c : Circle => ((c⁻¹ : Circle) : ℂ)) (Circle.ext ?_)
      rw [Jordan.coe_dir (by rw [← norm_ne_zero_iff, hnorm]; exact (Real.exp_pos _).ne'), hnorm,
        hp, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
  refine ⟨B.isOpenEmbedding_openTorus i, ?_, hn0, hji, fun x => ?_, fun y ζ hy => ?_⟩
  · exact ⟨-α i, -a i, by rw [hn]; linarith [B.det i]⟩
  · obtain ⟨w, v⟩ := x
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    rw [B.openTorus_exp]
    rcases eq_or_ne w 0 with rfl | hw
    · rw [B.baseMap_core, show tubeProj (-b i) n (0, Circle.exp t) = 0 from
        (tubeProj_eq_zero_iff hn0).2 rfl, Function.comp_apply, hz0]
    · obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, w = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) :=
        ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw]⟩
      rw [B.torus_exp, B.baseMap_pants _ (ring_mem_domain _ _ _), Function.comp_apply, hproj]
  · rcases B.cover y with ⟨φ, z, hz, rfl⟩ | ⟨k, t, rfl⟩
    · rw [B.baseMap_pants _ hz, Function.comp_apply] at hy
      rcases eq_or_ne ζ 0 with rfl | hζ
      · exfalso
        rw [hz0] at hy
        have hz' : ‖z‖ < 4 := mem_ball_zero_iff.1 hz.1
        fin_cases i
        · simp [endPoint] at hy
        · exact hz.2 (Or.inl (stretch_inj hz' (by simp) (OnePoint.coe_injective hy)))
        · exact hz.2 (Or.inr (stretch_inj hz' (by norm_num)
            (by simpa [endPoint] using OnePoint.coe_injective hy)))
      set u : ℝ := Real.log ‖ζ‖ / n
      set χ : ℝ := Complex.arg (dir ζ : ℂ)
      have hring : ring i u χ = z := by
        refine stretch_inj ?_ (mem_ball_zero_iff.1 hz.1) (OnePoint.coe_injective
          (Eq.trans ?_ hy.symm))
        · exact mem_ball_zero_iff.1 (ring_mem_domain i u χ).1
        · rw [endPoint_ring, endCoord]
          congr 3
          · rw [Real.rpow_def_of_pos (norm_pos_iff.2 hζ)]
            congr 1
          · exact congrArg (fun c : Circle => c⁻¹) (Circle.exp_arg (dir ζ))
      refine ⟨(Complex.exp ((u : ℂ) + (((b i : ℝ) * φ - (a i : ℝ) * χ : ℝ) : ℂ) * Complex.I),
        Circle.exp ((α i : ℝ) * χ - (β i : ℝ) * φ)), ?_⟩
      rw [B.openTorus_exp, B.torus_exp, ← hring]
      congr 2
      · linear_combination φ * hd
      · congr 1
        linear_combination χ * hd
    · rw [B.baseMap_core, Function.comp_apply] at hy
      obtain rfl : k = i := by
        by_contra hki
        have key : ∀ {w : ℂ}, ‖w‖ < 3 / 8 → stretch w ≠ stretch ((3 / 4 : ℝ) : ℂ) := by
          intro w hw h
          have := congrArg norm (stretch_inj (by linarith) (by norm_num) h)
          rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at this
          linarith
        have key' : ∀ {w : ℂ}, ‖w‖ < 3 / 8 → stretch (((3 / 4 : ℝ) : ℂ) + w) ≠ stretch 0 := by
          intro w hw h
          have h34 : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          have h0 := stretch_inj ((norm_add_le _ _).trans_lt (by linarith)) (by simp) h
          rw [add_eq_zero_iff_eq_neg] at h0
          rw [h0, norm_neg] at h34
          linarith
        have hsm : i ≠ 0 → ‖endCoord i n ζ‖ < 3 / 8 := fun hi => by
          rw [norm_endCoord]
          exact (endProfile_mem i (by positivity)).2 hi
        have hbig : i = 0 → ∀ c : ℂ, ‖c‖ ≤ 3 / 4 →
            sphereInv ((endCoord i n ζ : ℂ) : OnePoint ℂ) ≠ ((stretch c : ℂ) : OnePoint ℂ) := by
          rintro rfl c hc h
          rcases eq_or_ne ζ 0 with rfl | hζ
          · rw [hz0, sphereInv_zero] at h
            exact OnePoint.infty_ne_coe _ h
          have hne : endCoord 0 n ζ ≠ 0 := fun h0 =>
            hζ (endCoord_inj 0 hn0 (h0.trans hz0.symm))
          rw [sphereInv_coe_of_ne hne] at h
          set R := outerRadius (Real.log ‖ζ‖ / n)
          obtain ⟨h1, h2⟩ := outerRadius_mem (Real.log ‖ζ‖ / n)
          have hn' := congrArg norm (OnePoint.coe_injective h)
          rw [norm_inv, norm_endCoord, norm_stretch (by linarith), Real.rpow_def_of_pos
            (norm_pos_iff.2 hζ), show Real.log ‖ζ‖ * (n : ℝ)⁻¹ = Real.log ‖ζ‖ / n from rfl] at hn'
          change ((4 - R) / R)⁻¹ = _ at hn'
          rw [inv_div, div_eq_div_iff (by linarith) (by linarith)] at hn'
          linarith
        fin_cases i <;> fin_cases k <;> simp_all [endPoint]
        · exact hbig 0 (by norm_num) hy.symm
        · exact hbig ((3 / 4 : ℝ) : ℂ) (by norm_num) (by simpa using hy.symm)
        · exact key hsm (by simp)
        · exact key' hsm (by simp)
      exact ⟨(0, Circle.exp t), B.openTorus_exp k 0 t⟩

omit [T2Space M] [CompactSpace M] in
/-- Discs of the pants are tubes. -/
theorem isTubeOver_openPants {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hsub : ball z ρ ⊆ domain) :
    IsTubeOver B.baseMap 0 1 (B.openPants z ρ)
      fun w => ((stretch (discMap z ρ w) : ℂ) : OnePoint ℂ) := by
  have hmem : ∀ w, discMap z ρ w ∈ domain := fun w => hsub (discMap_mem_ball z hρ w)
  have h4 : ∀ {v : ℂ}, v ∈ domain → ‖v‖ < 4 := fun hv => mem_ball_zero_iff.1 hv.1
  refine ⟨B.isOpenEmbedding_openPants hρ hsub, by simpa using isCoprime_one_right, one_ne_zero,
    fun w w' h => (isOpenEmbedding_discMap z hρ).injective
      (stretch_inj (h4 (hmem w)) (h4 (hmem w')) (OnePoint.coe_injective h)),
    fun x => ?_, fun y ζ hy => ?_⟩
  · rw [openPants, B.baseMap_pants _ (hmem _)]
    simp [tubeProj]
  · rcases B.cover y with ⟨φ, v, hv, rfl⟩ | ⟨k, t, rfl⟩
    · rw [B.baseMap_pants _ hv] at hy
      obtain rfl := stretch_inj (h4 hv) (h4 (hmem ζ)) (OnePoint.coe_injective hy)
      refine ⟨(ζ, Circle.exp φ), (B.pants_eq_iff _ _ _ _ (hmem _) (hmem _)).2 ⟨rfl, ?_⟩⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
        (Circle.exp_arg (Circle.exp φ))
      exact ⟨m, by dsimp only; rw [hm]; ring⟩
    · rw [B.baseMap_core] at hy
      exfalso
      fin_cases k
      · simp [endPoint] at hy
      · exact (hmem ζ).2 (Or.inl (stretch_inj (h4 (hmem ζ)) (by simp)
          (OnePoint.coe_injective hy).symm))
      · exact (hmem ζ).2 (Or.inr (stretch_inj (h4 (hmem ζ)) (by norm_num)
          (by simpa [endPoint] using (OnePoint.coe_injective hy).symm)))

/-- **The fibration of the blocks.** Its base is the sphere; the cores of the solid tori are
fibres of the multiplicities `β i`, one further tube is regular, the four are disjoint, and
every fibre off the three cores is regular. -/
theorem exists_seifertFibration_tubes (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
    (hM : IsOrientableManifold M) :
    ∃ (S : SeifertFibration M) (V : Fin 4 → S.FibredTube),
      Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ) ∧ (V 0).α = 1 ∧
      (∀ i : Fin 3, ((V i.succ).α : ℤ) = β i) ∧
      Pairwise (fun i k => Disjoint (range (V i).toFun) (range (V k).toFun)) ∧
      ∀ x, (∀ i : Fin 3, x ∉ (V i.succ).core) → ∃ W : S.FibredTube, x ∈ W.core ∧ W.α = 1 := by
  choose n hn using fun i => Int.eq_ofNat_of_zero_le (hβ i).le
  have hn0 : ∀ i, n i ≠ 0 := fun i => by have := hβ i; have := hn i; omega
  have hT := fun i => B.isTubeOver_openTorus i (hn i).symm (hn0 i)
  have hP : ∀ z ∈ domain, ∃ ρ, 0 < ρ ∧ ball z ρ ⊆ domain := fun z hz =>
    Metric.isOpen_iff.1 isOpen_domain z hz
  have hz0 : ∀ i, endCoord i (n i) 0 = 0 := fun i => by
    have h := norm_endCoord i (n i) 0
    rw [norm_zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 (hn0 i))),
      endProfile_zero] at h
    exact norm_eq_zero.1 h
  have hloc : ∀ x, ∃ (k : ℤ) (m : ℕ) (φ : ℂ × Circle → M) (j : ℂ → OnePoint ℂ),
      IsTubeOver B.baseMap k m φ j ∧ Continuous j ∧ B.baseMap x = j 0 := fun x => by
    rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · obtain ⟨ρ, hρ, hsub⟩ := hP z hz
      refine ⟨0, 1, _, _, B.isTubeOver_openPants hρ hsub, ?_, ?_⟩
      · exact OnePoint.continuous_coe.comp (continuousOn_stretch.comp_continuous
          (isOpenEmbedding_discMap z hρ).continuous
          fun w => (hsub (discMap_mem_ball z hρ w)).1)
      · rw [B.baseMap_pants _ hz, discMap_zero]
    · exact ⟨_, _, _, _, hT i, (endPoint_continuous_inj i (hn0 i)).1,
        by rw [B.baseMap_core, Function.comp_apply, hz0]⟩
  have hΨc : Continuous B.baseMap := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨k, m, φ, j, hφ, hjc, hx⟩ := hloc x
    obtain ⟨w, rfl⟩ := hφ.exists_of_apply_eq_zero hx
    refine hφ.isOpenEmbedding.continuousAt_iff.1 ?_
    rw [show B.baseMap ∘ φ = j ∘ tubeProj k m from funext hφ.apply_eq]
    exact (hjc.comp continuous_tubeProj).continuousAt
  have hΨs : Function.Surjective B.baseMap := fun v => by
    rcases eq_or_ne v OnePoint.infty with rfl | hv
    · exact ⟨B.torus 0 (0, 0), by rw [B.baseMap_core]; simp [endPoint]⟩
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hv
    obtain ⟨z, hz, rfl⟩ := exists_stretch_eq w
    by_cases hd : z ∈ domain
    · exact ⟨B.pants (0, z), B.baseMap_pants 0 hd⟩
    · have : z = 0 ∨ z = ((3 / 4 : ℝ) : ℂ) := by
        simpa [domain, hz, or_iff_not_imp_left] using hd
      rcases this with rfl | rfl
      · exact ⟨B.torus 1 (0, 0), by rw [B.baseMap_core]; simp [endPoint]⟩
      · exact ⟨B.torus 2 (0, 0), by rw [B.baseMap_core]; simp [endPoint]⟩
  obtain ⟨S, hS, hquot⟩ := exists_seifertFibration_of_isTubeOver hM hΨc hΨs fun x => by
    obtain ⟨k, m, φ, j, hφ, -, hx⟩ := hloc x
    exact ⟨k, m, φ, j, hφ, hx⟩
  have h4 : ∀ {v : ℂ}, v ∈ domain → ‖v‖ < 4 := fun hv => mem_ball_zero_iff.1 hv.1
  have hI : ball Complex.I (1 / 10) ⊆ domain := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have h1 := norm_le_norm_add_norm_sub' w Complex.I
    have h2 := norm_le_norm_add_norm_sub Complex.I w
    rw [Complex.norm_I] at h1 h2
    refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
    rintro (rfl | rfl) <;>
      · refine absurd hw (not_lt.2 (le_trans ?_ (Complex.abs_im_le_norm _)))
        norm_num
  have hR := B.isTubeOver_openPants (by norm_num : (0 : ℝ) < 1 / 10) hI
  let V : Fin 4 → S.FibredTube := Fin.cases ((hR.isTube hS).toFibredTube one_pos)
    fun i => ((hT i).isTube hS).toFibredTube one_pos
  refine ⟨S, V, hquot, rfl, fun i => (hn i).symm, ?_, fun x hx => ?_⟩
  · have h34 : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    -- the four parts of the sphere
    let piece : Fin 4 → Set (OnePoint ℂ) := Fin.cases
      ((fun z => ((stretch z : ℂ) : OnePoint ℂ)) '' ball Complex.I (1 / 10))
      ![{v | ∀ z : ℂ, ‖z‖ < 4 → v = (stretch z : ℂ) → 3 / 2 < ‖z‖},
        (fun z => ((stretch z : ℂ) : OnePoint ℂ)) '' ball 0 (3 / 8),
        (fun z => ((stretch z : ℂ) : OnePoint ℂ)) '' ball ((3 / 4 : ℝ) : ℂ) (3 / 8)]
    have hpieces : ∀ i k, i ≠ k → Disjoint (piece i) (piece k) := by
      have hball : ∀ {c c' : ℂ} {r r' : ℝ}, r + r' ≤ ‖c - c'‖ → ‖c‖ + r ≤ 4 → ‖c'‖ + r' ≤ 4 →
          Disjoint ((fun z => ((stretch z : ℂ) : OnePoint ℂ)) '' ball c r)
            ((fun z => ((stretch z : ℂ) : OnePoint ℂ)) '' ball c' r') := by
        intro c c' r r' h hc hc'
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
        rw [mem_ball_iff_norm] at hz hw
        obtain rfl := stretch_inj (by linarith [norm_le_norm_add_norm_sub' w c'])
          (by linarith [norm_le_norm_add_norm_sub' z c]) (OnePoint.coe_injective e)
        have := norm_sub_le_norm_sub_add_norm_sub c w c'
        rw [norm_sub_rev c w] at this
        linarith
      have hout : ∀ {c : ℂ} {r : ℝ}, ‖c‖ + r ≤ 3 / 2 → Disjoint
          {v : OnePoint ℂ | ∀ z : ℂ, ‖z‖ < 4 → v = (stretch z : ℂ) → 3 / 2 < ‖z‖}
            ((fun z => ((stretch z : ℂ) : OnePoint ℂ)) '' ball c r) := by
        intro c r h
        refine disjoint_right.2 ?_
        rintro _ ⟨z, hz, rfl⟩ hv
        rw [mem_ball_iff_norm] at hz
        have hz' := norm_le_norm_add_norm_sub' z c
        linarith [hv z (by linarith) rfl]
      have hI0 : ‖Complex.I - 0‖ = 1 := by simp
      have hI3 : (1 : ℝ) ≤ ‖Complex.I - ((3 / 4 : ℝ) : ℂ)‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp
      have h03 : ‖(0 : ℂ) - ((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by rw [zero_sub, norm_neg, h34]
      have d01 : Disjoint (piece 0) (piece 1) := (hout (by norm_num)).symm
      have d02 : Disjoint (piece 0) (piece 2) :=
        hball (by rw [hI0]; norm_num) (by norm_num) (by norm_num)
      have d03 : Disjoint (piece 0) (piece 3) :=
        hball (by linarith) (by norm_num) (by rw [h34]; norm_num)
      have d12 : Disjoint (piece 1) (piece 2) := hout (by norm_num)
      have d13 : Disjoint (piece 1) (piece 3) := hout (by rw [h34]; norm_num)
      have d23 : Disjoint (piece 2) (piece 3) :=
        hball (by rw [h03]; norm_num) (by norm_num) (by rw [h34]; norm_num)
      intro i k hik
      fin_cases i <;> fin_cases k <;> first
        | exact absurd rfl hik | exact d01 | exact d02 | exact d03 | exact d12 | exact d13
        | exact d23 | exact d01.symm | exact d02.symm | exact d03.symm | exact d12.symm
        | exact d13.symm | exact d23.symm
    have hin : ∀ i (y : M), y ∈ range (V i).toFun → B.baseMap y ∈ piece i := by
      intro i
      cases i using Fin.cases with
      | zero =>
        rintro _ ⟨x, rfl⟩
        show B.baseMap (B.openPants _ _ _) ∈ _
        rw [hR.apply_eq]
        exact mem_image_of_mem _ (discMap_mem_ball _ (by norm_num) _)
      | succ i =>
        rintro _ ⟨x, rfl⟩
        show B.baseMap (B.openTorus i _) ∈ _
        rw [(hT i).apply_eq, Function.comp_apply]
        generalize tubeProj (-b i) (n i) _ = ζ
        have hsm : i ≠ 0 → ‖endCoord i (n i) ζ‖ < 3 / 8 := fun hi => by
          rw [norm_endCoord]
          exact (endProfile_mem i (by positivity)).2 hi
        fin_cases i
        · intro z hz hv
          rcases eq_or_ne ζ 0 with rfl | hζ
          · rw [hz0] at hv
            simp [endPoint] at hv
          have hpos : 0 < ‖ζ‖ ^ ((n 0 : ℕ) : ℝ)⁻¹ := Real.rpow_pos_of_pos (norm_pos_iff.2 hζ) _
          obtain ⟨u, hu⟩ : ∃ u, Real.exp u = ‖ζ‖ ^ ((n 0 : ℕ) : ℝ)⁻¹ :=
            ⟨_, Real.exp_log hpos⟩
          have hring := endPoint_ring 0 u (Complex.arg (dir ζ : ℂ))
          rw [Circle.exp_arg, hu] at hring
          obtain rfl := stretch_inj hz (h4 (ring_mem_domain 0 u _))
            (OnePoint.coe_injective (hv.symm.trans hring.symm))
          show 3 / 2 < ‖(outerRadius u : ℂ) * _‖
          rw [norm_mul_exp (by linarith [(outerRadius_mem u).1])]
          exact (outerRadius_mem u).1
        · exact mem_image_of_mem _ (mem_ball_zero_iff.2 (hsm (by decide)))
        · exact mem_image_of_mem _ (mem_ball_iff_norm.2 (by simpa using hsm (by decide)))
    intro i k hik
    exact disjoint_left.2 fun y hy hy' =>
      disjoint_left.1 (hpieces i k hik) (hin i y hy) (hin k y hy')
  · obtain ⟨φ, z, hz, rfl⟩ : ∃ φ, ∃ z ∈ domain, B.pants (φ, z) = x := by
      rcases B.cover x with h | ⟨i, t, rfl⟩
      · exact h
      · exact absurd (((hT i).mem_core_iff hS one_pos _).2
          (by rw [B.baseMap_core, Function.comp_apply, hz0])) (hx i)
    obtain ⟨ρ, hρ, hsub⟩ := hP z hz
    have h := B.isTubeOver_openPants hρ hsub
    refine ⟨(h.isTube hS).toFibredTube one_pos, (h.mem_core_iff hS one_pos _).2 ?_, rfl⟩
    rw [B.baseMap_pants _ hz, discMap_zero]

end Manifold3.SeifertBlocks
