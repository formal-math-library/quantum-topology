/-
The multicurves of the torus, and the three loops whose intersection numbers determine them.
-/
import Canon.Lemmas.Checks.TorusSlopeCurve
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.TorusMeridianPants
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Topology.Separation.Connected

/-!
# The multicurves of the torus

A multicurve of the torus `Circle × Circle` consists of parallel curves of one slope `(p, q)`.
One of its components is isotopic to the linear curve of that slope; after a linear change of
coordinates it is a meridian, and the other components are made meridians one after the other, each
by an isotopy that is supported between the meridians next to it.

The curves of slope `(p, q)` are the sets on which `x.1 ^ (-q) * x.2 ^ p` is constant, so a set `W`
of `n` points of the circle gives `n` parallel curves `{x | x.1 ^ (-q) * x.2 ^ p ∈ W}`.  Their
intersection number with the curve of slope `(r, s)` is `n * |p * s - q * r|`, and the numbers for
the meridian, the longitude and the diagonal determine `n` and the slope.

## Main results

* `Surface.IsMulticurve.exists_ambientIsotopic_slope`: a multicurve of the torus is ambient isotopic
  to finitely many parallel curves of one slope.
* `Surface.geometricIntersection_torus_parallel`: the intersection numbers of parallel curves.
* `Surface.IsMulticurve.exists_geometricIntersection_torus`: the numbers of a multicurve with the
  meridian, the longitude and the diagonal are `|b|`, `|a|` and `|a - b|`, for some integers.
* `Surface.IsMulticurve.isotopicB_torus_of_geometricIntersection_eq`: these three numbers determine
  the multicurve up to isotopy.
* `Surface.isPantsDecomposition_and_isotopicB_torus`: the three loops as a list that begins with a
  pants decomposition.
-/

open Set Metric Topology Jordan Knot

namespace Surface

/-- The angle from `b` to `a` on the circle is smaller than the angle from `b` to another point `c`,
if it is not larger than the angle from `c` to `a`. -/
theorem arg_neg_div_lt_of_le {a b c : Circle} (hca : c ≠ a) (hbc : b ≠ c)
    (h : Complex.arg (-((a / b : Circle) : ℂ)) ≤ Complex.arg (-((a / c : Circle) : ℂ))) :
    Complex.arg (-((a / b : Circle) : ℂ)) < Complex.arg (-((c / b : Circle) : ℂ)) := by
  have hmul : Circle.exp ((Complex.arg (-((c / b : Circle) : ℂ)) + Real.pi) +
      (Complex.arg (-((a / c : Circle) : ℂ)) + Real.pi)) =
      Circle.exp (Complex.arg (-((a / b : Circle) : ℂ)) + Real.pi) := by
    rw [Circle.exp_add, exp_arg_neg_add_pi, exp_arg_neg_add_pi, exp_arg_neg_add_pi]
    exact div_mul_div_cancel' c b a
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hmul
  have h1 := Complex.neg_pi_lt_arg (-((c / b : Circle) : ℂ))
  have h2 := arg_neg_lt_pi (w := c / b) fun h => hbc (div_eq_one.1 h).symm
  have h3 := arg_neg_lt_pi (w := a / c) fun h => hca (div_eq_one.1 h).symm
  have hm1 : (1 : ℝ) ≤ m := by
    have h0 : (0 : ℝ) < m * (2 * Real.pi) := by linarith
    have h0' : (0 : ℤ) < m := by exact_mod_cast pos_of_mul_pos_left h0 (by positivity)
    exact_mod_cast h0'
  nlinarith [Real.pi_pos]

/-- The norm of a point of the torus in the chart off a meridian. -/
theorem norm_torusChartInv (b : Circle) {x : Circle × Circle} (hx : x.2 ≠ b) :
    ‖torusChartInv b x‖ =
      Real.tan ((Complex.arg (-((x.2 / b : Circle) : ℂ)) + Real.pi) / 4) := by
  obtain ⟨h1, h2⟩ := torusChartInv_angle_mem b hx
  exact norm_ofReal_mul_circle (Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2).le _

/-- Two points of the torus with the same norm in the chart off a meridian lie on one meridian. -/
theorem snd_eq_of_norm_torusChartInv_eq {b : Circle} {x y : Circle × Circle} (hx : x.2 ≠ b)
    (hy : y.2 ≠ b) (h : ‖torusChartInv b x‖ = ‖torusChartInv b y‖) : x.2 = y.2 := by
  have h1 := congrArg Prod.snd (torusChart_torusChartInv b hx)
  have h2 := congrArg Prod.snd (torusChart_torusChartInv b hy)
  rw [← h1, ← h2]
  show b * Circle.exp (4 * Real.arctan _) = b * Circle.exp (4 * Real.arctan _)
  rw [h]

/-- **A curve beside parallel meridians.**  A simple closed curve of the torus that does not bound
a disc and misses the meridians `{x | x.2 = w}`, `w ∈ W`, is carried onto a further meridian by an
isotopy of the torus that preserves the union of the given ones. -/
theorem exists_ambientIsotopic_union_meridians {W : Set Circle} (hWf : W.Finite)
    (hW : W.Nonempty) {C : Set (Circle × Circle)} (hC : IsSimpleClosedCurve C)
    (hC' : ¬ BoundsDisk C) (hdisj : Disjoint C {x : Circle × Circle | x.2 ∈ W}) :
    ∃ w ∉ W, AmbientIsotopic ({x : Circle × Circle | x.2 ∈ W} ∪ C) {x | x.2 ∈ insert w W} := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  have hess : ¬ (⟨γ, hγ.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic := fun hn =>
    hC' (IsContractibleCurve.boundsDisk_torus ⟨⟨γ, hγ.continuous⟩, hγ, rfl, hn⟩)
  have hmiss : ∀ ζ, ∀ w ∈ W, (γ ζ).2 ≠ w := fun ζ w hw h =>
    hdisj.le_bot ⟨mem_range_self ζ, show (γ ζ).2 ∈ W from h ▸ hw⟩
  -- the last meridian before the curve
  obtain ⟨b, hb, hmin⟩ := W.exists_min_image
    (fun w => Complex.arg (-(((γ 1).2 / w : Circle) : ℂ))) hWf hW
  have hγb : ∀ ζ, (γ ζ).2 ≠ b := fun ζ => hmiss ζ b hb
  -- the curve read in the chart is a Jordan curve around the origin
  set g : Circle → ℂ := fun ζ => torusChartInv b (γ ζ) with hg
  have hgc : Continuous g := (continuousOn_torusChartInv b).comp_continuous hγ.continuous hγb
  have hginj : Function.Injective g := by
    intro ζ ζ' h
    have h' := congrArg (torusChart b) h
    simp only [hg, torusChart_torusChartInv b (hγb _)] at h'
    exact hγ.injective h'
  have hcomp : IsCompact (range g) := isCompact_range hgc
  have hE : range g ⊆ {0}ᶜ := by
    rintro _ ⟨ζ, rfl⟩
    exact mapsTo_torusChartInv b (hγb ζ)
  have h0 : (0 : ℂ) ∈ inside (range g) := by
    rcases mem_inside_or_mem_outside (fun h => hE h rfl) with h | h
    · exact h
    · exact (hess (nullhomotopic_of_hasLogOn hγ.continuous b hγb
        (hasLogOn_id_of_zero_mem_outside hcomp h))).elim
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (isOpen_inside hcomp.isClosed) 0 h0
  have hball : closedBall (0 : ℂ) (ε / 2) ⊆ inside (range g) :=
    (closedBall_subset_ball (by linarith)).trans hεsub
  -- the other meridians lie around it
  let r : Circle → ℝ := fun w => ‖torusChartInv b (1, w)‖
  have hr : ∀ w ∈ W, w ≠ b → ∀ ζ, ‖g ζ‖ < r w := by
    intro w hw hwb ζ
    have h1 : ‖g 1‖ < r w := by
      have hang := arg_neg_div_lt_of_le (fun h => hmiss 1 w hw h.symm) (fun h => hwb h.symm)
        (hmin w hw)
      have ha := torusChartInv_angle_mem b (hγb 1)
      have hb' := torusChartInv_angle_mem b (x := (1, w)) hwb
      simp only [r, hg]
      rw [norm_torusChartInv b (hγb 1), norm_torusChartInv b (x := (1, w)) hwb]
      exact Real.strictMonoOn_tan ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
        ⟨by linarith [hb'.1, Real.pi_pos], hb'.2⟩ (by linarith)
    by_contra! hcon
    obtain ⟨η, hη⟩ := mem_range_of_exists_le_of_exists_ge hgc.norm ⟨1, h1.le⟩ ⟨ζ, hcon⟩
    exact hmiss η w hw (snd_eq_of_norm_torusChartInv_eq (hγb η) (y := (1, w)) hwb hη)
  obtain ⟨z₀, hz₀, hmax⟩ := hcomp.exists_isMaxOn (range_nonempty g) continuous_norm.continuousOn
  obtain ⟨R, hR, hRr⟩ : ∃ R > ‖z₀‖, ∀ w ∈ W \ {b}, R < r w := by
    have h1 : ∀ᶠ R in 𝓝[>] ‖z₀‖, ∀ w ∈ W \ {b}, R < r w := by
      rw [Filter.eventually_all_finite (hWf.subset sdiff_subset)]
      rintro w ⟨hw, hwb⟩
      obtain ⟨ζ, rfl⟩ := hz₀
      exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr w hw hwb ζ))
    exact (h1.and self_mem_nhdsWithin).exists.imp fun R h => ⟨h.2, h.1⟩
  have hgR : range g ⊆ ball 0 R := fun z hz => mem_ball_zero_iff.2 ((hmax hz).trans_lt hR)
  -- the isotopy of the plane onto a round circle, read on the torus
  obtain ⟨K, hKc, hK0, hK1, hKsupp⟩ := exists_isotopy_sphere hgc hginj (half_pos hε) hball hgR
  have hAcomp : IsCompact (closedBall (0 : ℂ) R \ ball 0 (ε / 2 / 2)) :=
    (isCompact_closedBall 0 R).diff isOpen_ball
  have hAE : closedBall (0 : ℂ) R \ ball 0 (ε / 2 / 2) ⊆ {0}ᶜ := by
    rintro z ⟨-, hz⟩ rfl
    exact hz (mem_ball_self (by positivity))
  have hU : IsOpen {x : Circle × Circle | x.2 ≠ b} := isOpen_ne_fun continuous_snd continuous_const
  obtain ⟨h, hhc, hh0, hh⟩ := exists_isotopy_conjugate hU (continuousOn_torusChart b)
    (continuousOn_torusChartInv b) (mapsTo_torusChart b) (mapsTo_torusChartInv b)
    (fun z hz => torusChartInv_torusChart b hz) (fun x hx => torusChart_torusChartInv b hx)
    hKc hK0 hAcomp hAE hKsupp
  have hρ : 0 < 17 * (ε / 2) / 18 := by positivity
  have hrange : range γ = torusChart b '' range g := by
    rw [← range_comp]
    exact congrArg range (funext fun ζ => (torusChart_torusChartInv b (hγb ζ)).symm)
  have himg : h 1 '' range γ =
      {x | x.2 = b * Circle.exp (4 * Real.arctan (17 * (ε / 2) / 18))} := by
    rw [hrange, hh 1 _ hE, hK1, image_torusChart_sphere b hρ]
  -- the isotopy preserves the given meridians
  have hfix : h 1 '' {x | x.2 ∈ W} = {x | x.2 ∈ W} := by
    have key : ∀ w ∈ W, h 1 '' {x | x.2 = w} = {x | x.2 = w} := by
      intro w hw
      rcases eq_or_ne w b with rfl | hwb
      · have h1 : torusChart w '' {0}ᶜ = {x | x.2 = w}ᶜ :=
          (mapsTo_torusChart w).image_subset.antisymm fun x hx =>
            ⟨_, mapsTo_torusChartInv w hx, torusChart_torusChartInv w hx⟩
        have h2 : K 1 0 = 0 := hKsupp 1 0 fun h => h.2 (mem_ball_self (by positivity))
        have h3 := hh 1 {0}ᶜ subset_rfl
        rw [image_compl_eq (K 1).bijective, image_singleton, h2, h1,
          image_compl_eq (h 1).bijective] at h3
        exact compl_injective h3
      · have h1 : torusChart b '' sphere 0 (r w) = {x | x.2 = w} := by
          rw [image_torusChart_sphere b (norm_pos_iff.2 (mapsTo_torusChartInv b hwb))]
          have h2 : b * Circle.exp (4 * Real.arctan (r w)) = w :=
            congrArg Prod.snd (torusChart_torusChartInv b (x := (1, w)) hwb)
          rw [h2]
        have h2 : K 1 '' sphere 0 (r w) = sphere 0 (r w) :=
          (image_congr fun z hz => hKsupp 1 z fun h => (hRr w ⟨hw, hwb⟩).not_ge
            ((mem_sphere_zero_iff_norm.1 hz).symm.trans_le (mem_closedBall_zero_iff.1 h.1))).trans
            (image_id _)
        rw [← h1, hh 1 _ fun z hz => ?_, h2]
        rintro rfl
        rw [mem_sphere_zero_iff_norm, norm_zero] at hz
        exact (norm_pos_iff.2 (mapsTo_torusChartInv b (x := (1, w)) hwb)).ne hz
    have hU : {x : Circle × Circle | x.2 ∈ W} = ⋃ w ∈ W, {x | x.2 = w} := by
      ext x
      simp
    rw [hU, image_iUnion₂]
    exact iUnion₂_congr key
  have hnot : b * Circle.exp (4 * Real.arctan (17 * (ε / 2) / 18)) ∉ W := by
    intro hmem
    have h1 : Disjoint (h 1 '' range γ) (h 1 '' {x | x.2 ∈ W}) :=
      (disjoint_image_iff (h 1).injective).2 hdisj
    rw [himg, hfix] at h1
    exact h1.le_bot ⟨show ((1, _) : Circle × Circle).2 = _ from rfl, hmem⟩
  refine ⟨_, hnot, h, hhc, hh0, ?_⟩
  rw [image_union, hfix, himg]
  ext x
  simp only [mem_union, mem_ofPred_eq, mem_insert_iff]
  exact or_comm

/-- Finitely many disjoint simple closed curves of the torus off the meridian `{x | x.2 = 1}`, none
of which bounds a disc, become meridians under an isotopy of the torus that also carries the given
meridian to a meridian. -/
theorem exists_ambientIsotopic_meridians {n : ℕ} : ∀ c : Fin n → Set (Circle × Circle),
    (∀ i, IsSimpleClosedCurve (c i) ∧ ¬ BoundsDisk (c i)) →
    Pairwise (Function.onFun Disjoint c) →
    (∀ i, Disjoint (c i) {x : Circle × Circle | x.2 = 1}) →
    ∃ W : Set Circle, W.Finite ∧ W.Nonempty ∧
      AmbientIsotopic ({x : Circle × Circle | x.2 = 1} ∪ ⋃ i, c i) {x | x.2 ∈ W} := by
  induction n with
  | zero =>
    intro c _ _ _
    refine ⟨{1}, finite_singleton 1, singleton_nonempty 1, ?_⟩
    rw [iUnion_of_empty, union_empty]
    exact AmbientIsotopic.refl _
  | succ n ih =>
    intro c hc hd h1
    obtain ⟨W, hWf, hW, h, hhc, hh0, hh1⟩ := ih (fun i => c i.castSucc) (fun i => hc _)
      (fun i j hij => hd fun h => hij (Fin.castSucc_injective n h)) fun i => h1 _
    have hdisj : Disjoint (h 1 '' c (Fin.last n)) {x : Circle × Circle | x.2 ∈ W} := by
      rw [← hh1, disjoint_image_iff (h 1).injective, disjoint_union_right, disjoint_iUnion_right]
      exact ⟨h1 _, fun i => hd (Fin.castSucc_lt_last i).ne'⟩
    obtain ⟨w, -, hw⟩ := exists_ambientIsotopic_union_meridians hWf hW
      ((isSimpleClosedCurve_image_homeomorph (h 1) _).2 (hc (Fin.last n)).1)
      (fun hb => (hc (Fin.last n)).2 ((boundsDisk_image_homeomorph (h 1) _).1 hb)) hdisj
    refine ⟨insert w W, hWf.insert w, insert_nonempty w W, ?_⟩
    have hU : {x : Circle × Circle | x.2 = 1} ∪ ⋃ i, c i =
        ({x : Circle × Circle | x.2 = 1} ∪ ⋃ i : Fin n, c i.castSucc) ∪ c (Fin.last n) := by
      ext x
      simp only [mem_union, mem_iUnion, Fin.exists_fin_succ', or_assoc]
    refine AmbientIsotopic.trans ⟨h, hhc, hh0, ?_⟩ hw
    rw [hU, image_union, hh1]

/-- **Multicurves of the torus.**  Every multicurve of the torus is ambient isotopic to finitely
many parallel curves of one slope `(p, q)`: the curves on which `x.1 ^ (-q) * x.2 ^ p` takes one of
finitely many values. -/
theorem IsMulticurve.exists_ambientIsotopic_slope {C : Set (Circle × Circle)}
    (hC : IsMulticurve C) :
    ∃ (p q : ℤ) (W : Set Circle), IsCoprime p q ∧ W.Finite ∧
      AmbientIsotopic C {x | x.1 ^ (-q) * x.2 ^ p ∈ W} := by
  obtain ⟨n, c, hc, hd, rfl⟩ := hC
  rcases n with _ | n
  · refine ⟨1, 0, ∅, isCoprime_one_left, finite_empty, ?_⟩
    rw [iUnion_of_empty]
    exact AmbientIsotopic.refl _
  -- the first curve is isotopic to a linear one
  obtain ⟨γ, hγ, h0⟩ := (hc 0).1
  obtain ⟨⟨⟨p, q⟩, hpq⟩, ⟨g, θ, hg, -, hgθ⟩, -⟩ :=
    Checks.TorusSlopeCurve.existsUnique_orientedAmbientIsotopic
      (γ := ⟨γ, hγ.continuous⟩) hγ.injective fun hn => (hc 0).2
        (IsContractibleCurve.boundsDisk_torus ⟨⟨γ, hγ.continuous⟩, hγ, h0, hn⟩)
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopic_iff.1 hg
  obtain ⟨a, b, hab⟩ := id hpq
  -- in linear coordinates it is the meridian
  let M : Circle × Circle ≃ₜ Circle × Circle :=
    Torus.monomialHomeo (Matrix.nonsingInvUnit !![a, b; -q, p] (by
      rw [Matrix.det_fin_two_of, isUnit_iff_dvd_one]
      exact ⟨1, by linear_combination -hab⟩))
  have hM : M '' (g '' c 0) = {x | x.2 = 1} := by
    have h1 : g '' c 0 = {x | x.1 ^ (-q) * x.2 ^ p = 1} := by
      rw [← Torus.range_slopeMap_eq_kernel hpq, ← h0, ← range_comp]
      exact (congrArg range (funext hgθ)).trans (θ.surjective.range_comp _)
    rw [h1]
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨M.symm x, by
      rw [← M.apply_symm_apply x] at hx
      exact hx, M.apply_symm_apply x⟩⟩
  let e : Circle × Circle ≃ₜ Circle × Circle := g.trans M
  have he : ∀ S : Set (Circle × Circle), e '' S = M '' (g '' S) := fun S => image_comp M g S
  obtain ⟨W, hWf, -, hW⟩ := exists_ambientIsotopic_meridians (fun i : Fin n => e '' c i.succ)
    (fun i => ⟨(isSimpleClosedCurve_image_homeomorph e _).2 (hc _).1,
      fun hb => (hc _).2 ((boundsDisk_image_homeomorph e _).1 hb)⟩)
    (fun i j hij => (disjoint_image_iff e.injective).2
      (hd fun h => hij (Fin.succ_injective n h)))
    (fun i => by
      rw [← hM, ← he]
      exact (disjoint_image_iff e.injective).2 (hd (Fin.succ_ne_zero i)))
  refine ⟨p, q, W, hpq, hWf, ?_⟩
  have hU : ⋃ i, c i = c 0 ∪ ⋃ i : Fin n, c i.succ := by
    ext x
    simp only [mem_union, mem_iUnion, Fin.exists_fin_succ]
  have h2 : M '' (g '' ⋃ i, c i) = {x | x.2 = 1} ∪ ⋃ i : Fin n, e '' c i.succ := by
    rw [hU, image_union, image_union, hM, ← he, image_iUnion]
  have h3 := (h2 ▸ hW).image M.symm
  rw [← image_comp, M.symm_comp_self, image_id] at h3
  refine AmbientIsotopic.trans ⟨fun t => (hF t).homeomorph _, F.continuous, Homeomorph.ext hF0,
    image_congr fun x _ => hF1 x⟩ (?_ : AmbientIsotopic (g '' ⋃ i, c i) _)
  convert h3 using 1
  ext x
  rw [M.symm.image_eq_preimage_symm]
  rfl

/-- The curve of slope `(p, q)` is ambient isotopic to each of its parallel copies. -/
theorem ambientIsotopic_slope_level {p q : ℤ} (h : IsCoprime p q) (w : Circle) :
    AmbientIsotopic (range fun z : Circle => (z ^ p, z ^ q))
      {x : Circle × Circle | x.1 ^ (-q) * x.2 ^ p = w} := by
  obtain ⟨a, b, hab⟩ := id h
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  have hθ : Circle.exp (-b * θ) ^ (-q) * Circle.exp (a * θ) ^ p = Circle.exp θ := by
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 1
    have : (a : ℝ) * p + b * q = 1 := by exact_mod_cast hab
    push_cast
    linear_combination θ * this
  have key := ambientIsotopic_torus_translate (range fun z : Circle => (z ^ p, z ^ q))
    (-b * θ) (a * θ)
  rw [Torus.range_slopeMap_eq_kernel h] at key ⊢
  convert key using 1
  ext x
  constructor
  · intro hx
    refine ⟨(x.1 * (Circle.exp (-b * θ))⁻¹, x.2 * (Circle.exp (a * θ))⁻¹), ?_, by simp⟩
    show (x.1 * (Circle.exp (-b * θ))⁻¹) ^ (-q) * (x.2 * (Circle.exp (a * θ))⁻¹) ^ p = 1
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, show x.1 ^ (-q) * x.2 ^ p = _ from hx, inv_zpow,
      inv_zpow, ← mul_inv, hθ, mul_inv_cancel]
  · rintro ⟨y, hy, rfl⟩
    show (y.1 * Circle.exp (-b * θ)) ^ (-q) * (y.2 * Circle.exp (a * θ)) ^ p = Circle.exp θ
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, show y.1 ^ (-q) * y.2 ^ p = 1 from hy, one_mul, hθ]

/-- On the circle the equation `z ^ d = w` has at most `|d|` solutions, for `d ≠ 0`. -/
theorem encard_zpow_eq_le {d : ℤ} (hd : d ≠ 0) (w : Circle) :
    {z : Circle | z ^ d = w}.encard ≤ d.natAbs := by
  rcases ({z : Circle | z ^ d = w}).eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
  · rw [h]
    simp
  have hsub : {z : Circle | z ^ d = w} ⊆ (z₀ * ·) '' {z : Circle | z ^ d = 1} := fun z hz =>
    ⟨z₀⁻¹ * z, by
      show (z₀⁻¹ * z) ^ d = 1
      rw [mul_zpow, inv_zpow, show z ^ d = w from hz, show z₀ ^ d = w from hz₀, inv_mul_cancel],
      mul_inv_cancel_left z₀ z⟩
  have hfin : {z : Circle | z ^ d = 1}.Finite :=
    finite_of_ncard_ne_zero (by rw [Torus.ncard_zpow_eq_one hd]; exact Int.natAbs_ne_zero.2 hd)
  refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
  rw [← hfin.cast_ncard_eq, Torus.ncard_zpow_eq_one hd]

/-- **Intersection numbers of parallel curves on the torus**: `n` parallel curves of slope `(p, q)`
and the curve of slope `(r, s)` have geometric intersection number `n * |p * s - q * r|`. -/
theorem geometricIntersection_torus_parallel {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) {W : Set Circle} (hW : W.Finite) :
    geometricIntersection {x : Circle × Circle | x.1 ^ (-q) * x.2 ^ p ∈ W}
      (range fun z : Circle => (z ^ r, z ^ s)) = W.encard * (p * s - q * r).natAbs := by
  have hins : ∀ (w : Circle) (V : Set Circle),
      {x : Circle × Circle | x.1 ^ (-q) * x.2 ^ p ∈ insert w V} =
        {x | x.1 ^ (-q) * x.2 ^ p = w} ∪ {x | x.1 ^ (-q) * x.2 ^ p ∈ V} := fun _ _ => rfl
  have hdis : ∀ {w : Circle} {V : Set Circle}, w ∉ V →
      Disjoint {x : Circle × Circle | x.1 ^ (-q) * x.2 ^ p = w}
        {x | x.1 ^ (-q) * x.2 ^ p ∈ V} := fun hw =>
    disjoint_left.2 fun x hx hx' => hw ((show _ = _ from hx) ▸ hx')
  apply le_antisymm
  · rcases eq_or_ne (p * s - q * r) 0 with hd | hd
    · -- the slopes agree: move the curve off the parallel curves
      obtain ⟨a, b, hab⟩ := hpq
      set u : ℤ := a * r + b * s
      have hr : r = u * p := by linear_combination (-r) * hab - b * hd
      have hs : s = u * q := by linear_combination (-s) * hab + a * hd
      have : Nontrivial Circle := ⟨1, -1, fun h => by
        have := congrArg (fun z : Circle => (z : ℂ)) h
        norm_num at this⟩
      have : Infinite Circle := PreconnectedSpace.infinite
      obtain ⟨w, hw⟩ := (hW.image fun w => w ^ u).infinite_compl.nonempty
      rw [hd, Int.natAbs_zero, Nat.cast_zero, mul_zero, nonpos_iff_eq_zero,
        geometricIntersection_comm]
      refine geometricIntersection_eq_zero_of_disjoint
        (IsotopicWithCompactSupport.of_ambientIsotopic (ambientIsotopic_slope_level hrs w))
        (disjoint_left.2 fun x hx hx' => hw ⟨_, hx', ?_⟩)
      show (x.1 ^ (-q) * x.2 ^ p) ^ u = w
      rw [← show x.1 ^ (-s) * x.2 ^ r = w from hx, mul_zpow, ← zpow_mul, ← zpow_mul]
      congr 2
      · rw [hs]
        ring
      · rw [hr]
        ring
    · refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
      induction W, hW using Finite.induction_on with
      | empty => simp
      | @insert w V hw hV ih =>
        rw [hins, union_inter_distrib_right, encard_insert_of_notMem hw, add_comm, add_mul, one_mul]
        refine (encard_union_le _ _).trans (add_le_add ?_ ih)
        refine (encard_le_encard ?_).trans
          ((encard_image_le (fun z : Circle => (z ^ r, z ^ s)) _).trans (encard_zpow_eq_le hd w))
        rintro _ ⟨hx, z, rfl⟩
        refine ⟨z, ?_, rfl⟩
        show z ^ (p * s - q * r) = w
        rw [← show (z ^ r) ^ (-q) * (z ^ s) ^ p = w from hx, ← zpow_mul, ← zpow_mul, ← zpow_add]
        congr 1
        ring
  · refine le_geometricIntersection_of_ambientIsotopic fun _ β' hα hβ => ?_
    obtain ⟨h, hhc, hh0, rfl⟩ := hα
    induction W, hW using Finite.induction_on with
    | empty => simp
    | @insert w V hw hV ih =>
      rw [hins, image_union, union_inter_distrib_right, encard_insert_of_notMem hw, add_comm,
        add_mul, one_mul, encard_union_eq (((disjoint_image_iff (h 1).injective).2
          (hdis hw)).mono inter_subset_left inter_subset_left)]
      refine add_le_add ((natAbs_le_geometricIntersection_torus_slope hpq hrs).trans
        (geometricIntersection_le_encard_inter ?_ (.of_ambientIsotopic hβ))) ih
      exact .of_ambientIsotopic ((ambientIsotopic_slope_level hpq w).trans ⟨h, hhc, hh0, rfl⟩)

/-- Two finite subsets of the circle with equally many points can be joined by moving the points
without collisions: the point `w` turns through the angle `θ w`. -/
theorem exists_turn {W W' : Set Circle} (hW : W.Finite) (hW' : W'.Finite)
    (hc : W.encard = W'.encard) :
    ∃ θ : Circle → ℝ, (∀ t : unitInterval, InjOn (fun w => w * Circle.exp (t * θ w)) W) ∧
      (fun w => w * Circle.exp (θ w)) '' W = W' := by
  classical
  let arg : Circle → ℝ := fun w => Complex.arg w
  have hinj : Function.Injective arg := fun w w' h => by
    rw [← Circle.exp_arg w, ← Circle.exp_arg w']
    exact congrArg _ h
  let A : Finset ℝ := hW.toFinset.image arg
  let A' : Finset ℝ := hW'.toFinset.image arg
  have hA : A.card = hW.toFinset.card := Finset.card_image_of_injective _ hinj
  have hA' : A'.card = hW.toFinset.card := by
    rw [Finset.card_image_of_injective _ hinj]
    rw [hW.encard_eq_coe_toFinset_card, hW'.encard_eq_coe_toFinset_card] at hc
    exact_mod_cast hc.symm
  let e : A ≃o A' := (A.orderIsoOfFin hA).symm.trans (A'.orderIsoOfFin hA')
  have hmem : ∀ w ∈ W, arg w ∈ A := fun w hw =>
    Finset.mem_image_of_mem _ (hW.mem_toFinset.2 hw)
  let φ : ℝ → ℝ := fun x => if hx : x ∈ A then e ⟨x, hx⟩ else x
  have hφ : ∀ w (hw : w ∈ W), φ (arg w) = e ⟨arg w, hmem w hw⟩ := fun w hw => dif_pos _
  have hφA : ∀ w ∈ W, φ (arg w) ∈ A' := fun w hw => by
    rw [hφ w hw]
    exact (e _).2
  have hrange : ∀ x ∈ A', -Real.pi < x ∧ x ≤ Real.pi := fun x hx => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hexp : ∀ (t : ℝ) (w : Circle), w * Circle.exp (t * (φ (arg w) - arg w)) =
      Circle.exp ((1 - t) * arg w + t * φ (arg w)) := fun t w => by
    rw [show (1 - t) * arg w + t * φ (arg w) = arg w + t * (φ (arg w) - arg w) by ring,
      Circle.exp_add, show Circle.exp (arg w) = w from Circle.exp_arg w]
  refine ⟨fun w => φ (arg w) - arg w, fun t w hw w' hw' h => ?_, ?_⟩
  · have hin : ∀ w ∈ W, -Real.pi < (1 - (t : ℝ)) * arg w + t * φ (arg w) ∧
        (1 - (t : ℝ)) * arg w + t * φ (arg w) ≤ Real.pi := fun w hw => by
      have h1 := hrange _ (hφA w hw)
      have h2 : -Real.pi < arg w ∧ arg w ≤ Real.pi :=
        ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      exact (convex_Ioc (-Real.pi) Real.pi) h2 h1 (by linarith [t.2.2]) t.2.1 (by ring)
    simp only [hexp] at h
    have h' := congrArg arg h
    simp only [arg] at h'
    rw [Circle.arg_exp (hin w hw).1 (hin w hw).2,
      Circle.arg_exp (hin w' hw').1 (hin w' hw').2] at h'
    have hlt : ∀ w ∈ W, ∀ w' ∈ W, arg w < arg w' →
        (1 - (t : ℝ)) * arg w + t * φ (arg w) < (1 - (t : ℝ)) * arg w' + t * φ (arg w') := by
      intro w hw w' hw' hww
      have h1 : φ (arg w) < φ (arg w') := by
        rw [hφ w hw, hφ w' hw']
        exact e.strictMono hww
      rcases t.2.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hww
      · nlinarith [t.2.2]
    rcases lt_trichotomy (arg w) (arg w') with h1 | h1 | h1
    · exact absurd h' (hlt w hw w' hw' h1).ne
    · exact hinj h1
    · exact absurd h' (hlt w' hw' w hw h1).ne'
  · have h1 : ∀ w, w * Circle.exp (φ (arg w) - arg w) = Circle.exp (φ (arg w)) := fun w => by
      have := hexp 1 w
      rwa [one_mul, sub_self, zero_mul, zero_add, one_mul] at this
    ext w'
    simp only [h1, mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, hvw⟩ := Finset.mem_image.1 (hφA w hw)
      rw [← hvw]
      simpa only [arg, Circle.exp_arg] using hW'.mem_toFinset.1 hv
    · intro hw'
      have h2 : arg w' ∈ A' := Finset.mem_image_of_mem _ (hW'.mem_toFinset.2 hw')
      obtain ⟨w, hw, hww⟩ := Finset.mem_image.1 (e.symm ⟨arg w', h2⟩).2
      have hw := hW.mem_toFinset.1 hw
      refine ⟨w, hw, ?_⟩
      have h3 : (⟨arg w, hmem w hw⟩ : A) = e.symm ⟨arg w', h2⟩ := Subtype.ext hww
      rw [hφ w hw, h3, e.apply_symm_apply]
      exact Circle.exp_arg w'

/-- Two families of equally many parallel curves of one slope on the torus are isotopic. -/
theorem isotopicB_torus_parallel {p q : ℤ} (h : IsCoprime p q) {W W' : Set Circle}
    (hW : W.Finite) (hW' : W'.Finite) (hc : W.encard = W'.encard) :
    IsotopicB {x : Circle × Circle | x.1 ^ (-q) * x.2 ^ p ∈ W}
      {x | x.1 ^ (-q) * x.2 ^ p ∈ W'} := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨θ, hinj, himg⟩ := exists_turn hW hW' hc
  let l : Circle × Circle → Circle := fun x => x.1 ^ (-q) * x.2 ^ p
  -- the translation of the torus that turns the value `l` through the angle `s`
  let T : Circle × Circle → ℝ → Circle × Circle := fun x s =>
    (x.1 * Circle.exp (-b * s), x.2 * Circle.exp (a * s))
  have hT : ∀ x s, l (T x s) = l x * Circle.exp s := fun x s => by
    show (x.1 * Circle.exp (-b * s)) ^ (-q) * (x.2 * Circle.exp (a * s)) ^ p =
      x.1 ^ (-q) * x.2 ^ p * Circle.exp s
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
      ← Circle.exp_add]
    congr 2
    have : (a : ℝ) * p + b * q = 1 := by exact_mod_cast hab
    push_cast
    linear_combination s * this
  have hTinj : ∀ s, Function.Injective fun x => T x s := fun s x y h =>
    Prod.ext (mul_right_cancel (congrArg Prod.fst h)) (mul_right_cancel (congrArg Prod.snd h))
  have hlc : Continuous l := by fun_prop
  have : Finite W := hW.to_subtype
  have hθ : Continuous fun x : {x | l x ∈ W} => θ (l x) :=
    (continuous_of_discreteTopology (f := fun w : W => θ w)).comp
      ((hlc.comp continuous_subtype_val).subtype_mk fun x => x.2)
  have hcont : Continuous fun z : unitInterval × {x | l x ∈ W} =>
      T z.2 ((z.1 : ℝ) * θ (l z.2)) := by
    have h1 : Continuous fun z : unitInterval × {x | l x ∈ W} => (z.1 : ℝ) * θ (l z.2) :=
      (continuous_subtype_val.comp continuous_fst).mul (hθ.comp continuous_snd)
    have h2 : Continuous fun z : unitInterval × {x | l x ∈ W} => (z.2 : Circle × Circle) :=
      continuous_subtype_val.comp continuous_snd
    have h3 : ∀ c : ℝ, Continuous fun z : unitInterval × {x | l x ∈ W} =>
        Circle.exp (c * ((z.1 : ℝ) * θ (l z.2))) := fun c =>
      Circle.exp.continuous.comp (continuous_const.mul h1)
    exact ((continuous_fst.comp h2).mul (h3 _)).prodMk ((continuous_snd.comp h2).mul (h3 _))
  have : CompactSpace {x | l x ∈ W} :=
    isCompact_iff_compactSpace.1 (hW.isClosed.preimage hlc).isCompact
  refine ⟨fun z => T z.2 ((z.1 : ℝ) * θ (l z.2)), hcont, fun t => ?_, fun x => ?_, ?_⟩
  · refine ((hcont.comp (Continuous.prodMk_right t)).isClosedEmbedding fun x y h => ?_).isEmbedding
    have h1 : l x * Circle.exp (t * θ (l x)) = l y * Circle.exp (t * θ (l y)) := by
      rw [← hT, ← hT]
      exact congrArg l h
    have h2 : l x = l y := hinj t x.2 y.2 h1
    refine Subtype.ext (hTinj (t * θ (l x)) ?_)
    have h3 : T x (t * θ (l x)) = T y (t * θ (l y)) := h
    rwa [← h2] at h3
  · simp [T]
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      show l (T x ((1 : unitInterval) * θ (l x))) ∈ W'
      rw [hT, ← himg]
      exact ⟨l x, x.2, by simp⟩
    · intro hy
      obtain ⟨w, hw, hwy⟩ := himg.ge (show l y ∈ W' from hy)
      have h1 : l (T y (-θ w)) = w := by
        rw [hT, ← hwy, mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]
      refine ⟨⟨T y (-θ w), show l _ ∈ W from h1.symm ▸ hw⟩, ?_⟩
      show T (T y (-θ w)) ((1 : unitInterval) * θ (l (T y (-θ w)))) = y
      rw [h1]
      ext <;> simp [T, mul_assoc]

/-- The diagonal of the torus is the curve of slope `(1, 1)`. -/
theorem range_slopeMap_one_one :
    range (fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ))) = {x : Circle × Circle | x.1 = x.2} := by
  rw [Torus.range_slopeMap_eq_kernel isCoprime_one_left]
  ext x
  simp [inv_mul_eq_one]

/-- The geometric intersection numbers of a multicurve of the torus with the meridian, the longitude
and the diagonal are `|b|`, `|a|` and `|a - b|` for some integers `a` and `b`. -/
theorem IsMulticurve.exists_geometricIntersection_torus {α : Set (Circle × Circle)}
    (hα : IsMulticurve α) :
    ∃ a b : ℤ, geometricIntersection α {x | x.2 = 1} = b.natAbs ∧
      geometricIntersection α {x | x.1 = 1} = a.natAbs ∧
      geometricIntersection α {x | x.1 = x.2} = (a - b).natAbs := by
  obtain ⟨p, q, W, hpq, hW, hαW⟩ := hα.exists_ambientIsotopic_slope
  have h := fun β => geometricIntersection_congr_left (.of_ambientIsotopic hαW) β
  refine ⟨hW.toFinset.card * p, hW.toFinset.card * q, ?_, ?_, ?_⟩
  · rw [h, ← Torus.range_slopeMap_one_zero,
      geometricIntersection_torus_parallel hpq isCoprime_one_left hW,
      hW.encard_eq_coe_toFinset_card]
    simp [Int.natAbs_mul]
  · rw [h, ← Torus.range_slopeMap_zero_one,
      geometricIntersection_torus_parallel hpq isCoprime_one_right hW,
      hW.encard_eq_coe_toFinset_card]
    simp [Int.natAbs_mul]
  · rw [h, ← range_slopeMap_one_one,
      geometricIntersection_torus_parallel hpq isCoprime_one_left hW,
      hW.encard_eq_coe_toFinset_card, ← mul_sub, Int.natAbs_mul]
    simp

/-- **Three loops that determine the multicurves of the torus.**  Two multicurves of the torus with
the same geometric intersection numbers with the meridian, the longitude and the diagonal are
isotopic. -/
theorem IsMulticurve.isotopicB_torus_of_geometricIntersection_eq {α β : Set (Circle × Circle)}
    (hα : IsMulticurve α) (hβ : IsMulticurve β)
    (h₁ : geometricIntersection α {x | x.2 = 1} = geometricIntersection β {x | x.2 = 1})
    (h₂ : geometricIntersection α {x | x.1 = 1} = geometricIntersection β {x | x.1 = 1})
    (h₃ : geometricIntersection α {x | x.1 = x.2} = geometricIntersection β {x | x.1 = x.2}) :
    IsotopicB α β := by
  obtain ⟨p, q, W, hpq, hW, hαW⟩ := hα.exists_ambientIsotopic_slope
  obtain ⟨p', q', W', hpq', hW', hβW⟩ := hβ.exists_ambientIsotopic_slope
  refine (IsotopicB.of_ambientIsotopic hαW).trans
    (IsotopicB.trans ?_ (IsotopicB.of_ambientIsotopic hβW).symm)
  rw [geometricIntersection_congr_left (.of_ambientIsotopic hαW),
    geometricIntersection_congr_left (.of_ambientIsotopic hβW)] at h₁ h₂ h₃
  rw [← Torus.range_slopeMap_one_zero,
    geometricIntersection_torus_parallel hpq isCoprime_one_left hW,
    geometricIntersection_torus_parallel hpq' isCoprime_one_left hW'] at h₁
  rw [← Torus.range_slopeMap_zero_one,
    geometricIntersection_torus_parallel hpq isCoprime_one_right hW,
    geometricIntersection_torus_parallel hpq' isCoprime_one_right hW'] at h₂
  rw [← range_slopeMap_one_one, geometricIntersection_torus_parallel hpq isCoprime_one_left hW,
    geometricIntersection_torus_parallel hpq' isCoprime_one_left hW'] at h₃
  obtain ⟨m, hm⟩ : ∃ m : ℕ, W.encard = m := ⟨_, hW.encard_eq_coe_toFinset_card⟩
  obtain ⟨m', hm'⟩ : ∃ m : ℕ, W'.encard = m := ⟨_, hW'.encard_eq_coe_toFinset_card⟩
  rw [hm, hm'] at h₁ h₂ h₃
  norm_cast at h₁ h₂ h₃
  simp only [mul_zero, mul_one, zero_sub, sub_zero, Int.natAbs_neg] at h₁ h₂ h₃
  -- the numbers of curves agree
  have hg : ∀ {a b : ℤ} (n : ℕ), IsCoprime a b → Nat.gcd (n * a.natAbs) (n * b.natAbs) = n :=
    fun {a b} n hab => by
      rw [Nat.gcd_mul_left, show Nat.gcd a.natAbs b.natAbs = 1 from
        Int.isCoprime_iff_gcd_eq_one.1 hab, mul_one]
  have hmm : m = m' := by rw [← hg m hpq, ← hg m' hpq', h₁, h₂]
  subst hmm
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [Nat.cast_zero, encard_eq_zero] at hm hm'
    rw [hm, hm']
    exact IsotopicB.refl _
  -- so the slopes agree
  have e₁ := Nat.eq_of_mul_eq_mul_left hpos h₁
  have e₂ := Nat.eq_of_mul_eq_mul_left hpos h₂
  have e₃ := Nat.eq_of_mul_eq_mul_left hpos h₃
  have hs : (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by omega
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isotopicB_torus_parallel hpq hW hW' (hm.trans hm'.symm)
  · have h : {x : Circle × Circle | x.1 ^ (- -q) * x.2 ^ (-p) ∈ W'} =
        {x | x.1 ^ (-q) * x.2 ^ p ∈ W'⁻¹} := by
      ext x
      simp [mul_comm]
    rw [h]
    refine isotopicB_torus_parallel hpq hW hW'.inv ?_
    rw [hm, ← hm', ← image_inv_eq_inv, inv_injective.encard_image]

/-- The meridian, the longitude and the diagonal of the torus are simple closed curves, the first of
them is a pants decomposition, and two multicurves with the same geometric intersection numbers with
the three curves are isotopic. -/
theorem isPantsDecomposition_and_isotopicB_torus {P : Fin 3 → Set (Circle × Circle)}
    (hP : P = ![{x | x.2 = 1}, {x | x.1 = 1}, {x | x.1 = x.2}]) :
    (∀ i, IsSimpleClosedCurve (P i)) ∧
      (∃ (n : ℕ) (h : n ≤ 3), Function.Injective (P ∘ Fin.castLE h) ∧
        IsPantsDecomposition (range (P ∘ Fin.castLE h))) ∧
      ∀ α β, IsMulticurve α → IsMulticurve β →
        (∀ i, geometricIntersection α (P i) = geometricIntersection β (P i)) → IsotopicB α β := by
  subst hP
  refine ⟨fun i => ?_, ⟨1, by decide, Function.injective_of_subsingleton _, ?_⟩,
    fun α β hα hβ h => ?_⟩
  · fin_cases i
    · exact isSimpleClosedCurve_torus_meridian
    · exact isSimpleClosedCurve_torus_longitude
    · exact isSimpleClosedCurve_torus_diagonal
  · have h := isPantsDecomposition_finset_meridian
    rw [Finset.coe_singleton] at h
    rw [range_unique]
    exact h
  · exact hα.isotopicB_torus_of_geometricIntersection_eq hβ (h 0) (h 1) (h 2)

end Surface
