import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Margins
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.GenericReparam
import Canon.Other.Proofs.Lemmas.Knot.MoveFramed
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.BlackboardFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingAxes

/-!
# General position with a crossing site kept

A small shear puts a framed link with a crossing site in general position. Between the heights
`-2` and `2` over the site it is replaced by a translation, which only slides the two straight
branches along themselves, so the site moves rigidly.

## Main results

* `Canon.SpatialFramedLink.CrossingSite.exists_isGeneric`
-/

noncomputable section

open scoped ContDiff Topology
open Filter Set Function

namespace Canon

open GeneralPosition GaussIntegral

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace SiteShear

/-- The displacement of a shear, replaced by a translation where `χ = 1`. -/
def field (χ : E → ℝ) (v : ℝ × ℝ) (x : E) : E :=
  !₂[(1 - χ x) * (x 2 * v.1) - χ x * v.2, (1 - χ x) * (x 2 * v.2) - χ x * v.1, 0]

variable {χ : E → ℝ}

lemma field_eq_smul (v : ℝ × ℝ) (x : E) :
    field χ v x = v.1 • field χ (1, 0) x + v.2 • field χ (0, 1) x := by
  ext l
  fin_cases l <;> simp [field] <;> ring

lemma field_zero (x : E) : field χ 0 x = 0 := by
  rw [field_eq_smul]
  simp

lemma contDiff_field (hχ : ContDiff ℝ ∞ χ) (v : ℝ × ℝ) : ContDiff ℝ ∞ (field χ v) := by
  have hc : ∀ l : Fin 3, ContDiff ℝ ∞ fun x : E => x l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  have h2 := hc 2
  refine contDiff_euclidean.2 fun l => ?_
  fin_cases l <;> simp [field] <;> fun_prop

lemma field_of_eq_zero (v : ℝ × ℝ) {x : E} (h : χ x = 0) : x + field χ v x = shearBy v x := by
  ext l
  fin_cases l <;> simp [field, h, shearBy] <;> ring

lemma field_of_eq_one (v : ℝ × ℝ) {x : E} (h : χ x = 1) :
    field χ v x = !₂[-v.2, -v.1, 0] := by
  ext l
  fin_cases l <;> simp [field, h]

/-- The displacement has bounded derivative. -/
lemma exists_nnnorm_fderiv_field_le (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (v : ℝ × ℝ) : ∃ C : ℝ, ∀ x, ‖fderiv ℝ (field χ v) x‖ ≤ C := by
  let Λ : E →L[ℝ] E :=
    (EuclideanSpace.proj (2 : Fin 3) : E →L[ℝ] ℝ).smulRight !₂[v.1, v.2, 0]
  set g : E → E := fun x => χ x • (!₂[-v.2, -v.1, 0] - Λ x) with hg
  have hgs : ContDiff ℝ ∞ g := hχ.smul (contDiff_const.sub Λ.contDiff)
  have he : field χ v = fun x => Λ x + g x := by
    funext x
    ext l
    fin_cases l <;> simp [field, g, Λ] <;> ring
  have hsupp : HasCompactSupport g := hs.smul_right
  obtain ⟨C, hC⟩ := (hgs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  refine ⟨‖Λ‖ + C, fun x => ?_⟩
  rw [he, fderiv_fun_add Λ.differentiableAt (hgs.differentiable (by simp) x), Λ.fderiv]
  exact (norm_add_le _ _).trans (by linarith [hC x])

/-- Small displacements have derivative at most a half. -/
lemma eventually_nnnorm_fderiv_field_le (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ x, ‖fderiv ℝ (field χ v) x‖₊ ≤ 1 / 2 := by
  obtain ⟨C, hC⟩ := exists_nnnorm_fderiv_field_le hχ hs (1, 0)
  obtain ⟨C', hC'⟩ := exists_nnnorm_fderiv_field_le hχ hs (0, 1)
  have h0 : ∀ᶠ v : ℝ × ℝ in 𝓝 0, |v.1| * C + |v.2| * C' < 1 / 2 := by
    refine (Continuous.tendsto' ?_ 0 0 (by simp)).eventually (gt_mem_nhds (by norm_num))
    fun_prop
  filter_upwards [h0] with v hv x
  have hd := fun w : ℝ × ℝ => (contDiff_field hχ w).differentiable (by simp) x
  have he : field χ v = fun x => v.1 • field χ (1, 0) x + v.2 • field χ (0, 1) x :=
    funext (field_eq_smul v)
  rw [← NNReal.coe_le_coe, coe_nnnorm, he, fderiv_fun_add ((hd (1, 0)).fun_const_smul v.1)
    ((hd (0, 1)).fun_const_smul v.2), fderiv_fun_const_smul (hd _), fderiv_fun_const_smul (hd _)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  push_cast
  nlinarith [hC x, hC' x, abs_nonneg v.1, abs_nonneg v.2]

/-- A cutoff that is one on an inner box over `p` and zero off an outer one. -/
lemma exists_cutoff (p : ℝ × ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, ‖(x 0, x 1) - p‖ ≤ r / 4 → |x 2| ≤ 2 → χ x = 1) ∧
      ∀ x, ¬(‖(x 0, x 1) - p‖ ≤ r / 2 ∧ |x 2| ≤ 2 + δ) → χ x = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let c : ContDiffBump (0 : ℝ) := ⟨2, 2 + δ, by norm_num, by linarith⟩
  have hb0 : ∀ u, r / 2 < |u| → b u = 0 := fun u hu => b.zero_of_le_dist (by simpa using hu.le)
  have hc0 : ∀ u, 2 + δ < |u| → c u = 0 := fun u hu => c.zero_of_le_dist (by simpa using hu.le)
  set χ : E → ℝ := fun x => b (x 0 - p.1) * b (x 1 - p.2) * c (x 2) with hχ
  have hco : ∀ l : Fin 3, ContDiff ℝ ∞ fun x : E => x l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  have hout : ∀ x : E, ¬(‖(x 0, x 1) - p‖ ≤ r / 2 ∧ |x 2| ≤ 2 + δ) → χ x = 0 := fun x hx => by
    by_cases h0 : r / 2 < |x 0 - p.1|
    · simp [hχ, hb0 _ h0]
    by_cases h1 : r / 2 < |x 1 - p.2|
    · simp [hχ, hb0 _ h1]
    by_cases h2 : 2 + δ < |x 2|
    · simp [hχ, hc0 _ h2]
    exact absurd ⟨norm_prod_le_iff.2 ⟨not_lt.1 h0, not_lt.1 h1⟩, not_lt.1 h2⟩ hx
  refine ⟨χ, ((b.contDiff.comp ((hco 0).sub contDiff_const)).mul
    (b.contDiff.comp ((hco 1).sub contDiff_const))).mul (c.contDiff.comp (hco 2)), ?_,
    fun x => ⟨mul_nonneg (mul_nonneg b.nonneg b.nonneg) c.nonneg,
      mul_le_one₀ (mul_le_one₀ b.le_one b.nonneg b.le_one) c.nonneg c.le_one⟩,
    fun x hx hz => ?_, hout⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (!₂[p.1, p.2, 0] : E) (r + r + (2 + δ))) fun x hx => ?_
    obtain ⟨h, hz⟩ := of_not_not (mt (hout x) hx)
    obtain ⟨h0, h1⟩ := norm_prod_le_iff.1 h
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at h0 h1
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_le.1 h0, abs_le.1 h1, abs_le.1 hz, sq_abs (x 0 - p.1), sq_abs (x 1 - p.2),
      sq_abs (x 2), abs_nonneg (x 0 - p.1), abs_nonneg (x 1 - p.2), abs_nonneg (x 2)]
  · obtain ⟨h0, h1⟩ := norm_prod_le_iff.1 hx
    have hb1 : ∀ u, |u| ≤ r / 4 → b u = 1 := fun u hu =>
      b.one_of_mem_closedBall (by simpa using hu)
    simp only [hχ]
    rw [hb1 _ (by simpa using h0), hb1 _ (by simpa using h1),
      c.one_of_mem_closedBall (x := x 2) (by simpa [c] using hz)]
    norm_num

end SiteShear

open SiteShear

namespace SpatialFramedLink.CrossingSite

variable {F : SpatialFramedLink} {i j : Fin F.numComponents} {p : ℝ × ℝ} {r : ℝ}

/-- Over the half square nothing comes close to the box from outside it. -/
lemma exists_margin (hs : F.CrossingSite i j p r) :
    ∃ δ > 0, ∀ k t, ‖F.shadow k t - p‖ ≤ r / 2 → |F.curve k t 2| ≤ 2 + δ →
      |F.curve k t 2| ≤ 2 := by
  have hr := hs.pos
  have hgt : ∀ k t, ‖F.shadow k t - p‖ ≤ r / 2 → 2 ≤ |F.curve k t 2| →
      0 < |F.curve k t 2| - 2 := fun k t h h2 => by
    rcases h2.eq_or_lt with h2 | h2
    · obtain ⟨s, hsr, m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hs.clear k t (by linarith) h2.symm.le
      · rw [F.curve_add_int, (hs.upper_eq s hsr).1] at h2
        simp at h2
      · rw [F.curve_add_int, (hs.lower_eq s hsr).1] at h2
        simp at h2
    · linarith
  have hz : ∀ k, Continuous fun t => |F.curve k t 2| := fun k =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (F.smooth k).continuous)).abs
  have hS : ∀ k, IsCompact {t ∈ Icc (0 : ℝ) 1 | ‖F.shadow k t - p‖ ≤ r / 2 ∧
      2 ≤ |F.curve k t 2|} := fun k =>
    isCompact_Icc.inter_right ((isClosed_le (((F.contDiff_shadow_infty k).continuous.sub
      continuous_const).norm) continuous_const).inter (isClosed_le continuous_const (hz k)))
  obtain ⟨δ, hδ, hle⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioi (0 : ℝ)).and
    (eventually_all.2 fun k => Braiding.eventually_le_of_pos (hS k)
      ((hz k).sub continuous_const).continuousOn fun t ht => hgt k t ht.2.1 ht.2.2)).exists
  refine ⟨δ / 2, half_pos hδ, fun k t hsh ht => not_lt.1 fun h2 => ?_⟩
  have hsh' : F.shadow k (Int.fract t) = F.shadow k t := by
    rw [← F.shadow_add_int k (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  have hcu : F.curve k (Int.fract t) = F.curve k t := by
    rw [← F.curve_add_int k (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  have := hle k (Int.fract t)
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by rwa [hsh'], by rw [hcu]; exact h2.le⟩
  simp only [Pi.sub_apply, hcu] at this
  linarith [show (0 : ℝ) < δ from hδ]

/-- In a small shear with the site kept, a point near the site follows the sheared branch. -/
lemma exists_follows (hs : F.CrossingSite i j p r) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {v : ℝ × ℝ} (hv : ‖v‖ ≤ r / 24) {k : Fin F.numComponents}
    {t : ℝ} (ht : ‖F.shadow k t - p‖ ≤ r / 2) (hz : |F.curve k t 2| ≤ 2) :
    ∃ T : ℝ → ℝ, DifferentiableAt ℝ T t ∧
      (fun u => F.curve k u + field χ v (F.curve k u)) =ᶠ[𝓝 t]
        fun u => shearBy v (F.curve k (T u)) := by
  have hr := hs.pos
  obtain ⟨hv1, hv2⟩ := norm_prod_le_iff.1 hv
  simp only [Real.norm_eq_abs] at hv1 hv2
  obtain ⟨s, hsr, m, hk⟩ := hs.clear k t (by linarith) hz
  have key : ∀ (a c : ℝ), |c| ≤ r / 12 → |s| ≤ r / 2 → t = a + s + m →
      (∀ σ w : ℝ, |σ| ≤ r → |σ + w * c| ≤ r → 0 ≤ w → w ≤ 1 → w = χ (F.curve k (a + σ)) →
        F.curve k (a + σ) + field χ v (F.curve k (a + σ)) =
          shearBy v (F.curve k (a + (σ + w * c)))) →
      ∃ T : ℝ → ℝ, DifferentiableAt ℝ T t ∧
        (fun u => F.curve k u + field χ v (F.curve k u)) =ᶠ[𝓝 t]
          fun u => shearBy v (F.curve k (T u)) := by
    intro a c hc hs2 hta hline
    refine ⟨fun u => u + χ (F.curve k u) * c, differentiableAt_id.add
      (((hχ.comp (F.smooth k)).differentiable (by simp) t).mul_const c), ?_⟩
    filter_upwards [Metric.ball_mem_nhds t (show 0 < r / 4 by linarith)] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    set σ := u - a - m with hσ
    have hu' : u = a + σ + m := by rw [hσ]; ring
    have hσr : |σ| ≤ 3 * r / 4 := by
      have h1 : σ = s + (u - t) := by rw [hσ, hta]; ring
      have := abs_add_le s (u - t)
      rw [h1]; linarith
    have e : F.curve k u = F.curve k (a + σ) := by rw [hu', F.curve_add_int]
    obtain ⟨hw0, hw1⟩ := h01 (F.curve k u)
    have hwc : |χ (F.curve k u) * c| ≤ r / 12 := by
      rw [abs_mul, abs_of_nonneg hw0]; nlinarith [abs_nonneg c]
    have := hline σ (χ (F.curve k u)) (by linarith)
      ((abs_add_le _ _).trans (by linarith)) hw0 hw1 (by rw [e])
    rw [← e] at this
    rw [this]
    rw [show u + χ (F.curve k u) * c = a + (σ + χ (F.curve k u) * c) + m by rw [hu']; ring,
      F.curve_add_int]
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine key hs.upper (-(v.1 + v.2)) ?_ ?_ rfl fun σ w hσ hσ' _ _ hw => ?_
    · rw [abs_neg]; linarith [abs_add_le v.1 v.2]
    · rw [F.shadow_add_int] at ht
      simp [Link.shadow, (hs.upper_eq s hsr).1, Prod.norm_def] at ht
      exact ht
    · rw [(hs.upper_eq σ hσ).1] at hw ⊢
      rw [(hs.upper_eq _ hσ').1]
      ext l
      fin_cases l <;> simp [field, shearBy, ← hw] <;> ring
  · refine key hs.lower (v.2 - v.1) ?_ ?_ rfl fun σ w hσ hσ' _ _ hw => ?_
    · linarith [abs_sub v.2 v.1]
    · rw [F.shadow_add_int] at ht
      simp [Link.shadow, (hs.lower_eq s hsr).1, Prod.norm_def] at ht
      exact ht
    · rw [(hs.lower_eq σ hσ).1] at hw ⊢
      rw [(hs.lower_eq _ hσ').1]
      ext l
      fin_cases l <;> simp [field, shearBy, ← hw] <;> ring

/-- For small displacements a braided link stays braided, and the image of its blackboard field
stays on the same side as the blackboard field. -/
lemma eventually_braided {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hb : F.toLink.IsBraided) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ k t,
      0 < Link.planeCross
        ((F.curve k t + field χ v (F.curve k t)) 0, (F.curve k t + field χ v (F.curve k t)) 1)
        (deriv (fun u => F.curve k u + field χ v (F.curve k u)) t 0,
          deriv (fun u => F.curve k u + field χ v (F.curve k u)) t 1) ∧
      0 < triple (deriv (fun u => F.curve k u + field χ v (F.curve k u)) t)
        (blackboardField (F.curve k) t +
          fderiv ℝ (field χ v) (F.curve k t) (blackboardField (F.curve k) t)) !₂[0, 0, 1] := by
  refine eventually_all.2 fun k => ?_
  have him : IsShadowImmersed (F.curve k) := Link.isShadowImmersed (fun i t h0 => by
    have h : 0 < Link.planeCross _ (deriv (F.shadow i) t) := hb i t
    simp [h0, Link.planeCross] at h) k
  have hf := contDiff_field hχ
  have hd : ∀ v t, deriv (fun u => F.curve k u + field χ v (F.curve k u)) t =
      deriv (F.curve k) t + (v.1 • deriv (fun u => field χ (1, 0) (F.curve k u)) t +
        v.2 • deriv (fun u => field χ (0, 1) (F.curve k u)) t) := fun v t => by
    have h := fun w => ((hf w).comp (F.smooth k)).differentiable (by simp) t
    rw [funext fun u => congrArg (F.curve k u + ·) (field_eq_smul v (F.curve k u))]
    exact (((F.smooth k).differentiable (by simp) t).hasDerivAt.add
      (((h (1, 0)).hasDerivAt.const_smul v.1).add ((h (0, 1)).hasDerivAt.const_smul v.2))).deriv
  have hD : ∀ v x (y : E), fderiv ℝ (field χ v) x y =
      v.1 • fderiv ℝ (field χ (1, 0)) x y + v.2 • fderiv ℝ (field χ (0, 1)) x y := fun v x y => by
    have h := fun w => (hf w).differentiable (by simp) x
    rw [funext (field_eq_smul v), fderiv_fun_add ((h (1, 0)).fun_const_smul v.1)
      ((h (0, 1)).fun_const_smul v.2),
      fderiv_fun_const_smul (h _), fderiv_fun_const_smul (h _)]
    rfl
  have c0 := (F.smooth k).continuous
  have c1 := (contDiff_infty_iff_deriv.1 (F.smooth k)).2.continuous
  have cb := (contDiff_blackboardField him).continuous
  have ce := fun w => ((hf w).continuous_fderiv (by simp)).comp c0 |>.clm_apply cb
  have cd := fun w => (contDiff_infty_iff_deriv.1 ((hf w).comp (F.smooth k))).2.continuous
  have cf := fun w => ((hf w).continuous).comp c0
  set P : (ℝ × ℝ) × ℝ → E := fun q =>
    F.curve k q.2 + field χ q.1 (F.curve k q.2) with hP
  set V : (ℝ × ℝ) × ℝ → E := fun q =>
    deriv (fun u => F.curve k u + field χ q.1 (F.curve k u)) q.2 with hV
  set W : (ℝ × ℝ) × ℝ → E := fun q => blackboardField (F.curve k) q.2 +
    fderiv ℝ (field χ q.1) (F.curve k q.2) (blackboardField (F.curve k) q.2) with hW
  have hPc : Continuous P := by
    rw [show P = fun q => F.curve k q.2 + (q.1.1 • field χ (1, 0) (F.curve k q.2) +
      q.1.2 • field χ (0, 1) (F.curve k q.2)) from
        funext fun q => congrArg (F.curve k q.2 + ·) (field_eq_smul q.1 _)]
    exact (c0.comp continuous_snd).add ((continuous_fst.fst.smul
      ((cf _).comp continuous_snd)).add (continuous_fst.snd.smul ((cf _).comp continuous_snd)))
  have hVc : Continuous V := by
    rw [show V = _ from funext fun q => hd q.1 q.2]
    exact (c1.comp continuous_snd).add ((continuous_fst.fst.smul
      ((cd _).comp continuous_snd)).add (continuous_fst.snd.smul ((cd _).comp continuous_snd)))
  have hWc : Continuous W := by
    rw [show W = _ from funext fun q => congrArg (blackboardField (F.curve k) q.2 + ·)
      (hD q.1 (F.curve k q.2) (blackboardField (F.curve k) q.2))]
    exact (cb.comp continuous_snd).add ((continuous_fst.fst.smul
      ((ce _).comp continuous_snd)).add (continuous_fst.snd.smul ((ce _).comp continuous_snd)))
  have hl : ∀ {f : (ℝ × ℝ) × ℝ → E} (l : Fin 3), Continuous f → Continuous fun q => f q l :=
    fun l hf => (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp hf
  have hper : ∀ v, Periodic (fun t => (P (v, t), V (v, t), W (v, t))) 1 := fun v t => by
    simp only [hP, hV, hW, F.periodic k t, periodic_blackboardField him t]
    congr 2
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext fun u => by simp only [F.periodic k u])
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      0 < Link.planeCross (P (v, t) 0, P (v, t) 1) (V (v, t) 0, V (v, t) 1) ∧
      0 < triple (V (v, t)) (W (v, t)) !₂[0, 0, 1] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have a0 := hl 0 hPc; have a1 := hl 1 hPc
    have b0 := hl 0 hVc; have b1 := hl 1 hVc; have b2 := hl 2 hVc
    have w0 := hl 0 hWc; have w1 := hl 1 hWc; have w2 := hl 2 hWc
    refine Eventually.and (ContinuousAt.eventually_mem ?_ (Ioi_mem_nhds ?_))
      (ContinuousAt.eventually_mem ?_ (Ioi_mem_nhds ?_))
    · simp only [Link.planeCross]; fun_prop
    · have h := hb k t
      rw [F.toLink.deriv_shadow] at h
      rw [show P (0, t) = F.curve k t by simp [hP, field_zero],
        show V (0, t) = deriv (F.curve k) t by simp [hV, field_zero]]
      exact h
    · simp only [triple_def]; fun_prop
    · have h : W (0, t) = blackboardField (F.curve k) t := by
        simp [hW, show field χ 0 = fun _ => (0 : E) from funext field_zero]
      have h' : V (0, t) = deriv (F.curve k) t := by simp [hV, field_zero]
      simpa [h, h', triple_blackboard] using him.sq_pos t
  filter_upwards [hev] with v hv t
  have := hv (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have e := (hper v).sub_int_mul_eq ⌊t⌋ (x := t)
  rw [mul_one] at e
  simp only [Prod.mk.injEq] at e
  rw [show Int.fract t = t - ⌊t⌋ from rfl, e.1, e.2.1, e.2.2] at this
  exact this

/-- **A crossing site survives a shear into general position**, moving a little; a braided link
stays braided and keeps its blackboard framings. -/
theorem exists_isGeneric (hs : F.CrossingSite i j p r) {η : ℝ} (hη : 0 < η) :
    ∃ (M : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin M.numComponents) (p' : ℝ × ℝ)
      (r' : ℝ), M.toLink.IsGeneric ∧ Nonempty (M.CrossingSite (e i) (e j) p' r') ∧
      F.IsSiteMove M e p p' ∧ ‖p' - p‖ < η ∧
      (F.toLink.IsBraided → M.toLink.IsBraided ∧
        ∀ k, AreFramingsHomotopic (F.curve k) (F.framing k) (blackboardField (F.curve k)) →
          AreFramingsHomotopic (M.curve (e k)) (M.framing (e k))
            (blackboardField (M.curve (e k)))) := by
  have hr := hs.pos
  obtain ⟨δ, hδ, hmargin⟩ := hs.exists_margin
  obtain ⟨χ, hχ, hχs, h01, hin, hout⟩ := exists_cutoff p hr hδ
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ‖v‖ < min η (r / 24) ∧
      (∀ x, ‖fderiv ℝ (field χ v) x‖₊ ≤ 1 / 2) ∧ (F.toLink.IsBraided → ∀ k t,
      0 < Link.planeCross
        ((F.curve k t + field χ v (F.curve k t)) 0, (F.curve k t + field χ v (F.curve k t)) 1)
        (deriv (fun u => F.curve k u + field χ v (F.curve k u)) t 0,
          deriv (fun u => F.curve k u + field χ v (F.curve k u)) t 1) ∧
      0 < triple (deriv (fun u => F.curve k u + field χ v (F.curve k u)) t)
        (blackboardField (F.curve k) t +
          fderiv ℝ (field χ v) (F.curve k t) (blackboardField (F.curve k) t)) !₂[0, 0, 1]) := by
    refine ((continuous_norm.tendsto' 0 0 norm_zero).eventually
      (gt_mem_nhds (lt_min hη (by positivity)))).and
      ((eventually_nnnorm_fderiv_field_le hχ hχs).and ?_)
    by_cases hb : F.toLink.IsBraided
    · exact (eventually_braided hχ hb).mono fun v hv _ => hv
    · exact Eventually.of_forall fun v h => absurd h hb
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨v, hvρ, hgen⟩ := exists_mem_isGeneric_shearLink F.toLink Metric.isOpen_ball
    (Metric.nonempty_ball.2 hρ)
  obtain ⟨hv, hsmall, hbraid⟩ := hball v hvρ
  have hvr : ‖v‖ ≤ r / 24 := (hv.trans_le (min_le_right _ _)).le
  obtain ⟨hv1, hv2⟩ := norm_prod_le_iff.1 hvr
  simp only [Real.norm_eq_abs] at hv1 hv2
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_small (contDiff_field hχ v) hsmall
  set p' : ℝ × ℝ := (p.1 - v.2, p.2 - v.1) with hp'
  have hcurve : ∀ k t, (F.move ψ).curve k t = F.curve k t + field χ v (F.curve k t) :=
    fun k t => hψ _
  have hD : ∀ x, fderiv ℝ (ψ.toFun 1) x = .id ℝ E + fderiv ℝ (field χ v) x := fun x => by
    rw [funext hψ, fderiv_fun_add differentiableAt_fun_id
      ((contDiff_field hχ v).differentiable (by simp) x), fderiv_fun_id]
  have hfix : ∀ x : E, ‖(x 0, x 1) - p‖ < r / 4 → |x 2| < 2 →
      ψ.toFun 1 x = x + !₂[-v.2, -v.1, 0] ∧ fderiv ℝ (ψ.toFun 1) x = .id ℝ E := fun x hx hz => by
    have hf : ψ.toFun 1 =ᶠ[𝓝 x] fun y => y + !₂[-v.2, -v.1, 0] := by
      have c : ∀ l : Fin 3, Continuous fun y : E => y l := fun l =>
        (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
      filter_upwards [(isOpen_lt ((((c 0).prodMk (c 1)).sub continuous_const).norm)
        continuous_const).mem_nhds hx, (isOpen_lt (c 2).abs continuous_const).mem_nhds hz]
        with y hy hy2
      rw [hψ, field_of_eq_one v (hin y (le_of_lt hy) (le_of_lt hy2))]
    refine ⟨hf.eq_of_nhds, ?_⟩
    rw [hf.fderiv_eq, fderiv_add_const, fderiv_fun_id]
  have hsite : (F.move ψ).CrossingSite i j p' (r / 8) := by
    refine ⟨hs.upper, hs.lower, hs.ne, by positivity, fun s h => ?_, fun s h => ?_,
      fun k t hk hz => ?_⟩
    · obtain ⟨e1, e2⟩ := hs.upper_eq s (by linarith)
      obtain ⟨f1, f2⟩ := hfix (F.curve i (hs.upper + s))
        (by rw [e1]; simp [Prod.norm_def]; linarith) (by rw [e1]; simp)
      refine ⟨(show _ = ψ.toFun 1 (F.curve i (hs.upper + s)) from rfl).trans ?_,
        (show _ = fderiv ℝ (ψ.toFun 1) _ _ from rfl).trans (by rw [f2, e2]; rfl)⟩
      rw [f1, e1]
      ext l
      fin_cases l <;> simp [hp'] <;> ring
    · obtain ⟨e1, e2⟩ := hs.lower_eq s (by linarith)
      obtain ⟨f1, f2⟩ := hfix (F.curve j (hs.lower + s))
        (by rw [e1]; simp [Prod.norm_def]; linarith) (by rw [e1]; simp)
      refine ⟨(show _ = ψ.toFun 1 (F.curve j (hs.lower + s)) from rfl).trans ?_,
        (show _ = fderiv ℝ (ψ.toFun 1) _ _ from rfl).trans (by rw [f2, e2]; rfl)⟩
      rw [f1, e1]
      ext l
      fin_cases l <;> simp [hp'] <;> ring
    · change Fin F.numComponents at k
      have hc' := hcurve k t
      change ‖((F.move ψ).curve k t 0, (F.move ψ).curve k t 1) - p'‖ ≤ r / 8 at hk
      erw [hc'] at hk hz
      set x := F.curve k t with hx
      have hz' : |x 2| ≤ 2 := by simpa [field] using hz
      obtain ⟨hk0, hk1⟩ := norm_prod_le_iff.1 hk
      simp [field, hp', Real.norm_eq_abs] at hk0 hk1
      obtain ⟨hw0, hw1⟩ := h01 x
      have hb0 : |(1 - χ x) * (x 2 * v.1 + v.2)| ≤ r / 8 := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - χ x)]
        have h3 := abs_add_le (x 2 * v.1) v.2
        rw [abs_mul] at h3
        nlinarith [mul_le_mul hz' hv1 (abs_nonneg _) (by norm_num),
          abs_nonneg (x 2 * v.1 + v.2)]
      have hb1 : |(1 - χ x) * (x 2 * v.2 + v.1)| ≤ r / 8 := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - χ x)]
        have h3 := abs_add_le (x 2 * v.2) v.1
        rw [abs_mul] at h3
        nlinarith [mul_le_mul hz' hv2 (abs_nonneg _) (by norm_num),
          abs_nonneg (x 2 * v.2 + v.1)]
      have h4 : ‖(x 0, x 1) - p‖ ≤ r / 4 := by
        refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub,
          Real.norm_eq_abs, abs_le]
        · constructor <;> linarith [abs_le.1 hk0, abs_le.1 hb0]
        · constructor <;> linarith [abs_le.1 hk1, abs_le.1 hb1]
      have hone := hin x h4 hz'
      simp [hone] at hk0 hk1
      obtain ⟨s, hsr, m, hkt⟩ := hs.clear k t
        (show ‖(x 0, x 1) - p‖ ≤ r by linarith) hz'
      refine ⟨s, ?_, m, hkt⟩
      rcases hkt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hx, F.curve_add_int, (hs.upper_eq s hsr).1] at hk0
        simp at hk0
        rwa [show p.1 + s + -v.2 - (p.1 - v.2) = s by ring] at hk0
      · rw [hx, F.curve_add_int, (hs.lower_eq s hsr).1] at hk0
        simp at hk0
        rwa [show p.1 - s + -v.2 - (p.1 - v.2) = -s by ring, abs_neg] at hk0
  refine ⟨F.move ψ, Equiv.refl _, p', r / 8, hgen.of_follows (e := fun k => k) fun k t => ?_,
    ⟨hsite⟩, ⟨ψ, r / 4, by positivity, fun _ _ => rfl,
      fun k => ((F.move ψ).isFraming k).homotopic_refl, fun q hq hz => ?_⟩, ?_,
    fun hb => ⟨fun k t => ?_, fun k hk => ?_⟩⟩
  · change Fin F.numComponents at k
    by_cases h : ‖F.shadow k t - p‖ ≤ r / 2 ∧ |F.curve k t 2| ≤ 2 + δ
    · obtain ⟨T, hT, hev⟩ := hs.exists_follows hχ h01 hvr h.1 (hmargin k t h.1 h.2)
      exact ⟨T, hT, hev.mono fun u hu => (hcurve k u).trans hu⟩
    · refine ⟨fun u => u, differentiableAt_id, ?_⟩
      have hopen : IsOpen {u | ¬(‖F.shadow k u - p‖ ≤ r / 2 ∧ |F.curve k u 2| ≤ 2 + δ)} :=
        ((isClosed_le (((F.contDiff_shadow_infty k).continuous.sub continuous_const).norm)
          continuous_const).inter (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ)
            (2 : Fin 3)).continuous.comp (F.smooth k).continuous).abs
              continuous_const)).isOpen_compl
      filter_upwards [hopen.mem_nhds h] with u hu
      exact (hcurve k u).trans (field_of_eq_zero v (hout _ hu))
  · rw [hψ, field_of_eq_one v (hin q hq hz)]
    ext l
    fin_cases l <;> simp [hp']
  · have : p' - p = (-v.2, -v.1) := by ext <;> simp [hp']
    rw [this]
    refine lt_of_le_of_lt ?_ (hv.trans_le (min_le_left _ _))
    rw [Prod.norm_def, Prod.norm_def, norm_neg, norm_neg, max_comm]
  · change Fin F.numComponents at k
    show 0 < Link.planeCross ((F.move ψ).shadow k t) (deriv ((F.move ψ).shadow k) t)
    have hcf : (F.move ψ).curve k = fun u => F.curve k u + field χ v (F.curve k u) :=
      funext (hcurve k)
    erw [(F.move ψ).toLink.deriv_shadow k t]
    simp only [Link.shadow]
    erw [hcf]
    exact (hbraid hb k t).1
  · show AreFramingsHomotopic (fun u => ψ.toFun 1 (F.curve k u))
      (fun u => fderiv ℝ (ψ.toFun 1) (F.curve k u) (F.framing k u))
      (blackboardField fun u => ψ.toFun 1 (F.curve k u))
    have h1 := hk.map (ψ.smooth_at 1) (ψ.smooth_inv_at 1) (ψ.left_inv 1) (F.smooth k)
      (F.periodic k)
    have him : IsShadowImmersed (F.curve k) := Link.isShadowImmersed (fun i t h0 => by
      have h : 0 < Link.planeCross _ (deriv (F.shadow i) t) := hb i t
      simp [h0, Link.planeCross] at h) k
    have hfr := (F.toLink.blackboard (fun i t h0 => by
      have h : 0 < Link.planeCross _ (deriv (F.shadow i) t) := hb i t
      simp [h0, Link.planeCross] at h)).isFraming k
    have hfr' : IsFraming (fun u => ψ.toFun 1 (F.curve k u))
        (fun u => fderiv ℝ (ψ.toFun 1) (F.curve k u) (blackboardField (F.curve k) u)) :=
      hfr.map (ψ.smooth_at 1) (ψ.smooth_inv_at 1) (ψ.left_inv 1) (F.smooth k) (F.periodic k)
    have him' : IsShadowImmersed (fun u => ψ.toFun 1 (F.curve k u)) := by
      refine ⟨(ψ.smooth_at 1).comp (F.smooth k), fun u => by simp [F.periodic k u], fun u => ?_⟩
      have h := (hbraid hb k u).1
      rw [show (fun u => ψ.toFun 1 (F.curve k u)) = fun u => F.curve k u + field χ v (F.curve k u)
        from funext fun u => hψ _]
      simp only [Link.planeCross] at h
      by_contra hc
      push Not at hc
      have h0 : deriv (fun u => F.curve k u + field χ v (F.curve k u)) u 0 = 0 := by
        nlinarith [sq_nonneg (deriv (fun u => F.curve k u + field χ v (F.curve k u)) u 0),
          sq_nonneg (deriv (fun u => F.curve k u + field χ v (F.curve k u)) u 1)]
      have h1 : deriv (fun u => F.curve k u + field χ v (F.curve k u)) u 1 = 0 := by
        nlinarith [sq_nonneg (deriv (fun u => F.curve k u + field χ v (F.curve k u)) u 1)]
      simp [h0, h1] at h
    refine h1.trans (areFramingsHomotopic_of_triple_pos (B := fun _ => !₂[0, 0, 1])
      hfr'.smooth hfr'.periodic (contDiff_blackboardField him') (periodic_blackboardField him')
      (fun u => ?_) fun u => ?_)
    · rw [hD, show (fun u => ψ.toFun 1 (F.curve k u)) = fun u => F.curve k u +
        field χ v (F.curve k u) from funext fun u => hψ _]
      exact (hbraid hb k u).2
    · rw [triple_blackboard]
      exact him'.sq_pos u

end SpatialFramedLink.CrossingSite

end Canon

end
