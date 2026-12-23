import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Domain
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The two sheets of a doubled disc with holes

The double of a disc with holes is connected. Away from the rims of the holes its two sheets fit
along the outer circle into a sphere, which is the stereographic picture of the disc and of its
mirror image, and leave out two closed discs for each hole.

## Main definitions

* `HoledDisc.toSphere`: the map of the surface off the rims into the sphere;
* `HoledDisc.capDisc k σ`: the two discs left out at a hole.

## Main results

* `HoledDisc.connectedSpace_surface`;
* `HoledDisc.isEmbedding_toSphere`, `HoledDisc.compl_range_toSphere`.
-/

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Topology

namespace Canon

/-- A closed disc inside an open connected set of the plane does not disconnect it. -/
theorem isPreconnected_sdiff_closedBall {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {a : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : closedBall a r ⊆ U) :
    IsPreconnected (U \ closedBall a r) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall a r).exists_thickening_subset_open hU h
  rw [thickening_closedBall hδ hr] at hsub
  set A := ball a (δ + r) \ closedBall a r with hAdef
  have hA : IsPreconnected A := by
    have he : A = (fun q : ℝ × ℝ => a + (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
        (Ioo r (δ + r) ×ˢ univ) := by
      ext x
      constructor
      · intro hx
        simp only [hAdef, Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le] at hx
        exact ⟨(‖x - a‖, Complex.arg (x - a)), ⟨⟨hx.2, hx.1⟩, trivial⟩, by
          simp [Complex.norm_mul_exp_arg_mul_I]⟩
      · rintro ⟨⟨ρ, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
        have hρ : 0 ≤ ρ := hr.trans h1.le
        simp [hAdef, dist_eq_norm, abs_of_nonneg hρ, h1, h2]
    rw [he]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  intro u v hu hv hcov ⟨xu, hxu⟩ ⟨xv, hxv⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hex : ∀ x ∈ U \ closedBall a r, x ∈ u → x ∈ v → False := fun x hx h₁ h₂ =>
    (eq_empty_iff_forall_notMem.1 hne) x ⟨hx, h₁, h₂⟩
  have hAU : A ⊆ U \ closedBall a r := fun x hx => ⟨hsub hx.1, hx.2⟩
  have main : ∀ p q : Set ℂ, IsOpen p → IsOpen q → U \ closedBall a r ⊆ p ∪ q →
      (∀ x ∈ U \ closedBall a r, x ∈ p → x ∈ q → False) → A ⊆ p →
      ∀ x ∈ U \ closedBall a r, x ∈ q → False := by
    intro p q hp hq hpq hex' hAp x hx hxq
    obtain ⟨y, hyU, hy1, hy2⟩ := hc (p ∪ ball a (δ + r)) (q ∩ (closedBall a r)ᶜ)
      (hp.union isOpen_ball) (hq.inter isClosed_closedBall.isOpen_compl)
      (fun y hy => by
        by_cases hyB : y ∈ closedBall a r
        · exact .inl (.inr ((closedBall_subset_ball (by linarith)) hyB))
        · exact (hpq ⟨hy, hyB⟩).elim (fun h => .inl (.inl h)) fun h => .inr ⟨h, hyB⟩)
      ⟨a, h (mem_closedBall_self hr), .inr (mem_ball_self (by linarith))⟩
      ⟨x, hx.1, hxq, hx.2⟩
    exact hex' y ⟨hyU, hy2.2⟩ (hy1.elim id fun hb => hAp ⟨hb, hy2.2⟩) hy2.1
  by_cases hu' : A ⊆ u
  · exact main u v hu hv hcov hex hu' xv hxv.1 hxv.2
  refine main v u hv hu (union_comm u v ▸ hcov) (fun x hx h₁ h₂ => hex x hx h₂ h₁) ?_ xu hxu.1
    hxu.2
  by_contra hv'
  obtain ⟨y, hy, hyu⟩ := not_subset.1 hu'
  obtain ⟨y', hy', hyv⟩ := not_subset.1 hv'
  obtain ⟨z, hz, hzu, hzv⟩ := hA u v hu hv (hAU.trans hcov)
    ⟨y', hy', (hcov (hAU hy')).resolve_right hyv⟩ ⟨y, hy, (hcov (hAU hy)).resolve_left hyu⟩
  exact hex z (hAU hz) hzu hzv

namespace HoledDisc

variable {g : ℕ} (D : HoledDisc g)

/-- The inside of the domain is connected. -/
theorem isPreconnected_setOf_potential_pos : IsPreconnected {p | 0 < D.potential p} := by
  classical
  suffices h : ∀ s : Finset (Fin g), IsOpen (ball (0 : ℂ) D.radius \
      ⋃ k ∈ s, closedBall (D.centre k) (D.holeRadius k)) ∧ IsPreconnected (ball (0 : ℂ) D.radius \
      ⋃ k ∈ s, closedBall (D.centre k) (D.holeRadius k)) by
    convert (h Finset.univ).2 using 1
    ext p
    simp [D.potential_pos_iff, dist_eq_norm]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simpa using isOpen_ball (x := (0 : ℂ)) (r := D.radius),
      by simpa using (convex_ball (0 : ℂ) D.radius).isPreconnected⟩
  | @insert k s hk ih =>
    rw [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff]
    refine ⟨ih.1.sdiff isClosed_closedBall,
      isPreconnected_sdiff_closedBall ih.1 ih.2 (D.holeRadius_pos k).le fun p hp => ⟨?_, ?_⟩⟩
    · rw [mem_closedBall, dist_eq_norm] at hp
      rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le p (D.centre k), D.norm_centre_add_lt k]
    · simp only [mem_iUnion, not_exists]
      intro l hl hpl
      exact (closedBall_disjoint_closedBall (by
        rw [dist_eq_norm]
        exact D.holeRadius_add_lt_norm (fun e : k = l => hk (e ▸ hl)))).notMem_of_mem_left hp hpl

/-- The domain is the closure of its inside. -/
theorem setOf_potential_nonneg_subset_closure :
    {p | 0 ≤ D.potential p} ⊆ closure {p | 0 < D.potential p} := by
  intro p (hp : 0 ≤ D.potential p)
  rcases hp.lt_or_eq with h | h
  · exact subset_closure h
  obtain ⟨v, a, ha, hd⟩ := D.exists_hasDerivAt_potential_ne_zero h.symm
  have hd' : HasDerivAt (fun s : ℝ => D.potential (p + s • a • v)) (a * a) 0 := by
    have := HasDerivAt.comp_of_eq (0 : ℝ) hd ((hasDerivAt_id (0 : ℝ)).mul_const a) (by simp)
    simpa [comp_def, mul_smul, mul_assoc] using this
  have hev := ((hasDerivAt_iff_tendsto_slope.1 hd').mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (lt_mem_nhds (mul_self_pos.2 ha))
  refine mem_closure_of_tendsto (f := fun s : ℝ => p + s • a • v) (b := 𝓝[>] 0) ?_ ?_
  · simpa using ((show Continuous fun s : ℝ => p + s • a • v by fun_prop).tendsto 0).mono_left
      nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  simp only [slope_def_field, zero_smul, add_zero, ← h, sub_zero] at hs
  exact (div_pos_iff.1 hs).resolve_right (fun hn => by linarith [hn.2]) |>.1

/-- The domain is connected. -/
theorem isPreconnected_setOf_potential_nonneg : IsPreconnected {p | 0 ≤ D.potential p} :=
  D.isPreconnected_setOf_potential_pos.subset_closure (fun _ (h : (0 : ℝ) < _) => h.le)
    D.setOf_potential_nonneg_subset_closure

/-- The surface is the union of the two graphs over the domain. -/
theorem setOf_height_eq_zero : {x | D.height x = 0} =
    (fun p => spacePoint p (√(2 * D.potential p))) '' {p | 0 ≤ D.potential p} ∪
      (fun p => spacePoint p (-√(2 * D.potential p))) '' {p | 0 ≤ D.potential p} := by
  ext x
  constructor
  · intro hx
    have hΦ := D.potential_planar hx
    have hs : √(2 * D.potential (planar x)) = |x 2| := by
      rw [hΦ, show 2 * (x 2 ^ 2 / 2) = x 2 ^ 2 by ring, Real.sqrt_sq_eq_abs]
    have hp : 0 ≤ D.potential (planar x) := by rw [hΦ]; positivity
    rcases abs_choice (x 2) with h | h
    · exact .inl ⟨planar x, hp, by simp only [hs, h, spacePoint_planar]⟩
    · exact .inr ⟨planar x, hp, by simp only [hs, h, neg_neg, spacePoint_planar]⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;>
      simp only [mem_ofPred_eq, height_spacePoint, neg_sq,
        Real.sq_sqrt (mul_nonneg zero_le_two hp)] <;> ring

/-- The surface is connected. -/
theorem connectedSpace_surface : ConnectedSpace D.Surface := by
  refine (isConnected_iff_connectedSpace.1 ?_ : ConnectedSpace {x | D.height x = 0})
  have hR : D.potential D.radius = 0 := by
    classical
    exact Finset.prod_eq_zero (Finset.mem_univ none) (by simp [factor])
  have hmem : ∀ σ : ℝ, spacePoint D.radius (σ * √(2 * D.potential D.radius)) =
      spacePoint D.radius 0 := fun σ => by simp [hR]
  rw [D.setOf_height_eq_zero]
  refine ⟨⟨_, .inl ⟨D.radius, hR.ge, rfl⟩⟩, ?_⟩
  have hc : ∀ σ : ℝ, Continuous fun p => spacePoint p (σ * √(2 * D.potential p)) := fun σ =>
    contDiff_spacePoint.continuous.comp (continuous_id.prodMk
      (continuous_const.mul (continuous_const.mul D.contDiff_potential.continuous).sqrt))
  have h1 := D.isPreconnected_setOf_potential_nonneg.image _ (hc 1).continuousOn
  have h2 := D.isPreconnected_setOf_potential_nonneg.image _ (hc (-1)).continuousOn
  have hm : ∀ σ : ℝ, spacePoint D.radius 0 ∈
      (fun p => spacePoint p (σ * √(2 * D.potential p))) '' {p | 0 ≤ D.potential p} :=
    fun σ => ⟨D.radius, hR.ge, hmem σ⟩
  have h := h1.union (spacePoint D.radius 0) (hm 1) (hm (-1)) h2
  simpa using h

/-! ### The planar picture off the rims -/

/-- The product of the factors of the holes. -/
def holeFactor (p : ℂ) : ℝ := ∏ k, D.factor (some k) p

/-- The potential is the factor of the outer circle times those of the holes. -/
theorem potential_eq (p : ℂ) : D.potential p = (D.radius ^ 2 - ‖p‖ ^ 2) * D.holeFactor p := by
  rw [potential, Fintype.prod_option]
  rfl

/-- The point of the sphere over `p`, above for `σ = 1` and below for `σ = -1`. -/
def capPoint (σ : ℝ) (p : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (D.radius ^ 2 + ‖p‖ ^ 2)⁻¹ •
    spacePoint ((2 * D.radius : ℝ) • p) (σ * (D.radius ^ 2 - ‖p‖ ^ 2))

/-- The denominator is positive. -/
theorem den_pos (p : ℂ) : 0 < D.radius ^ 2 + ‖p‖ ^ 2 :=
  add_pos_of_pos_of_nonneg (pow_pos D.radius_pos 2) (sq_nonneg _)

/-- The point is on the sphere. -/
theorem norm_capPoint {σ : ℝ} (hσ : σ ^ 2 = 1) (p : ℂ) : ‖D.capPoint σ p‖ = 1 := by
  rw [capPoint, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (D.den_pos p)),
    inv_mul_eq_one₀ (D.den_pos p).ne', eq_comm, ← sq_eq_sq₀ (norm_nonneg _) (D.den_pos p).le,
    EuclideanSpace.norm_sq_eq]
  simp only [spacePoint, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_pow, hσ, one_mul]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The map is continuous. -/
theorem continuous_capPoint (σ : ℝ) : Continuous (D.capPoint σ) := by
  have h : Continuous fun p : ℂ =>
      ((2 * D.radius : ℝ) • p, σ * (D.radius ^ 2 - ‖p‖ ^ 2)) := by fun_prop
  have hd : Continuous fun p : ℂ => D.radius ^ 2 + ‖p‖ ^ 2 := by fun_prop
  exact (hd.inv₀ fun p => (D.den_pos p).ne').smul (contDiff_spacePoint.continuous.comp h)

/-- The plane point under a point of the sphere. -/
def capShadow (v : UnitSphere 2) : ℂ := (D.radius / (1 + |v.1 2|)) • planar v.1

/-- The shadow is continuous. -/
theorem continuous_capShadow : Continuous D.capShadow := by
  have h : Continuous fun v : UnitSphere 2 => 1 + |v.1 2| :=
    continuous_const.add ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).abs
  exact (continuous_const.div h fun v => by positivity).smul
    (planar.continuous.comp continuous_subtype_val)

/-- The shadow of a point over the disc. -/
theorem capShadow_capPoint {σ : ℝ} (hσ : σ ^ 2 = 1) {p : ℂ} (hp : ‖p‖ ≤ D.radius)
    (v : UnitSphere 2) (hv : v.1 = D.capPoint σ p) : D.capShadow v = p := by
  have h2 : |v.1 2| = (D.radius ^ 2 - ‖p‖ ^ 2) / (D.radius ^ 2 + ‖p‖ ^ 2) := by
    have hs : |σ| = 1 := by rw [← pow_eq_one_iff_of_nonneg (abs_nonneg σ) two_ne_zero, sq_abs, hσ]
    rw [hv, capPoint, PiLp.smul_apply, spacePoint_two, smul_eq_mul, abs_mul, abs_mul, hs, one_mul,
      abs_of_pos (inv_pos.2 (D.den_pos p)),
      abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg p) hp 2)), inv_mul_eq_div]
  rw [capShadow, h2, hv, capPoint, map_smul, planar_spacePoint, smul_smul, smul_smul]
  convert one_smul ℝ p using 2
  have := D.den_pos p
  have hR := D.radius_pos
  field_simp
  ring

/-- Above the shadow of a point of the sphere lies the point. -/
theorem capPoint_capShadow (v : UnitSphere 2) {σ : ℝ} (hσ : v.1 2 = σ * |v.1 2|) :
    D.capPoint σ (D.capShadow v) = v.1 ∧ D.radius ^ 2 - ‖D.capShadow v‖ ^ 2 =
      |v.1 2| * (D.radius ^ 2 + ‖D.capShadow v‖ ^ 2) ∧ ‖D.capShadow v‖ ≤ D.radius := by
  have hn : v.1 0 ^ 2 + v.1 1 ^ 2 + |v.1 2| ^ 2 = 1 := by
    have := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.1 v.2)
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, one_pow] at this
    rw [Fin.sum_univ_three] at this
    rw [sq_abs]
    exact this
  set s := |v.1 2| with hs
  have hs0 : 0 ≤ s := abs_nonneg _
  have hR := D.radius_pos
  have hq : ‖D.capShadow v‖ ^ 2 = D.radius ^ 2 * (1 - s) / (1 + s) := by
    rw [capShadow, Complex.sq_norm, Complex.normSq_apply, Complex.smul_re, Complex.smul_im,
      planar_re, planar_im, ← hs, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination hn
  have hden : D.radius ^ 2 + ‖D.capShadow v‖ ^ 2 = 2 * D.radius ^ 2 / (1 + s) := by
    rw [hq]
    field_simp
    ring
  have hsub : D.radius ^ 2 - ‖D.capShadow v‖ ^ 2 = 2 * D.radius ^ 2 * s / (1 + s) := by
    rw [hq]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [capPoint, hden, hsub]
    ext i
    fin_cases i <;> simp [spacePoint, capShadow, ← hs, Complex.smul_re, Complex.smul_im,
      -Complex.real_smul]
    · field_simp
    · field_simp
    · conv_rhs => rw [hσ]
      field_simp
  · rw [hden, hsub]
    field_simp
  · exact (sq_le_sq₀ (norm_nonneg _) hR.le).1 (by
      have : 0 ≤ 2 * D.radius ^ 2 * s / (1 + s) := by positivity
      linarith)

/-- The part of the surface off the rims of the holes. -/
def offRims : Set D.Surface :=
  {x | ∀ k, D.holeRadius k < ‖planar (RegularFunction.incl x) - D.centre k‖}

variable {D}

/-- Off the rims the factors of the holes have positive product. -/
theorem holeFactor_pos {p : ℂ} (h : ∀ k, D.holeRadius k < ‖p - D.centre k‖) :
    0 < D.holeFactor p :=
  Finset.prod_pos fun k _ => sub_pos.2 (pow_lt_pow_left₀ (h k) (D.holeRadius_pos k).le two_ne_zero)

variable (D)

/-- The coordinates of the point of the sphere of a point of the surface off the rims. -/
def sphereCoords (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (D.radius ^ 2 + ‖planar x‖ ^ 2)⁻¹ •
    spacePoint ((2 * D.radius : ℝ) • planar x) (x 2 * |x 2| / (2 * D.holeFactor (planar x)))

/-- The point of the sphere is over the same point of the disc. -/
theorem sphereCoords_eq (x : D.offRims) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ D.sphereCoords (RegularFunction.incl x.1) =
      D.capPoint σ (planar (RegularFunction.incl x.1)) := by
  set y := RegularFunction.incl x.1
  have hy : D.height y = 0 := RegularFunction.toFun_incl x.1
  have hF₀ := holeFactor_pos x.2
  have hΦ := D.potential_planar hy
  rw [D.potential_eq] at hΦ
  obtain ⟨σ, hσ, habs⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ |y 2| = σ * y 2 := by
    rcases abs_choice (y 2) with h | h
    · exact ⟨1, one_pow 2, by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  refine ⟨σ, hσ, ?_⟩
  rw [sphereCoords, capPoint]
  congr 2
  rw [habs, div_eq_iff (by positivity)]
  linear_combination (-2 * σ) * hΦ

/-- The surface off the rims, put into the sphere. -/
def toSphere (x : D.offRims) : UnitSphere 2 :=
  ⟨D.sphereCoords (RegularFunction.incl x.1), mem_sphere_zero_iff_norm.2 (by
    obtain ⟨σ, hσ, h⟩ := D.sphereCoords_eq x
    rw [h, D.norm_capPoint hσ])⟩

/-- The point of space over a point of the sphere. -/
def ofSphere (v : UnitSphere 2) : EuclideanSpace ℝ (Fin 3) :=
  let y := 2 * v.1 2 * D.holeFactor (D.capShadow v) * (D.radius ^ 2 + ‖D.capShadow v‖ ^ 2)
  spacePoint (D.capShadow v) (√y - √(-y))

/-- The signed square root undoes the signed square. -/
theorem sqrt_sub_sqrt_neg_mul_abs (z : ℝ) : √(z * |z|) - √(-(z * |z|)) = z := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h, Real.sqrt_mul_self h,
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 (mul_self_nonneg z)), sub_zero]
  · rw [abs_of_neg h, mul_neg, neg_neg, Real.sqrt_eq_zero_of_nonpos
      (neg_nonpos.2 (mul_self_nonneg z)), zero_sub, ← neg_mul_neg,
      Real.sqrt_mul_self (neg_nonneg.2 h.le), neg_neg]

/-- The point of the sphere lies over the point of the surface. -/
theorem capShadow_toSphere (x : D.offRims) :
    D.capShadow (D.toSphere x) = planar (RegularFunction.incl x.1) := by
  obtain ⟨σ, hσ, h⟩ := D.sphereCoords_eq x
  refine D.capShadow_capPoint hσ ?_ _ h
  refine (D.potential_nonneg_iff.1 ?_).1
  rw [D.potential_planar (RegularFunction.toFun_incl x.1)]
  positivity

/-- The surface off the rims is embedded in the sphere. -/
theorem isEmbedding_toSphere : Topology.IsEmbedding D.toSphere := by
  have hincl : Continuous fun x : D.offRims => RegularFunction.incl x.1 :=
    RegularFunction.isEmbedding_incl.continuous.comp continuous_subtype_val
  have hp : Continuous fun x : D.offRims => planar (RegularFunction.incl x.1) :=
    planar.continuous.comp hincl
  have hz : Continuous fun x : D.offRims => RegularFunction.incl x.1 2 :=
    (PiLp.continuous_apply 2 _ 2).comp hincl
  have hF : Continuous D.holeFactor :=
    continuous_finsetProd _ fun k _ => (D.contDiff_factor (some k)).continuous
  have hF' : Continuous fun x : D.offRims => D.holeFactor (planar (RegularFunction.incl x.1)) :=
    hF.comp hp
  have he : Continuous D.toSphere := by
    refine Continuous.subtype_mk (Continuous.smul
      (Continuous.inv₀ (continuous_const.add (hp.norm.pow 2)) fun x => (D.den_pos _).ne') ?_) _
    refine contDiff_spacePoint.continuous.comp ((hp.const_smul (2 * D.radius)).prodMk ?_)
    exact (hz.mul hz.abs).div (continuous_const.mul hF')
      fun x => (mul_pos two_pos (holeFactor_pos x.2)).ne'
  have hG : Continuous D.ofSphere := by
    have hy : Continuous fun v : UnitSphere 2 => 2 * v.1 2 * D.holeFactor (D.capShadow v) *
        (D.radius ^ 2 + ‖D.capShadow v‖ ^ 2) :=
      ((continuous_const.mul ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)).mul
        (hF.comp D.continuous_capShadow)).mul
        (continuous_const.add (D.continuous_capShadow.norm.pow 2))
    exact contDiff_spacePoint.continuous.comp
      (D.continuous_capShadow.prodMk (hy.sqrt.sub hy.neg.sqrt))
  have hcomp : D.ofSphere ∘ D.toSphere = fun x : D.offRims => RegularFunction.incl x.1 := by
    funext x
    set y := RegularFunction.incl x.1 with hy
    have hF₀ := holeFactor_pos x.2
    have hd := D.den_pos (planar y)
    have e : 2 * (D.toSphere x).1 2 * D.holeFactor (planar y) * (D.radius ^ 2 + ‖planar y‖ ^ 2) =
        y 2 * |y 2| := by
      simp only [toSphere, sphereCoords, PiLp.smul_apply, spacePoint_two, smul_eq_mul, ← hy]
      rw [← hy] at hF₀
      field_simp [hF₀.ne', hd.ne']
    simp only [comp_apply, ofSphere, D.capShadow_toSphere]
    rw [← hy, e, sqrt_sub_sqrt_neg_mul_abs, spacePoint_planar]
  exact Topology.IsEmbedding.of_comp he hG (hcomp ▸
    RegularFunction.isEmbedding_incl.comp Topology.IsEmbedding.subtypeVal)

/-- The discs left out at a hole, on the side of the sign `σ`. -/
def capDisc (k : Fin g) (σ : ℤˣ) : Set (UnitSphere 2) :=
  {v | v.1 ∈ D.capPoint σ '' closedBall (D.centre k) (D.holeRadius k)}

/-- A point of the sphere whose shadow is off the closed holes comes from the surface. -/
theorem mem_range_toSphere_iff (v : UnitSphere 2) :
    v ∈ range D.toSphere ↔ ∀ k, D.holeRadius k < ‖D.capShadow v - D.centre k‖ := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩
    rw [D.capShadow_toSphere]
    exact x.2
  set p := D.capShadow v with hp
  set y := 2 * v.1 2 * D.holeFactor p * (D.radius ^ 2 + ‖p‖ ^ 2) with hy
  set z := √y - √(-y) with hz
  have hzz : z * |z| = y := by
    rcases le_or_gt 0 y with h0 | h0
    · rw [hz, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h0), sub_zero,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt h0]
    · rw [hz, Real.sqrt_eq_zero_of_nonpos h0.le, zero_sub, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, Real.mul_self_sqrt (by linarith), neg_neg]
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ v.1 2 = σ * |v.1 2| := by
    rcases abs_choice (v.1 2) with h | h
    · exact ⟨1, one_pow 2, by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  obtain ⟨hcap, hsub, -⟩ := D.capPoint_capShadow v hs
  have hF₀ := holeFactor_pos h
  have hd := D.den_pos p
  have hx : D.height (spacePoint p z) = 0 := by
    rw [height_spacePoint, D.potential_eq, hsub, ← hp, sub_eq_zero]
    have habs : abs (z * |z|) = z ^ 2 := by rw [abs_mul, abs_abs, ← sq, sq_abs]
    rw [← habs, hzz, hy, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hF₀, abs_of_pos hd]
    ring
  refine ⟨⟨⟨spacePoint p z, hx⟩, fun k => by
    show _ < ‖planar (spacePoint p z) - _‖
    rw [planar_spacePoint]
    exact h k⟩, Subtype.ext ?_⟩
  show D.sphereCoords (spacePoint p z) = v.1
  rw [← hcap, sphereCoords, capPoint, planar_spacePoint, spacePoint_two, hzz, ← hp, hy]
  congr 2
  rw [hsub]
  conv_lhs => rw [hs]
  rw [← hp]
  field_simp

/-- The sign of a side squares to one. -/
theorem units_sq (σ : ℤˣ) : ((σ : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num

/-- What the surface off the rims leaves out is two discs for each hole. -/
theorem compl_range_toSphere :
    (range D.toSphere)ᶜ = ⋃ q : Fin g × ℤˣ, D.capDisc q.1 q.2 := by
  have hin : ∀ k (p : ℂ), p ∈ closedBall (D.centre k) (D.holeRadius k) → ‖p‖ ≤ D.radius := by
    intro k p hp
    rw [mem_closedBall, dist_eq_norm] at hp
    linarith [norm_sub_norm_le p (D.centre k), D.norm_centre_add_lt k]
  ext v
  simp only [mem_compl_iff, D.mem_range_toSphere_iff, not_forall, not_lt, mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨σ, hs⟩ : ∃ σ : ℤˣ, v.1 2 = ((σ : ℤ) : ℝ) * |v.1 2| := by
      rcases abs_choice (v.1 2) with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
    exact ⟨(k, σ), D.capShadow v, by rwa [mem_closedBall, dist_eq_norm],
      (D.capPoint_capShadow v hs).1⟩
  · rintro ⟨⟨k, σ⟩, p, hp, hpv⟩
    refine ⟨k, ?_⟩
    rwa [D.capShadow_capPoint (units_sq σ) (hin k p hp) v hpv.symm, ← dist_eq_norm,
      ← mem_closedBall]

/-- A disc left out as the image of the closed hole. -/
theorem capDisc_eq_image (k : Fin g) (σ : ℤˣ) : D.capDisc k σ =
    (fun p => (⟨D.capPoint σ p, mem_sphere_zero_iff_norm.2 (D.norm_capPoint (units_sq σ) p)⟩ :
      UnitSphere 2)) '' closedBall (D.centre k) (D.holeRadius k) := by
  ext v
  simp [capDisc, Subtype.ext_iff, eq_comm]

/-- The discs left out are connected. -/
theorem isPreconnected_capDisc (k : Fin g) (σ : ℤˣ) : IsPreconnected (D.capDisc k σ) := by
  rw [capDisc_eq_image]
  exact (convex_closedBall _ _).isPreconnected.image _
    ((D.continuous_capPoint σ).subtype_mk _).continuousOn

/-- The discs left out reach the closure of the picture of the surface. -/
theorem capDisc_inter_closure_nonempty (k : Fin g) (σ : ℤˣ) :
    (D.capDisc k σ ∩ closure (range D.toSphere)).Nonempty := by
  set q := D.centre k + (D.holeRadius k : ℂ) with hq
  set E : ℂ → UnitSphere 2 := fun p =>
    ⟨D.capPoint σ p, mem_sphere_zero_iff_norm.2 (D.norm_capPoint (units_sq σ) p)⟩
  have hqk : ‖q - D.centre k‖ = D.holeRadius k := by
    simp [hq, (D.holeRadius_pos k).le]
  have hball : q ∈ closedBall (D.centre k) (D.holeRadius k) := by
    rw [mem_closedBall, dist_eq_norm, hqk]
  refine ⟨E q, (D.capDisc_eq_image k σ).ge ⟨q, hball, rfl⟩, ?_⟩
  have hΦ : D.potential q = 0 := by
    classical
    exact Finset.prod_eq_zero (Finset.mem_univ (some k)) (by simp [factor, hqk])
  refine closure_mono ?_ (image_closure_subset_closure_image
    (f := E) ((D.continuous_capPoint σ).subtype_mk _)
    ⟨q, D.setOf_potential_nonneg_subset_closure hΦ.ge, rfl⟩)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨h1, h2⟩ := D.potential_pos_iff.1 hp
  refine (D.mem_range_toSphere_iff _).2 fun l => ?_
  rw [D.capShadow_capPoint (units_sq σ) h1.le (E p) rfl]
  exact h2 l

end HoledDisc

end Canon
