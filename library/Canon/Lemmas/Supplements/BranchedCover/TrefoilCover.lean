/-
The 3-sphere as an irregular covering of itself, branched over the trefoil.
-/
import Canon.Lemmas.BranchedCover.FiniteFibres
import Canon.Lemmas.BranchedCover.TameLink
import Canon.Lemmas.Knot.SphereTrefoil
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.Knot.TorusKnotCurve
import Canon.Lemmas.Topology.BranchedCover.Proper
import Canon.Lemmas.Topology.ConnectedDiff

/-!
# A covering with three sheets branched over the trefoil

The roots `z` of the cubic `X³ - 3 a X + 2 w` are the points over `(a, w)` of the map
`(a, z) ↦ (a, (3 a z - z³) / 2)` of `ℂ²`.  The cubic has a double root where `a³ = w²`, and this
curve meets the 3-sphere of radius `√2` in the trefoil `s ↦ (s², s³)`.  So the part of the map over
the 3-sphere is a covering with three sheets off the trefoil.  Over each point of the trefoil one
sheet is separate and two are joined.

The scalings `(a, z) ↦ (t² a, t z)` of `ℂ²` move the space over the 3-sphere to the 3-sphere itself.

## Main results

* `Supplements.TrefoilCover.isBranchedCoveringOverLink_cover`: the branched covering.
* `Supplements.TrefoilCover.apply_eq_self`: it has no covering transformation but the identity.
* `Supplements.TrefoilCover.exists_sphere_cover`: an irregular covering of the 3-sphere by itself,
  with three sheets, branched over the torus knot `T(3, 2)`.
-/

open Set Topology Metric Knot.SphereTrefoil

noncomputable section

namespace Supplements.TrefoilCover

/-! ### The roots of a cubic -/

/-- The plane `ℂ²` as `ℝ⁴`, in coordinates scaled by `√2`. -/
def coords : ℂ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun q := pt q.1 q.2
  invFun x := (zOne x, zTwo x)
  left_inv q := by simp
  right_inv := pt_zOne_zTwo
  continuous_toFun := continuous_pt continuous_fst continuous_snd
  continuous_invFun := continuous_zOne.prodMk continuous_zTwo

/-- The map `(a, z) ↦ (a, (3 a z - z³) / 2)`.  The points over `(a, w)` are the roots `z` of the
cubic `X³ - 3 a X + 2 w`. -/
def cubic (q : ℂ × ℂ) : ℂ × ℂ := (q.1, (3 * q.1 * q.2 - q.2 ^ 3) / 2)

/-- The map is continuous. -/
theorem continuous_cubic : Continuous cubic := by
  unfold cubic
  fun_prop

/-- The second coordinate of a point is a root of the cubic given by its image. -/
theorem root (q : ℂ × ℂ) : q.2 ^ 3 + -3 * (cubic q).1 * q.2 + 2 * (cubic q).2 = 0 := by
  simp only [cubic]
  ring

/-- Only the origin lies over the origin. -/
theorem cubic_ne_zero {q : ℂ × ℂ} (hq : q ≠ 0) : cubic q ≠ 0 := fun h => hq (by
  have h1 : q.1 = 0 := congrArg Prod.fst h
  have h2 := root q
  rw [h] at h2
  exact Prod.ext h1 (by simpa using h2))

/-- The map is proper: the roots of a cubic are bounded by its coefficients. -/
theorem isProperMap_cubic : IsProperMap cubic := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_cubic, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine isCompact_of_isClosed_isBounded (hK.isClosed.preimage continuous_cubic) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨1 + 5 * R, fun q hq => ?_⟩
  have h := hR _ hq
  have h1 : ‖(cubic q).1‖ ≤ R := (norm_fst_le _).trans h
  have h2 : ‖(cubic q).2‖ ≤ R := (norm_snd_le _).trans h
  have h3 := CubicCovering.norm_root_le (root q)
  rw [norm_mul, norm_mul, norm_neg] at h3
  norm_num at h3
  have h4 := norm_nonneg (cubic q).1
  exact max_le (show ‖(cubic q).1‖ ≤ _ by linarith) (by linarith)

/-- The fibres are finite. -/
theorem finite_preimage_cubic (y : ℂ × ℂ) : (cubic ⁻¹' {y}).Finite := by
  refine ((finite_singleton y.1).prod (CubicCovering.finite_roots (-3 * y.1) (2 * y.2))).subset
    fun q hq => ?_
  obtain rfl : cubic q = y := hq
  exact ⟨rfl, root q⟩

/-- The map is a local homeomorphism at the simple roots. -/
theorem isLocalHomeomorphOn_cubic : IsLocalHomeomorphOn cubic {q | q.1 ≠ q.2 ^ 2} := by
  intro q hq
  have hu : 3 * (q.1 - q.2 ^ 2) / 2 ≠ 0 := by
    have := sub_ne_zero.2 hq
    simp [this]
  have h1 : HasStrictFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) q :=
    hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) q :=
    hasStrictFDerivAt_snd
  let D : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ := (ContinuousLinearEquiv.refl ℂ ℂ).skewProd
    (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hu))
    ((3 * q.2 / 2) • ContinuousLinearMap.id ℂ ℂ)
  have h : HasStrictFDerivAt cubic (D : ℂ × ℂ →L[ℂ] ℂ × ℂ) q := by
    have h3 := h1.prodMk ((((h1.const_mul 3).mul h2).sub (h2.pow 3)).mul_const (2⁻¹ : ℂ))
    refine h3.congr_fderiv ?_
    ext <;> simp [D] <;> ring
  exact ⟨_, h.mem_toOpenPartialHomeomorph_source, by simp⟩

/-- The map is a covering off the curve `a³ = w²`. -/
theorem isCoveringMapOn_cubic : IsCoveringMapOn cubic {y | y.1 ^ 3 ≠ y.2 ^ 2} := by
  refine isProperMap_cubic.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_preimage_cubic y) (isLocalHomeomorphOn_cubic.mono fun q hq h => hq ?_)
  simp only [cubic, h]
  ring

/-- The points over the curve `a³ = w²`, with double and with simple roots. -/
theorem cubic_mem_iff (q : ℂ × ℂ) :
    (cubic q).1 ^ 3 = (cubic q).2 ^ 2 ↔ q.1 = q.2 ^ 2 ∨ 4 * q.1 = q.2 ^ 2 := by
  have h : (cubic q).1 ^ 3 - (cubic q).2 ^ 2 = (q.1 - q.2 ^ 2) ^ 2 * (4 * q.1 - q.2 ^ 2) / 4 := by
    simp only [cubic]
    ring
  rw [← sub_eq_zero, h]
  simp [sub_eq_zero]

/-- Each cubic without a quadratic term is given by two of its roots. -/
theorem surjective_coeffMap : Function.Surjective CubicCovering.coeffMap := fun ⟨a, b⟩ => by
  open Polynomial in
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (X ^ 3 + C a * X + C b : ℂ[X]) (by
    rw [show (X ^ 3 + C a * X + C b : ℂ[X]).degree = 3 by compute_degree!]
    norm_num)
  open Polynomial in
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root (X ^ 2 + C u * X + C (u ^ 2 + a) : ℂ[X]) (by
    rw [show (X ^ 2 + C u * X + C (u ^ 2 + a) : ℂ[X]).degree = 2 by compute_degree!]
    norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hu hv
  refine ⟨(u, v), Prod.ext ?_ ?_⟩ <;> simp only [CubicCovering.coeffMap]
  · linear_combination -hv
  · linear_combination u * hv - hu

/-! ### Scalings -/

/-- The scaling of `ℂ²` by `t`, with weights two and one. -/
def scale (t : ℝ) (q : ℂ × ℂ) : ℂ × ℂ := ((t : ℂ) ^ 2 * q.1, t * q.2)

/-- Scalings are continuous in both arguments. -/
theorem continuousOn_scale {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → ℂ × ℂ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => scale (f x) (g x)) s := by
  unfold scale
  fun_prop

/-- Scalings compose. -/
theorem scale_scale (s t : ℝ) (q : ℂ × ℂ) : scale s (scale t q) = scale (s * t) q := by
  ext <;> simp [scale] <;> ring

/-- Scaling by one. -/
theorem scale_one (q : ℂ × ℂ) : scale 1 q = q := by simp [scale]

/-- Scaling by zero. -/
theorem scale_zero (q : ℂ × ℂ) : scale 0 q = 0 := by
  ext <;> simp [scale]

/-- A scaling by a positive number fixes only the origin. -/
theorem scale_ne_zero {t : ℝ} (ht : 0 < t) {q : ℂ × ℂ} (hq : q ≠ 0) : scale t q ≠ 0 := fun h =>
  hq (by
    rw [← scale_one q, ← inv_mul_cancel₀ ht.ne', ← scale_scale, h]
    simp [scale])

/-- The map `cubic` turns the scalings into those with weights two and three. -/
theorem cubic_scale (t : ℝ) (q : ℂ × ℂ) :
    cubic (scale t q) = ((t : ℂ) ^ 2 * (cubic q).1, (t : ℂ) ^ 3 * (cubic q).2) := by
  refine Prod.ext rfl ?_
  simp only [scale, cubic]
  ring

/-- A **gauge** is a continuous function that grows strictly along the scalings, from below one to
one. -/
structure IsGauge (ν : ℂ × ℂ → ℝ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous ν
  /-- It grows along the scalings. -/
  strictMonoOn : ∀ q ≠ 0, StrictMonoOn (fun t => ν (scale t q)) (Ici 0)
  /-- It is below one at the origin. -/
  zero : ν 0 < 1
  /-- It reaches one. -/
  exists_le : ∀ q ≠ 0, ∃ t ≥ 0, 1 ≤ ν (scale t q)

namespace IsGauge

variable {ν ν' : ℂ × ℂ → ℝ}

/-- The hypersurface `ν = 1` misses the origin. -/
theorem ne_zero (h : IsGauge ν) {q : ℂ × ℂ} (hq : ν q = 1) : q ≠ 0 := fun h0 =>
  (h0 ▸ h.zero).ne hq

/-- Two points of the hypersurface `ν = 1` are no multiples of each other. -/
theorem eq_one (h : IsGauge ν) {q : ℂ × ℂ} (hq : ν q = 1) {t : ℝ} (ht : 0 < t)
    (htq : ν (scale t q) = 1) : t = 1 :=
  (h.strictMonoOn q (h.ne_zero hq)).injOn ht.le (mem_Ici.2 zero_le_one)
    (by simp only [scale_one, htq, hq])

/-- Each point is scaled onto the hypersurface `ν = 1` by one factor, which depends continuously on
the point. -/
theorem exists_scale (h : IsGauge ν) : ∃ τ : ℂ × ℂ → ℝ, ContinuousOn τ {0}ᶜ ∧
    ∀ q ≠ 0, 0 < τ q ∧ ν (scale (τ q) q) = 1 := by
  have hex : ∀ q : ℂ × ℂ, ∃ t : ℝ, q ≠ 0 → 0 < t ∧ ν (scale t q) = 1 := fun q => by
    by_cases hq : q = 0
    · exact ⟨0, fun h => absurd hq h⟩
    obtain ⟨T, hT, hT1⟩ := h.exists_le q hq
    have h0 : ν (scale 0 q) < 1 := by
      rw [scale_zero]
      exact h.zero
    have hc : ContinuousOn (fun t => ν (scale t q)) (Icc 0 T) :=
      h.continuous.comp_continuousOn (continuousOn_scale continuousOn_id continuousOn_const)
    obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc hT hc ⟨h0.le, hT1⟩
    exact ⟨t, fun _ => ⟨ht.1.lt_of_ne (by rintro rfl; exact h0.ne ht1), ht1⟩⟩
  choose τ hτ using hex
  refine ⟨τ, continuousOn_iff_continuous_domRestrict.2
    (OrderTopology.continuous_iff.2 fun a => ?_), hτ⟩
  have hc : Continuous fun q : ({0}ᶜ : Set (ℂ × ℂ)) => ν (scale a q) :=
    h.continuous.comp (continuousOn_univ.1
      (continuousOn_scale continuousOn_const continuous_subtype_val.continuousOn))
  rcases lt_or_ge a 0 with ha | ha
  · constructor
    · convert isOpen_univ
      exact eq_univ_of_forall fun q => ha.trans (hτ q q.2).1
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun q hq => (ha.trans (hτ q q.2).1).not_gt hq
  · constructor
    · convert isOpen_lt hc (continuous_const (y := (1 : ℝ)))
      ext q
      rw [mem_preimage, mem_Ioi, mem_ofPred_eq, ← (hτ q q.2).2]
      exact ((h.strictMonoOn q q.2).lt_iff_lt ha (hτ q q.2).1.le).symm
    · convert isOpen_lt (continuous_const (y := (1 : ℝ))) hc
      ext q
      rw [mem_preimage, mem_Iio, mem_ofPred_eq, ← (hτ q q.2).2]
      exact ((h.strictMonoOn q q.2).lt_iff_lt (hτ q q.2).1.le ha).symm

/-- The hypersurfaces of two gauges are homeomorphic. -/
theorem nonempty_homeomorph (h : IsGauge ν) (h' : IsGauge ν') :
    Nonempty ({q // ν q = 1} ≃ₜ {q // ν' q = 1}) := by
  obtain ⟨τ, hτc, hτ⟩ := h.exists_scale
  obtain ⟨τ', hτc', hτ'⟩ := h'.exists_scale
  refine ⟨⟨⟨fun q => ⟨scale (τ' q) q, (hτ' q (h.ne_zero q.2)).2⟩,
    fun q => ⟨scale (τ q) q, (hτ q (h'.ne_zero q.2)).2⟩, fun q => Subtype.ext ?_,
    fun q => Subtype.ext ?_⟩, ?_, ?_⟩⟩
  · have h1 := hτ' q (h.ne_zero q.2)
    have h2 := hτ _ (scale_ne_zero h1.1 (h.ne_zero q.2))
    rw [scale_scale] at h2
    show scale _ (scale _ _) = _
    rw [scale_scale, h.eq_one q.2 (mul_pos h2.1 h1.1) h2.2, scale_one]
  · have h1 := hτ q (h'.ne_zero q.2)
    have h2 := hτ' _ (scale_ne_zero h1.1 (h'.ne_zero q.2))
    rw [scale_scale] at h2
    show scale _ (scale _ _) = _
    rw [scale_scale, h'.eq_one q.2 (mul_pos h2.1 h1.1) h2.2, scale_one]
  · exact (continuousOn_univ.1 (continuousOn_scale (hτc'.comp continuous_subtype_val.continuousOn
      fun q _ => h.ne_zero q.2) continuous_subtype_val.continuousOn)).subtype_mk _
  · exact (continuousOn_univ.1 (continuousOn_scale (hτc.comp continuous_subtype_val.continuousOn
      fun q _ => h'.ne_zero q.2) continuous_subtype_val.continuousOn)).subtype_mk _

/-- Small neighbourhoods in the hypersurface of a gauge are connected off a set that is invariant
under the scalings, if small neighbourhoods in `ℂ²` are. -/
theorem exists_isConnected_diff (h : IsGauge ν) {C : Set (ℂ × ℂ)}
    (hC : ∀ t > 0, ∀ q, scale t q ∈ C ↔ q ∈ C)
    (hV : ∀ q ≠ 0, ∀ N ∈ 𝓝 q, ∃ V ⊆ N, IsOpen V ∧ q ∈ V ∧ IsConnected (V \ C))
    (x : {q // ν q = 1}) {N : Set {q // ν q = 1}} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ Subtype.val ⁻¹' C) := by
  obtain ⟨τ, hτc, hτ⟩ := h.exists_scale
  have hx := h.ne_zero x.2
  have hπ : ContinuousOn (fun q => scale (τ q) q) {0}ᶜ := continuousOn_scale hτc continuousOn_id
  have hπt : ∀ (y : {q // ν q = 1}) (t), 0 < t → scale (τ (scale t y)) (scale t y) = y := by
    intro y t ht
    have h2 := hτ _ (scale_ne_zero ht (h.ne_zero y.2))
    rw [scale_scale] at h2 ⊢
    rw [h.eq_one y.2 (mul_pos h2.1 ht) h2.2, scale_one]
  obtain ⟨O, hO, hON⟩ := (mem_nhds_subtype _ _ _).1 hN
  have hπx : scale (τ x) x = x := by simpa [scale_one] using hπt x 1 one_pos
  have hO' : {0}ᶜ ∩ (fun q => scale (τ q) q) ⁻¹' O ∈ 𝓝 (x : ℂ × ℂ) :=
    Filter.inter_mem (isOpen_compl_singleton.mem_nhds hx)
      ((hπ.continuousAt (isOpen_compl_singleton.mem_nhds hx)).preimage_mem_nhds (by rwa [hπx]))
  obtain ⟨V, hVO, hVo, hxV, hVC⟩ := hV x hx _ hO'
  refine ⟨{y | ∃ t > 0, scale t y ∈ V}, ?_, ?_, ⟨1, one_pos, by rwa [scale_one]⟩, ?_⟩
  · rintro y ⟨t, ht, hy⟩
    exact hON (by simpa [hπt y t ht] using (hVO hy).2)
  · have : {y : {q // ν q = 1} | ∃ t > 0, scale t y ∈ V} =
        ⋃ t : Ioi (0 : ℝ), (fun y : {q // ν q = 1} => scale t y) ⁻¹' V := by
      ext y
      simp
    rw [this]
    exact isOpen_iUnion fun t => hVo.preimage (continuousOn_univ.1
      (continuousOn_scale continuousOn_const continuous_subtype_val.continuousOn))
  · have hi : Subtype.val '' ({y : {q // ν q = 1} | ∃ t > 0, scale t y ∈ V} \ Subtype.val ⁻¹' C) =
        (fun q => scale (τ q) q) '' (V \ C) := by
      ext q
      constructor
      · rintro ⟨y, ⟨⟨t, ht, hy⟩, hyC⟩, rfl⟩
        exact ⟨_, ⟨hy, fun hC' => hyC ((hC t ht _).1 hC')⟩, hπt y t ht⟩
      · rintro ⟨q, ⟨hq, hqC⟩, rfl⟩
        have h1 := hτ q (hVO hq).1
        refine ⟨⟨_, h1.2⟩, ⟨⟨(τ q)⁻¹, inv_pos.2 h1.1, ?_⟩, fun h => hqC ((hC _ h1.1 _).1 h)⟩, rfl⟩
        rwa [scale_scale, inv_mul_cancel₀ h1.1.ne', scale_one]
    have h2 := hVC.image _ (hπ.mono fun q hq => (hVO hq.1).1)
    rw [← hi] at h2
    exact ⟨h2.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 h2.isPreconnected⟩

/-- A nonnegative function is a gauge if twice its square is, along the scalings, a sum of two
monomials with nonnegative coefficients. -/
theorem of_sq (hν : Continuous ν) (h0 : ∀ q, 0 ≤ ν q) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {A B : ℂ × ℂ → ℝ} (hA : ∀ q, 0 ≤ A q) (hB : ∀ q, 0 ≤ B q) (hAB : ∀ q ≠ 0, 0 < A q + B q)
    (h : ∀ t q, 2 * ν (scale t q) ^ 2 = t ^ m * A q + t ^ n * B q) : IsGauge ν := by
  refine ⟨hν, fun q hq s hs t ht hst => ?_, ?_, fun q hq => ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (h0 _) ?_
    have hm' := pow_lt_pow_left₀ hst hs hm
    have hn' := pow_lt_pow_left₀ hst hs hn
    have h1 := h s q
    have h2 := h t q
    rcases (hA q).eq_or_lt with hA0 | hA0
    · have hB0 : 0 < B q := by simpa [← hA0] using hAB q hq
      nlinarith [mul_lt_mul_of_pos_right hn' hB0]
    · nlinarith [mul_lt_mul_of_pos_right hm' hA0, mul_le_mul_of_nonneg_right hn'.le (hB q)]
  · have h1 := h 0 0
    rw [scale_zero, zero_pow hm, zero_pow hn, zero_mul, zero_mul, add_zero] at h1
    nlinarith [h0 0]
  · set T := 1 + 2 / (A q + B q)
    have hc := hAB q hq
    have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
    refine ⟨T, zero_le_one.trans hT, ?_⟩
    have h1 := h T q
    have h2 : T * (A q + B q) = A q + B q + 2 := by
      simp only [T]
      field_simp
    have h3 := mul_le_mul_of_nonneg_right (le_self_pow₀ hT hm) (hA q)
    have h4 := mul_le_mul_of_nonneg_right (le_self_pow₀ hT hn) (hB q)
    nlinarith [h0 (scale T q)]

end IsGauge

/-- The norm in the scaled coordinates. -/
theorem two_mul_dist_sq (q : ℂ × ℂ) :
    2 * dist (coords q) 0 ^ 2 = Complex.normSq q.1 + Complex.normSq q.2 := by
  rw [dist_zero_right, two_mul_norm_sq]
  simp [coords]

/-- The norm vanishes only at the origin. -/
theorem normSq_add_pos {q : ℂ × ℂ} (hq : q ≠ 0) :
    0 < Complex.normSq q.1 + Complex.normSq q.2 := by
  by_contra h
  have h1 := Complex.normSq_nonneg q.1
  have h2 := Complex.normSq_nonneg q.2
  exact hq (Prod.ext (Complex.normSq_eq_zero.1 (by linarith))
    (Complex.normSq_eq_zero.1 (by linarith)))

/-- The norm is a gauge. -/
theorem isGauge_dist : IsGauge fun q => dist (coords q) 0 := by
  refine .of_sq (coords.continuous.dist continuous_const) (fun _ => dist_nonneg) four_ne_zero
    two_ne_zero (fun q => Complex.normSq_nonneg q.1) (fun q => Complex.normSq_nonneg q.2)
    (fun q => normSq_add_pos) fun t q => ?_
  rw [two_mul_dist_sq]
  simp only [scale, map_mul, map_pow, Complex.normSq_ofReal]
  ring

/-- The norm of the image is a gauge. -/
theorem isGauge_dist_cubic : IsGauge fun q => dist (coords (cubic q)) 0 := by
  refine .of_sq ((coords.continuous.comp continuous_cubic).dist continuous_const)
    (fun _ => dist_nonneg) four_ne_zero (n := 6) (by norm_num)
    (fun q => Complex.normSq_nonneg (cubic q).1) (fun q => Complex.normSq_nonneg (cubic q).2)
    (fun q hq => normSq_add_pos (cubic_ne_zero hq)) fun t q => ?_
  rw [two_mul_dist_sq, cubic_scale]
  simp only [map_mul, map_pow, Complex.normSq_ofReal]
  ring

/-- The points over the curve `a³ = w²` are invariant under the scalings. -/
theorem cubic_scale_mem_iff {t : ℝ} (ht : 0 < t) (q : ℂ × ℂ) :
    (cubic (scale t q)).1 ^ 3 = (cubic (scale t q)).2 ^ 2 ↔ (cubic q).1 ^ 3 = (cubic q).2 ^ 2 := by
  rw [cubic_scale, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  exact mul_right_inj' (pow_ne_zero 6 (Complex.ofReal_ne_zero.2 ht.ne'))

/-- Small neighbourhoods in `ℂ²`, away from the origin, are connected off the points over the curve
`a³ = w²`. -/
theorem exists_isConnected_diff (q : ℂ × ℂ) (hq : q ≠ 0) (N : Set (ℂ × ℂ)) (hN : N ∈ 𝓝 q) :
    ∃ V ⊆ N, IsOpen V ∧ q ∈ V ∧ IsConnected (V \ {q | (cubic q).1 ^ 3 = (cubic q).2 ^ 2}) := by
  by_cases h2 : q.2 = 0
  · have hC : {q | (cubic q).1 ^ 3 = (cubic q).2 ^ 2}ᶜ ∈ 𝓝 q := by
      refine (isClosed_eq ?_ ?_).isOpen_compl.mem_nhds fun h => hq (Prod.ext ?_ h2)
      · exact (continuous_fst.comp continuous_cubic).pow 3
      · exact (continuous_snd.comp continuous_cubic).pow 2
      · have := (cubic_mem_iff q).1 h
        simpa [h2] using this
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hN hC)
    refine ⟨ball q r, fun y hy => (hrN hy).1, isOpen_ball, mem_ball_self hr, ?_⟩
    rw [sdiff_eq, inter_eq_left.2 fun y hy => (hrN hy).2]
    exact (convex_ball q r).isConnected ⟨q, mem_ball_self hr⟩
  -- in the coordinates `(a / z², z)` the points over the curve are those with `a / z² = 1` or `1/4`
  · have hφ : Continuous fun b : ℂ × ℂ => (b.1 * b.2 ^ 2, b.2) := by fun_prop
    have hφq : (q.1 / q.2 ^ 2 * q.2 ^ 2, q.2) = q :=
      Prod.ext (div_mul_cancel₀ _ (pow_ne_zero 2 h2)) rfl
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hφ.continuousAt
      (x := (q.1 / q.2 ^ 2, q.2)) (by rwa [hφq]))
    obtain ⟨V, hVA, hVo, hqV, hVC⟩ := exists_isConnected_diff_of_countable
      (by simp : 1 < Module.rank ℝ ℂ) (toFinite {1, (4 : ℂ)⁻¹}).countable _ hA
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem hB (isOpen_compl_singleton.mem_nhds h2))
    have h0 : ∀ z ∈ ball q.2 r, z ^ 2 ≠ 0 := fun z hz => pow_ne_zero 2 (hrB hz).2
    refine ⟨{y | y.2 ∈ ball q.2 r} ∩ (fun y => y.1 / y.2 ^ 2) ⁻¹' V, fun y hy => ?_, ?_,
      ⟨mem_ball_self hr, hqV⟩, ?_⟩
    · have := hAB (mk_mem_prod (hVA hy.2) (hrB hy.1).1)
      rwa [mem_preimage, div_mul_cancel₀ _ (h0 _ hy.1)] at this
    · exact ContinuousOn.isOpen_inter_preimage
        (continuousOn_fst.div (continuousOn_snd.pow 2) fun y hy => h0 _ hy)
        (isOpen_ball.preimage continuous_snd) hVo
    · convert (hVC.prod ((convex_ball q.2 r).isConnected ⟨_, mem_ball_self hr⟩)).image _
        hφ.continuousOn using 1
      ext y
      simp only [mem_sdiff, mem_inter_iff, mem_preimage, mem_ofPred_eq, cubic_mem_iff, mem_image,
        mem_prod, mem_insert_iff, mem_singleton_iff, Prod.exists]
      constructor
      · rintro ⟨⟨hy, hyV⟩, hyC⟩
        refine ⟨_, _, ⟨⟨hyV, ?_⟩, hy⟩, Prod.ext (div_mul_cancel₀ _ (h0 _ hy)) rfl⟩
        rintro (h | h)
        · exact hyC (.inl (by rwa [div_eq_one_iff_eq (h0 _ hy)] at h))
        · exact hyC (.inr (by linear_combination 4 * (div_eq_iff (h0 _ hy)).1 h))
      · rintro ⟨b, z, ⟨⟨hb, hbC⟩, hz⟩, rfl⟩
        refine ⟨⟨hz, by rwa [mul_div_cancel_right₀ _ (h0 _ hz)]⟩, ?_⟩
        rintro (h | h)
        · exact hbC (.inl (mul_right_cancel₀ (h0 _ hz) (by simpa using h)))
        · refine hbC (.inr (mul_right_cancel₀ (h0 _ hz) ?_))
          simp only at h
          linear_combination h / 4

/-! ### The covering -/

/-- The hypersurface of the points of `ℂ²` that `cubic` maps to the 3-sphere. -/
abbrev Space : Type := ↥((coords ∘ cubic) ⁻¹' sphere 0 1)

/-- The part of `cubic` over the 3-sphere. -/
def cover : Space → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (sphere 0 1).restrictPreimage (coords ∘ cubic)

/-- The first coordinate of the image. -/
theorem zOne_cover (q : Space) : zOne (cover q) = (cubic q).1 := zOne_pt _ _

/-- The second coordinate of the image. -/
theorem zTwo_cover (q : Space) : zTwo (cover q) = (cubic q).2 := zTwo_pt _ _

/-- The covering is continuous. -/
theorem continuous_cover : Continuous cover :=
  (coords.continuous.comp continuous_cubic).restrictPreimage

/-- The space over the 3-sphere is a 3-sphere. -/
theorem nonempty_homeomorph : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ Space) := by
  obtain ⟨e⟩ := isGauge_dist.nonempty_homeomorph isGauge_dist_cubic
  exact ⟨(coords.symm.subtype fun x => by simp).trans e⟩

/-- The trefoil is a tame knot. -/
theorem isTame_range_curve : Knot.IsTame (range curve) :=
  .of_isEmbedding isEmbedding_tube tube_image_core

/-- The trefoil is the torus knot `T(3, 2)`. -/
theorem range_curve_eq_carrier : range curve = (Knot.torusKnot 3 2 (by decide)).carrier := by
  rw [Knot.carrier_torusKnot_eq_range_cliffordCurve, Knot.range_cliffordCurve, range_curve_eq_setOf]
  rfl

/-- The points over the trefoil. -/
theorem preimage_range_curve :
    cover ⁻¹' range curve = Subtype.val ⁻¹' {q | (cubic q).1 ^ 3 = (cubic q).2 ^ 2} := by
  ext q
  rw [mem_preimage, mem_range_curve_iff, zOne_cover, zTwo_cover]
  rfl

/-- The points over `y` are the roots of a cubic. -/
theorem image_preimage_cover {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {u v : ℂ}
    (h : CubicCovering.coeffMap (u, v) = coeff y) :
    (fun q : Space => (q : ℂ × ℂ).2) '' (cover ⁻¹' {y}) = {u, v, -u - v} := by
  have h1 : -(u ^ 2 + u * v + v ^ 2) = -3 * zOne y := congrArg Prod.fst h
  have h2 : u * v * (u + v) = 2 * zTwo y := congrArg Prod.snd h
  ext z
  have h3 : z ^ 3 - 3 * zOne y * z + 2 * zTwo y = (z - u) * (z - v) * (z - (-u - v)) := by
    linear_combination -z * h1 - h2
  have h4 : z ∈ ({u, v, -u - v} : Set ℂ) ↔ z ^ 3 - 3 * zOne y * z + 2 * zTwo y = 0 := by
    rw [h3]
    simp [sub_eq_zero, or_assoc]
  rw [h4]
  constructor
  · rintro ⟨q, rfl, rfl⟩
    rw [zOne_cover, zTwo_cover]
    linear_combination root q
  · intro hz
    have h5 : coords (cubic (zOne y, z)) = y := by
      refine coords.eq_symm_apply.1 (Prod.ext rfl ?_)
      show (3 * zOne y * z - z ^ 3) / 2 = zTwo y
      linear_combination -hz / 2
    exact ⟨⟨(zOne y, z), by rw [mem_preimage, Function.comp_apply, h5]; exact y.2⟩,
      Subtype.ext h5, rfl⟩

/-- The covering is onto. -/
theorem surjective_cover : Function.Surjective cover := fun y => by
  obtain ⟨⟨u, v⟩, h⟩ := surjective_coeffMap (coeff y)
  obtain ⟨q, hq, -⟩ := (image_preimage_cover h).ge (mem_insert u _)
  exact ⟨q, hq⟩

/-- There are three points over each point off the trefoil, and two over each of its points. -/
theorem ncard_preimage_cover (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (y ∉ range curve → (cover ⁻¹' {y}).ncard = 3) ∧
      (y ∈ range curve → (cover ⁻¹' {y}).ncard = 2) := by
  obtain ⟨⟨u, v⟩, h⟩ := surjective_coeffMap (coeff y)
  have hinj : InjOn (fun q : Space => (q : ℂ × ℂ).2) (cover ⁻¹' {y}) := by
    rintro q rfl r hr hqr
    have h1 : (q : ℂ × ℂ).1 = (r : ℂ × ℂ).1 :=
      (zOne_cover q).symm.trans ((congrArg (fun x => zOne x.1) (Eq.symm hr)).trans (zOne_cover r))
    exact Subtype.ext (Prod.ext h1 hqr)
  have hd := CubicCovering.discr_coeffMap (u, v)
  rw [h] at hd
  have hb : y ∉ range curve ↔ (u - v) * (2 * u + v) * (u + 2 * v) ≠ 0 := by
    rw [← coeff_mem_base_iff_notMem, CubicCovering.base, mem_ofPred_eq, hd, neg_ne_zero, ne_eq,
      sq_eq_zero_iff]
  rw [← hinj.ncard_image, image_preimage_cover h]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have h0 := hb.1 hy
    simp only [mul_ne_zero_iff] at h0
    obtain ⟨⟨h1, h2⟩, h3⟩ := h0
    exact ncard_eq_three.2 ⟨u, v, -u - v, sub_ne_zero.1 h1, fun h => h2 (by linear_combination h),
      fun h => h3 (by linear_combination h), rfl⟩
  · have huv : ¬(u = 0 ∧ v = 0) := by
      rintro ⟨rfl, rfl⟩
      have h1 := normSq_add_normSq y
      have h2 : (0, 0) = coeff y := h ▸ by simp [CubicCovering.coeffMap]
      have h3 : zOne y = 0 := by simpa [coeff] using (congrArg Prod.fst h2).symm
      have h4 : zTwo y = 0 := by simpa [coeff] using (congrArg Prod.snd h2).symm
      simp [h3, h4] at h1
    have h0 := not_not.1 fun h => hb.2 h hy
    simp only [mul_eq_zero] at h0
    rcases h0 with (h1 | h1) | h1
    · obtain rfl : u = v := sub_eq_zero.1 h1
      rw [insert_eq_of_mem (mem_insert u _)]
      exact ncard_pair fun h => huv ⟨by linear_combination h / 3, by linear_combination h / 3⟩
    · obtain rfl : v = -2 * u := by linear_combination h1
      rw [show -u - -2 * u = u by ring, pair_comm, insert_eq_of_mem (mem_insert u _)]
      exact ncard_pair fun h => huv ⟨by linear_combination h / 3, by linear_combination -2 * h / 3⟩
    · obtain rfl : u = -2 * v := by linear_combination h1
      rw [show -(-2 * v) - v = v by ring, pair_eq_singleton]
      exact ncard_pair fun h => huv ⟨by linear_combination 2 * h / 3, by linear_combination -h / 3⟩

/-- Small neighbourhoods are connected off the points over the trefoil. -/
theorem exists_isConnected_diff_cover (x : Space) {N : Set Space} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ cover ⁻¹' range curve) := by
  rw [preimage_range_curve]
  exact isGauge_dist_cubic.exists_isConnected_diff (fun t ht q => cubic_scale_mem_iff ht q)
    exists_isConnected_diff x hN

/-- **The map `cover` is a branched covering over the trefoil.** -/
theorem isBranchedCoveringOverLink_cover : IsBranchedCoveringOverLink (range curve) cover := by
  have : CompactSpace Space := isCompact_iff_compactSpace.1
    ((coords.isProperMap.comp isProperMap_cubic).isCompact_preimage (isCompact_sphere 0 1))
  have := locallyConnectedSpace_of_exists_isConnected_diff (C := cover ⁻¹' range curve)
    fun x N hN => exists_isConnected_diff_cover x hN
  refine BranchedCover.isBranchedCoveringOverLink_of_finite ⟨1, _, range_curve_eq_carrier.symm⟩
    continuous_cover surjective_cover (fun y => ?_) ?_ fun x _ => ⟨fun N => ⟨fun hN => ?_, ?_⟩⟩
  · exact ((finite_preimage_cubic (coords.symm y)).preimage Subtype.val_injective.injOn).subset
      fun q hq => coords.eq_symm_apply.2 (congrArg Subtype.val hq)
  · exact ((isCoveringMapOn_cubic.homeomorph_comp coords).restrictPreimage (sphere 0 1)).mono
      fun y hy h => hy ((mem_range_curve_iff y).2 h)
  · obtain ⟨V, hVN, hV, hxV, hVc⟩ := exists_isConnected_diff_cover x hN
    exact ⟨V, ⟨hV, hxV, hVc⟩, hVN⟩
  · rintro ⟨V, ⟨hV, hxV, -⟩, hVN⟩
    exact Filter.mem_of_superset (hV.mem_nhds hxV) hVN

/-! ### Covering transformations -/

/-- The points off the trefoil form a connected set. -/
theorem isPreconnected_preimage_cover : IsPreconnected (cover ⁻¹' (range curve)ᶜ) := by
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨Sphere3.isConnected_univ_sphere.isPreconnected⟩
  obtain ⟨e⟩ := nonempty_homeomorph
  have : PreconnectedSpace Space := e.surjective.denseRange.preconnectedSpace e.continuous
  refine isPreconnected_compl_of_forall_exists_isPreconnected_diff
    ((Checks.CyclicCovers.isClosed_of_isTame isTame_range_curve).preimage continuous_cover)
    fun x _ V hV => ?_
  obtain ⟨U, hUV, hU, hxU, hUc⟩ := exists_isConnected_diff_cover x hV
  exact ⟨U, hUV, hU, hxU, hUc.nonempty, hUc.isPreconnected⟩

/-- The covering is one-to-one near a simple root. -/
theorem exists_injOn_cover {x : Space} (hx : (x : ℂ × ℂ).1 ≠ (x : ℂ × ℂ).2 ^ 2) :
    ∃ N ∈ 𝓝 x, InjOn cover N := by
  obtain ⟨e, hxe, he⟩ := isLocalHomeomorphOn_cubic x hx
  refine ⟨Subtype.val ⁻¹' e.source,
    (e.open_source.preimage continuous_subtype_val).mem_nhds hxe, fun y hy z hz h => ?_⟩
  have h1 : cubic y = cubic z := coords.injective (congrArg Subtype.val h)
  exact Subtype.ext (e.injOn hy hz (by simpa only [he] using h1))

/-- Over a point of the trefoil the covering is not one-to-one near both points. -/
theorem not_injOn_cover {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {b c : Space}
    (hbc : cover ⁻¹' {y} = {b, c}) {N N' : Set Space} (hN : N ∈ 𝓝 b) (hN' : N' ∈ 𝓝 c)
    (hb : InjOn cover N) : ¬ InjOn cover N' := fun hc => by
  have := isBranchedCoveringOverLink_cover.compactSpace
  have h1 : N ∪ N' ∈ 𝓝ˢ (cover ⁻¹' {y}) := by
    rw [hbc, nhdsSet_insert, nhdsSet_singleton]
    exact Filter.union_mem_sup hN hN'
  obtain ⟨W, hW, hWN⟩ := isClosedMap_iff_comap_nhds_le.1 continuous_cover.isClosedMap h1
  have hd := TameLink.dense_compl (K := fun _ : Fin 1 => range curve)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => isTame_range_curve
  rw [iUnion_const] at hd
  obtain ⟨y', hy'W, hy'⟩ := mem_closure_iff_nhds.1 (hd y) W hW
  obtain ⟨u, v, w, huv, huw, hvw, h3⟩ := ncard_eq_three.1 ((ncard_preimage_cover y').1 hy')
  have hm : ∀ x ∈ ({u, v, w} : Set Space), cover x = y' := fun x hx => by rwa [← h3] at hx
  have hu := hm u (by simp)
  have hv := hm v (by simp)
  have hw := hm w (by simp)
  have hn : ∀ x, cover x = y' → x ∈ N ∨ x ∈ N' := fun x hx => hWN (by rwa [mem_preimage, hx])
  rcases hn u hu with h4 | h4 <;> rcases hn v hv with h5 | h5 <;> rcases hn w hw with h6 | h6 <;>
    first
      | exact huv (hb h4 h5 (hu.trans hv.symm))
      | exact huw (hb h4 h6 (hu.trans hw.symm))
      | exact hvw (hb h5 h6 (hv.trans hw.symm))
      | exact huv (hc h4 h5 (hu.trans hv.symm))
      | exact huw (hc h4 h6 (hu.trans hw.symm))
      | exact hvw (hc h5 h6 (hv.trans hw.symm))

/-- **There is no covering transformation but the identity.** -/
theorem apply_eq_self {h : Space ≃ₜ Space} (hp : cover ∘ h = cover) {x : Space}
    (hx : cover x ∉ range curve) : h x = x := by
  have hph : ∀ y, cover (h y) = cover y := congrFun hp
  -- the simple root `-2` of the cubic over the point `(1, 1)` of the trefoil
  have hc1 : coords (cubic (1, -2)) = curve 1 := by
    refine coords.eq_symm_apply.1 (Prod.ext ?_ ?_)
    · simp [cubic, coords, zOne_curve]
    · norm_num [cubic, coords, zTwo_curve]
  let c : Space := ⟨(1, -2), by rw [mem_preimage, Function.comp_apply, hc1]; exact (curve 1).2⟩
  obtain ⟨N, hN, hcN⟩ := exists_injOn_cover (x := c) (by norm_num [c])
  have hhc : h c = c := by
    by_contra hne
    obtain ⟨b, b', hbb, h2⟩ :=
      ncard_eq_two.1 ((ncard_preimage_cover (cover c)).2 ⟨1, Subtype.ext hc1.symm⟩)
    have h3 : cover ⁻¹' {cover c} = {h c, c} := by
      have h4 : h c ∈ cover ⁻¹' {cover c} := hph c
      have h5 : c ∈ cover ⁻¹' {cover c} := rfl
      rw [h2] at h4 h5 ⊢
      rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
      · exact absurd (h4.trans h5.symm) hne
      · rw [h4, h5]
      · rw [h4, h5, pair_comm]
      · exact absurd (h4.trans h5.symm) hne
    refine not_injOn_cover h3 (h.isOpenMap.image_mem_nhds hN) hN ?_ hcN
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    rw [hph, hph] at huv
    rw [hcN hu hv huv]
  have hU : N ∩ h ⁻¹' N ∈ 𝓝 c :=
    Filter.inter_mem hN (h.continuous.continuousAt.preimage_mem_nhds (by rwa [hhc]))
  obtain ⟨u, hu, huL⟩ := mem_closure_iff_nhds.1
    (isBranchedCoveringOverLink_cover.dense_preimage_compl c) _ hU
  have := Subtype.preconnectedSpace isPreconnected_preimage_cover
  have hmem : ∀ a : ↥(cover ⁻¹' (range curve)ᶜ), h a ∈ cover ⁻¹' (range curve)ᶜ := fun a => by
    rw [mem_preimage, hph]
    exact a.2
  have hcont : Continuous fun a : ↥(cover ⁻¹' (range curve)ᶜ) =>
      (⟨h a, hmem a⟩ : ↥(cover ⁻¹' (range curve)ᶜ)) :=
    (h.continuous.comp continuous_subtype_val).subtype_mk _
  exact congrArg Subtype.val (congrFun
    (isBranchedCoveringOverLink_cover.isCoveringMapOn.isCoveringMap_restrictPreimage.eq_of_comp_eq
      hcont continuous_id (funext fun a => Subtype.ext (hph a)) ⟨u, huL⟩
      (Subtype.ext (hcN hu.2 hu.1 (hph u)))) ⟨x, hx⟩)

/-- The covering is irregular. -/
theorem not_isRegular_cover : ¬ IsRegularBranchedCoveringOverLink (range curve) cover := fun H => by
  have : Nonempty Space := (surjective_cover (curve 1)).nonempty
  obtain ⟨x, hx⟩ := isBranchedCoveringOverLink_cover.dense_preimage_compl.nonempty
  obtain ⟨y, hy, hyx⟩ := exists_ne_of_one_lt_ncard
    (by rw [(ncard_preimage_cover _).1 hx]; norm_num : 1 < (cover ⁻¹' {cover x}).ncard) x
  obtain ⟨h, hp, hxy⟩ := H.exists_deck x y hx (Eq.symm hy)
  exact hyx (hxy ▸ apply_eq_self hp hx)

/-- **The 3-sphere is an irregular covering of itself, with three sheets, branched over the
trefoil.**  Over each point of the trefoil two of the sheets are joined. -/
theorem exists_sphere_cover :
    ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsBranchedCoveringOverLink (Knot.torusKnot 3 2 (by decide)).carrier p ∧
        ¬ IsRegularBranchedCoveringOverLink (Knot.torusKnot 3 2 (by decide)).carrier p ∧
          (∀ y ∉ (Knot.torusKnot 3 2 (by decide)).carrier, (p ⁻¹' {y}).ncard = 3) ∧
            ∀ y ∈ (Knot.torusKnot 3 2 (by decide)).carrier, (p ⁻¹' {y}).ncard = 2 := by
  rw [← range_curve_eq_carrier]
  obtain ⟨e⟩ := nonempty_homeomorph
  have h := isBranchedCoveringOverLink_cover
  have hn : ∀ y, (cover ∘ e ⁻¹' {y}).ncard = (cover ⁻¹' {y}).ncard := fun y => by
    rw [preimage_comp, ← e.image_symm, ncard_image_of_injective _ e.symm.injective]
  have := Sphere3.locallyConnectedSpace_sphere
  refine ⟨cover ∘ e, BranchedCover.isBranchedCoveringOverLink_of_finite h.isClassicalLink
    (h.continuous.comp e.continuous) (surjective_cover.comp e.surjective) (fun y => ?_)
    (h.isCoveringMapOn.comp_homeomorph e)
    fun x hx => BranchedCover.hasBasis_nhds_preimage e (h.hasBasis_nhds (e x) hx),
    fun H => not_isRegular_cover ⟨h, fun x y hx hxy => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · refine finite_of_ncard_pos ?_
    rw [hn]
    by_cases hy : y ∈ range curve
    · rw [(ncard_preimage_cover y).2 hy]
      norm_num
    · rw [(ncard_preimage_cover y).1 hy]
      norm_num
  · obtain ⟨f, hf, hfx⟩ :=
      H.exists_deck (e.symm x) (e.symm y) (by simpa using hx) (by simpa using hxy)
    refine ⟨(e.symm.trans f).trans e, funext fun z => ?_, by simp [hfx]⟩
    simpa using congrFun hf (e.symm z)
  · rw [hn, (ncard_preimage_cover y).1 hy]
  · rw [hn, (ncard_preimage_cover y).2 hy]

end Supplements.TrefoilCover
