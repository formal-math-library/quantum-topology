/-
A one-sided torus in the product of the projective plane with the circle.
-/
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Moebius
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.Manifold3.TubularBoundaryModels
import Canon.Lemmas.Manifold3.TubularBoundaryOneSided
import Canon.Lemmas.MarkedSurface.TorusLoop.Classify
import Canon.Lemmas.Topology.CircleEvenDegree
import Canon.Surface.ProjectivePlane

/-!
# A line of the projective plane, times the circle

The projective plane is the quotient of the plane by the antipodal map `z ↦ -1 / conj z`.  The unit
circle covers a line of it, and the line times the circle is a one-sided torus in the product of the
projective plane with the circle.

## Main definitions

* `Manifold3.AntipodalPlane`: the projective plane.
* `Manifold3.AntipodalPlane.lineTorus`: the torus.

## Main results

* `Manifold3.AntipodalPlane.isProjectivePlane`: the quotient is a projective plane.
* `Manifold3.AntipodalPlane.isTubularBoundary_lineTorus`: a circle around the origin, times the
  circle, bounds a tubular neighbourhood of the torus.
* `Manifold3.AntipodalPlane.isLoopIncompressible_lineTorus`: an embedded disc that meets the torus
  in its boundary circle only has a boundary circle that bounds a disc in the torus.
* `Manifold3.AntipodalPlane.not_isPi1Injective_lineTorus`: the fundamental group of the torus does
  not inject into that of the product.
* `Manifold3.AntipodalPlane.not_isLoopContractible_double`: the boundary of the tubular
  neighbourhood is compressed by a disc of the projective plane.
-/

open Set Metric Topology ComplexConjugate unitInterval

namespace Manifold3

/-- The relation on the plane that identifies `z` with `-1 / conj z`. -/
def antipodal : Setoid ℂ where
  r z w := z = w ∨ w * conj z = -1
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro z w (rfl | h)
        · exact Or.inl rfl
        · refine Or.inr ?_
          have := congrArg conj h
          simpa [mul_comm] using this
      trans := by
        rintro z w v (rfl | h) (rfl | h')
        · exact Or.inl rfl
        · exact Or.inr h'
        · exact Or.inr h
        · have h2 := congrArg conj h
          simp only [map_mul, Complex.conj_conj, map_neg, map_one] at h2
          have hw : conj w ≠ 0 := fun h0 => by simp [h0] at h2
          exact Or.inl (mul_right_cancel₀ hw (by rw [h', mul_comm, h2])) }

/-- The projective plane: the closed unit disc with the opposite points of its boundary circle
identified, or the plane with `z` identified with `-1 / conj z`. -/
abbrev AntipodalPlane : Type := Quotient antipodal

namespace AntipodalPlane

/-- The projection of the plane onto the projective plane. -/
def mk (z : ℂ) : AntipodalPlane := Quotient.mk antipodal z

theorem mk_eq_mk_iff {z w : ℂ} : mk z = mk w ↔ z = w ∨ w * conj z = -1 := Quotient.eq

theorem continuous_mk : Continuous mk := continuous_quotient_mk'

theorem isOpenMap_mk : IsOpenMap mk := fun U hU => by
  have hq : IsQuotientMap mk := isQuotientMap_quotient_mk'
  rw [← hq.isOpen_preimage]
  have h : mk ⁻¹' (mk '' U) = U ∪ {z | z ≠ 0 ∧ -(conj z)⁻¹ ∈ U} := by
    ext z
    constructor
    · rintro ⟨w, hw, h⟩
      rcases mk_eq_mk_iff.1 h with rfl | h
      · exact Or.inl hw
      · have hz : z ≠ 0 := fun h0 => by simp [h0] at h
        refine Or.inr ⟨hz, ?_⟩
        have h2 := congrArg conj h
        simp only [map_mul, Complex.conj_conj, map_neg, map_one] at h2
        rwa [show -(conj z)⁻¹ = w from ?_]
        have hz' : conj z ≠ 0 := by simpa using hz
        field_simp
        linear_combination -h2
    · rintro (hz | ⟨hz, h⟩)
      · exact ⟨z, hz, rfl⟩
      · refine ⟨_, h, mk_eq_mk_iff.2 (Or.inr ?_)⟩
        simp [hz]
  rw [h]
  refine hU.union ?_
  have hc : ContinuousOn (fun z : ℂ => -(conj z)⁻¹) {z | z ≠ 0} :=
    (ContinuousOn.inv₀ (by fun_prop) fun z hz => by simpa using hz).neg
  exact hc.isOpen_inter_preimage isOpen_ne hU

theorem isOpenQuotientMap_mk : IsOpenQuotientMap mk :=
  ⟨Quotient.mk_surjective, continuous_mk, isOpenMap_mk⟩

instance : T2Space AntipodalPlane := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk]
  simp only [mk_eq_mk_iff, ofPred_or]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq (by fun_prop) continuous_const)

instance : SecondCountableTopology AntipodalPlane :=
  isOpenQuotientMap_mk.isQuotientMap.secondCountableTopology isOpenMap_mk

theorem isLocalHomeomorph_mk : IsLocalHomeomorph mk := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  have h : {p : ℂ × ℂ | p.2 * conj p.1 ≠ -1} ∈ 𝓝 (z, z) :=
    (isOpen_ne.preimage (by fun_prop : Continuous fun p : ℂ × ℂ => p.2 * conj p.1)).mem_nhds (by
      intro (h : z * conj z = -1)
      have h2 := congrArg Complex.re h
      rw [Complex.mul_conj, Complex.ofReal_re] at h2
      have := Complex.normSq_nonneg z
      simp at h2
      linarith)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h
  refine ⟨interior (U ∩ V), isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2
    (Filter.inter_mem hU hV)), .of_continuous_injective_isOpenMap
      (continuous_mk.comp continuous_subtype_val) ?_
        (isOpenMap_mk.comp isOpen_interior.isOpenMap_subtype_val)⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  rcases mk_eq_mk_iff.1 hxy with h | h
  · exact Subtype.ext h
  · exact absurd h (hUV (a := (x, y)) ⟨(interior_subset hx).1, (interior_subset hy).2⟩)

/-- Two numbers of modulus at most one are identified exactly when they are equal or opposite
points of the unit circle. -/
theorem mk_eq_mk_iff_of_norm_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    mk z = mk w ↔ z = w ∨ ‖z‖ = 1 ∧ w = -z := by
  rw [mk_eq_mk_iff]
  refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg norm h
    rw [norm_mul, RCLike.norm_conj, norm_neg, norm_one] at h1
    have hz1 : ‖z‖ = 1 := le_antisymm hz (by nlinarith [norm_nonneg z, norm_nonneg w])
    refine ⟨hz1, ?_⟩
    have h2 : conj z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]
      norm_num
    calc w = w * conj z * z := by rw [mul_assoc, h2, mul_one]
      _ = -z := by rw [h, neg_one_mul]
  · rw [h.2, neg_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.1]
    norm_num

theorem exists_norm_le (x : AntipodalPlane) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ mk z = x := by
  obtain ⟨z, rfl⟩ := isOpenQuotientMap_mk.surjective x
  rcases le_total ‖z‖ 1 with h | h
  · exact ⟨z, h, rfl⟩
  · have hz : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
    refine ⟨-(conj z)⁻¹, ?_, mk_eq_mk_iff.2 (Or.inr ?_)⟩
    · rw [norm_neg, norm_inv, RCLike.norm_conj]
      exact inv_le_one_of_one_le₀ h
    · simp [hz]

instance : CompactSpace AntipodalPlane := by
  rw [← isCompact_univ_iff]
  convert (isCompact_closedBall (0 : ℂ) 1).image continuous_mk
  refine (eq_univ_of_forall fun x => ?_).symm
  obtain ⟨z, hz, rfl⟩ := exists_norm_le x
  exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩

/-- Every point of the projective plane has a chart into the plane. -/
theorem exists_chart (x : AntipodalPlane) :
    ∃ ψ : OpenPartialHomeomorph AntipodalPlane (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source := by
  obtain ⟨z, rfl⟩ := isOpenQuotientMap_mk.surjective x
  obtain ⟨e, hz, he⟩ := isLocalHomeomorph_mk z
  refine ⟨e.symm.trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  rw [he]
  exact e.map_source hz

/-- The quotient is the projective plane: stereographic projection carries opposite points of the
sphere to antipodes. -/
theorem isProjectivePlane : Surface.IsProjectivePlane AntipodalPlane := by
  let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := fun v => ⟨v.1 0, v.1 1⟩
  have hh : Continuous h := by
    have : h = fun v => ((v.1 0 : ℝ) : ℂ) + (v.1 1 : ℝ) * Complex.I :=
      funext fun v => Complex.mk_eq_add_mul_I _ _
    rw [this]
    fun_prop
  have hn : ∀ v, ‖h v‖ ^ 2 = (1 - v.1 2) * (1 + v.1 2) := fun v => by
    have hv := EuclideanSpace.norm_sq_eq v.1
    rw [mem_sphere_zero_iff_norm.1 v.2, Fin.sum_univ_three] at hv
    simp only [Real.norm_eq_abs, sq_abs] at hv
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    show v.1 0 * v.1 0 + v.1 1 * v.1 1 = _
    linarith
  have hext : ∀ v w, h v = h w → v.1 2 = w.1 2 → v = w := fun v w h1 h2 =>
    Subtype.ext (PiLp.ext fun i => by
      fin_cases i
      exacts [congrArg Complex.re h1, congrArg Complex.im h1, h2])
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := fun v => h v / ((1 + v.1 2 : ℝ) : ℂ)
  have hneg : ∀ v, mk (p (-v)) = mk (p v) := fun v => by
    have hv : p (-v) = -h v / ((1 - v.1 2 : ℝ) : ℂ) := rfl
    rw [hv]
    rcases eq_or_ne (h v) 0 with h0 | h0
    · simp [p, h0]
    · have h1 : (1 - v.1 2) * (1 + v.1 2) ≠ 0 := by
        rw [← hn]
        exact pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
      have h2 := Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul h1)
      have h3 := Complex.ofReal_ne_zero.2 (right_ne_zero_of_mul h1)
      refine mk_eq_mk_iff.2 (Or.inr ?_)
      rw [map_div₀, Complex.conj_ofReal, map_neg, div_mul_div_comm, mul_neg, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hn, mul_comm (1 - v.1 2), neg_div, ← Complex.ofReal_mul,
        div_self]
      rw [Complex.ofReal_mul]
      exact mul_ne_zero h3 h2
  have hle : ∀ v, ∃ w, 0 ≤ w.1 2 ∧ mk (p w) = mk (p v) ∧ (v = w ∨ v = -w) := fun v => by
    rcases le_total 0 (v.1 2) with h0 | h0
    · exact ⟨v, h0, rfl, Or.inl rfl⟩
    · exact ⟨-v, neg_nonneg.2 h0, hneg v, Or.inr (neg_neg v).symm⟩
  have hp : ∀ v, 0 ≤ v.1 2 → ‖p v‖ ^ 2 * (1 + v.1 2) = 1 - v.1 2 := fun v h0 => by
    have h1 : 1 + v.1 2 ≠ 0 := by linarith
    rw [norm_div, Complex.norm_real, div_pow, hn, Real.norm_eq_abs, sq_abs]
    field_simp
  have hp1 : ∀ v, 0 ≤ v.1 2 → ‖p v‖ ≤ 1 := fun v h0 => by
    nlinarith [hp v h0, norm_nonneg (p v), mul_nonneg (sq_nonneg ‖p v‖) h0]
  have hc : ∀ v, 0 ≤ v.1 2 → ContinuousAt (fun w => mk (p w)) v := fun v h0 =>
    continuous_mk.continuousAt.comp (hh.continuousAt.div (by fun_prop)
      (Complex.ofReal_ne_zero.2 (by linarith)))
  refine ⟨fun v => mk (p v), .of_surjective_continuous (fun x => ?_)
    (continuous_iff_continuousAt.2 fun v => ?_), fun v w => ⟨fun hq => ?_, ?_⟩⟩
  · obtain ⟨z, hz, rfl⟩ := exists_norm_le x
    have h0 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    refine ⟨⟨!₂[2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2),
      (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)], ?_⟩, congrArg mk ?_⟩
    · have hz2 := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at hz2
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (2 * z.re / (1 + ‖z‖ ^ 2)) ^ 2 + (2 * z.im / (1 + ‖z‖ ^ 2)) ^ 2 +
        ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) ^ 2 = 1
      field_simp
      linear_combination 4 * hz2
    · change (⟨2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2)⟩ : ℂ) /
        ((1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) = z
      have h1 : 1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) := by
        field_simp
        ring
      rw [h1, div_eq_iff (Complex.ofReal_ne_zero.2 (by positivity))]
      refine Complex.ext ?_ ?_
      · rw [Complex.re_mul_ofReal]
        ring
      · rw [Complex.im_mul_ofReal]
        ring
  · rcases le_total 0 (v.1 2) with h0 | h0
    · exact hc v h0
    · have h1 : (fun w => mk (p w)) = (fun w => mk (p w)) ∘ fun w => -w :=
        funext fun w => (hneg w).symm
      rw [h1]
      exact ContinuousAt.comp (hc _ (neg_nonneg.2 h0)) continuous_neg.continuousAt
  · obtain ⟨v', hv0, hv, hvv⟩ := hle v
    obtain ⟨w', hw0, hw, hww⟩ := hle w
    have h1 : v' = w' ∨ v' = -w' := by
      have hv1 := hp v' hv0
      have hw1 := hp w' hw0
      rcases (mk_eq_mk_iff_of_norm_le (hp1 v' hv0) (hp1 w' hw0)).1 (hv.trans (hq.trans hw.symm))
        with h1 | ⟨h1, h2⟩
      · have h2 : v'.1 2 = w'.1 2 := by
          rw [← h1] at hw1
          have : 0 ≤ ‖p v'‖ ^ 2 := sq_nonneg _
          have h3 : (‖p v'‖ ^ 2 + 1) * (v'.1 2 - w'.1 2) = 0 := by linear_combination hv1 - hw1
          rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
        refine Or.inl (hext _ _ ?_ h2)
        have h3 : h v' / ((1 + v'.1 2 : ℝ) : ℂ) = h w' / ((1 + w'.1 2 : ℝ) : ℂ) := h1
        rwa [h2, div_left_inj' (Complex.ofReal_ne_zero.2 (by linarith))] at h3
      · have hv2 : v'.1 2 = 0 := by
          rw [h1] at hv1
          linarith
        have hw2 : w'.1 2 = 0 := by
          rw [h2, norm_neg, h1] at hw1
          linarith
        refine Or.inr (hext _ _ ?_ (by rw [hv2]; show 0 = -w'.1 2; rw [hw2, neg_zero]))
        have h3 : h w' / ((1 + w'.1 2 : ℝ) : ℂ) = -(h v' / ((1 + v'.1 2 : ℝ) : ℂ)) := h2
        rw [hv2, hw2] at h3
        show h v' = -h w'
        simpa using congrArg Neg.neg h3.symm
    rcases hvv with rfl | rfl <;> rcases hww with rfl | rfl <;> rcases h1 with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    exacts [rfl, hneg w]

/-- The line of the projective plane: the image of the unit circle. -/
def line : Set AntipodalPlane := mk '' {z | ‖z‖ = 1}

/-- The circle of radius `3 / 4`, which bounds a disc of the projective plane and, on the other
side, a neighbourhood of the line. -/
def rim : Set AntipodalPlane := mk '' {z | ‖z‖ = 3 / 4}

theorem mk_mem_line_iff {z : ℂ} : mk z ∈ line ↔ ‖z‖ = 1 := by
  refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
  rintro ⟨w, hw, h⟩
  have hw : ‖w‖ = 1 := hw
  rcases mk_eq_mk_iff.1 h with rfl | h
  · exact hw
  · have h1 := congrArg norm h
    rwa [norm_mul, RCLike.norm_conj, norm_neg, norm_one, hw, mul_one] at h1

/-- The circle of radius `3 / 4` is a circle. -/
noncomputable def circleRim : Circle ≃ₜ rim :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun u : Circle => (⟨mk (3 / 4 * u), _, by simp [Circle.norm_coe], rfl⟩ : rim)) (by
      constructor
      · intro u v h
        rcases (mk_eq_mk_iff_of_norm_le (by norm_num [Circle.norm_coe])
          (by norm_num [Circle.norm_coe])).1 (congrArg Subtype.val h) with h | h
        · exact Circle.ext (mul_left_cancel₀ (by norm_num) h)
        · norm_num [Circle.norm_coe] at h
      · rintro ⟨_, z, hz, rfl⟩
        have hz : ‖z‖ = 3 / 4 := hz
        refine ⟨Circle.ofNormOne (4 / 3 * z) (by rw [norm_mul, hz]; norm_num), Subtype.ext ?_⟩
        show mk (3 / 4 * (4 / 3 * z)) = mk z
        rw [← mul_assoc]
        norm_num))
    (Continuous.subtype_mk (continuous_mk.comp (by fun_prop)) _)

theorem circleRim_apply (u : Circle) : (circleRim u : AntipodalPlane) = mk (3 / 4 * u) := rfl

/-- The circle of radius `3 / 4` bounds a tubular neighbourhood of the line. -/
theorem isTubularBoundary_line : IsTubularBoundary line rim := by
  have hD : IsCompact rim := isCompact_iff_compactSpace.2 circleRim.compactSpace
  have hn : ∀ (u : Circle) (t : ℝ), t ≤ 2 → ‖((1 - t / 4 : ℝ) : ℂ) * u‖ = 1 - t / 4 :=
    fun u t ht => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine isTubularBoundary_of_flow hD (fun x => circleRim (-circleRim.symm x)) (by fun_prop) ?_
    (fun p => mk (((1 - p.2 / 4 : ℝ) : ℂ) * circleRim.symm p.1)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := congrArg circleRim.symm hx
    rw [circleRim.symm_apply_apply] at h
    have h2 := congrArg (fun u : Circle => (u : ℂ)) h
    simp only [Circle.coe_neg] at h2
    exact Circle.coe_ne_zero _ (self_eq_neg.1 h2.symm)
  · exact (continuous_mk.comp (by fun_prop)).continuousOn
  · intro x
    have h := circleRim_apply (circleRim.symm x)
    rw [circleRim.apply_symm_apply] at h
    rw [h]
    norm_num
  · intro x y s hs t ht
    have hs' := hn (circleRim.symm x) s hs.2
    have ht' := hn (circleRim.symm y) t ht.2
    rw [mk_eq_mk_iff_of_norm_le (by linarith [hs.1]) (by linarith [ht.1])]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · obtain rfl : s = t := by
          rw [h, ht'] at hs'
          linarith
        refine ⟨rfl, Or.inl (circleRim.symm.injective (Circle.ext (mul_left_cancel₀ ?_ h)))⟩
        rw [Ne, Complex.ofReal_eq_zero]
        linarith [hs.2]
      · obtain rfl : s = 0 := by linarith
        obtain rfl : t = 0 := by
          rw [h', norm_neg, hs'] at ht'
          linarith
        refine ⟨rfl, Or.inr ⟨rfl, (circleRim.symm_apply_eq.1 (Circle.ext ?_))⟩⟩
        simpa using h'
    · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨by rw [hs']; norm_num, ?_⟩
        simp
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, by simp [Circle.norm_coe], rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨circleRim (Circle.ofNormOne z hz), ?_⟩
      simp [Circle.coe_ofNormOne]
  · convert isOpenMap_mk _ ((isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 2)).preimage continuous_norm)
      using 1
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ⟨-, ht0, ht2⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [mem_preimage, hn _ _ (le_of_lt ht2)]
      constructor <;> simp only at ht0 ht2 <;> linarith
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      obtain ⟨w, hw1, hw2, hwz⟩ : ∃ w : ℂ, 1 / 2 < ‖w‖ ∧ ‖w‖ ≤ 1 ∧ mk w = mk z := by
        rcases le_total ‖z‖ 1 with h | h
        · exact ⟨z, hz1, h, rfl⟩
        · have hz : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
          have hn : ‖-(conj z)⁻¹‖ = ‖z‖⁻¹ := by rw [norm_neg, norm_inv, RCLike.norm_conj]
          refine ⟨-(conj z)⁻¹, ?_, ?_, mk_eq_mk_iff.2 (Or.inr ?_)⟩
          · rw [hn, one_div]
            exact inv_strictAnti₀ (by linarith) hz2
          · rw [hn]
            exact inv_le_one_of_one_le₀ h
          · simp [hz]
      have hw0 : (0 : ℝ) < ‖w‖ := by linarith
      refine ⟨(circleRim (Circle.ofNormOne (w / ‖w‖) ?_), 4 * (1 - ‖w‖)),
        ⟨mem_univ _, by simp only; linarith, by simp only; linarith⟩, ?_⟩
      · simp [hw0.ne']
      · rw [← hwz]
        refine congrArg mk ?_
        simp only [Homeomorph.symm_apply_apply]
        rw [show 1 - 4 * (1 - ‖w‖) / 4 = ‖w‖ by ring]
        exact mul_div_cancel₀ _ (by simpa using hw0.ne')

/-- The line times the circle, a torus in the product of the projective plane with the circle. -/
def lineTorus : Set (AntipodalPlane × Circle) := line ×ˢ univ

theorem isClosed_line : IsClosed line := by
  have h : line = mk '' sphere 0 1 := congrArg (image mk) (ext fun z => by simp)
  rw [h]
  exact ((isCompact_sphere (0 : ℂ) 1).image continuous_mk).isClosed

theorem isProperSubmanifold_lineTorus : TopManifold.IsProperSubmanifold 3 2 lineTorus := by
  refine StandardTorus.isProperSubmanifold.of_forall_openPartialHomeomorph
    (isClosed_line.prod isClosed_univ) ?_
  rintro ⟨_, w⟩ ⟨⟨z, -, rfl⟩, -⟩
  obtain ⟨e, hze, he⟩ := isLocalHomeomorph_mk z
  refine ⟨e.symm.prod (OpenPartialHomeomorph.refl Circle), ⟨?_, trivial⟩, ?_⟩
  · rw [he]
    exact e.map_source hze
  · rintro ⟨y, v⟩ ⟨hy, -⟩
    have h : mk (e.symm y) = y := by
      rw [he]
      exact e.right_inv hy
    show y ∈ line ∧ v ∈ univ ↔ ‖e.symm y‖ = 1
    rw [← mk_mem_line_iff, h]
    exact and_iff_left (mem_univ v)

theorem isTubularBoundary_lineTorus : IsTubularBoundary lineTorus (rim ×ˢ univ) :=
  isTubularBoundary_line.prod_univ (isCompact_iff_compactSpace.2 circleRim.compactSpace)

theorem not_isTwoSided_lineTorus : ¬ IsTwoSided lineTorus := by
  refine isTubularBoundary_lineTorus.not_isTwoSided
    ((isCompact_iff_compactSpace.2 circleRim.compactSpace).prod isCompact_univ) ?_
  exact (isConnected_iff_connectedSpace.2
    (circleRim.surjective.connectedSpace circleRim.continuous)).prod isConnected_univ

/-- The map of the projective plane to the plane that sends the class of `z` in the unit disc to
`z ^ 2`. -/
noncomputable def sqMap : AntipodalPlane → ℂ :=
  Quotient.lift (fun z : ℂ => z ^ 2 / ((max 1 ‖z‖ ^ 4 : ℝ) : ℂ)) (by
    rintro z w (rfl | h)
    · rfl
    · have hn : ‖w‖ * ‖z‖ = 1 := by
        have h1 := congrArg norm h
        rwa [norm_mul, RCLike.norm_conj, norm_neg, norm_one] at h1
      have key : ∀ a b : ℂ, b * conj a = -1 → ‖b‖ * ‖a‖ = 1 → ‖a‖ ≤ 1 →
          a ^ 2 / ((max 1 ‖a‖ ^ 4 : ℝ) : ℂ) = b ^ 2 / ((max 1 ‖b‖ ^ 4 : ℝ) : ℂ) := by
        intro a b h hn ha
        have hb : 1 ≤ ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
        have hb0 : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by
          rw [Ne, Complex.ofReal_eq_zero]
          linarith
        have h2 : a * conj b = -1 := by
          have := congrArg conj h
          simpa [mul_comm] using this
        have h3 : b * conj b = ((‖b‖ : ℝ) : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          rfl
        rw [max_eq_left ha, max_eq_right hb]
        push_cast
        rw [one_pow, div_one, eq_div_iff (pow_ne_zero 4 hb0)]
        calc a ^ 2 * ((‖b‖ : ℝ) : ℂ) ^ 4 = (a * conj b) ^ 2 * b ^ 2 := by
              rw [show ((‖b‖ : ℝ) : ℂ) ^ 4 = (((‖b‖ : ℝ) : ℂ) ^ 2) ^ 2 by ring, ← h3]
              ring
          _ = b ^ 2 := by rw [h2]; ring
      rcases le_total ‖z‖ 1 with hz | hz
      · exact key z w h hn hz
      · have h2 : z * conj w = -1 := by
          have := congrArg conj h
          simpa [mul_comm] using this
        have hw : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w, norm_nonneg z]
        exact (key w z h2 (by rw [mul_comm]; exact hn) hw).symm)

theorem sqMap_mk {z : ℂ} (hz : ‖z‖ ≤ 1) : sqMap (mk z) = z ^ 2 := by
  show z ^ 2 / ((max 1 ‖z‖ ^ 4 : ℝ) : ℂ) = z ^ 2
  rw [max_eq_left hz]
  simp

theorem continuous_sqMap : Continuous sqMap := by
  refine Continuous.quotient_lift (Continuous.div (by fun_prop) (by fun_prop) fun z => ?_) _
  have : (0 : ℝ) < max 1 ‖z‖ ^ 4 := by positivity
  exact Complex.ofReal_ne_zero.2 this.ne'

/-- The line times the circle is a torus. -/
theorem exists_homeomorph_lineTorus :
    ∃ e : lineTorus ≃ₜ Circle × Circle, ∀ x : lineTorus,
      ((e x).1 : ℂ) = sqMap (x : AntipodalPlane × Circle).1 ∧
        (e x).2 = (x : AntipodalPlane × Circle).2 := by
  have hn : ∀ x : lineTorus, ‖sqMap (x : AntipodalPlane × Circle).1‖ = 1 := by
    rintro ⟨⟨x, w⟩, hx⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ line := hx.1
    have hz : ‖z‖ = 1 := hz
    show ‖sqMap (mk z)‖ = 1
    rw [sqMap_mk hz.le, norm_pow, hz, one_pow]
  have : CompactSpace lineTorus :=
    isCompact_iff_compactSpace.1 (isClosed_line.isCompact.prod isCompact_univ)
  let f : lineTorus → Circle × Circle := fun x =>
    (Circle.ofNormOne _ (hn x), (x : AntipodalPlane × Circle).2)
  have hf : Continuous f :=
    (Continuous.subtype_mk (continuous_sqMap.comp (by fun_prop)) _).prodMk (by fun_prop)
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x, w⟩, hx⟩ ⟨⟨x', w'⟩, hx'⟩ h
      obtain ⟨z, hz, rfl⟩ : x ∈ line := hx.1
      obtain ⟨z', hz', rfl⟩ : x' ∈ line := hx'.1
      have hz : ‖z‖ = 1 := hz
      have hz' : ‖z'‖ = 1 := hz'
      have h2 : sqMap (mk z) = sqMap (mk z') := congrArg (fun p : Circle × Circle => (p.1 : ℂ)) h
      rw [sqMap_mk hz.le, sqMap_mk hz'.le] at h2
      refine Subtype.ext (Prod.ext ?_ (congrArg Prod.snd h :))
      exact (mk_eq_mk_iff_of_norm_le hz.le hz'.le).2
        ((sq_eq_sq_iff_eq_or_eq_neg.1 h2).imp_right fun h => ⟨hz, by rw [h, neg_neg]⟩)
    · rintro ⟨v, w⟩
      obtain ⟨u, rfl⟩ := exists_circle_sq_eq v
      refine ⟨⟨(mk u, w), ⟨u, Circle.norm_coe u, rfl⟩, mem_univ _⟩, Prod.ext (Circle.ext ?_) rfl⟩
      show sqMap (mk u) = _
      rw [sqMap_mk (Circle.norm_coe u).le, Circle.coe_pow]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf, fun x => ⟨rfl, rfl⟩⟩

/-- The line times the circle satisfies the loop condition: the boundary circle of a disc that
meets it in that circle only runs an even number of times around the line, and it is simple. -/
theorem isLoopIncompressible_lineTorus : IsLoopIncompressible lineTorus := by
  obtain ⟨e, he⟩ := exists_homeomorph_lineTorus
  refine IsLoopContractible.isLoopIncompressible_of_torus (fun d hd hpre => ?_) ⟨e⟩
  set b := boundaryLoop d hd.continuous hpre
  refine exists_extension_of_nullhomotopic_boundaryLoop d hd.continuous hpre ?_
  let c : C(Circle, Circle × Circle) := (e : C(lineTorus, Circle × Circle)).comp b
  have hinj : Function.Injective c := e.injective.comp (isEmbedding_boundaryLoop hd hpre).injective
  have h1 : Torus.loopClass c 1 = 0 := by
    rw [Torus.loopClass_one, Circle.degree_eq_zero_iff_nullhomotopic]
    convert Circle.nullhomotopic_of_extends_closedBall
      ((⟨_, continuous_snd.comp hd.continuous⟩ : C(closedBall (0 : ℂ) 1, Circle))) using 1
    ext1 u
    exact (he (b u)).2
  -- inside the disc the square has a continuous root
  have h0 : Even (Torus.loopClass c 0) := by
    let ι : ball (0 : ℂ) 1 → AntipodalPlane := fun z => mk z
    have hιinj : Function.Injective ι := fun z w h => by
      have hz := mem_ball_zero_iff.1 z.2
      rcases (mk_eq_mk_iff_of_norm_le hz.le (mem_ball_zero_iff.1 w.2).le).1 h with h | h
      · exact Subtype.ext h
      · exact absurd h.1 hz.ne
    have hι : IsOpenEmbedding ι := .of_continuous_injective_isOpenMap
      (continuous_mk.comp continuous_subtype_val) hιinj
        (isOpenMap_mk.comp isOpen_ball.isOpenMap_subtype_val)
    have hmem : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → (d z).1 ∈ range ι := fun z hz => by
      obtain ⟨w, hw, h⟩ := exists_norm_le (d z).1
      refine ⟨⟨w, mem_ball_zero_iff.2 (lt_of_le_of_ne hw fun h1 => hz.ne ?_)⟩, h⟩
      exact hpre.subset (show d z ∈ lineTorus from ⟨⟨w, h1, h⟩, mem_univ _⟩)
    have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, by simp⟩⟩
    let E := hι.toOpenPartialHomeomorph ι
    refine Circle.even_degree_of_sq (f := fun z => sqMap (d z).1)
      (continuous_sqMap.comp (continuous_fst.comp hd.continuous)) (fun u => ((he (b u)).1).symm)
      (G := fun z => (E.symm (d z).1 : ℂ)) ?_ fun z hz => ?_
    · refine continuous_subtype_val.comp_continuousOn (E.continuousOn_symm.comp
        (continuous_fst.comp hd.continuous).continuousOn fun z hz => ?_)
      rw [hι.toOpenPartialHomeomorph_target]
      exact hmem z hz
    · have h : ι (E.symm (d z).1) = (d z).1 := E.right_inv (by
        rw [hι.toOpenPartialHomeomorph_target]
        exact hmem z hz)
      rw [← h]
      exact (sqMap_mk (mem_ball_zero_iff.1 (E.symm (ι (E.symm (d z).1))).2).le).symm.trans
        (by rw [h]; exact congrArg sqMap h)
  have hc : Torus.loopClass c = 0 := by
    by_contra hne
    have h2 := Torus.gcd_loopClass_eq_one_of_injective hinj hne
    rw [h1, Int.gcd_zero_right] at h2
    have h3 := Int.natAbs_even.2 h0
    rw [h2] at h3
    exact absurd h3 (by decide)
  have hb : b = (e.symm : C(Circle × Circle, lineTorus)).comp c := by
    ext1 u
    exact (e.symm_apply_apply (b u)).symm
  show b.Nullhomotopic
  rw [hb]
  exact (Torus.loopClass_eq_zero_iff.1 hc).comp_right _

/-- The fundamental group of the torus does not inject into that of the product: the loop that runs
twice around the line bounds a singular disc. -/
theorem not_isPi1Injective_lineTorus : ¬ IsPi1Injective lineTorus := fun h => by
  obtain ⟨g, hg, hgS, hgd⟩ := h.exists_extension (fun z => (mk z, 1))
    ((continuous_mk.comp continuous_subtype_val).prodMk continuous_const)
    fun z hz => ⟨⟨z, hz, rfl⟩, mem_univ _⟩
  obtain ⟨e, he⟩ := exists_homeomorph_lineTorus
  let G : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun z => (e ⟨g z, hgS ⟨z, rfl⟩⟩).1, by fun_prop⟩
  have h2 : G.comp Circle.toClosedBall = ⟨fun u => u ^ (2 : ℤ), continuous_zpow 2⟩ := by
    ext1 u
    refine Circle.ext ?_
    show ((e ⟨g (Circle.toClosedBall u), _⟩).1 : ℂ) = _
    rw [(he _).1]
    show sqMap (g (Circle.toClosedBall u)).1 = _
    rw [hgd _ (Circle.norm_coe u)]
    show sqMap (mk u) = _
    rw [sqMap_mk (Circle.norm_coe u).le]
    simp
  have h0 := Circle.degree_zpow 2
  rw [← h2, Circle.degree_eq_zero_iff_nullhomotopic.2
    (Circle.nullhomotopic_of_extends_closedBall G)] at h0
  exact absurd h0 (by norm_num)

/-- A disc of the projective plane compresses the double of the torus. -/
theorem not_isLoopContractible_double :
    ¬ IsLoopContractible (rim ×ˢ univ : Set (AntipodalPlane × Circle)) := by
  intro h
  have hn : ∀ z : closedBall (0 : ℂ) 1, ‖(3 / 4 : ℂ) * z‖ = 3 / 4 * ‖(z : ℂ)‖ := fun z => by
    rw [norm_mul]
    norm_num
  have hz1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  let e : C(closedBall (0 : ℂ) 1, AntipodalPlane × Circle) :=
    ⟨fun z => (mk (3 / 4 * z), 1), (continuous_mk.comp (by fun_prop)).prodMk continuous_const⟩
  have he : IsEmbedding e := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine (e.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
    have hz : ∀ z : closedBall (0 : ℂ) 1, ‖(3 / 4 : ℂ) * z‖ ≤ 1 := fun z => by
      rw [hn]
      linarith [hz1 z]
    rcases (mk_eq_mk_iff_of_norm_le (hz z) (hz w)).1 (congrArg Prod.fst h) with h | ⟨h, -⟩
    · exact Subtype.ext (mul_left_cancel₀ (by norm_num) h)
    · rw [hn] at h
      linarith [hz1 z]
  have hpre : e ⁻¹' (rim ×ˢ univ) = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, h⟩, -⟩
      have hw : ‖w‖ = 3 / 4 := hw
      have hz : ‖(3 / 4 : ℂ) * z‖ ≤ 1 := by
        rw [hn]
        linarith [hz1 z]
      rcases (mk_eq_mk_iff_of_norm_le (by rw [hw]; norm_num) hz).1 h with rfl | ⟨h, -⟩
      · rw [hn] at hw
        show ‖(z : ℂ)‖ = 1
        linarith
      · rw [hw] at h
        norm_num at h
    · intro hz
      have hz : ‖(z : ℂ)‖ = 1 := hz
      exact ⟨⟨_, by show ‖_‖ = _; rw [hn, hz, mul_one], rfl⟩, mem_univ _⟩
  obtain ⟨g, hg, hgT, hgd⟩ := h e he hpre
  let G : C(closedBall (0 : ℂ) 1, ↥(rim ×ˢ univ : Set (AntipodalPlane × Circle))) :=
    ⟨fun z => ⟨g z, hgT ⟨z, rfl⟩⟩, Continuous.subtype_mk hg _⟩
  let ρ : C(↥(rim ×ˢ univ : Set (AntipodalPlane × Circle)), Circle) :=
    ⟨fun p => circleRim.symm ⟨p.1.1, p.2.1⟩, by fun_prop⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id (G.comp Circle.toClosedBall) ρ ?_
    (Circle.nullhomotopic_of_extends_closedBall G)
  intro u
  show circleRim.symm ⟨(g (Circle.toClosedBall u)).1, _⟩ = u
  rw [circleRim.symm_apply_eq]
  refine Subtype.ext ?_
  show (g (Circle.toClosedBall u)).1 = _
  rw [hgd _ (Circle.norm_coe u)]
  rfl

end AntipodalPlane

end Manifold3
