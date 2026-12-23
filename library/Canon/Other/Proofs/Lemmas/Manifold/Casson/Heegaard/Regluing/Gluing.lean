import Canon.Other.Proofs.Lemmas.Manifold.Casson.CoreSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Regluing.BoundaryTube
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistWords.Ring
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SurgeryUnique
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# Surgery on the tube about the boundary of a thick surface

The longitude of the tube about the boundary of a thick surface is pushed out to the edge of the
square, where it is a commutator in the punctured torus. So the tube is Seifert framed, and every
surgery with coefficient `±1` on the boundary can be read on this tube.

## Main results

* `Canon.CassonHeegaard.IsThickSurface.isSeifertFramedTube_boundaryTube`
* `Canon.CassonHeegaard.IsThickSurface.exists_isReciprocalGluing`
-/

noncomputable section

open Set Topology Real
open scoped Manifold ContDiff unitInterval

attribute [local instance] finrank_real_complex_fact'

namespace Canon.CassonHeegaard

open BorromeanTubes (squeeze)

/-- The circle of radius two lies in the punctured torus times the line. -/
theorem surfaceBoundary_subset : surfaceBoundary ⊆ thickDomain := by
  rintro _ ⟨t, rfl⟩
  exact ringPoint_notMem_puncture (θ := t) one_lt_two
    (by linarith [pi_le_squareRadius t, pi_gt_three])

/-- A loop that runs along a curve gives its class. -/
theorem isNullHomologousCurve_of_loop {X : Type*} [TopologicalSpace X] {q : C(Circle, X)} {x : X}
    (hx : q 1 = x) (P : Path x x) (hP : ∀ t : I, q (Circle.exp (2 * π * t)) = P t)
    (h : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P)) = 1) :
    IsNullHomologousCurve q := by
  subst hx
  have : curveClass q = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P) :=
    congrArg Quotient.mk'' (Path.ext (funext hP))
  show Additive.ofMul (Abelianization.of (curveClass q)) = 0
  rw [this, h]
  rfl

theorem squareRadius_le (θ : ℝ) : squareRadius θ ≤ π * √2 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have hm : 1 ≤ √2 * max |cos θ| |sin θ| := by
    have hc := mul_self_le_mul_self (abs_nonneg (cos θ)) (le_max_left _ |sin θ|)
    have hs := mul_self_le_mul_self (abs_nonneg (sin θ)) (le_max_right |cos θ| _)
    rw [abs_mul_abs_self] at hc hs
    nlinarith [cos_sq_add_sin_sq θ, max_abs_cos_sin_pos θ, sqrt_nonneg (2 : ℝ)]
  rw [squareRadius, div_le_iff₀ (max_abs_cos_sin_pos θ), mul_assoc]
  exact le_mul_of_one_le_right pi_pos.le hm

/-- The point at time `p.1` of the push of the longitude out to the edge of the square. -/
private def radialPush (c : ℝ) (p : ℝ × Circle) : Circle × Circle :=
  let w : ℂ := (Circle.exp (p.1 * (π / 4)) * p.2⁻¹ : Circle)
  let R := (1 - p.1) * (2 + c) + p.1 * (π / max |w.re| |w.im|)
  (Circle.exp (R * w.re), Circle.exp (R * w.im))

private theorem radialPush_eq {c s θ : ℝ} {z : Circle}
    (h : Circle.exp (s * (π / 4)) * z⁻¹ = Circle.exp θ) : radialPush c (s, z) =
      (ringPoint ((1 - s) * (2 + c) + s * squareRadius θ, θ)).1 := by
  simp [radialPush, h, ringPoint, squareRadius, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

private theorem continuous_radialPush (c : ℝ) : Continuous (radialPush c) := by
  have hw : Continuous fun p : ℝ × Circle =>
      ((Circle.exp (p.1 * (π / 4)) * p.2⁻¹ : Circle) : ℂ) := by fun_prop
  have hre := Complex.continuous_re.comp hw
  have him := Complex.continuous_im.comp hw
  have hR := (((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul
    (continuous_const (y := 2 + c))).add
    (continuous_fst.mul ((continuous_const (y := π)).div (hre.abs.max him.abs) fun p hp => by
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective (Circle.exp (p.1 * (π / 4)) * p.2⁻¹)
      simp only [Function.comp_apply, ← hθ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] at hp
      exact (max_abs_cos_sin_pos θ).ne' hp))
  exact (Circle.exp.continuous.comp (hR.mul hre)).prodMk
    (Circle.exp.continuous.comp (hR.mul him))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M}
  {e : (Circle × Circle) × ℝ → M}

/-- Points of the thick surface on the knot lie on the circle of radius two. -/
theorem IsThickSurface.mem_surfaceBoundary (he : IsThickSurface o K e)
    {p : (Circle × Circle) × ℝ} (hp : p ∈ thickDomain) (h : e p ∈ K) : p ∈ surfaceBoundary := by
  rw [← he.image_boundary] at h
  obtain ⟨q, hq, hqp⟩ := h
  exact he.injOn (surfaceBoundary_subset hq) hp hqp ▸ hq

/-- The distance from a point of the torus to the two circles through the corner, as a product. -/
private def edgeGap (x : Circle × Circle) : ℝ := ‖(x.1 : ℂ) + 1‖ * ‖(x.2 : ℂ) + 1‖

private theorem edgeGap_ringPoint_squareRadius (θ : ℝ) :
    edgeGap (ringPoint (squareRadius θ, θ)).1 = 0 := by
  have key : ∀ x : ℝ, |x| = max |cos θ| |sin θ| →
      (Circle.exp (squareRadius θ * x) : ℂ) + 1 = 0 := fun x hx => by
    have h0 := max_abs_cos_sin_pos θ
    have h : |squareRadius θ * x| = π := by
      rw [abs_mul, hx, abs_of_nonneg (pi_pos.le.trans (pi_le_squareRadius θ)), squareRadius,
        div_mul_cancel₀ _ h0.ne']
    rcases (abs_eq pi_pos.le).1 h with h | h <;> simp [Circle.coe_exp, h]
  rcases max_choice |cos θ| |sin θ| with h | h
  · simp only [edgeGap, ringPoint, key _ h.symm, norm_zero, zero_mul]
  · simp only [edgeGap, ringPoint, key _ h.symm, norm_zero, mul_zero]

private theorem eq_expPi_of_edgeGap {x : Circle × Circle} (h : edgeGap x = 0) :
    x.1 = Circle.exp π ∨ x.2 = Circle.exp π := by
  refine (mul_eq_zero.1 h).imp ?_ ?_ <;>
    · intro hx
      exact Circle.ext (by simp [Circle.coe_exp, eq_neg_of_add_eq_zero_left (norm_eq_zero.1 hx)])

/-- The punctured torus maps into the complement of the knot, at height zero on the two circles
through the corner and off it elsewhere. -/
private def IsThickSurface.pushMap (he : IsThickSurface o K e) : C(HandleTorus, ↥Kᶜ) :=
  ⟨fun x => ⟨e (x.1, edgeGap x.1), fun hK => by
      obtain ⟨t, ht⟩ := he.mem_surfaceBoundary x.2 hK
      simp only [Prod.ext_iff] at ht
      have hb : ∀ a : ℝ, |a| ≤ 1 → Circle.exp (2 * a) ≠ Circle.exp π := fun a ha h => by
        obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
        have hlt : |2 * a - π| < 2 * π :=
          abs_lt.2 ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        linarith [eq_of_circle_exp_eq h hlt, pi_gt_three]
      rcases eq_expPi_of_edgeGap ht.2.symm with h | h
      exacts [hb _ (abs_cos_le_one t) (ht.1.1.trans h), hb _ (abs_sin_le_one t) (ht.1.2.trans h)]⟩,
    ((he.contMDiffOn.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk ((show Continuous edgeGap by unfold edgeGap; fun_prop).comp
        continuous_subtype_val)) fun x => x.2).subtype_mk _)⟩

/-- **The tube about the boundary of a thick surface is Seifert framed.** -/
theorem IsThickSurface.isSeifertFramedTube_boundaryTube (he : IsThickSurface o K e) :
    IsSeifertFramedTube o K (boundaryTube e) := by
  refine ⟨he.isOrientedTube_boundaryTube, ?_⟩
  set c : ℝ := 1 / 2 / √2 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 / 2 := by
    rw [hc, div_lt_iff₀ (by positivity)]
    nlinarith [one_lt_sqrt_two]
  have hsq : squeeze (1 / 2) 1 = (c : ℂ) := by
    norm_num [squeeze, OpenPartialHomeomorph.univUnitBall_apply, hc, Complex.real_smul]
    ring
  -- the push stays between radius two and the edge
  have key : ∀ (s : I) (z : Circle), ∃ θ, Circle.exp ((s : ℝ) * (π / 4)) * z⁻¹ = Circle.exp θ ∧
      2 < (1 - (s : ℝ)) * (2 + c) + s * squareRadius θ ∧
      (1 - (s : ℝ)) * (2 + c) + s * squareRadius θ ≤ squareRadius θ := fun s z => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (Circle.exp ((s : ℝ) * (π / 4)) * z⁻¹)
    have := pi_le_squareRadius θ
    refine ⟨θ, hθ.symm, ?_, ?_⟩ <;>
      nlinarith [s.2.1, s.2.2, pi_gt_three]
  have hmem : ∀ (s : I) (z : Circle),
      ((radialPush c (s, z), 0) : (Circle × Circle) × ℝ) ∈ thickDomain := fun s z => by
    obtain ⟨θ, hθ, h2, hR⟩ := key s z
    rw [radialPush_eq hθ]
    exact ringPoint_notMem_puncture (one_lt_two.trans h2) hR
  have hK : ∀ (s : I) (z : Circle), e (radialPush c (s, z), 0) ∉ K := fun s z h => by
    obtain ⟨θ, hθ, h2, hR⟩ := key s z
    obtain ⟨t, ht⟩ := he.mem_surfaceBoundary (hmem s z) h
    rw [radialPush_eq hθ] at ht
    exact h2.ne' (radius_eq_of_ringPoint_eq (R' := 2) (θ' := t) (zero_le_two.trans h2.le) hR
      zero_le_two (by linarith [pi_gt_three]) ht.symm)
  -- the end of the push
  let q : C(Circle, HandleTorus) := ⟨fun z => ⟨radialPush c (((1 : I) : ℝ), z), hmem 1 z⟩,
    ((continuous_radialPush c).comp (Continuous.prodMk_right _)).subtype_mk _⟩
  have hgap : ∀ z, edgeGap (q z).1 = 0 := fun z => by
    obtain ⟨θ, hθ, -, -⟩ := key 1 z
    show edgeGap (radialPush c (((1 : I) : ℝ), z)) = 0
    rw [radialPush_eq hθ]
    simpa using edgeGap_ringPoint_squareRadius θ
  have hq : ∀ t : I, q (Circle.exp (2 * π * t)) = turnLoop 1 t := fun t => by
    refine Subtype.ext ?_
    show radialPush c (((1 : I) : ℝ), _) = (ringPoint (min (π * √2)
      (squareRadius (π / 4 - (1 : ℤ) * (2 * π) * t)), π / 4 - (1 : ℤ) * (2 * π) * t)).1
    rw [radialPush_eq (θ := π / 4 - (1 : ℤ) * (2 * π) * t) (by
      rw [← Circle.exp_neg, ← Circle.exp_add]; exact congrArg _ (by push_cast; simp; ring))]
    simp [min_eq_right (squareRadius_le (π / 4 - 2 * π * (t : ℝ)))]
  have hnull : IsNullHomologousCurve q := by
    refine isNullHomologousCurve_of_loop (x := torusCorner) ?_ (turnLoop 1) hq ?_
    · simpa using hq 0
    · rw [mk_turnLoop_one]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      show Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk handleA) *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk handleB) *
          ((FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk handleA))⁻¹ *
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk handleB))⁻¹))) = 1
      simp only [map_mul, map_inv]
      rw [mul_left_comm (Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk handleB))), mul_inv_cancel, mul_one, mul_inv_cancel]
  let H : C(I × Circle, ↥Kᶜ) := ⟨fun p => ⟨e (radialPush c ((p.1 : ℝ), p.2), 0), hK p.1 p.2⟩,
    (he.contMDiffOn.continuousOn.comp_continuous (((continuous_radialPush c).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).prodMk
        continuous_const) fun p => hmem p.1 p.2).subtype_mk _⟩
  refine (hnull.comp he.pushMap).of_homotopic (ContinuousMap.Homotopic.symm ?_)
  refine ⟨⟨H, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
  · show e (radialPush c (((0 : I) : ℝ), z), 0) = e (tubePoint z (squeeze (1 / 2) 1))
    rw [hsq]
    simp [radialPush, tubePoint]
  · show e (radialPush c (((1 : I) : ℝ), z), 0) = e ((q z).1, edgeGap (q z).1)
    rw [hgap]
    rfl

/-- **Surgery on the boundary of a thick surface can be read on the tube about it.** -/
theorem IsThickSurface.exists_isReciprocalGluing {M N : OrientedHomologySphere} {K : Set M.carrier}
    {e : (Circle × Circle) × ℝ → M.carrier} {ε : ℤˣ} (he : IsThickSurface M.orientation K e)
    (hs : IsReciprocalSurgery M.orientation N.orientation K ε) :
    ∃ S ψ, IsReciprocalGluing M.orientation N.orientation K ε (boundaryTube e) S ψ := by
  obtain ⟨N', S, ψ, h⟩ :=
    M.exists_isReciprocalGluing he.isSeifertFramedTube_boundaryTube (ε : ℤ)
  obtain ⟨f, hf⟩ := IsReciprocalSurgery.exists_diffeomorph_of_unit ⟨_, S, ψ, h⟩ hs
  exact ⟨_, _, h.comp_diffeomorph f hf⟩

end Canon.CassonHeegaard

end
