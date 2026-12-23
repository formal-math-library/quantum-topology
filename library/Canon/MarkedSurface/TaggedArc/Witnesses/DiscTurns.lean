/-
The disc with four marked points on its circle turned by a quarter, and the Dehn twist of the disc
with two punctures and one marked boundary point.
-/
import Canon.MarkedSurface.TaggedArc.Tagged
import Canon.MarkedSurface.TaggedArc.Witnesses.Square
import Canon.Manifold.Models.ClosedBallTwist
import Canon.Manifold.OrientedHomeomorphic.Sanity
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfPlaneExample
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Turns and twists of the disc

The rotations of the closed disc preserve its orientation.  A quarter turn carries the square to
itself and one diameter to the other.  The Dehn twist about a circle that separates the two
punctures `(0, 0)`, `(1/2, 0)` from the boundary point `(1, 0)` fixes the three points, and no
isotopy fixing them throughout joins it to the identity: the angle seen from `(0, 0)` winds once
along the segment between the other two points.
-/

open Set Metric Manifold Module
open scoped Manifold Topology ContDiff unitInterval

noncomputable section

namespace MarkedSurface.DiscTurns

open SquareModel hiding twist
open Manifold.ClosedBallTwist (rot norm_rot rot_add rot_zero planeTwist twist profile)

/-- The rotation of the closed disc by the angle `θ`. -/
def rotation (θ : ℝ) : Disc ≃ₜ Disc where
  toFun x := ClosedBall.mk (rot θ x.val) (by rw [norm_rot]; exact x.norm_val_le)
  invFun x := ClosedBall.mk (rot (-θ) x.val) (by rw [norm_rot]; exact x.norm_val_le)
  left_inv x := ClosedBall.ext (by
    rw [ClosedBall.val_mk, ClosedBall.val_mk, ← rot_add, neg_add_cancel, rot_zero])
  right_inv x := ClosedBall.ext (by
    rw [ClosedBall.val_mk, ClosedBall.val_mk, ← rot_add, add_neg_cancel, rot_zero])
  continuous_toFun := Continuous.subtype_mk (by
    unfold rot
    have := ClosedBall.continuous_val (n := 2)
    fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by
    unfold rot
    have := ClosedBall.continuous_val (n := 2)
    fun_prop) _

theorem rotation_val (θ : ℝ) (x : Disc) : (rotation θ x).val = rot θ x.val := rfl

theorem contMDiff_rotation (θ : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (rotation θ) := by
  have hr : ContDiff ℝ ∞ (rot θ) := by
    rw [contDiff_euclidean]
    have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    intro i
    fin_cases i
    · simpa [rot] using (contDiff_const.mul h0).sub (contDiff_const.mul h1)
    · simpa [rot] using (contDiff_const.mul h0).add (contDiff_const.mul h1)
  have h3 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun x : Disc => rot θ x.val :=
    hr.comp_contMDiff ClosedBall.contMDiff_val
  exact ClosedBall.contMDiff_mk (m := ⊤) h3
    (fun x => by rw [norm_rot]; exact x.norm_val_le)

/-- The rotation as a diffeomorphism. -/
def rotationDiffeo (θ : ℝ) : Disc ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Disc where
  toEquiv := (rotation θ).toEquiv
  contMDiff_toFun := contMDiff_rotation θ
  contMDiff_invFun := by
    have h : ((rotation θ).symm : Disc → Disc) = rotation (-θ) := rfl
    change ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (rotation θ).symm
    rw [h]
    exact contMDiff_rotation _

/-- The twist as a diffeomorphism. -/
def twistDiffeo (s : ℝ) : Disc ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Disc where
  toEquiv := (twist s).toEquiv
  contMDiff_toFun := ClosedBallTwist.contMDiff_twist s
  contMDiff_invFun := by exact ClosedBallTwist.contMDiff_twist_symm s

/-- A twist preserves the orientation as a homeomorphism. -/
theorem twist_preserves (o : Manifold.Orientation (𝓡∂ 2) Disc) (s : ℝ) :
    o.HomeomorphPreserves o (twist s) :=
  Manifold.Orientation.Preserves.homeomorphPreserves (f := twistDiffeo s)
    (ClosedBallTwist.twist_preserves o s)

/-- A rotation preserves every orientation: near the centre it is a twist. -/
theorem rotation_preserves (o : Manifold.Orientation (𝓡∂ 2) Disc) (θ : ℝ) :
    o.HomeomorphPreserves o (rotation θ) := by
  refine Manifold.Orientation.Preserves.homeomorphPreserves (f := rotationDiffeo θ) fun x => ?_
  let e : Disc := ClosedBall.mk 0 (by simp)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (U := univ) isPreconnected_univ
    (fun y _ => (contMDiff_rotation θ).contMDiffAt.of_le (by simp))
    (fun y _ => Manifold.bijective_mfderiv_of_inverse (g := rotation (-θ))
      ((contMDiff_rotation θ).mdifferentiableAt (by simp))
      ((contMDiff_rotation (-θ)).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun z => (rotation θ).symm_apply_apply z)
      (Filter.Eventually.of_forall fun z => (rotation θ).apply_symm_apply z))
    (mem_univ e) ?_ (mem_univ x)
  refine (ClosedBallTwist.twist_preserves o (θ / (2 * Real.pi)) e).congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : Disc | ‖y.val‖ ^ 2 < 1 / 3} :=
    isOpen_lt ((continuous_norm.comp ClosedBall.continuous_val).pow 2) continuous_const
  have he : e ∈ {y : Disc | ‖y.val‖ ^ 2 < 1 / 3} := by
    simp [e, ClosedBall.val_mk]
  filter_upwards [hopen.mem_nhds he] with y hy
  refine ClosedBall.ext ?_
  change planeTwist _ y.val = rot θ y.val
  rw [ClosedBallTwist.planeTwist_of_le _ hy.le]
  congr 1
  field_simp

/-- The quarter turn. -/
def quarter : Disc ≃ₜ Disc := rotation (Real.pi / 2)

theorem quarter_val (x : Disc) :
    (quarter x).val 0 = -x.val 1 ∧ (quarter x).val 1 = x.val 0 := by
  simp [quarter, rotation_val, rot]

theorem quarter_image : quarter '' (marked : Set Disc) = marked := by
  have h : ∀ x : Disc, quarter x ∈ marked ↔ x ∈ marked := fun x => by
    obtain ⟨h0, h1⟩ := quarter_val x
    rw [mem_marked_iff, mem_marked_iff, h0, h1]
    constructor <;> rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;>
      first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  ext y
  obtain ⟨x, rfl⟩ := quarter.surjective y
  rw [quarter.injective.mem_set_image, Finset.mem_coe, Finset.mem_coe, h]

theorem quarter_diameter : quarter '' diameter 0 = diameter 1 := by
  ext y
  obtain ⟨x, rfl⟩ := quarter.surjective y
  rw [quarter.injective.mem_set_image]
  change x.val (1 - 0) = 0 ↔ (quarter x).val (1 - 1) = 0
  simp [(quarter_val x).1]

/-- A diameter is no boundary circle of an embedded disc, up to homeomorphism. -/
theorem not_monogon (k : Fin 2) : ¬ (diameterArc k).CutsOutOncePuncturedMonogon := by
  rintro ⟨C, ⟨hC, hCa⟩, e, he, hcirc, -⟩
  let P : Arc (𝓡∂ 2) marked → Prop :=
    Quot.lift (fun C : {C : Set Disc // IsSimpleArcCurve (𝓡∂ 2) marked C} =>
      ∃ g : Disc ≃ₜ Disc, g '' diameter k = C.1) fun C D ⟨h, _, _, _, hD⟩ => propext
      ⟨fun ⟨g, hg⟩ => ⟨g.trans (h 1), by rw [← hD, ← hg, image_image]; rfl⟩,
        fun ⟨g, hg⟩ => ⟨g.trans (h 1).symm, by
          have : (h 1).symm '' D.1 = C.1 := by rw [← hD]; simp [image_image]
          rw [← this, ← hg, image_image]; rfl⟩⟩
  have h1 : P (diameterArc k) := ⟨Homeomorph.refl Disc, image_id _⟩
  rw [← hCa] at h1
  obtain ⟨g, hg⟩ := (h1 : ∃ g : Disc ≃ₜ Disc, g '' diameter k = C)
  classical
  let f : ℂ → ℝ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (g.symm (e ⟨z, hz⟩)).val k else 0
  refine HalfPlaneExample.false_of_injective_on_circle (f := f) ?_ ?_
  · refine ContinuousOn.mono ?_ sphere_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((EuclideanSpace.proj k).continuous.comp (ClosedBall.continuous_val.comp
      (g.symm.continuous.comp he.continuous))).congr fun z => ?_
    simp [f, mem_closedBall_zero_iff.1 z.2]
  · intro z hz w hw h
    have hz' := sphere_subset_closedBall hz
    have hw' := sphere_subset_closedBall hw
    simp only [f, dif_pos hz', dif_pos hw'] at h
    have hmem : ∀ u : closedBall (0 : ℂ) 1, (u : ℂ) ∈ sphere (0 : ℂ) 1 →
        (g.symm (e u)).val (1 - k) = 0 := fun u hu => by
      have : e u ∈ g '' diameter k := hg ▸ hcirc ▸ mem_image_of_mem e hu
      obtain ⟨x, hx, hxe⟩ := this
      rw [← hxe, g.symm_apply_apply]
      exact hx
    have a := hmem ⟨z, hz'⟩ hz
    have b := hmem ⟨w, hw'⟩ hw
    have hzw : g.symm (e ⟨z, hz'⟩) = g.symm (e ⟨w, hw'⟩) := by
      fin_cases k
      · exact ext_coords h (a.trans b.symm)
      · exact ext_coords (a.trans b.symm) h
    exact Or.inl (congrArg Subtype.val (he.injective (g.symm.injective hzw)))

/-- A diameter, plain at both ends. -/
def plainDiameter (k : Fin 2) : TaggedArc (𝓡∂ 2) marked where
  arc := diameterArc k
  notched := ∅
  notched_subset := empty_subset _
  not_monogon := not_monogon k

/-- The centre. -/
def centre : Disc := point 0 0 (by norm_num)

/-- The puncture `(1/2, 0)`. -/
def half : Disc := point (1 / 2) 0 (by norm_num)

open Classical in
/-- Two punctures and a marked point of the boundary. -/
def twistMarks : Finset Disc := {centre, half, east}

theorem mem_twistMarks {x : Disc} :
    x ∈ (twistMarks : Set Disc) ↔ x = centre ∨ x = half ∨ x = east := by
  classical simp [twistMarks]

/-- The Dehn twist fixes the three marked points. -/
theorem twist_fix {x : Disc} (hx : x ∈ (twistMarks : Set Disc)) : twist 1 x = x := by
  rcases mem_twistMarks.1 hx with rfl | rfl | rfl
  all_goals refine ClosedBall.ext ?_; rw [ClosedBallTwist.twist_val]
  · rw [ClosedBallTwist.planeTwist_of_le _ (by rw [norm_sq_coords]; norm_num [centre]),
      mul_one]
    exact ext_two (by simp [rot, centre]) (by simp [rot, centre])
  · rw [ClosedBallTwist.planeTwist_of_le _ (by rw [norm_sq_coords]; norm_num [half]), mul_one]
    exact ext_two (by simp [rot, half]) (by simp [rot, half])
  · exact ClosedBallTwist.planeTwist_of_ge _ (by rw [norm_sq_coords]; norm_num [east])
where
  ext_two {v w : EuclideanSpace ℝ (Fin 2)} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w :=
    PiLp.ext fun i => by fin_cases i <;> assumption

theorem twist_image : twist 1 '' (twistMarks : Set Disc) = twistMarks :=
  (image_congr fun _ hx => twist_fix hx).trans (image_id _)

/-- The segment from `half` to `east`. -/
def between (s : I) : Disc := point ((1 + s) / 2) 0 (by nlinarith [s.2.1, s.2.2])

theorem continuous_between : Continuous between :=
  Continuous.subtype_mk (by fun_prop) _

theorem between_ne_centre (s : I) : between s ≠ centre := fun h => by
  have := congrArg (fun x : Disc => x.val 0) h
  simp [between, centre] at this
  linarith [s.2.1]

/-- No isotopy that fixes the three points throughout ends at the Dehn twist. -/
theorem twist_not_isotopic : ¬ ∃ h : I → Disc ≃ₜ Disc,
    Continuous (fun x : I × Disc => h x.1 x.2) ∧ h 0 = Homeomorph.refl Disc ∧
      (∀ t, ∀ x ∈ (twistMarks : Set Disc), h t x = x) ∧ h 1 = twist 1 := by
  rintro ⟨h, hc, h0, hfix, h1⟩
  let z : I × I → ℂ := fun p => ⟨(h p.1 (between p.2)).val 0, (h p.1 (between p.2)).val 1⟩
  have hzc : Continuous z := by
    have hh : Continuous fun p : I × I => (h p.1 (between p.2)).val :=
      ClosedBall.continuous_val.comp
        (hc.comp (continuous_fst.prodMk (continuous_between.comp continuous_snd)))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hh).prodMk
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hh))
  have hne : ∀ p, z p ≠ 0 := fun p hp => by
    have : h p.1 (between p.2) = h p.1 centre := by
      rw [hfix p.1 centre (mem_twistMarks.2 (Or.inl rfl))]
      refine ext_coords ?_ ?_
      · simpa [z, centre] using congrArg Complex.re hp
      · simpa [z, centre] using congrArg Complex.im hp
    exact between_ne_centre p.2 ((h p.1).injective this)
  let u : C(I × I, Circle) :=
    ⟨fun p => ⟨z p / (‖z p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hne p])⟩,
      Continuous.subtype_mk (hzc.div (Complex.continuous_ofReal.comp hzc.norm)
        fun p => by simp [hne p]) _⟩
  have hpos : ∀ (t s : I) (r θ : ℝ), 0 < r →
      z (t, s) = r * Complex.exp (θ * Complex.I) → u (t, s) = Circle.exp θ := by
    intro t s r θ hr hz
    ext
    change z (t, s) / (‖z (t, s)‖ : ℂ) = (Circle.exp θ : ℂ)
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, Circle.coe_exp]
    field_simp [hr.ne']
  have hz0 : ∀ t s, (t = 0 ∨ s = 0 ∨ s = 1) →
      z (t, s) = (((1 + (s : ℝ)) / 2 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I) := by
    intro t s hts
    have : h t (between s) = between s := by
      rcases hts with rfl | rfl | rfl
      · rw [h0]; rfl
      · refine hfix t _ (mem_twistMarks.2 (Or.inr (Or.inl ?_)))
        exact ext_coords (by simp [between, half]) (by simp [between, half])
      · refine hfix t _ (mem_twistMarks.2 (Or.inr (Or.inr ?_)))
        exact ext_coords (by norm_num [between, east]) (by simp [between, east])
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    refine Complex.ext ?_ ?_ <;> simp only [z, this] <;> simp [between]
  have hr : ∀ s : I, 0 < (1 + (s : ℝ)) / 2 := fun s => by linarith [s.2.1]
  let θ : C(I, ℝ) := ⟨fun s => 2 * Real.pi * profile (between s).val,
    continuous_const.mul (ClosedBallTwist.contDiff_profile.continuous.comp
      (ClosedBall.continuous_val.comp continuous_between))⟩
  have hlast : ∀ s, u (1, s) = Circle.exp (θ s) := by
    intro s
    refine hpos 1 s _ _ (hr s) ?_
    have e : (h 1 (between s)).val = rot (θ s) (between s).val := by
      rw [h1, ClosedBallTwist.twist_val, planeTwist]
      simp [θ]
    generalize θ s = φ at e ⊢
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    refine Complex.ext ?_ ?_ <;> simp only [z, e] <;>
      simp [rot, between, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
  let γ₀ : C(I, Circle) := ContinuousMap.const I 1
  let γ₁ : C(I, Circle) := ⟨fun s => u (1, s), u.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hfirst : ∀ t s, (t = 0 ∨ s = 0 ∨ s = 1) → u (t, s) = 1 := fun t s hts => by
    rw [hpos t s _ 0 (hr s) (hz0 t s hts), Circle.exp_zero]
  have hom : γ₀.HomotopicRel γ₁ {0, 1} :=
    ⟨{ toContinuousMap := u
       map_zero_left := fun s => hfirst 0 s (Or.inl rfl)
       map_one_left := fun s => rfl
       prop' := fun t s hs => by
        change u (t, s) = 1
        exact hfirst t s (Or.inr hs) }⟩
  have hθ0 : θ 0 = 2 * Real.pi := by
    change 2 * Real.pi * profile (between 0).val = _
    rw [ClosedBallTwist.profile_of_le (by rw [norm_sq_coords]; norm_num [between]), mul_one]
  have hθ1 : θ 1 = 0 := by
    change 2 * Real.pi * profile (between 1).val = _
    rw [ClosedBallTwist.profile_of_ge (by rw [norm_sq_coords]; norm_num [between]), mul_zero]
  have e0 : γ₀ 0 = Circle.exp (2 * Real.pi) := (Circle.exp_two_pi).symm
  have e1 : γ₁ 0 = Circle.exp (2 * Real.pi) :=
    (hfirst 1 0 (Or.inr (Or.inl rfl))).trans e0
  have key := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hom _ e0 e1
  have L0 : ContinuousMap.const I (2 * Real.pi) =
      Circle.isCoveringMap_exp.liftPath γ₀ (2 * Real.pi) e0 :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' e0).2
      ⟨funext fun _ => Circle.exp_two_pi, rfl⟩
  have L1 : θ = Circle.isCoveringMap_exp.liftPath γ₁ (2 * Real.pi) e1 :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' e1).2
      ⟨funext fun s => (hlast s).symm, hθ0⟩
  rw [← L0, ← L1, hθ1] at key
  simp [Real.pi_ne_zero] at key

end MarkedSurface.DiscTurns

end
