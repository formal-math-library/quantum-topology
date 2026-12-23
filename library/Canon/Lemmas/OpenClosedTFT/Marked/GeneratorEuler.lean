/-
The Euler characteristics of the generators.
-/
import Canon.Bordism.OpenClosed.Generators
import Canon.Lemmas.Bordism.EulerGenus
import Canon.Lemmas.Bordism.SurfaceWeightHandle
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.PlanarDomain.Diffeo.Shift
import Mathlib.Analysis.Convex.Contractible

/-!
# The generators are connected, of Euler characteristic one, zero or minus one

The disc, the half disc and the hexagon are convex, the zipper is homotopy equivalent to the
circle, and the pair of pants is carried onto the pair of pants of the closed theory by moving its two
holes.

## Main results

* `OpenClosedBordism.connected_euler_disc`, `OpenClosedBordism.connected_euler_halfDisc`,
  `OpenClosedBordism.connected_euler_merge`: connected with `χ = 1`.
* `OpenClosedBordism.connected_euler_zipper`: connected with `χ = 0`.
* `OpenClosedBordism.connected_euler_pants`: connected with `χ = -1`.
-/

open Set Manifold AlgebraicTopology
open scoped ContDiff

noncomputable section

namespace OpenClosedBordism

variable {X Y : CompactOrientedCurve} {W : OpenClosedBordism X Y} {ι : W.carrier → ℂ}

/-- A planar embedding is a topological embedding. -/
theorem IsPlanarEmbedding.isEmbedding (h : W.IsPlanarEmbedding ι) : Topology.IsEmbedding ι :=
  (h.isSmoothDomain.contMDiff.continuous.isClosedEmbedding
    h.isSmoothDomain.injective).isEmbedding

/-- A cobordism with a convex planar model is connected with Euler characteristic one. -/
theorem IsPlanarEmbedding.connected_euler_of_convex (h : W.IsPlanarEmbedding ι) {K : Set ℂ}
    (hr : range ι = K) (hc : Convex ℝ K) (hne : K.Nonempty) :
    ConnectedSpace W.carrier ∧ eulerCharacteristic W.carrier = 1 := by
  have := hc.contractibleSpace hne
  have : ContractibleSpace W.carrier :=
    (h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).contractibleSpace
  exact ⟨inferInstance, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _⟩

/-- The disc is connected with Euler characteristic one. -/
theorem connected_euler_disc :
    ConnectedSpace disc.carrier ∧ eulerCharacteristic disc.carrier = 1 := by
  obtain ⟨ι, h, hr, -⟩ : ∃ ι, IsStandardDisc disc ι :=
    Classical.choose_spec exists_isStandardDisc
  exact h.connected_euler_of_convex hr (convex_closedBall _ _)
    (Metric.nonempty_closedBall.2 zero_le_one)

/-- The half disc is connected with Euler characteristic one. -/
theorem connected_euler_halfDisc :
    ConnectedSpace halfDisc.carrier ∧ eulerCharacteristic halfDisc.carrier = 1 := by
  obtain ⟨ι, h, hr, -⟩ : ∃ ι, IsStandardHalfDisc halfDisc ι :=
    Classical.choose_spec exists_isStandardHalfDisc
  refine h.connected_euler_of_convex hr ?_ ⟨0, by norm_num⟩
  have e : {z : ℂ | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im} =
      Metric.closedBall 0 1 ∩ {z | -1 / 2 ≤ Complex.imLm z} := by
    ext z
    simp
  rw [e]
  exact (convex_closedBall _ _).inter (convex_halfSpace_ge Complex.imLm.isLinear _)

/-- The merging strip is connected with Euler characteristic one. -/
theorem connected_euler_merge :
    ConnectedSpace merge.carrier ∧ eulerCharacteristic merge.carrier = 1 := by
  obtain ⟨ι, h, hr, -⟩ : ∃ ι, IsStandardMerge merge ι :=
    Classical.choose_spec exists_isStandardMerge
  refine h.connected_euler_of_convex hr ?_ ⟨1, by norm_num⟩
  have hre := Complex.reLm
  have e : {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 ∧ 1 ≤ z.re + z.im ∧ z.re + z.im ≤ 4 ∧
      z.im - z.re ≤ 1 ∧ z.re - z.im ≤ 2} =
      {z | 0 ≤ Complex.imLm z} ∩ {z | Complex.imLm z ≤ 2} ∩
        ({z | 1 ≤ (Complex.reLm + Complex.imLm) z} ∩ {z | (Complex.reLm + Complex.imLm) z ≤ 4}) ∩
        ({z | (Complex.imLm - Complex.reLm) z ≤ 1} ∩
          {z | (Complex.reLm - Complex.imLm) z ≤ 2}) := by
    ext z
    simp [and_assoc]
  rw [e]
  exact ((convex_halfSpace_ge Complex.imLm.isLinear _).inter
    (convex_halfSpace_le Complex.imLm.isLinear _)).inter
      ((convex_halfSpace_ge (Complex.reLm + Complex.imLm).isLinear _).inter
        (convex_halfSpace_le (Complex.reLm + Complex.imLm).isLinear _)) |>.inter
      ((convex_halfSpace_le (Complex.imLm - Complex.reLm).isLinear _).inter
        (convex_halfSpace_le (Complex.reLm - Complex.imLm).isLinear _))

/-- The planar model of the zipper. -/
def zipperRegion : Set ℂ := {z | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im ∧ 1 / 6 ≤ ‖z‖}

/-- The radial contraction keeps the region of the zipper. -/
theorem radial_mem_zipperRegion {z : ℂ} (hz : z ∈ zipperRegion) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) / (6 * ‖z‖) + t : ℝ) • z ∈ zipperRegion := by
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨ht, ht'⟩ := ht
  have hpos : 0 < ‖z‖ := by linarith
  set u := (1 : ℝ) / (6 * ‖z‖) with hu
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by positivity)]; linarith
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hs : (1 - t) / (6 * ‖z‖) + t = (1 - t) * u + t := by rw [hu]; ring
  have hun : u * ‖z‖ = 1 / 6 := by rw [hu]; field_simp
  have hs0 : 0 ≤ (1 - t) * u + t := by nlinarith
  have hs1 : (1 - t) * u + t ≤ 1 := by nlinarith
  rw [hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left hpos.le hs1).trans h1
  · rw [Complex.smul_im, smul_eq_mul]
    rcases le_or_gt 0 z.im with h | h
    · nlinarith
    · nlinarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith

/-- The region of the zipper is homotopy equivalent to the circle. -/
theorem nonempty_homotopyEquiv_zipperRegion :
    Nonempty (ContinuousMap.HomotopyEquiv zipperRegion Circle) := by
  have hne : ∀ z : zipperRegion, ‖(z : ℂ)‖ ≠ 0 := fun z => by
    have := z.2.2.2
    positivity
  let r : C(zipperRegion, Circle) :=
    ⟨fun z => ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
        simp [Submonoid.unitSphere, hne z]⟩, by
      refine Continuous.subtype_mk (continuous_subtype_val.div ?_ fun z => ?_) _
      · exact Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)
      · exact_mod_cast hne z⟩
  let i : C(Circle, zipperRegion) :=
    ⟨fun w => ⟨((1 / 6 : ℝ) : ℂ) * (w : ℂ), by
        refine ⟨?_, ?_, ?_⟩
        · simp [Circle.norm_coe]
          norm_num
        · rw [Complex.im_ofReal_mul]
          have := (Complex.abs_im_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w)
          rw [abs_le] at this
          linarith
        · simp [Circle.norm_coe]⟩, by
      exact (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let K : C(unitInterval × zipperRegion, zipperRegion) :=
    ⟨fun q => ⟨((1 - (q.1 : ℝ)) / (6 * ‖(q.2 : ℂ)‖) + (q.1 : ℝ)) • (q.2 : ℂ),
      radial_mem_zipperRegion q.2.2 q.1.2⟩, by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.smul (Continuous.add (Continuous.div ?_ ?_
        fun (q : unitInterval × zipperRegion) => mul_ne_zero (by norm_num) (hne q.2)) ?_) ?_ <;>
          fun_prop⟩
  have hri : r.comp i = ContinuousMap.id Circle := by
    refine ContinuousMap.ext fun w => Subtype.ext ?_
    show ((1 / 6 : ℝ) : ℂ) * (w : ℂ) / (‖((1 / 6 : ℝ) : ℂ) * (w : ℂ)‖ : ℂ) = w
    simp [Circle.norm_coe]
    ring
  refine ⟨⟨r, i, ⟨⟨K, fun z => ?_, fun z => ?_⟩⟩, by rw [hri]⟩⟩
  · apply Subtype.ext
    show ((1 - 0) / (6 * ‖(z : ℂ)‖) + 0) • (z : ℂ) =
      ((1 / 6 : ℝ) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ))
    rw [Complex.real_smul]
    push_cast
    ring
  · apply Subtype.ext
    show ((1 - 1) / (6 * ‖(z : ℂ)‖) + 1) • (z : ℂ) = z
    simp

/-- The zipper is connected with Euler characteristic zero. -/
theorem connected_euler_zipper :
    ConnectedSpace zipper.carrier ∧ eulerCharacteristic zipper.carrier = 0 := by
  obtain ⟨ι, h, hr, -⟩ : ∃ ι, IsStandardZipper zipper ι :=
    Classical.choose_spec exists_isStandardZipper
  let e : zipper.carrier ≃ₜ zipperRegion :=
    h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  obtain ⟨H⟩ := nonempty_homotopyEquiv_zipperRegion
  have hpc : ConnectedSpace zipperRegion := by
    obtain ⟨K⟩ := H.left_inv
    have hz : Nonempty zipperRegion := ⟨H.invFun 1⟩
    have hpath : PathConnectedSpace zipperRegion := ⟨hz, fun x y =>
      ⟨(K.evalAt x).symm.trans (((PathConnectedSpace.joined (H.toFun x) (H.toFun y)).some.map
        H.invFun.continuous).trans (K.evalAt y))⟩⟩
    infer_instance
  refine ⟨e.symm.surjective.connectedSpace e.symm.continuous, ?_⟩
  rw [eulerCharacteristic_eq_of_homeomorph e,
    eulerCharacteristic_eq_of_homotopyEquiv (H : ContinuousMap.HomotopyEquiv zipperRegion Circle)]
  exact BordismB.eulerCharacteristic_circle

/-- A homeomorphism of the plane which carries the hole about `a = ±1 / 4` of the closed theory
onto the hole about `2 * a` and is the identity on the other half plane and near the unit
circle. -/
theorem exists_moveHole (a : ℝ) (ha : |a| = 1 / 4) :
    ∃ F : ℂ ≃ₜ ℂ, F '' Metric.ball (a : ℂ) (1 / 12) = Metric.ball ((2 * a : ℝ) : ℂ) (1 / 4) ∧
      (∀ z : ℂ, a * z.re ≤ 0 → F z = z) ∧ ∀ z : ℂ, 7 / 8 ≤ ‖z‖ → F z = z := by
  obtain ⟨T, -, hT, hT0⟩ := PlaneDiffeo.exists_isOrientedDiffeo_translate (a : ℂ) (a : ℂ)
    (r := 1 / 12) (R := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨D, -, hD, hD0⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation ((2 * a : ℝ) : ℂ)
    (c := 3) (ρ := 1 / 12) (R := 3 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hre : ∀ (z : ℂ) (b : ℝ), 0 ≤ b → a * z.re ≤ 0 → b / 4 ≤ dist z ((b * a : ℝ) : ℂ) := by
    intro z b hb hz
    refine le_trans ?_ ((Complex.abs_re_le_norm _).trans_eq (dist_eq_norm z _).symm)
    rw [Complex.sub_re, Complex.ofReal_re]
    rcases eq_or_eq_neg_of_abs_eq ha with h | h <;> subst h <;> rw [le_abs]
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hfar : ∀ (z : ℂ) (b : ℝ), 0 ≤ b → b ≤ 2 → 7 / 8 ≤ ‖z‖ →
      3 / 8 ≤ dist z ((b * a : ℝ) : ℂ) := by
    intro z b hb hb' hz
    have hn : ‖((b * a : ℝ) : ℂ)‖ = b * (1 / 4) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb, ha]
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le z ((b * a : ℝ) : ℂ)]
  have hseg : ∀ t : ℝ, (a : ℂ) + t • (a : ℂ) = (((1 + t) * a : ℝ) : ℂ) := fun t => by
    push_cast [Complex.real_smul]
    ring
  refine ⟨T.trans D, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · show (fun z => D (T z)) '' Metric.ball (a : ℂ) (1 / 12) = _
    rw [← Function.comp_def, image_comp,
      PlaneDiffeo.image_ball_of_translate (fun z hz => hT z (by rwa [dist_eq_norm])) le_rfl]
    ext w
    rw [show (a : ℂ) + (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball] at hz
      rw [hD z hz.le, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
      linarith
    · intro hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hd : dist (((2 * a : ℝ) : ℂ) + (3 : ℝ)⁻¹ • (w - ((2 * a : ℝ) : ℂ)))
          ((2 * a : ℝ) : ℂ) < 1 / 12 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      refine ⟨_, hd, ?_⟩
      rw [hD _ hd.le, add_sub_cancel_left, smul_inv_smul₀ (by norm_num), add_sub_cancel]
  · show D (T z) = z
    rw [hT0 z fun t ht => ?_, hD0 z (le_trans (by norm_num) (hre z 2 (by norm_num) hz))]
    rw [hseg]
    exact le_trans (by linarith [ht.1]) (hre z (1 + t) (by linarith [ht.1]) hz)
  · show D (T z) = z
    rw [hT0 z fun t ht => ?_, hD0 z (hfar z 2 (by norm_num) le_rfl hz)]
    rw [hseg]
    exact le_trans (by norm_num) (hfar z (1 + t) (by linarith [ht.1]) (by linarith [ht.2]) hz)

/-- The pair of pants of the closed theory and that with holes of radius `1 / 4` about `±1 / 2`
are homeomorphic. -/
theorem exists_homeomorph_pantsRegion : ∃ F : ℂ ≃ₜ ℂ,
    F '' {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} =
      {z | ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z + 1 / 2‖ ∧ 1 / 4 ≤ ‖z - 1 / 2‖} := by
  obtain ⟨L, hL, hL0, hL1⟩ := exists_moveHole (-1 / 4) (by norm_num)
  obtain ⟨R, hR, hR0, hR1⟩ := exists_moveHole (1 / 4) (by norm_num)
  refine ⟨L.trans R, ?_⟩
  have hout : ∀ (c : ℂ) (r : ℝ), {z : ℂ | r ≤ ‖z - c‖} = (Metric.ball c r)ᶜ := fun c r => by
    ext z
    simp [dist_eq_norm]
  have e : ∀ (c : ℂ) (r : ℝ), {z : ℂ | ‖z‖ ≤ 1 ∧ r ≤ ‖z + c‖ ∧ r ≤ ‖z - c‖} =
      Metric.closedBall 0 1 ∩ ((Metric.ball (-c) r)ᶜ ∩ (Metric.ball c r)ᶜ) := fun c r => by
    rw [← hout, ← hout]
    ext z
    simp
  have hsrc : ∀ z ∈ Metric.ball ((1 / 4 : ℝ) : ℂ) (1 / 12), L z = z := fun z hz => hL0 z (by
    have := (Complex.abs_re_le_norm (z - ((1 / 4 : ℝ) : ℂ))).trans_lt (mem_ball_iff_norm.1 hz)
    rw [abs_lt, Complex.sub_re, Complex.ofReal_re] at this
    nlinarith)
  have htgt : ∀ z ∈ Metric.ball ((2 * (-1 / 4) : ℝ) : ℂ) (1 / 4), R z = z := fun z hz => hR0 z (by
    have := (Complex.abs_re_le_norm (z - ((2 * (-1 / 4) : ℝ) : ℂ))).trans_lt
      (mem_ball_iff_norm.1 hz)
    rw [abs_lt, Complex.sub_re, Complex.ofReal_re] at this
    nlinarith)
  have h1 : (fun z => R (L z)) '' Metric.closedBall 0 1 = Metric.closedBall 0 1 :=
    PlaneDiffeo.image_closedBall_of_fix (F := L.trans R) (R := 7 / 8) (by norm_num) fun z hz => by
      show R (L z) = z
      rw [hL1 z hz, hR1 z hz]
  have h2 : (fun z => R (L z)) '' Metric.ball ((-1 / 4 : ℝ) : ℂ) (1 / 12) =
      Metric.ball ((2 * (-1 / 4) : ℝ) : ℂ) (1 / 4) := by
    rw [← Function.comp_def, image_comp, hL]
    exact (image_congr htgt).trans (image_id _)
  have h3 : (fun z => R (L z)) '' Metric.ball ((1 / 4 : ℝ) : ℂ) (1 / 12) =
      Metric.ball ((2 * (1 / 4) : ℝ) : ℂ) (1 / 4) := by
    rw [← Function.comp_def, image_comp, (image_congr hsrc).trans (image_id _), hR]
  norm_num [Complex.ofReal_neg, Complex.ofReal_div] at h2 h3
  rw [e, e, image_inter (L.trans R).injective, image_inter (L.trans R).injective,
    image_compl_eq (L.trans R).bijective, image_compl_eq (L.trans R).bijective]
  show _ '' _ ∩ _ = _
  rw [show (⇑(L.trans R)) = fun z => R (L z) from rfl, h1]
  congr 2
  · exact congrArg _ h2
  · exact congrArg _ h3

/-- The pair of pants is connected with Euler characteristic minus one. -/
theorem connected_euler_pants :
    ConnectedSpace pants.carrier ∧ eulerCharacteristic pants.carrier = -1 := by
  obtain ⟨ι, h, hr, -⟩ : ∃ ι, IsStandardPants pants ι :=
    Classical.choose_spec exists_isStandardPants
  obtain ⟨κ, hk⟩ := BordismB.pants_spec
  have hke : Topology.IsEmbedding κ :=
    (hk.1.2.1.continuous.isClosedEmbedding hk.1.1).isEmbedding
  obtain ⟨F, hF⟩ := exists_homeomorph_pantsRegion
  let e := h.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr (hr.trans hF.symm)).trans
    ((F.image _).symm.trans ((Homeomorph.setCongr hk.2.1.symm).trans hke.toHomeomorph.symm)))
  have := BordismB.connectedSpace_pants
  refine ⟨e.symm.surjective.connectedSpace e.symm.continuous, ?_⟩
  rw [eulerCharacteristic_eq_of_homeomorph e]
  have hw := BordismB.eulerWeight_mk_pants (κ := 1)
  rw [BordismB.Hom.eulerWeight_mk, BordismB.eulerWeight,
    BordismB.ClosedOrientedManifold.eulerCharacteristic_sum,
    BordismB.eulerCharacteristic_circle] at hw
  simp only [Int.cast_zero, add_zero, mul_zero, sub_zero, one_mul] at hw
  have h1 : ((eulerCharacteristic BordismB.pants.carrier : ℤ) : ℝ) = -1 :=
    BordismB.eq_of_exp_ofReal_eq (by push_cast; exact hw)
  exact_mod_cast h1

end OpenClosedBordism
