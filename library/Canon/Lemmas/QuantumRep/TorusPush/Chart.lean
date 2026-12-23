/-
A hole opened at a point of the torus, in the coordinates of the two angles.
-/
import Canon.Lemmas.QuantumRep.TorusPush.Radial
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Surface.PointPush.Torus
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.PlanarDomain.Polar
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Complex.Module

/-!
# A hole at a point of the torus

The point `topPoint = (i, 1)` of the torus has the coordinates `angles`, the two angles measured
from it, and `cover` is the exponential map back to the torus.  The map `openPoint` is
`openHole` read in these coordinates: it sends the torus without `topPoint` injectively into the
torus without the points both of whose angles are small, and fixes the points away from
`topPoint`.  It is smooth and preserves orientation.  The map `fillPoint η` agrees with it away
from the point and is continuous and injective on the whole torus.
-/

open Set Filter Function
open scoped Topology Manifold ContDiff

noncomputable section

namespace QuantumRep.TorusPush

/-- The point `(i, 1)` of the torus. -/
def topPoint : Circle × Circle :=
  (Circle.exp (Real.pi / 2), 1)

/-- The exponential map from the plane to the torus, taking `0` to `topPoint`. -/
def cover (z : ℂ) : Circle × Circle :=
  topPoint * (Circle.exp z.re, Circle.exp z.im)

/-- The two angles of a point, measured from `topPoint`, in `(-π, π]`. -/
def angles (p : Circle × Circle) : ℂ :=
  ⟨Complex.arg ((topPoint⁻¹ * p).1 : ℂ), Complex.arg ((topPoint⁻¹ * p).2 : ℂ)⟩

/-- The points at which `openHole`, read in the angles, is not the identity lie in this set. -/
def moved : Set (Circle × Circle) :=
  cover '' Metric.closedBall 0 (4 / 5)

/-- The map `openHole` read in the angles at `topPoint`. -/
def openPoint (p : Circle × Circle) : Circle × Circle :=
  cover (openHole (angles p))

/-- The map `openHoleFill η` read in the angles at `topPoint`. -/
def fillPoint (η : ℝ) (p : Circle × Circle) : Circle × Circle :=
  cover (openHoleFill η (angles p))

/-- The map `cover` undoes `angles`. -/
theorem cover_angles (p : Circle × Circle) : cover (angles p) = p := by
  simp only [cover, angles]
  rw [Circle.exp_arg, Circle.exp_arg, Prod.mk.eta, mul_inv_cancel_left]

/-- The map `angles` is injective. -/
theorem injective_angles : Injective angles :=
  LeftInverse.injective cover_angles

/-- The map `angles` undoes `cover` on the square of side `2π`. -/
theorem angles_cover {z : ℂ} (h1 : z.re ∈ Ioc (-Real.pi) Real.pi)
    (h2 : z.im ∈ Ioc (-Real.pi) Real.pi) : angles (cover z) = z := by
  simp only [cover, angles, inv_mul_cancel_left]
  rw [Circle.arg_exp h1.1 h1.2, Circle.arg_exp h2.1 h2.2]

/-- Small vectors lie in the square of side `2π`. -/
theorem angles_cover_of_norm_lt {z : ℂ} (h : ‖z‖ < 3) : angles (cover z) = z := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt h)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt h)
  exact angles_cover ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

/-- The angles vanish at `topPoint` alone. -/
theorem angles_eq_zero_iff {p : Circle × Circle} : angles p = 0 ↔ p = topPoint := by
  have h0 : cover 0 = topPoint := by simp [cover]
  constructor
  · intro h
    rw [← cover_angles p, h, h0]
  · rintro rfl
    rw [← h0, angles_cover_of_norm_lt (by simp)]

/-- The exponential map `cover` is smooth. -/
theorem contMDiff_cover : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) ∞ cover := by
  have h : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) ∞
      fun z : ℂ => (Circle.exp z.re, Circle.exp z.im) :=
    (contMDiff_circleExp.comp Complex.reCLM.contDiff.contMDiff).prodMk
      (contMDiff_circleExp.comp Complex.imCLM.contDiff.contMDiff)
  exact (contMDiff_mul_left (a := topPoint)).comp h

/-- The exponential map `cover` is continuous. -/
theorem continuous_cover : Continuous cover :=
  contMDiff_cover.continuous

/-- The set `moved` is closed. -/
theorem isClosed_moved : IsClosed moved :=
  ((isCompact_closedBall _ _).image continuous_cover).isClosed

/-- Off the set `moved` both angles together are long. -/
theorem lt_norm_angles_of_notMem_moved {p : Circle × Circle} (h : p ∉ moved) :
    4 / 5 < ‖angles p‖ := by
  by_contra h'
  exact h ⟨angles p, mem_closedBall_zero_iff.2 (not_lt.1 h'), cover_angles p⟩

/-- Off the set `moved` the map `openPoint` is the identity. -/
theorem openPoint_of_notMem_moved {p : Circle × Circle} (h : p ∉ moved) : openPoint p = p := by
  rw [openPoint, openHole_of_ge (lt_norm_angles_of_notMem_moved h).le, cover_angles]

/-- Off the set `moved` the map `fillPoint η` is the identity for small `η`. -/
theorem fillPoint_of_notMem_moved {η : ℝ} (hη : η ≤ 4 / 5) {p : Circle × Circle}
    (h : p ∉ moved) : fillPoint η p = p := by
  have h' := (lt_norm_angles_of_notMem_moved h).le
  rw [fillPoint, openHoleFill_of_le (hη.trans h'), openHole_of_ge h', cover_angles]

/-- Where the angles have a norm of at least `η`, `fillPoint η` is `openPoint`. -/
theorem fillPoint_of_le {η : ℝ} {p : Circle × Circle} (h : η ≤ ‖angles p‖) :
    fillPoint η p = openPoint p := by
  rw [fillPoint, openPoint, openHoleFill_of_le h]

/-- The angles are smooth at the images of small vectors. -/
theorem contMDiffAt_angles {p : Circle × Circle} (h : ‖angles p‖ < 3 / 2) :
    ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ angles p := by
  have key : ∀ w : Circle, |Complex.arg (w : ℂ)| < 3 / 2 →
      ContDiffAt ℝ ∞ Complex.arg (w : ℂ) := by
    intro w hw
    have hs : (w : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun h => ?_, Circle.coe_ne_zero w⟩
      rw [h, abs_of_pos Real.pi_pos] at hw
      linarith [Real.pi_gt_three]
    have he : Complex.arg = fun z : ℂ => (Complex.log z).im :=
      funext fun z => (Complex.log_im z).symm
    rw [he]
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
  have hm : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      fun q : Circle × Circle => topPoint⁻¹ * q := contMDiff_mul_left
  have h1 : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : Circle × Circle => Complex.arg ((topPoint⁻¹ * q).1 : ℂ)) p :=
    (key _ ((Complex.abs_re_le_norm (angles p)).trans_lt h)).contMDiffAt.comp p
      ((PlanarDomain.contMDiff_coe_circle.comp (contMDiff_fst.comp hm)) p)
  have h2 : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : Circle × Circle => Complex.arg ((topPoint⁻¹ * q).2 : ℂ)) p :=
    (key _ ((Complex.abs_im_le_norm (angles p)).trans_lt h)).contMDiffAt.comp p
      ((PlanarDomain.contMDiff_coe_circle.comp (contMDiff_snd.comp hm)) p)
  have he : angles = fun q : Circle × Circle => Complex.equivRealProdCLM.symm
      (Complex.arg ((topPoint⁻¹ * q).1 : ℂ), Complex.arg ((topPoint⁻¹ * q).2 : ℂ)) := rfl
  rw [he]
  exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp p
    (h1.prodMk_space h2)

/-- The map `openPoint` is smooth away from `topPoint`. -/
theorem contMDiffAt_openPoint {p : Circle × Circle} (hp : p ≠ topPoint) :
    ContMDiffAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ openPoint p := by
  by_cases h : p ∈ moved
  · obtain ⟨z, hz, rfl⟩ := h
    rw [mem_closedBall_zero_iff] at hz
    have ha : angles (cover z) = z := angles_cover_of_norm_lt (by linarith)
    have hz0 : angles (cover z) ≠ 0 := mt angles_eq_zero_iff.1 hp
    exact (contMDiff_cover _).comp _ ((contDiffAt_openHole hz0).contMDiffAt.comp _
      (contMDiffAt_angles (by rw [ha]; linarith)))
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [isClosed_moved.isOpen_compl.mem_nhds h] with q hq
    exact openPoint_of_notMem_moved hq

/-- The map `fillPoint η` is continuous. -/
theorem continuous_fillPoint {η : ℝ} (hη : 0 < η) (hη' : η ≤ 4 / 5) :
    Continuous (fillPoint η) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases h : p ∈ moved
  · obtain ⟨z, hz, rfl⟩ := h
    rw [mem_closedBall_zero_iff] at hz
    have ha : angles (cover z) = z := angles_cover_of_norm_lt (by linarith)
    exact continuous_cover.continuousAt.comp ((continuous_openHoleFill hη).continuousAt.comp
      (contMDiffAt_angles (by rw [ha]; linarith)).continuousAt)
  · refine continuousAt_id.congr ?_
    filter_upwards [isClosed_moved.isOpen_compl.mem_nhds h] with q hq
    exact (fillPoint_of_notMem_moved hη' hq).symm

/-- The filled radial map keeps the square of side `2π`. -/
theorem angles_cover_openHoleFill {η : ℝ} (hη : 0 < η) (hη' : η ≤ 4 / 5) (p : Circle × Circle) :
    angles (cover (openHoleFill η (angles p))) = openHoleFill η (angles p) := by
  rcases le_or_gt (4 / 5) ‖angles p‖ with h | h
  · rw [openHoleFill_of_le (hη'.trans h), openHole_of_ge h, cover_angles]
  · refine angles_cover_of_norm_lt ?_
    have hm : 0 < max η ‖angles p‖ := lt_max_of_lt_left hη
    have h1 : holeRadius (max η ‖angles p‖) ≤ holeRadius (4 / 5) :=
      strictMono_holeRadius.monotone (max_le hη' h.le)
    rw [holeRadius_of_ge le_rfl] at h1
    rw [norm_openHoleFill hη]
    calc holeRadius (max η ‖angles p‖) / max η ‖angles p‖ * ‖angles p‖
        ≤ holeRadius (max η ‖angles p‖) / max η ‖angles p‖ * max η ‖angles p‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg
            (by linarith [one_fifth_lt_holeRadius hm]) hm.le)
      _ < 3 := by rw [div_mul_cancel₀ _ hm.ne']; linarith

/-- The map `fillPoint η` is injective. -/
theorem injective_fillPoint {η : ℝ} (hη : 0 < η) (hη' : η ≤ 4 / 5) :
    Injective (fillPoint η) := by
  intro p q h
  refine injective_angles (injective_openHoleFill hη ?_)
  rw [← angles_cover_openHoleFill hη hη' p, ← angles_cover_openHoleFill hη hη' q]
  exact congrArg angles h

/-- The map `openPoint` is injective away from `topPoint`. -/
theorem injOn_openPoint : InjOn openPoint {topPoint}ᶜ := by
  intro p hp q hq h
  have h1 : 0 < ‖angles p‖ := norm_pos_iff.2 (mt angles_eq_zero_iff.1 hp)
  have h2 : 0 < ‖angles q‖ := norm_pos_iff.2 (mt angles_eq_zero_iff.1 hq)
  set η : ℝ := min (min ‖angles p‖ ‖angles q‖) (4 / 5) with hη
  refine injective_fillPoint (η := η) (lt_min (lt_min h1 h2) (by norm_num)) (min_le_right _ _) ?_
  rw [fillPoint_of_le ((min_le_left _ _).trans (min_le_left _ _)),
    fillPoint_of_le ((min_le_left _ _).trans (min_le_right _ _)), h]

/-- An orientation of the plane for which `cover` preserves orientation. -/
theorem exists_preserves_cover : ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
    o.Preserves Surface.torusOrientation cover := by
  obtain ⟨o⟩ : Nonempty (Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :=
    ⟨Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) ((Complex.basisOneI).reindex
      (finCongr Complex.finrank_real_complex.symm)).orientation⟩
  have hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) cover z) := by
    intro z
    -- a left inverse of `cover` near `z`: the angles, measured from the image of `z`
    set g : Circle × Circle → ℂ :=
      fun p => z + angles (topPoint * (cover z)⁻¹ * p) with hg
    have hgz : angles (topPoint * (cover z)⁻¹ * cover z) = 0 := by
      rw [inv_mul_cancel_right, angles_eq_zero_iff]
    have hgd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) g (cover z) :=
      mdifferentiableAt_const.add (((contMDiffAt_angles (by rw [hgz]; simp)).comp (cover z)
        (contMDiff_mul_left (a := topPoint * (cover z)⁻¹)).contMDiffAt).mdifferentiableAt
          (by simp))
    have hev : g ∘ cover =ᶠ[𝓝 z] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self three_pos)] with w hw
      have hw' : topPoint * (cover z)⁻¹ * cover w = cover (w - z) := by
        simp only [cover, mul_inv_rev, Complex.sub_re, Complex.sub_im, Circle.exp_sub]
        ext <;> simp [div_eq_mul_inv] <;> ring
      show z + angles (topPoint * (cover z)⁻¹ * cover w) = w
      rw [hw', angles_cover_of_norm_lt (by rwa [← dist_eq_norm]), add_sub_cancel]
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) cover z :=
      contMDiff_cover.mdifferentiableAt (by simp)
    have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) cover z) := by
      intro a b hab
      have h1 := (mfderiv_comp z hgd hd).symm.trans (hev.mfderiv_eq.trans mfderiv_id)
      have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L a) h1
      have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => L b) h1
      exact h2.symm.trans ((congrArg _ hab).trans h3)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := ℂ)
      (V₂ := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (by simp [Complex.finrank_real_complex]) (f := (_ : ℂ →L[ℝ] _).toLinearMap)).1 hinj⟩
  have hon : ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) 1 cover univ :=
    (contMDiff_cover.of_le (by simp)).contMDiffOn
  rcases Manifold.Orientation.preservesAt_or_neg o Surface.torusOrientation (hbij 0) with h | h
  · exact ⟨o, fun z => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ hon (fun z _ => hbij z) (mem_univ 0) h (mem_univ z)⟩
  · refine ⟨-o, fun z => ?_⟩
    have hz : o.PreservesAt (-Surface.torusOrientation) cover z :=
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        isOpen_univ isPreconnected_univ hon (fun z _ => hbij z) (mem_univ 0) h (mem_univ z)
    have h' := Manifold.Orientation.preservesAt_neg_neg_iff.2 hz
    rwa [Manifold.Orientation.neg_neg] at h'

/-- The map `openPoint` preserves the orientation of the torus away from `topPoint`. -/
theorem preservesAt_openPoint {p : Circle × Circle} (hp : p ≠ topPoint) :
    Surface.torusOrientation.PreservesAt Surface.torusOrientation openPoint p := by
  by_cases h : p ∈ moved
  swap
  · refine (Surface.torusOrientation.preservesAt_id p).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_moved.isOpen_compl.mem_nhds h] with q hq
    exact (openPoint_of_notMem_moved hq).symm
  obtain ⟨z, hz, rfl⟩ := h
  rw [mem_closedBall_zero_iff] at hz
  have ha : angles (cover z) = z := angles_cover_of_norm_lt (by linarith)
  have hz0 : z ≠ 0 := ha ▸ mt angles_eq_zero_iff.1 hp
  obtain ⟨o, ho⟩ := exists_preserves_cover
  have hF : ∀ w ∈ ({0}ᶜ : Set ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ openHole w := fun w hw =>
    (contDiffAt_openHole hw).contMDiffAt
  have hbij : ∀ w ∈ ({0}ᶜ : Set ℂ), Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) openHole w) := by
    intro w hw
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_openHole hw
  have h1 : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := one_ne_zero
  have hid : o.PreservesAt o openHole 1 := by
    refine (o.preservesAt_id 1).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (4 / 5 : ℝ) < ‖(1 : ℂ)‖ by norm_num)] with w hw
    exact (openHole_of_ge (le_of_lt hw)).symm
  have hFo : o.PreservesAt o openHole z :=
    Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_compl_singleton
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
        (0 : ℂ)).isPreconnected
      (fun w hw => ((hF w hw).of_le (by simp)).contMDiffWithinAt) hbij h1 hid hz0
  have hcd : MDifferentiable 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) cover :=
    contMDiff_cover.mdifferentiable (by simp)
  refine Manifold.Orientation.PreservesAt.of_comp_right (ho z) ?_
    ((contMDiffAt_openPoint hp).mdifferentiableAt (by simp)) (hcd z)
  refine ((ho _).comp hFo (hcd _) ((hF z hz0).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 (show ‖z‖ < 3 by linarith))] with w hw
  show cover (openHole w) = openPoint (cover w)
  rw [openPoint, angles_cover_of_norm_lt (mem_ball_zero_iff.1 hw)]

end QuantumRep.TorusPush
