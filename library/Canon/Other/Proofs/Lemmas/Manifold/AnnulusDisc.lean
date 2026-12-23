import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A disc with one round hole, times an interval, is a solid torus
-/

noncomputable section

open Metric Set Topology

namespace Canon.SolidTorus

/-- The distance from the centre of the hole to the outer circle in the direction of `c`. -/
def rayLength (c : Circle) : ℝ := -3 * (c : ℂ).re + √(25 - 9 * (c : ℂ).im ^ 2)

theorem rayLength_spec (c : Circle) :
    2 ≤ rayLength c ∧ rayLength c ^ 2 + 6 * (c : ℂ).re * rayLength c = 16 := by
  have h1 : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
    have h := Complex.sq_norm (c : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have h4 : 0 ≤ 25 - 9 * (c : ℂ).im ^ 2 := by nlinarith [sq_nonneg (c : ℂ).re]
  have hs := Real.sq_sqrt h4
  have h0 := Real.sqrt_nonneg (25 - 9 * (c : ℂ).im ^ 2)
  unfold rayLength
  constructor
  · have : (c : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (c : ℂ).im]
    nlinarith
  · nlinarith

theorem continuous_rayLength : Continuous rayLength := by
  unfold rayLength
  fun_prop

/-- The ray coordinates on the disc with one hole. -/
def annulusPoint (x : Circle × Icc (0 : ℝ) 1) : ℂ :=
  3 + ((1 + x.2 * (rayLength x.1 - 1) : ℝ) : ℂ) * x.1

theorem annulusPoint_injective : Function.Injective annulusPoint := by
  intro ⟨c, s⟩ ⟨c', s'⟩ h
  have hp : ∀ (c : Circle) (s : Icc (0 : ℝ) 1), 0 < 1 + (s : ℝ) * (rayLength c - 1) :=
    fun c s => by nlinarith [(rayLength_spec c).1, s.2.1]
  have h' : ((1 + s * (rayLength c - 1) : ℝ) : ℂ) * c =
      ((1 + s' * (rayLength c' - 1) : ℝ) : ℂ) * c' := add_left_cancel h
  have hn := congrArg (‖·‖) h'
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hp c s), abs_of_pos (hp c' s')] at hn
  rw [hn] at h'
  have hc : c = c' := Subtype.ext (mul_left_cancel₀ (by exact_mod_cast (hp c' s').ne') h')
  subst hc
  refine Prod.ext rfl (Subtype.ext (mul_right_cancel₀ ?_ (add_left_cancel hn)))
  linarith [(rayLength_spec c).1]

theorem normSq_three_add (r : ℝ) (c : Circle) :
    ‖(3 : ℂ) + (r : ℂ) * c‖ ^ 2 = r ^ 2 + 6 * (c : ℂ).re * r + 9 := by
  have h := Complex.sq_norm (c : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  linear_combination (-r ^ 2) * h

/-- The closed disc of radius five less the open unit disc about three. -/
def annulusRegion : Set ℂ := {z | ‖z‖ ≤ 5 ∧ 1 ≤ ‖z - 3‖}

theorem range_annulusPoint : range annulusPoint = annulusRegion := by
  ext z
  show z ∈ range annulusPoint ↔ ‖z‖ ≤ 5 ∧ 1 ≤ ‖z - 3‖
  constructor
  · rintro ⟨⟨c, s⟩, rfl⟩
    obtain ⟨hR, hR2⟩ := rayLength_spec c
    have hs := s.2
    have h1 : 0 ≤ (s : ℝ) * (rayLength c - 1) := mul_nonneg hs.1 (by linarith)
    refine ⟨?_, ?_⟩
    · have h := normSq_three_add (1 + s * (rayLength c - 1)) c
      have h2 : (s : ℝ) * (rayLength c - 1) ≤ rayLength c - 1 :=
        mul_le_of_le_one_left (by linarith) hs.2
      have h3 : (1 + s * (rayLength c - 1)) ^ 2 +
          6 * (c : ℂ).re * (1 + s * (rayLength c - 1)) ≤ 16 := by
        have hc : (c : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans (Circle.norm_coe c).le
        nlinarith [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) (sq_nonneg (rayLength c - 1)),
          mul_nonneg (sub_nonneg.2 hs.2) (show (0 : ℝ) ≤ 15 - 6 * (c : ℂ).re by linarith)]
      have h4 : ‖annulusPoint (c, s)‖ ^ 2 ≤ 25 := by
        show ‖3 + _ * _‖ ^ 2 ≤ 25
        linarith
      nlinarith [norm_nonneg (annulusPoint (c, s))]
    · simp only [annulusPoint, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]
      linarith
  · rintro ⟨h5, h1⟩
    let c : Circle := Circle.exp (z - 3).arg
    have hz : z - 3 = (‖z - 3‖ : ℂ) * c := by
      rw [Circle.coe_exp]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
    obtain ⟨hR, hR2⟩ := rayLength_spec c
    have hle : ‖z - 3‖ ≤ rayLength c := by
      have h := normSq_three_add ‖z - 3‖ c
      rw [← hz, add_sub_cancel] at h
      have h6 : 0 < rayLength c + 6 * (c : ℂ).re := by nlinarith
      have h7 : ‖z‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg z]
      by_contra! hlt
      nlinarith [mul_pos (sub_pos.2 hlt)
        (show 0 < ‖z - 3‖ + rayLength c + 6 * (c : ℂ).re by linarith)]
    refine ⟨(c, ⟨(‖z - 3‖ - 1) / (rayLength c - 1), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩⟩), ?_⟩
    simp only [annulusPoint]
    rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel, ← hz, add_sub_cancel]

/-- The disc with one hole is an annulus. -/
def annulusHomeomorph : Circle × Icc (0 : ℝ) 1 ≃ₜ annulusRegion :=
  haveI : CompactSpace (Circle × Icc (0 : ℝ) 1) := inferInstance
  (Continuous.isClosedEmbedding (by
      have := continuous_rayLength
      unfold annulusPoint; fun_prop)
    annulusPoint_injective).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_annulusPoint)

theorem nonempty_homeomorph_disc_square :
    Nonempty (ClosedDisc ≃ₜ ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  let L : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  let t : Set ℂ := L ⁻¹' (Icc 0 1 ×ˢ Icc 0 1)
  have htk : IsCompact t := L.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  have htc : Convex ℝ t := ((convex_Icc 0 1).prod (convex_Icc 0 1)).linear_preimage
    Complex.equivRealProdCLM.toLinearEquiv.toLinearMap
  have htn : (interior t).Nonempty := by
    rw [← L.preimage_interior, interior_prod_eq, interior_Icc]
    exact Set.Nonempty.preimage ((nonempty_Ioo.2 one_pos).prod (nonempty_Ioo.2 one_pos))
      L.surjective
  obtain ⟨e, -, he, -⟩ := exists_homeomorph_image_eq (convex_closedBall (0 : ℂ) 1)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ one_pos)⟩
    (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)
    htc htn (NormedSpace.isVonNBounded_of_isBounded ℝ htk.isBounded)
  rw [isClosed_closedBall.closure_eq, htk.isClosed.closure_eq] at he
  exact ⟨(e.image (closedBall (0 : ℂ) 1)).trans ((Homeomorph.setCongr he).trans
    ((L.image t).trans (Homeomorph.setCongr (image_preimage_eq _ L.surjective))))⟩

/-- A disc with one round hole, times an interval, is a solid torus. -/
theorem nonempty_homeomorph_annulus_prod :
    Nonempty (SolidTorus ≃ₜ ↥(annulusRegion ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_disc_square
  exact ⟨((Homeomorph.refl Circle).prodCongr (e.trans (Homeomorph.Set.prod _ _))).trans
    ((Homeomorph.prodAssoc Circle (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)).symm.trans
      ((annulusHomeomorph.prodCongr (Homeomorph.refl _)).trans
        (Homeomorph.Set.prod _ _).symm))⟩

end Canon.SolidTorus

end
