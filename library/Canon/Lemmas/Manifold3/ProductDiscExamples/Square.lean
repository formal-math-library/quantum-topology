/-
Squares, discs, and squares that are not parallel into a boundary.
-/
import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.UnitInterval

/-!
# Squares that wind around

A square of `M` whose boundary circle winds once around `0` under a map to the plane that does
not vanish on the boundary of `M` is not parallel into that boundary.  The closed disc and the
square are homeomorphic.

## Main results

* `Manifold3.ProductDiscWitness.not_parallel`.
* `Manifold3.ProductDiscWitness.exists_homeomorph_square`.
-/

namespace Manifold3.ProductDiscWitness

open Set

/-- The point `(2u - 1) + (2t - 1)i`: the square seen with its centre at `0`. -/
noncomputable def centred (p : unitInterval × unitInterval) : ℂ :=
  ⟨2 * (p.1 : ℝ) - 1, 2 * (p.2 : ℝ) - 1⟩

/-- The largest coordinate of a point of the plane, up to sign. -/
noncomputable def supNorm (z : ℂ) : ℝ := max |z.re| |z.im|

/-- A denominator that is positive everywhere, and the sup norm on the unit circle. -/
noncomputable def denom (z : ℂ) : ℝ := max (supNorm z) (1 - ‖z‖)

theorem denom_pos (z : ℂ) : 0 < denom z := by
  by_cases hz : z = 0
  · simp [denom, supNorm, hz]
  · refine lt_max_of_lt_left ?_
    by_contra h
    simp only [supNorm, not_lt, max_le_iff, abs_nonpos_iff] at h
    exact hz (Complex.ext h.1 h.2)

/-- The plane pushed onto the square, the unit circle radially onto its boundary. -/
noncomputable def toSquare (z : ℂ) : unitInterval × unitInterval :=
  (projIcc 0 1 zero_le_one ((1 + z.re / denom z) / 2),
    projIcc 0 1 zero_le_one ((1 + z.im / denom z) / 2))

theorem continuous_toSquare : Continuous toSquare := by
  have h : Continuous denom := by unfold denom supNorm; fun_prop
  have h0 : ∀ z, denom z ≠ 0 := fun z => (denom_pos z).ne'
  exact (continuous_projIcc.comp ((continuous_const.add
    (Complex.continuous_re.div h h0)).div_const 2)).prodMk
    (continuous_projIcc.comp ((continuous_const.add
      (Complex.continuous_im.div h h0)).div_const 2))

theorem toSquare_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ((toSquare z).1 = 0 ∨ (toSquare z).1 = 1 ∨ (toSquare z).2 = 0 ∨ (toSquare z).2 = 1) ∧
      centred (toSquare z) = ((denom z)⁻¹ : ℝ) • z := by
  have hd : denom z = supNorm z := by
    unfold denom
    exact max_eq_left (by rw [hz, sub_self]; exact le_max_of_le_left (abs_nonneg _))
  have hm := denom_pos z
  have key : ∀ r : ℝ, |r| ≤ supNorm z →
      ((projIcc 0 1 zero_le_one ((1 + r / denom z) / 2) : unitInterval) : ℝ) =
        (1 + r / denom z) / 2 := fun r hr => by
    have h1 : |r / denom z| ≤ 1 := by
      rw [abs_div, abs_of_pos hm, div_le_one hm, hd]
      exact hr
    have := abs_le.1 h1
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have hre := key z.re (le_max_left _ _)
  have him := key z.im (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · rcases le_total |z.im| |z.re| with h | h
    · have e : denom z = |z.re| := hd.trans (max_eq_left h)
      rcases le_total 0 z.re with hs | hs
      · refine Or.inr (Or.inl (Subtype.ext (hre.trans ?_)))
        rw [show z.re = denom z by rw [e, abs_of_nonneg hs], div_self hm.ne']
        norm_num
      · refine Or.inl (Subtype.ext (hre.trans ?_))
        rw [show z.re = -denom z by rw [e, abs_of_nonpos hs, neg_neg], neg_div, div_self hm.ne']
        norm_num
    · have e : denom z = |z.im| := hd.trans (max_eq_right h)
      rcases le_total 0 z.im with hs | hs
      · refine Or.inr (Or.inr (Or.inr (Subtype.ext (him.trans ?_))))
        rw [show z.im = denom z by rw [e, abs_of_nonneg hs], div_self hm.ne']
        norm_num
      · refine Or.inr (Or.inr (Or.inl (Subtype.ext (him.trans ?_))))
        rw [show z.im = -denom z by rw [e, abs_of_nonpos hs, neg_neg], neg_div, div_self hm.ne']
        norm_num
  · refine Complex.ext ?_ ?_
    · simp only [centred, toSquare, hre, Complex.smul_re, smul_eq_mul]
      ring
    · simp only [centred, toSquare, him, Complex.smul_im, smul_eq_mul]
      ring

/-- A square whose boundary winds once around `0` is not parallel into the boundary `B`: no copy
of the square times an interval starts at it and has its side and top faces in `B`, on which the
map to the plane does not vanish. -/
theorem not_parallel {M : Type*} [TopologicalSpace M] {B : Set M} (π : C(M, ℂ))
    (hπ : ∀ x ∈ B, π x ≠ 0) (g : (unitInterval × unitInterval) × unitInterval → M)
    (hg : Continuous g) (h0 : ∀ p, π (g (p, 0)) = centred p)
    (hh : ∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ B)
    (hv : ∀ p s, (p.1 = 0 ∨ p.1 = 1) → g (p, s) ∈ B) (ht : ∀ p, g (p, 1) ∈ B) : False := by
  let G : Metric.closedBall (0 : ℂ) 1 → M := fun z =>
    g (toSquare (((max ‖(z : ℂ)‖ (1 / 2))⁻¹ : ℝ) • (z : ℂ)),
      projIcc 0 1 zero_le_one (2 * (1 - ‖(z : ℂ)‖)))
  have hGc : Continuous G := hg.comp
    ((continuous_toSquare.comp ((Continuous.inv₀ (by fun_prop)
      (fun z => (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne')).smul
        continuous_subtype_val)).prodMk (continuous_projIcc.comp (by fun_prop)))
  have hGB : ∀ z, G z ∈ B := fun z => by
    rcases le_total (1 / 2) ‖(z : ℂ)‖ with h | h
    · have hn : ‖(((max ‖(z : ℂ)‖ (1 / 2))⁻¹ : ℝ) • (z : ℂ))‖ = 1 := by
        rw [max_eq_left h, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (by linarith)]
      rcases (toSquare_of_norm_eq_one hn).1 with e | e | e | e
      exacts [hv _ _ (Or.inl e), hv _ _ (Or.inr e), hh _ _ (Or.inl e), hh _ _ (Or.inr e)]
    · have e : projIcc 0 1 zero_le_one (2 * (1 - ‖(z : ℂ)‖)) = (1 : unitInterval) :=
        projIcc_of_right_le _ (by linarith)
      show g (_, projIcc 0 1 zero_le_one (2 * (1 - ‖(z : ℂ)‖))) ∈ B
      rw [e]
      exact ht _
  let K : C(Metric.closedBall (0 : ℂ) 1, Circle) :=
    Circle.ofNonzero.comp ⟨fun z => ⟨π (G z), hπ _ (hGB z)⟩,
      (π.continuous.comp hGc).subtype_mk _⟩
  refine Circle.not_nullhomotopic_id ?_
  convert Circle.nullhomotopic_of_extends_closedBall K using 1
  ext w
  have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
  have e1 : G (Circle.toClosedBall w) = g (toSquare w, 0) := by
    show g (toSquare (((max ‖(w : ℂ)‖ (1 / 2))⁻¹ : ℝ) • (w : ℂ)),
      projIcc 0 1 zero_le_one (2 * (1 - ‖(w : ℂ)‖))) = _
    rw [hw, sub_self, mul_zero, max_eq_left (by norm_num), inv_one, one_smul,
      projIcc_of_le_left _ le_rfl]
    rfl
  show (w : ℂ) = (π (G (Circle.toClosedBall w)) / ‖π (G (Circle.toClosedBall w))‖ : ℂ)
  rw [e1, h0, (toSquare_of_norm_eq_one hw).2, norm_smul, hw, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (denom_pos _)), mul_one, Complex.real_smul]
  field_simp [(denom_pos (w : ℂ)).ne']

/-- The closed disc is homeomorphic to the square. -/
theorem exists_homeomorph_square :
    Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₜ unitInterval × unitInterval) := by
  let s : Set ℂ := Icc 0 1 ×ℂ Icc 0 1
  have hs : Convex ℝ s :=
    (((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm))
  have hi : (interior s).Nonempty := by
    refine ⟨⟨1 / 2, 1 / 2⟩, ?_⟩
    rw [show interior s = interior (Icc 0 1) ×ℂ interior (Icc 0 1) from
      Complex.interior_reProdIm _ _, interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  have hcl : IsClosed s := isClosed_Icc.reProdIm isClosed_Icc
  have hb : Bornology.IsBounded s :=
    (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  obtain ⟨h, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs hi hb
  rw [hcl.closure_eq] at h2
  let e : s ≃ₜ unitInterval × unitInterval :=
    { toFun := fun z => (⟨z.1.re, z.2.1⟩, ⟨z.1.im, z.2.2⟩)
      invFun := fun p => ⟨⟨p.1, p.2⟩, p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) _ }
  exact ⟨((h.image s).trans (Homeomorph.setCongr h2)).symm.trans e⟩

end Manifold3.ProductDiscWitness
