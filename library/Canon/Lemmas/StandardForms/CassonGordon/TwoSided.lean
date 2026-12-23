/-
Two solid cylinders on opposite sides of a surface of space, and their compressed equation.
-/
import Canon.Lemmas.StandardForms.CassonGordon.RoundedCylinder

/-!
# A two-sided model

The first piece is the solid cylinder about the vertical axis together with the part beyond the
plane `x = 5/2` of the outside of the cylinder about the line through `(5, 0, 0)`; the second is
the closure of the rest.  Each piece has a cylinder with a flat disc across it.

* `StandardForms.CassonGordon.RoundedCylinder.twoSidedFst`,
  `StandardForms.CassonGordon.RoundedCylinder.twoSidedSnd`: the pieces.
* `StandardForms.CassonGordon.RoundedCylinder.twoSidedEquation`: the equation of their common
  boundary after both rims are rounded.
-/

namespace StandardForms.CassonGordon.RoundedCylinder

open Set Metric Topology Manifold3.WeakReducibilityTest
open scoped Manifold ContDiff

/-- The zero set of a function regular on it is the boundary of both of its sides. -/
theorem frontier_sides_of_regular {F : E3 → ℝ} (hF : ContDiff ℝ ∞ F)
    (hreg : ∀ q, F q = 0 → fderiv ℝ F q ≠ 0) :
    frontier {q | 0 ≤ F q} = {q | F q = 0} ∧ frontier {q | F q ≤ 0} = {q | F q = 0} := by
  have key : ∀ G : E3 → ℝ, ContDiff ℝ ∞ G → (∀ q, G q = 0 → fderiv ℝ G q ≠ 0) →
      frontier {q | 0 ≤ G q} = {q | G q = 0} := by
    intro G hG hGr
    have hc := hG.continuous
    refine Subset.antisymm ?_ fun x (hx : G x = 0) => ?_
    · exact fun x hx => (frontier_le_subset_eq continuous_const hc hx : (0 : ℝ) = G x).symm
    · rw [(isClosed_le continuous_const hc).frontier_eq]
      refine ⟨hx.ge, fun hi => hGr x hx (IsLocalMin.fderiv_eq_zero ?_)⟩
      filter_upwards [mem_interior_iff_mem_nhds.1 hi] with y hy
      exact hx.le.trans hy
  refine ⟨key F hF hreg, ?_⟩
  simpa [neg_eq_zero] using key (fun q => -F q) hF.neg fun q hq => by
    rw [fderiv_fun_neg]
    exact neg_ne_zero.2 (hreg q (neg_eq_zero.1 hq))

/-- A product of three functions whose zero sets are disjoint is regular on its zeros, if each
factor is. -/
theorem regular_mul_mul {a b c : E3 → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hc : Differentiable ℝ c) (hab : ∀ q, a q = 0 → b q ≠ 0) (hac : ∀ q, a q = 0 → c q ≠ 0)
    (hbc : ∀ q, b q = 0 → c q ≠ 0) (da : ∀ q, a q = 0 → fderiv ℝ a q ≠ 0)
    (db : ∀ q, b q = 0 → fderiv ℝ b q ≠ 0) (dc : ∀ q, c q = 0 → fderiv ℝ c q ≠ 0) :
    ∀ q, a q * b q * c q = 0 → fderiv ℝ (fun q => a q * b q * c q) q ≠ 0 := by
  intro q hq
  rw [fderiv_fun_mul ((ha q).fun_mul (hb q)) (hc q), fderiv_fun_mul (ha q) (hb q)]
  rcases mul_eq_zero.1 hq with h | h
  · rcases mul_eq_zero.1 h with h | h
    · simp [h, hab q h, hac q h, da q h]
    · simp [h, mt (hab q) (not_not.2 h), hbc q h, db q h]
  · have h1 : a q ≠ 0 := fun e => hac q e h
    have h2 : b q ≠ 0 := fun e => hbc q e h
    simp [h, h1, h2, dc q h]

/-- Space as the product of plane and line, measured from the axis through `(c, 0, 0)`, over the
disc of radius `2`. -/
noncomputable def tubeAt (c : ℝ) : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) E3 ∞ where
  toFun p := spaceTube p + c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  invFun q := (shadow c q, q 2)
  source := ball 0 2 ×ˢ univ
  target := shadow c ⁻¹' ball 0 2
  map_source' p hp := by
    simpa [spaceTube, shadow, Complex.re_add_im] using hp.1
  map_target' q hq := ⟨hq, mem_univ _⟩
  left_inv' p _ := by simp [spaceTube, shadow, Complex.re_add_im]
  right_inv' q _ := by
    ext i
    fin_cases i <;> simp [spaceTube, shadow]
  open_source := isOpen_ball.prod isOpen_univ
  open_target := isOpen_ball.preimage (continuous_shadow c)
  contMDiffOn_toFun := by
    refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
    exact (contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 spaceTube.contMDiffOn_toFun)).add
      contDiff_const
  contMDiffOn_invFun := by
    refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
    refine ContDiff.prodMk ?_ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    unfold shadow
    exact ((Complex.ofRealCLM.contDiff.comp (((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 3)).contDiff).sub contDiff_const))).add ((Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).mul contDiff_const)

/-- Membership of a region carried by a tube. -/
theorem mem_image_tubeAt_iff (c : ℝ) {A : Set (ℂ × ℝ)} (hA : A ⊆ ball 0 2 ×ˢ univ) (q : E3) :
    q ∈ tubeAt c '' A ↔ (shadow c q, q 2) ∈ A := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [show (shadow c (tubeAt c p), (tubeAt c p) 2) = p from (tubeAt c).left_inv' (hA hp)]
  · exact fun h => ⟨_, h, (tubeAt c).right_inv' (hA h).1⟩

/-- The first piece. -/
def twoSidedFst : Set E3 :=
  {q | ‖shadow 0 q‖ ≤ 1 ∨ 5 / 2 ≤ q 0 ∧ 1 ≤ ‖shadow 5 q‖}

/-- The second piece. -/
def twoSidedSnd : Set E3 :=
  {q | ‖shadow 5 q‖ ≤ 1 ∨ q 0 ≤ 5 / 2 ∧ 1 ≤ ‖shadow 0 q‖}

/-- Near each axis only its own cylinder is seen. -/
theorem coord_of_norm_shadow_le {c r : ℝ} {q : E3} (h : ‖shadow c q‖ ≤ r) :
    c - r ≤ q 0 ∧ q 0 ≤ c + r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h
  have h2 := norm_shadow_sq c q
  constructor <;> nlinarith [norm_nonneg (shadow c q), sq_nonneg (q 1)]

/-- The equation of the boundary of a cylinder, at rim depth `s`. -/
noncomputable def wallEquation (c s : ℝ) (q : E3) : ℝ :=
  1 - ‖shadow c q‖ ^ 2 - s * (2 * Real.exp 1 * expNegInvGlue (1 - q 2 ^ 2))

/-- The equation of the common boundary of the two pieces at `s = 0`, of the compressed ones at
`s = 1`. -/
noncomputable def twoSidedEquation (s : ℝ) (q : E3) : ℝ :=
  (q 0 - 5 / 2) * wallEquation 0 s q * wallEquation 5 s q

/-- The walls are smooth and regular on their zeros. -/
theorem wallEquation_regular (c : ℝ) {s : ℝ} (hs : s = 0 ∨ s = 1) :
    ContDiff ℝ ∞ (wallEquation c s) ∧
      ∀ q, wallEquation c s q = 0 → fderiv ℝ (wallEquation c s) q ≠ 0 := by
  set v : E3 := c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  rcases hs with rfl | rfl
  · have heq : wallEquation c 0 = fun q : E3 => 1 - ((q 0 - c) ^ 2 + q 1 ^ 2) := by
      funext q
      simp [wallEquation, norm_shadow_sq]
    have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E3 => q k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    rw [heq]
    refine ⟨contDiff_const.sub ((((h 0).sub contDiff_const).pow 2).add ((h 1).pow 2)),
      fun q hq hzero => ?_⟩
    have hd : ∀ k : Fin 3, HasFDerivAt (fun q : E3 => q k) (EuclideanSpace.proj (𝕜 := ℝ) k) q :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have hD := ((((hd 0).sub_const c).pow 2).fun_add ((hd 1).pow 2)).const_sub 1
    rw [hD.fderiv] at hzero
    have h0 := congrArg (fun L => L (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) hzero
    have h1 := congrArg (fun L => L (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) hzero
    simp at h0 h1
    nlinarith
  · have heq : wallEquation c 1 = fun q => rimEquation (q - v) := by
      funext q
      rw [wallEquation, norm_shadow_sq, rimEquation]
      simp [v]
      ring
    rw [heq]
    refine ⟨rimEquation_regular.1.comp (contDiff_id.sub contDiff_const), fun q hq => ?_⟩
    rw [show fderiv ℝ (fun q => rimEquation (q - v)) q = fderiv ℝ rimEquation (q - v) from
      fderiv_comp_sub v]
    exact rimEquation_regular.2 _ hq

/-- A wall is positive only over its disc, and its zeros lie there. -/
theorem norm_le_of_wallEquation {c s : ℝ} (hs : 0 ≤ s) {q : E3} (h : 0 ≤ wallEquation c s q) :
    ‖shadow c q‖ ≤ 1 := by
  have := mul_nonneg hs (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
    (expNegInvGlue.nonneg (1 - q 2 ^ 2)))
  rw [wallEquation] at h
  nlinarith [norm_nonneg (shadow c q)]

/-- The equation is smooth and regular on its zeros. -/
theorem twoSidedEquation_regular {s : ℝ} (hs : s = 0 ∨ s = 1) :
    ContDiff ℝ ∞ (twoSidedEquation s) ∧
      ∀ q, twoSidedEquation s q = 0 → fderiv ℝ (twoSidedEquation s) q ≠ 0 := by
  have hs0 : 0 ≤ s := by rcases hs with rfl | rfl <;> norm_num
  have hp : ContDiff ℝ ∞ fun q : E3 => q 0 - 5 / 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const
  have h0 := wallEquation_regular 0 hs
  have h5 := wallEquation_regular 5 hs
  refine ⟨(hp.mul h0.1).mul h5.1, ?_⟩
  refine regular_mul_mul (hp.differentiable (by simp)) (h0.1.differentiable (by simp))
    (h5.1.differentiable (by simp)) (fun q hq hw => ?_) (fun q hq hw => ?_) (fun q hq hw => ?_)
    (fun q _ hz => ?_) h0.2 h5.2
  · linarith [(coord_of_norm_shadow_le (norm_le_of_wallEquation hs0 hw.ge)).2]
  · linarith [(coord_of_norm_shadow_le (norm_le_of_wallEquation hs0 hw.ge)).1]
  · linarith [(coord_of_norm_shadow_le (norm_le_of_wallEquation hs0 hq.ge)).2,
      (coord_of_norm_shadow_le (norm_le_of_wallEquation hs0 hw.ge)).1]
  · rw [fderiv_sub_const] at hz
    have := congrArg (fun L => L (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) hz
    rw [show (fun q : E3 => q 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) from rfl,
      ContinuousLinearMap.fderiv] at this
    simp at this

/-- The side of the equation on which a point lies, read off the cylinder near it. -/
theorem twoSidedEquation_sign {s : ℝ} (hs : 0 ≤ s) (q : E3) :
    (q 0 = 5 / 2 → twoSidedEquation s q = 0) ∧
      (q 0 < 5 / 2 → (0 ≤ twoSidedEquation s q ↔ 0 ≤ wallEquation 0 s q) ∧
        (twoSidedEquation s q ≤ 0 ↔ wallEquation 0 s q ≤ 0)) ∧
      (5 / 2 < q 0 → (0 ≤ twoSidedEquation s q ↔ wallEquation 5 s q ≤ 0) ∧
        (twoSidedEquation s q ≤ 0 ↔ 0 ≤ wallEquation 5 s q)) := by
  refine ⟨fun h => by simp [twoSidedEquation, h], fun h => ?_, fun h => ?_⟩
  · have h5 : wallEquation 5 s q < 0 := not_le.1 fun hw => by
      linarith [(coord_of_norm_shadow_le (norm_le_of_wallEquation hs hw)).1]
    have hk : 0 < (q 0 - 5 / 2) * wallEquation 5 s q := mul_pos_of_neg_of_neg (by linarith) h5
    rw [twoSidedEquation, mul_right_comm, mul_nonneg_iff_of_pos_left hk]
    exact ⟨Iff.rfl, ⟨fun h' => nonpos_of_mul_nonpos_right (by linarith) hk,
      fun h' => mul_nonpos_of_nonneg_of_nonpos hk.le h'⟩⟩
  · have h0 : wallEquation 0 s q < 0 := not_le.1 fun hw => by
      linarith [(coord_of_norm_shadow_le (norm_le_of_wallEquation hs hw)).2]
    have hk : (q 0 - 5 / 2) * wallEquation 0 s q < 0 := mul_neg_of_pos_of_neg (by linarith) h0
    rw [twoSidedEquation]
    constructor <;> constructor <;> intro h' <;> nlinarith

end StandardForms.CassonGordon.RoundedCylinder
