/-
Curves along the longitude of the boundary act on the solid torus by multiplication.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Skein.LensSpace.ShellCollar
import Canon.Lemmas.SkeinStructure.Interface.TorusMaps
import Canon.Lemmas.SkeinStructure.SolidTorus.CollarAction
import Canon.Lemmas.SkeinStructure.SolidTorus.PlaneMap

/-!
# The longitude of the boundary torus

Let `γ = ± 1`.  A link decorating the first axis of the boundary torus along `γ`, glued into the
collar outside a link `c` of the solid torus, lies in a half plane of every meridian disc after a
quarter turn, outside a disc which contains `c`.  It is therefore moved to a height above `c`:
gluing is the product of the annulus.

## Main results

* `SkeinStructure.collarAction_decorate_axis`: the value on two links.
* `SkeinStructure.collarAction_decorate_one`: along `(1, 0)` gluing is multiplication.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff
open Matrix Skein Function Set Homfly Homfly.TorusPlacement

/-! ### The paths in the plane -/

/-- The radius in the shell of the height `h` of a link glued into the collar. -/
def collarRadius (h : ℝ) : ℝ := Real.exp (Collar.lift h)

/-- The height of the radius `w`, a left inverse of `SkeinStructure.collarRadius`. -/
def collarHeight (w : ℝ) : ℝ := Real.log (Real.log w - 1)

/-- The collar height undoes the collar radius. -/
theorem collarHeight_collarRadius (h : ℝ) : collarHeight (collarRadius h) = h := by
  simp [collarHeight, collarRadius, Collar.lift]

/-- The collar radius is positive. -/
theorem collarRadius_pos (h : ℝ) : 0 < collarRadius h := Real.exp_pos _

/-- A link glued into the collar lies farther than `e` from the core. -/
theorem exp_one_lt_collarRadius (h : ℝ) : Real.exp 1 < collarRadius h :=
  Real.exp_lt_exp.2 (Collar.one_lt_lift h)

/-- The collar radius is smooth. -/
theorem contDiff_collarRadius : ContDiff ℝ ∞ collarRadius :=
  Real.contDiff_exp.comp Collar.contDiff_lift

/-- The collar radius increases with the height. -/
theorem deriv_collarRadius_pos (t : ℝ) : 0 < deriv collarRadius t :=
  Collar.deriv_comp_pos Real.differentiable_exp (Collar.contDiff_lift.differentiable (by simp))
    (fun s => by rw [Real.deriv_exp]; exact Real.exp_pos s) Collar.deriv_lift_pos t

/-- The collar height is differentiable at radii above `e`. -/
theorem differentiableAt_collarHeight {w : ℝ} (hw : Real.exp 1 < w) :
    DifferentiableAt ℝ collarHeight w := by
  have h0 : 0 < w := (Real.exp_pos 1).trans hw
  have h1 : 1 < Real.log w := (Real.lt_log_iff_exp_lt h0).2 hw
  exact ((Real.differentiableAt_log h0.ne').sub_const 1).log (by linarith)

/-- The rotation of the plane which turns by a quarter between the times `0` and `1`. -/
def quarterTurn (u : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (Real.pi / 2 * Real.smoothTransition u) * q.1 -
      Real.sin (Real.pi / 2 * Real.smoothTransition u) * q.2,
    Real.sin (Real.pi / 2 * Real.smoothTransition u) * q.1 +
      Real.cos (Real.pi / 2 * Real.smoothTransition u) * q.2)

/-- At time `0` nothing is turned. -/
theorem quarterTurn_zero : quarterTurn 0 = id := by
  funext q
  simp [quarterTurn, Real.smoothTransition.zero]

/-- At time `1` the plane is turned by a quarter. -/
theorem quarterTurn_one (q : ℝ × ℝ) : quarterTurn 1 q = (-q.2, q.1) := by
  simp [quarterTurn, Real.smoothTransition.one]

/-- The rotations depend smoothly on the time and the point. -/
theorem contDiff_quarterTurn : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => quarterTurn q.1 q.2 := by
  have hσ : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  unfold quarterTurn
  fun_prop

/-- A rotated family is a family of bands. -/
theorem isBandFamily_quarterTurn {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (u : ℝ) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => planeMap (quarterTurn u) (b i p) := by
  set θ := Real.pi / 2 * Real.smoothTransition u
  have h := Real.sin_sq_add_cos_sq θ
  refine isBandFamily_planeMap hb (P := quarterTurn u) (by unfold quarterTurn; fun_prop)
    (Q := fun q => (Real.cos θ * q.1 + Real.sin θ * q.2, -(Real.sin θ * q.1) + Real.cos θ * q.2))
    (fun q => Prod.ext ?_ ?_) fun q => ?_
  · simp only [quarterTurn]
    linear_combination q.1 * h
  · simp only [quarterTurn]
    linear_combination q.2 * h
  · fun_prop

/-- The lowering of the second coordinate to negative values. -/
def lower (u : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, Height.mix id Height.down u q.2)

/-- The lowering is smooth in the time and the point. -/
theorem contDiff_lower : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => lower q.1 q.2 :=
  (contDiff_fst.comp contDiff_snd).prodMk
    ((Height.contDiff_mix contDiff_id Height.contDiff_down).comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))

/-- Lowered points have negative height. -/
theorem lower_one_neg (q : ℝ × ℝ) : (lower 1 q).2 < 0 := by
  simp only [lower, Height.mix_one]
  exact Height.down_neg _

/-- Lowering raises no point above the larger of its height and `0`. -/
theorem lower_le (u : ℝ) (q : ℝ × ℝ) : (lower u q).2 ≤ max q.2 0 := by
  have h0 := Real.smoothTransition.nonneg u
  have h1 := Real.smoothTransition.le_one u
  have hd : Height.down q.2 ≤ max q.2 0 := (Height.down_neg _).le.trans (le_max_right _ _)
  simp only [lower, Height.mix, id]
  nlinarith [le_max_left q.2 0]

/-- The first stage: `(y, h)` goes to the ray of direction `(y, 1)`, at the distance `r h` from
the origin at time `0` and at the height `r h` at time `1`, where `r` is the collar radius. -/
def rayPath (u : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (collarRadius q.2 * Height.mix (fun y => (Real.sqrt (1 + y ^ 2))⁻¹) (fun _ => 1) u q.1 * q.1,
    collarRadius q.2 * Height.mix (fun y => (Real.sqrt (1 + y ^ 2))⁻¹) (fun _ => 1) u q.1)

/-- The cosine of the arctangent is smooth. -/
theorem contDiff_inv_sqrt_one_add_sq : ContDiff ℝ ∞ fun y : ℝ => (Real.sqrt (1 + y ^ 2))⁻¹ :=
  (((contDiff_const.add (contDiff_id.pow 2)).sqrt fun y => (show (1 : ℝ) + id y ^ 2 ≠ 0 by
    positivity)).inv fun y => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + id y ^ 2 by positivity)).ne')

/-- The factor of the first stage is positive. -/
theorem rayScale_pos (u y : ℝ) :
    0 < Height.mix (fun y => (Real.sqrt (1 + y ^ 2))⁻¹) (fun _ => 1) u y :=
  Height.mix_weights_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) one_pos u

/-- The first stage is smooth in the time and the point. -/
theorem contDiff_rayPath : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => rayPath q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => collarRadius q.2.2 *
      Height.mix (fun y => (Real.sqrt (1 + y ^ 2))⁻¹) (fun _ => 1) q.1 q.2.1 :=
    (contDiff_collarRadius.comp (contDiff_snd.comp contDiff_snd)).mul
      ((Height.contDiff_mix contDiff_inv_sqrt_one_add_sq contDiff_const).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  exact (h.mul (contDiff_fst.comp contDiff_snd)).prodMk h

/-- The first stage stays in the upper half plane. -/
theorem rayPath_snd_pos (u : ℝ) (q : ℝ × ℝ) : 0 < (rayPath u q).2 :=
  mul_pos (collarRadius_pos _) (rayScale_pos _ _)

/-- At the start a point is at the collar radius from the core. -/
theorem sq_add_sq_rayPath_zero (q : ℝ × ℝ) :
    (rayPath 0 q).1 ^ 2 + (rayPath 0 q).2 ^ 2 = collarRadius q.2 ^ 2 := by
  have h : (0 : ℝ) < 1 + q.1 ^ 2 := by positivity
  have hs := Real.sq_sqrt h.le
  have hp := (Real.sqrt_pos.2 h).ne'
  simp only [rayPath, Height.mix_zero]
  field_simp
  linear_combination -(collarRadius q.2 ^ 2) * hs

variable {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}

/-- The first stage carries families of bands to families of bands. -/
theorem isBandFamily_rayPath (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (u : ℝ) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => planeMap (rayPath u) (b i p) := by
  set k : ℝ → ℝ := Height.mix (fun y => (Real.sqrt (1 + y ^ 2))⁻¹) (fun _ => 1) u with hk
  have hk0 : ∀ y, k y ≠ 0 := fun y => (rayScale_pos u y).ne'
  have hr : ∀ q : ℝ × ℝ, (rayPath u q).1 / (rayPath u q).2 = q.1 := fun q => by
    simp only [rayPath, ← hk]
    field_simp [hk0 q.1, (collarRadius_pos q.2).ne']
  refine isBandFamily_planeMap hb (contDiff_rayPath.comp (contDiff_const.prodMk contDiff_id))
    (Q := fun q => (q.1 / q.2, collarHeight (q.2 / k (q.1 / q.2))))
    (fun q => Prod.ext (hr q) ?_) fun q => ?_
  · show collarHeight ((rayPath u q).2 / k ((rayPath u q).1 / (rayPath u q).2)) = q.2
    rw [hr, show (rayPath u q).2 = collarRadius q.2 * k q.1 from rfl,
      mul_div_cancel_right₀ _ (hk0 _), collarHeight_collarRadius]
  · have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1 / p.2) (rayPath u q) := by
      have hne := (rayPath_snd_pos u q).ne'
      fun_prop (disch := assumption)
    have hkd : Differentiable ℝ k :=
      (Height.contDiff_mix_apply contDiff_inv_sqrt_one_add_sq contDiff_const u).differentiable
        (by simp)
    have hk1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => k (p.1 / p.2)) (rayPath u q) :=
      (hkd _).comp _ hd
    have hne := hk0 ((rayPath u q).1 / (rayPath u q).2)
    have he : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.2 / k (p.1 / p.2)) (rayPath u q) := by
      fun_prop (disch := assumption)
    refine hd.prodMk (DifferentiableAt.comp (rayPath u q) (g := collarHeight)
      (differentiableAt_collarHeight ?_) he)
    rw [hr, show (rayPath u q).2 = collarRadius q.2 * k q.1 from rfl,
      mul_div_cancel_right₀ _ (hk0 _)]
    exact exp_one_lt_collarRadius _

/-- The second stage: the first coordinate is rescaled. -/
def narrowPath (u : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Height.mix collarRadius (fun _ => 1) u q.2 * q.1, collarRadius q.2)

/-- The second stage is smooth in the time and the point. -/
theorem contDiff_narrowPath : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => narrowPath q.1 q.2 :=
  (((Height.contDiff_mix contDiff_collarRadius contDiff_const).comp
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).mul
      (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_collarRadius.comp (contDiff_snd.comp contDiff_snd))

/-- The second stage carries families of bands to families of bands. -/
theorem isBandFamily_narrowPath (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (u : ℝ) : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => planeMap (narrowPath u) (b i p) := by
  have hm : ∀ h, Height.mix collarRadius (fun _ => 1) u h ≠ 0 := fun h =>
    (Height.mix_weights_pos (collarRadius_pos h) one_pos u).ne'
  refine isBandFamily_planeMap hb (contDiff_narrowPath.comp (contDiff_const.prodMk contDiff_id))
    (Q := fun q => (q.1 / Height.mix collarRadius (fun _ => 1) u (collarHeight q.2),
      collarHeight q.2)) (fun q => ?_) fun q => ?_
  · simp [narrowPath, collarHeight_collarRadius, mul_div_cancel_left₀ _ (hm q.2)]
  · have hh : DifferentiableAt ℝ (fun p : ℝ × ℝ => collarHeight p.2) (narrowPath u q) :=
      DifferentiableAt.comp (narrowPath u q) (g := collarHeight) (f := Prod.snd)
        (differentiableAt_collarHeight (exp_one_lt_collarRadius q.2)) differentiableAt_snd
    have hk : Differentiable ℝ (Height.mix collarRadius (fun _ => 1) u) :=
      (Height.contDiff_mix_apply contDiff_collarRadius contDiff_const u).differentiable (by simp)
    have hc : DifferentiableAt ℝ
        (fun p : ℝ × ℝ => Height.mix collarRadius (fun _ => 1) u (collarHeight p.2))
        (narrowPath u q) := (hk _).comp _ hh
    have hne := hm (collarHeight (narrowPath u q).2)
    fun_prop (disch := assumption)

/-- The third stage: the height is changed. -/
def raisePath (u : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, Height.mix collarRadius Height.up u q.2)

/-- The third stage is smooth in the time and the point. -/
theorem contDiff_raisePath : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => raisePath q.1 q.2 :=
  (contDiff_fst.comp contDiff_snd).prodMk
    ((Height.contDiff_mix contDiff_collarRadius Height.contDiff_up).comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))

/-- The third stage carries families of bands to families of bands. -/
theorem isBandFamily_raisePath (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (u : ℝ) : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => planeMap (raisePath u) (b i p) :=
  FramedSkeinAlgebra.isBandFamily_planeChange hb (f := id) contDiff_id Height.deriv_id_pos
    (Height.contDiff_mix_apply contDiff_collarRadius Height.contDiff_up u)
    (Height.deriv_mix_pos (contDiff_collarRadius.differentiable (by simp))
      Height.differentiable_up deriv_collarRadius_pos Height.deriv_up_pos u)

/-- Lowering carries families of bands to families of bands. -/
theorem isBandFamily_lower (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (u : ℝ) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => planeMap (lower u) (b i p) :=
  FramedSkeinAlgebra.isBandFamily_planeChange hb (f := id) contDiff_id Height.deriv_id_pos
    (Height.contDiff_mix_apply contDiff_id Height.contDiff_down u)
    (Height.deriv_mix_pos differentiable_id Height.differentiable_down Height.deriv_id_pos
      Height.deriv_down_pos u)

/-! ### The axis -/

/-- The symmetry `((z, y), h) ↦ ((z ^ ε, ε y), h)` of the solid torus, for `ε = ± 1`. -/
def axisFlip (ε : ℤ) (x : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((x.1.1 ^ ε, (ε : ℝ) * x.1.2), x.2)

/-- The symmetry carries families of bands to families of bands. -/
theorem isBandFamily_axisFlip (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => axisFlip ε (b i p) := by
  have hf : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (axisFlip ε) := by
    have hz : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ ε := by
      rcases hε with rfl | rfl
      · simp only [zpow_one]
        exact contMDiff_id
      · simp only [_root_.zpow_neg, zpow_one]
        exact contMDiff_inv (𝓡 1) ∞
    exact ((hz.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
      ((contDiff_const.mul contDiff_id).contMDiff.comp
        (contMDiff_snd.comp contMDiff_fst))).prodMk contMDiff_snd
  have hl : LeftInverse (axisFlip ε) (axisFlip ε) := fun x => by
    rcases hε with rfl | rfl <;> simp [axisFlip]
  exact hb.comp_of_injOn hf hl.injective.injOn (fun x _ => injective_mfderiv_of_leftInverse
    (hf.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) hl)
    fun x _ => BoundarylessManifold.isInteriorPoint

/-- A link of the first axis in the collar, turned by a quarter, lies on the rays above. -/
theorem quarterTurn_outer_slopeEmbedding {γ : SpecialLinearGroup (Fin 2) ℤ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h00 : γ 0 0 = ε) (h01 : γ 0 1 = 0) (h10 : γ 1 0 = 0) (h11 : γ 1 1 = ε)
    (x : (Circle × ℝ) × ℝ) :
    planeMap (quarterTurn 1) (Collar.outer Lens.shell (slopeEmbedding γ x)) =
      planeMap (rayPath 0) (axisFlip ε x) := by
  have he : slopeEmbedding γ x =
      ((x.1.1 ^ ε, Circle.exp (Real.arctan ((ε : ℝ) * x.1.2))), x.2) := by
    rcases hε with rfl | rfl <;>
      simp [slopeEmbedding, thickMatrix, axisAnnulus, h00, h01, h10, h11, Circle.exp_neg]
  simp only [Collar.outer, he, planeMap, axisFlip, quarterTurn_one, rayPath, Height.mix_zero,
    Lens.shell, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.sin_arctan, Real.cos_arctan, collarRadius]
  refine Prod.ext (Prod.ext rfl ?_) ?_ <;> simp only [neg_neg] <;> ring

/-- A point of the solid torus shrunk along the shell lies in the disc of radius `e`. -/
theorem sq_add_sq_shrink_lt (w : (Circle × ℝ) × ℝ) :
    (Collar.shrink Lens.shell w).1.2 ^ 2 + (Collar.shrink Lens.shell w).2 ^ 2 <
      Real.exp 1 ^ 2 := by
  by_cases hw : w ∈ range Lens.shell
  · obtain ⟨x, rfl⟩ := hw
    rw [Collar.shrink, Collar.push_apply Lens.injective_shell, Lens.sq_add_sq_shell]
    exact pow_lt_pow_left₀ (Real.exp_lt_exp.2 (Collar.squeeze_lt_one _)) (Real.exp_pos _).le
      two_ne_zero
  · rw [Collar.shrink, Collar.push_of_notMem_range hw]
    rw [Lens.range_shell, mem_ofPred_eq, not_not, Prod.mk.injEq] at hw
    simp [hw.1, hw.2, Real.exp_pos]

variable {R : Type*} [CommRing R] (a z δ : R)

/-- A link decorating the first axis of the boundary, run either way, glued outside a link of the
solid torus: the product of the symmetric image of the one with the other. -/
theorem collarAction_decorate_axis {γ : SpecialLinearGroup (Fin 2) ℤ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h00 : γ 0 0 = ε) (h01 : γ 0 1 = 0) (h10 : γ 1 0 = 0) (h11 : γ 1 1 = ε)
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (x : FramedSkeinAlgebra annulusOrientation a z δ) :
    FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell
        (TorusAlgebra.decorate a z δ γ (FramedSkein.mk _ a z δ b hb)) x =
      FramedSkein.mk (thickenedOrientation annulusOrientation) a z δ
          (fun i p => axisFlip ε (b i p)) (isBandFamily_axisFlip hb hε) * x := by
  revert x
  refine LinearMap.congr_fun (?_ : _ = FramedSkeinAlgebra.mul annulusOrientation a z δ
    (FramedSkein.mk (thickenedOrientation annulusOrientation) a z δ
      (fun i p => axisFlip ε (b i p)) (isBandFamily_axisFlip hb hε)))
  refine FramedSkein.hom_ext fun m c hc => ?_
  rw [decorate_mk]
  obtain ⟨h0, e⟩ := collarAction_mk a z δ Lens.isCollarOfEnd_shell
    (hb.comp_of_preserves (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ)
      (preserves_slopeEmbedding γ)) hc
  rw [e]
  have hb' := isBandFamily_axisFlip hb hε
  have hs : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => Collar.shrink Lens.shell (c i p) :=
    hc.comp_of_preserves
      (Collar.contMDiff_shrink Lens.isCollarOfEnd_shell.1 Lens.isCollarOfEnd_shell.2.1
        Lens.isCollarOfEnd_shell.2.2.2)
      (Collar.injective_shrink Lens.isCollarOfEnd_shell.2.1)
      (Collar.preserves_shrink Lens.isCollarOfEnd_shell.1 Lens.isCollarOfEnd_shell.2.1
        Lens.isCollarOfEnd_shell.2.2.1 Lens.isCollarOfEnd_shell.2.2.2)
  set c' : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ :=
    fun i p => planeMap (quarterTurn 1) (Collar.shrink Lens.shell (c i p)) with hc'def
  have hc' : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c' := isBandFamily_quarterTurn hs 1
  -- the lowered link stays clear of the rays above
  have hsmall : ∀ y ∈ bandSet c', y.1.2 ^ 2 + y.2 ^ 2 < Real.exp 1 ^ 2 := by
    rintro _ ⟨i, p, t, -, rfl⟩
    have h := sq_add_sq_shrink_lt (c i (p, t))
    simp only [hc'def, planeMap, quarterTurn_one]
    linarith
  have hclear : ∀ u, ∀ x ∈ bandSet fun i p => axisFlip ε (b i p), ∀ y ∈ bandSet c',
      planeMap (rayPath 0) x ≠ planeMap (lower u) y := by
    intro u x _ y hy he
    have h1 : (rayPath 0 (x.1.2, x.2)).1 = y.1.2 := congrArg (fun q => q.1.2) he
    have h2 : (rayPath 0 (x.1.2, x.2)).2 = (lower u (y.1.2, y.2)).2 :=
      congrArg (fun q => q.2) he
    have h3 := sq_add_sq_rayPath_zero (x.1.2, x.2)
    have h4 := rayPath_snd_pos 0 (x.1.2, x.2)
    have h5 := lower_le u (y.1.2, y.2)
    have h6 := pow_lt_pow_left₀ (exp_one_lt_collarRadius x.2) (Real.exp_pos 1).le two_ne_zero
    have h7 : (rayPath 0 (x.1.2, x.2)).2 ^ 2 ≤ y.2 ^ 2 := by
      rcases le_max_iff.1 (h2 ▸ h5) with h | h <;> nlinarith
    have h8 := hsmall y hy
    rw [h1] at h3
    simp only at h3
    linarith
  have hpos : ∀ {P : ℝ × ℝ → ℝ × ℝ}, (∀ q, 0 < (P q).2) → ∀ x y,
      planeMap P x ≠ planeMap (lower 1) y := fun h x y he =>
    (lower_one_neg (y.1.2, y.2)).not_gt ((h (x.1.2, x.2)).trans_eq (congrArg (fun q => q.2) he :))
  have hdisj : ∀ {P : ℝ × ℝ → ℝ × ℝ},
      IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (fun i p => planeMap P (axisFlip ε (b i p))) → (∀ q, 0 < (P q).2) →
      IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (Fin.append (fun i p => planeMap P (axisFlip ε (b i p)))
          fun i p => planeMap (lower 1) (c' i p)) := fun hP h =>
    hP.append (isBandFamily_lower hc' 1) (Set.disjoint_left.2 (by
      rintro _ ⟨i, s, t, -, rfl⟩ ⟨j, s', t', -, he⟩
      exact hpos h _ _ he.symm))
  have hraise : ∀ u q, 0 < (raisePath u q).2 := fun u q =>
    Height.mix_weights_pos (collarRadius_pos _) (Height.up_pos _) u
  have hray1 : rayPath 1 = narrowPath 0 := funext fun q => by
    simp [rayPath, narrowPath, Height.mix_one, Height.mix_zero]
  have hnarrow1 : narrowPath 1 = raisePath 0 := funext fun q => by
    simp [narrowPath, raisePath, Height.mix_one, Height.mix_zero]
  have hlower0 : lower 0 = id := funext fun q => by simp [lower, Height.mix_zero]
  -- the turned link
  have h1 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Fin.append (fun i p => planeMap (rayPath 0) (axisFlip ε (b i p))) c') :=
    (isBandFamily_rayPath hb' 0).append hc' (Set.disjoint_left.2 (by
      rintro _ ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', he⟩
      refine hclear 0 _ ⟨i, s, t, ht, rfl⟩ _ ⟨j, s', t', ht', rfl⟩ ?_
      rw [hlower0]
      exact he.symm.trans (by simp [planeMap])))
  have h2 := hdisj (isBandFamily_rayPath hb' 0) (rayPath_snd_pos 0)
  have h3 := hdisj (isBandFamily_narrowPath hb' 0) fun q => collarRadius_pos q.2
  have h4 := hdisj (isBandFamily_raisePath hb' 0) (hraise 0)
  have e1 : OrientedLinkClass.mk _ h0 = OrientedLinkClass.mk _ h1 :=
    mk_comp_planeMap_eq h0 contDiff_quarterTurn (isBandFamily_quarterTurn h0)
      (by funext i p; simp [planeMap, quarterTurn_zero]) (by
        funext i p
        induction i using Fin.addCases with
        | left i =>
          simp only [Fin.append_left]
          exact (quarterTurn_outer_slopeEmbedding hε h00 h01 h10 h11 (b i p)).symm
        | right i => simp only [Fin.append_right, hc'def]) h0 h1
  have e2 : OrientedLinkClass.mk _ h1 = OrientedLinkClass.mk _ h2 :=
    mk_append_planeMap_eq hb' hc' (P := fun _ => rayPath 0) (P' := lower)
      (contDiff_rayPath.comp (contDiff_const.prodMk contDiff_snd)) contDiff_lower
      (fun _ => isBandFamily_rayPath hb' 0) (isBandFamily_lower hc') hclear
      (by simp [hlower0, planeMap]) rfl h1 h2
  have e3 : OrientedLinkClass.mk _ h2 = OrientedLinkClass.mk _ h3 :=
    mk_append_planeMap_eq hb' hc' (P := rayPath) (P' := fun _ => lower 1) contDiff_rayPath
      (contDiff_lower.comp (contDiff_const.prodMk contDiff_snd)) (isBandFamily_rayPath hb')
      (fun _ => isBandFamily_lower hc' 1) (fun u x _ y _ => hpos (rayPath_snd_pos u) x y)
      rfl (by rw [hray1]) h2 h3
  have e4 : OrientedLinkClass.mk _ h3 = OrientedLinkClass.mk _ h4 :=
    mk_append_planeMap_eq hb' hc' (P := narrowPath) (P' := fun _ => lower 1) contDiff_narrowPath
      (contDiff_lower.comp (contDiff_const.prodMk contDiff_snd)) (isBandFamily_narrowPath hb')
      (fun _ => isBandFamily_lower hc' 1)
      (fun u x _ y _ => hpos (fun q => collarRadius_pos q.2) x y) rfl (by rw [hnarrow1]) h3 h4
  have e5 : OrientedLinkClass.mk _ h4 = OrientedLinkClass.mk _ (hb'.stack hc') :=
    mk_append_planeMap_eq hb' hc' (P := raisePath) (P' := fun _ => lower 1) contDiff_raisePath
      (contDiff_lower.comp (contDiff_const.prodMk contDiff_snd)) (isBandFamily_raisePath hb')
      (fun _ => isBandFamily_lower hc' 1) (fun u x _ y _ => hpos (hraise u) x y) rfl
      (by simp [planeMap, raisePath, lower, Height.mix_one]) h4 (hb'.stack hc')
  have e6 : FramedSkein.mk (thickenedOrientation annulusOrientation) a z δ c' hc' =
      FramedSkein.mk _ a z δ c hc :=
    (FramedSkein.mk_congr _ a z δ (mk_comp_planeMap_eq hs contDiff_quarterTurn
      (isBandFamily_quarterTurn hs) (by funext i p; simp [planeMap, quarterTurn_zero]) rfl
      hs hc').symm).trans (mk_push_eq a z δ Lens.isCollarOfEnd_shell Collar.contDiff_squeeze
        Collar.deriv_squeeze_pos (fun _ => Collar.squeeze_of_nonpos) hc hs)
  rw [← e6]
  exact (FramedSkein.mk_congr _ a z δ (e1.trans (e2.trans (e3.trans (e4.trans e5))))).trans
    (FramedSkeinAlgebra.mul_mk annulusOrientation a z δ _ hb' _ hc').symm

/-- Along the curve `(1, 0)` of the boundary gluing is multiplication. -/
theorem collarAction_decorate_one (x c : FramedSkeinAlgebra annulusOrientation a z δ) :
    FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell (TorusAlgebra.decorate a z δ 1 x) c =
      x * c := by
  refine LinearMap.congr_fun (?_ : ((FramedSkein.collarAction a z δ
    Lens.isCollarOfEnd_shell).comp (TorusAlgebra.decorate a z δ 1)).flip c =
      (FramedSkeinAlgebra.mul annulusOrientation a z δ).flip c) x
  refine FramedSkein.hom_ext fun n b hb => ?_
  rw [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    collarAction_decorate_axis a z δ (ε := 1) (Or.inl rfl) (by simp) (by simp) (by simp) (by simp)
      hb c]
  congr 1
  exact FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _)
    fun i => by simp [axisFlip])

end SkeinStructure
