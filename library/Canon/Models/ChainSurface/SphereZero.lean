import Canon.Lemmas.Topology.TorusChain.Smooth
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType

/-!
# The chain of genus zero is the sphere

`StandardSurface.ChainSpace 0` glues two discs along an annulus by an inversion.  Inverse
stereographic projections of the two discs, scaled by `2`, give a homeomorphism with the unit
sphere of `ℝ³`.
-/

open Set Real Topology StandardSurface

noncomputable section

namespace StandardSurface.TorusChain.Zero

/-- A point of the plane with squared norm `r`, scaled by `2` and carried to the sphere by inverse
stereographic projection from the north pole. -/
def south (a b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 * a / (4 * (a ^ 2 + b ^ 2) + 1), 4 * b / (4 * (a ^ 2 + b ^ 2) + 1),
    (4 * (a ^ 2 + b ^ 2) - 1) / (4 * (a ^ 2 + b ^ 2) + 1)]

/-- The same from the south pole, with the first coordinate reversed. -/
def north (a b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(4 * a / (4 * (a ^ 2 + b ^ 2) + 1)), 4 * b / (4 * (a ^ 2 + b ^ 2) + 1),
    -((4 * (a ^ 2 + b ^ 2) - 1) / (4 * (a ^ 2 + b ^ 2) + 1))]

/-- The map of the two discs to space. -/
def fun0 (x : ChainPiece 0) : EuclideanSpace ℝ (Fin 3) :=
  if (x.1.1 : ℕ) = 0 then south (Complex.arg (x.1.2.1 : ℂ)) (Complex.arg (x.1.2.2 : ℂ))
  else north (Complex.arg (-(x.1.2.1 : ℂ))) (Complex.arg (x.1.2.2 : ℂ))

/-- The region of the disc with index `0`. -/
theorem region_zero {x : ChainPiece 0} (h : (x.1.1 : ℕ) = 0) : distSqOne x.1.2 < 1 := by
  simpa [chainRegion, h] using x.2

/-- The region of the disc with index `1`. -/
theorem region_one {x : ChainPiece 0} (h : ¬(x.1.1 : ℕ) = 0) : distSqNegOne x.1.2 < 1 := by
  simpa [chainRegion, h] using x.2

/-- Glued points have the same image. -/
theorem fun0_neck {x y : ChainPiece 0} (h : Neck 0 x y) : fun0 x = fun0 y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hlt : (y.1.1 : ℕ) < 2 := y.1.1.isLt
  obtain ⟨c1, c2⟩ := Topo.neckMap_coords ⟨h2, h3⟩
  rw [fun0, fun0, if_pos (by omega), if_neg (by omega), h4, c1, c2]
  have hr : 0 < Complex.arg (x.1.2.1 : ℂ) ^ 2 + Complex.arg (x.1.2.2 : ℂ) ^ 2 :=
    lt_trans (by norm_num) h2
  rw [south, north, distSqOne]
  set a := Complex.arg (x.1.2.1 : ℂ)
  set b := Complex.arg (x.1.2.2 : ℂ)
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The map of the genus-zero chain to space. -/
def toSpace : ChainSpace 0 → EuclideanSpace ℝ (Fin 3) :=
  Quot.lift fun0 fun _ _ h => fun0_neck h

/-- The two inverse stereographic projections are continuous. -/
theorem continuous_south_north : Continuous (Function.uncurry south) ∧
    Continuous (Function.uncurry north) := by
  constructor <;> refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_) <;>
    fin_cases i <;> simp <;> fun_prop (disch := intro p; positivity)

/-- A point of the circle at angle less than `1` from `z` is off the branch cut of `arg (z ·)`. -/
theorem mem_slitPlane_of_arg_sq {z : ℂ} (hz : ‖z‖ = 1) (h : Complex.arg z ^ 2 < 1) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun he => ?_, fun he => by simp [he] at hz⟩
  rw [he] at h
  nlinarith [two_le_pi]

/-- The map on the chain is continuous. -/
theorem continuous_toSpace : Continuous toSpace := by
  refine continuous_quot_lift _ ?_
  have hk : ∀ k, IsOpen {x : ChainPiece 0 | x.1.1 = k} := fun k =>
    (isOpen_discrete {k}).preimage (continuous_fst.comp continuous_subtype_val)
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hev : ∀ᶠ y in 𝓝 x, y.1.1 = x.1.1 := (hk x.1.1).mem_nhds rfl
  have hval2 : Continuous fun y : ChainPiece 0 => (y.1.2.2 : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hb : ContinuousAt (fun y : ChainPiece 0 => Complex.arg (y.1.2.2 : ℂ)) x := by
    refine ContinuousAt.comp (g := Complex.arg) (f := fun y : ChainPiece 0 => (y.1.2.2 : ℂ))
      (Complex.continuousAt_arg (mem_slitPlane_of_arg_sq (Circle.norm_coe _) ?_))
      hval2.continuousAt
    by_cases h : (x.1.1 : ℕ) = 0
    · have := region_zero h
      rw [distSqOne] at this
      nlinarith [sq_nonneg (Complex.arg (x.1.2.1 : ℂ))]
    · have := region_one h
      rw [distSqNegOne] at this
      nlinarith [sq_nonneg (Complex.arg (-(x.1.2.1 : ℂ)))]
  have hval : Continuous fun y : ChainPiece 0 => (y.1.2.1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  by_cases h : (x.1.1 : ℕ) = 0
  · have ha : ContinuousAt (fun y : ChainPiece 0 => Complex.arg (y.1.2.1 : ℂ)) x := by
      refine ContinuousAt.comp (g := Complex.arg) (f := fun y : ChainPiece 0 => (y.1.2.1 : ℂ))
        (Complex.continuousAt_arg (mem_slitPlane_of_arg_sq (Circle.norm_coe _) ?_))
        hval.continuousAt
      have := region_zero h
      rw [distSqOne] at this
      nlinarith [sq_nonneg (Complex.arg (x.1.2.2 : ℂ))]
    refine (ContinuousAt.comp' continuous_south_north.1.continuousAt
      (ha.prodMk hb)).congr ?_
    filter_upwards [hev] with y hy
    simp only [fun0, Function.uncurry, hy, h, if_true]
  · have ha : ContinuousAt (fun y : ChainPiece 0 => Complex.arg (-(y.1.2.1 : ℂ))) x := by
      refine ContinuousAt.comp (g := Complex.arg) (f := fun y : ChainPiece 0 => -(y.1.2.1 : ℂ))
        (Complex.continuousAt_arg (mem_slitPlane_of_arg_sq (by
          rw [norm_neg, Circle.norm_coe]) ?_))
        hval.neg.continuousAt
      have := region_one h
      rw [distSqNegOne] at this
      nlinarith [sq_nonneg (Complex.arg (x.1.2.2 : ℂ))]
    refine (ContinuousAt.comp' continuous_south_north.2.continuousAt
      (ha.prodMk hb)).congr ?_
    filter_upwards [hev] with y hy
    simp only [fun0, Function.uncurry, hy, h, if_false]

/-- Both projections land in the unit sphere. -/
theorem norm_south_north (a b : ℝ) : ‖south a b‖ = 1 ∧ ‖north a b‖ = 1 := by
  have hd : 0 < 4 * (a ^ 2 + b ^ 2) + 1 := by positivity
  constructor <;>
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three] <;>
    simp [south, north] <;> field_simp <;> simp only [sq_abs] <;> ring

/-- Equal projections of two points have equal coordinates. -/
theorem south_injective {a b a' b' : ℝ} (h : south a b = south a' b') : a = a' ∧ b = b' := by
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have hd : 0 < 4 * (a ^ 2 + b ^ 2) + 1 := by positivity
  have hd' : 0 < 4 * (a' ^ 2 + b' ^ 2) + 1 := by positivity
  simp [south] at e0 e1 e2
  rw [div_eq_div_iff hd.ne' hd'.ne'] at e0 e1 e2
  have hr : a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2 := by nlinarith
  rw [hr] at e0 e1
  exact ⟨by nlinarith, by nlinarith⟩

/-- The second projection is the first followed by a rotation of the sphere. -/
theorem north_injective {a b a' b' : ℝ} (h : north a b = north a' b') : a = a' ∧ b = b' := by
  refine south_injective ?_
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [north] at e0 e1 e2
  ext i
  fin_cases i <;> simp [south, e0, e1, e2]

/-- A point of the circle is determined by the angle of it or of its opposite. -/
theorem eq_of_arg_neg_eq {z w : Circle} (h : Complex.arg (-(z : ℂ)) = Complex.arg (-(w : ℂ))) :
    z = w := by
  refine Circle.ext (neg_injective ?_)
  rw [← Topo.exp_arg_neg z, ← Topo.exp_arg_neg w, h]

/-- If the two discs have the same image at two points, these are glued. -/
theorem neck_of_fun0_eq {x y : ChainPiece 0} (hx : (x.1.1 : ℕ) = 0) (hy : ¬(y.1.1 : ℕ) = 0)
    (h : fun0 x = fun0 y) : Neck 0 x y := by
  rw [fun0, fun0, if_pos hx, if_neg hy] at h
  have hxr := region_zero hx
  have hyr := region_one hy
  rw [distSqOne] at hxr
  rw [distSqNegOne] at hyr
  set a := Complex.arg (x.1.2.1 : ℂ) with ha
  set b := Complex.arg (x.1.2.2 : ℂ) with hb
  set a' := Complex.arg (-(y.1.2.1 : ℂ)) with ha'
  set b' := Complex.arg (y.1.2.2 : ℂ) with hb'
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [south, north] at e0 e1 e2
  set r := a ^ 2 + b ^ 2 with hr
  set r' := a' ^ 2 + b' ^ 2 with hr'
  have hd : 0 < 4 * r + 1 := by positivity
  have hd' : 0 < 4 * r' + 1 := by positivity
  rw [neg_div', div_eq_div_iff hd.ne' hd'.ne'] at e0 e2
  rw [div_eq_div_iff hd.ne' hd'.ne'] at e1
  have hprod : 16 * r * r' = 1 := by nlinarith
  have hr0 : 1 / 16 < r := by nlinarith [sq_nonneg a', sq_nonneg b', sq_nonneg a, sq_nonneg b]
  have hA : Topo.Ann x.1.2 := ⟨hr0, hxr⟩
  obtain ⟨c1, c2⟩ := Topo.neckMap_coords hA
  have hlt : (y.1.1 : ℕ) < 2 := y.1.1.isLt
  refine ⟨by omega, hr0, hxr, Prod.ext (eq_of_arg_neg_eq ?_) ?_⟩
  · rw [c1, ← ha', ← ha]
    change a' = -(a / (4 * r))
    have : (4 * r + 1) * (a + 4 * a' * r) = 0 := by linear_combination r * e0 - a * hprod
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · field_simp
      linarith
  · have hb2 : b' = Complex.arg ((neckMap x.1.2).2 : ℂ) := by
      rw [c2, ← hb]
      change b' = b / (4 * r)
      have : (4 * r + 1) * (b - 4 * b' * r) = 0 := by linear_combination r * e1 - b * hprod
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · field_simp
        linarith
    rw [← Circle.exp_arg y.1.2.2, ← Circle.exp_arg (neckMap x.1.2).2, ← hb', hb2]

/-- The map on the chain is injective. -/
theorem injective_toSpace : Function.Injective toSpace := by
  intro u v h
  obtain ⟨x, rfl⟩ := Quot.exists_rep u
  obtain ⟨y, rfl⟩ := Quot.exists_rep v
  change fun0 x = fun0 y at h
  have hx2 : (x.1.1 : ℕ) < 2 := x.1.1.isLt
  have hy2 : (y.1.1 : ℕ) < 2 := y.1.1.isLt
  by_cases hx : (x.1.1 : ℕ) = 0 <;> by_cases hy : (y.1.1 : ℕ) = 0
  · rw [fun0, fun0, if_pos hx, if_pos hy] at h
    obtain ⟨h1, h2⟩ := south_injective h
    exact congrArg _ (Subtype.ext (Prod.ext (Fin.ext (hx.trans hy.symm)) (Prod.ext
      ((Circle.exp_arg _).symm.trans ((congrArg _ h1).trans (Circle.exp_arg _)))
      ((Circle.exp_arg _).symm.trans ((congrArg _ h2).trans (Circle.exp_arg _))))))
  · exact Quot.sound (neck_of_fun0_eq hx hy h)
  · exact (Quot.sound (neck_of_fun0_eq hy hx h.symm)).symm
  · rw [fun0, fun0, if_neg hx, if_neg hy] at h
    obtain ⟨h1, h2⟩ := north_injective h
    exact congrArg _ (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Prod.ext
      (eq_of_arg_neg_eq h1)
      ((Circle.exp_arg _).symm.trans ((congrArg _ h2).trans (Circle.exp_arg _))))))

/-- Every point of the unit sphere is an image. -/
theorem exists_toSpace_eq (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ u, toSpace u = v := by
  obtain ⟨v, hv⟩ := v
  have hs : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [mem_sphere_zero_iff_norm.1 hv, Fin.sum_univ_three] at h
    simpa using h.symm
  by_cases ht : v 2 ≤ 0
  · set a := v 0 / (2 * (1 - v 2)) with ha
    set b := v 1 / (2 * (1 - v 2)) with hb
    have hd : 0 < 1 - v 2 := by linarith
    have hr : a ^ 2 + b ^ 2 = (1 + v 2) / (4 * (1 - v 2)) := by
      rw [ha, hb]
      field_simp
      linear_combination (4 : ℝ) * hs
    have h4 : a ^ 2 + b ^ 2 ≤ 1 / 4 := by
      rw [hr, div_le_iff₀ (by positivity)]
      linarith
    have hA : Complex.arg (Circle.exp a : ℂ) = a :=
      Topo.arg_exp_of_abs_lt (abs_lt.2 ⟨by nlinarith [two_le_pi], by nlinarith [two_le_pi]⟩)
    have hB : Complex.arg (Circle.exp b : ℂ) = b :=
      Topo.arg_exp_of_abs_lt (abs_lt.2 ⟨by nlinarith [two_le_pi], by nlinarith [two_le_pi]⟩)
    refine ⟨Quot.mk _ ⟨(⟨0, by decide⟩, (Circle.exp a, Circle.exp b)), ?_⟩, ?_⟩
    · simp only [chainRegion, distSqOne, mem_ofPred_eq, ↓reduceIte, hA, hB]
      linarith
    · change fun0 _ = v
      rw [fun0, if_pos rfl]
      simp only [hA, hB, south, hr]
      ext i
      fin_cases i <;> simp [ha, hb] <;> field_simp <;> ring
  · set a := -v 0 / (2 * (1 + v 2)) with ha
    set b := v 1 / (2 * (1 + v 2)) with hb
    have hd : 0 < 1 + v 2 := by linarith
    have hr : a ^ 2 + b ^ 2 = (1 - v 2) / (4 * (1 + v 2)) := by
      rw [ha, hb]
      field_simp
      linear_combination (4 : ℝ) * hs
    have h4 : a ^ 2 + b ^ 2 ≤ 1 / 4 := by
      rw [hr, div_le_iff₀ (by positivity)]
      linarith
    have hA : Complex.arg (-(Circle.exp (π + a) : ℂ)) = a := by
      rw [Conn.exp_pi_add, neg_neg]
      exact Topo.arg_exp_of_abs_lt (abs_lt.2 ⟨by nlinarith [two_le_pi], by nlinarith [two_le_pi]⟩)
    have hB : Complex.arg (Circle.exp b : ℂ) = b :=
      Topo.arg_exp_of_abs_lt (abs_lt.2 ⟨by nlinarith [two_le_pi], by nlinarith [two_le_pi]⟩)
    refine ⟨Quot.mk _ ⟨(⟨1, by decide⟩, (Circle.exp (π + a), Circle.exp b)), ?_⟩, ?_⟩
    · simp only [chainRegion, distSqNegOne, mem_ofPred_eq, one_ne_zero, ↓reduceIte, hA, hB]
      linarith
    · change fun0 _ = v
      rw [fun0, if_neg (by simp)]
      simp only [hA, hB, north, hr]
      ext i
      fin_cases i <;> simp [ha, hb] <;> field_simp <;> ring

/-- The image of the chain is in the unit sphere. -/
theorem toSpace_mem (u : ChainSpace 0) :
    toSpace u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep u
  rw [mem_sphere_zero_iff_norm]
  change ‖fun0 x‖ = 1
  rw [fun0]
  split_ifs
  · exact (norm_south_north _ _).1
  · exact (norm_south_north _ _).2

/-- The chain of genus zero is homeomorphic to the unit sphere. -/
def sphereHomeo : ChainSpace 0 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun u => ⟨toSpace u, toSpace_mem u⟩)
      ⟨fun _ _ h => injective_toSpace (congrArg Subtype.val h),
        fun v => (exists_toSpace_eq v).imp fun _ hu => Subtype.ext hu⟩)
    (continuous_toSpace.subtype_mk _)

/-- The chain of genus zero is a closed surface of genus zero. -/
theorem isOfType_zero : Surface.IsOfType (ChainSpace 0) 0 0 0 :=
  Surface.isOfType_of_homeomorph_standard
    (sphereHomeo.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))

end StandardSurface.TorusChain.Zero
