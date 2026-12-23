/-
Two parametrised pieces of the three-sphere: a collar of the Clifford torus and a solid torus.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere

/-!
# Pieces of the three-sphere adapted to its Seifert fibrations

* `Published3.Seifert.hopfCollar`: a collar `S¹ × S¹ × ℝ` of the Clifford torus, in which the fibres
  of the Hopf fibration are the circles of the second factor.
* `Published3.Seifert.sphereTorus`: the solid torus `‖u‖ ≤ 4/5`.
-/

namespace Published3.Seifert

open Set Metric
open scoped Topology

/-- The collar of the Clifford torus along which the fibres of the Hopf fibration are the circles of
the second factor: `((u, v), t)` goes to the point of the three-sphere with coordinates proportional
to `(exp t * u * v, v)`. -/
noncomputable def hopfCollar (p : (Circle × Circle) × ℝ) : Manifold3.complexUnitSphere :=
  ⟨(((Real.exp p.2 / √(1 + Real.exp p.2 ^ 2) : ℝ) : ℂ) * ((p.1.1 * p.1.2 : Circle) : ℂ),
    ((1 / √(1 + Real.exp p.2 ^ 2) : ℝ) : ℂ) * (p.1.2 : ℂ)), by
    have h : 0 < 1 + Real.exp p.2 ^ 2 := by positivity
    change ‖_‖ ^ 2 + ‖_‖ ^ 2 = 1
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_real, Complex.norm_real,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow, div_pow,
      Real.sq_sqrt h.le, ← add_div, one_pow, add_comm, div_self h.ne']⟩

/-- The collar of the Clifford torus is an open embedding: its image consists of the points with two
non-zero coordinates. -/
theorem isOpenEmbedding_hopfCollar : Topology.IsOpenEmbedding hopfCollar := by
  have hpos : ∀ t : ℝ, 0 < √(1 + Real.exp t ^ 2) := fun t => Real.sqrt_pos.2 (by positivity)
  have hr : ∀ t : ℝ, 0 < Real.exp t / √(1 + Real.exp t ^ 2) := fun t =>
    div_pos (Real.exp_pos t) (hpos t)
  have hs : ∀ t : ℝ, 0 < 1 / √(1 + Real.exp t ^ 2) := fun t => one_div_pos.2 (hpos t)
  let e : OpenPartialHomeomorph ((Circle × Circle) × ℝ) Manifold3.complexUnitSphere :=
    { toFun := hopfCollar
      invFun := fun x => ((Jordan.dir (x : ℂ × ℂ).1 / Jordan.dir (x : ℂ × ℂ).2,
        Jordan.dir (x : ℂ × ℂ).2), Real.log (‖(x : ℂ × ℂ).1‖ / ‖(x : ℂ × ℂ).2‖))
      source := univ
      target := {x | (x : ℂ × ℂ).1 ≠ 0 ∧ (x : ℂ × ℂ).2 ≠ 0}
      map_source' := fun p _ =>
        ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (hr p.2).ne') (Circle.coe_ne_zero _),
          mul_ne_zero (Complex.ofReal_ne_zero.2 (hs p.2).ne') (Circle.coe_ne_zero _)⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := by
        rintro ⟨⟨u, v⟩, t⟩ -
        have h1 : Jordan.dir (hopfCollar ((u, v), t) : ℂ × ℂ).1 = u * v :=
          Jordan.dir_ofReal_mul (hr t) _
        have h2 : Jordan.dir (hopfCollar ((u, v), t) : ℂ × ℂ).2 = v :=
          Jordan.dir_ofReal_mul (hs t) _
        have h3 : ‖(hopfCollar ((u, v), t) : ℂ × ℂ).1‖ / ‖(hopfCollar ((u, v), t) : ℂ × ℂ).2‖ =
            Real.exp t := by
          change ‖((_ : ℝ) : ℂ) * _‖ / ‖((_ : ℝ) : ℂ) * _‖ = _
          rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
            Complex.norm_real, mul_one, mul_one, Real.norm_of_nonneg (hr t).le,
            Real.norm_of_nonneg (hs t).le]
          have := (hpos t).ne'
          field_simp
        rw [h1, h2, h3, Real.log_exp, mul_div_cancel_right]
      right_inv' := by
        rintro x ⟨h1, h2⟩
        have n1 := norm_pos_iff.2 h1
        have n2 := norm_pos_iff.2 h2
        have hx := Manifold3.complexUnitSphere.norm_sq_add x
        have h3 : √(1 + Real.exp (Real.log (‖(x : ℂ × ℂ).1‖ / ‖(x : ℂ × ℂ).2‖)) ^ 2) =
            1 / ‖(x : ℂ × ℂ).2‖ := by
          rw [Real.exp_log (div_pos n1 n2), Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
          field_simp
          linarith
        apply Subtype.ext
        apply Prod.ext
        · change ((_ : ℝ) : ℂ) * ((Jordan.dir (x : ℂ × ℂ).1 / Jordan.dir (x : ℂ × ℂ).2 *
            Jordan.dir (x : ℂ × ℂ).2 : Circle) : ℂ) = _
          rw [div_mul_cancel]
          conv_rhs => rw [← Jordan.norm_mul_dir h1]
          congr 2
          dsimp only
          rw [h3, Real.exp_log (div_pos n1 n2)]
          field_simp
        · change ((_ : ℝ) : ℂ) * (Jordan.dir (x : ℂ × ℂ).2 : ℂ) = _
          conv_rhs => rw [← Jordan.norm_mul_dir h2]
          congr 2
          dsimp only
          rw [h3, one_div_one_div]
      open_source := isOpen_univ
      open_target := (isOpen_ne_fun (continuous_fst.comp continuous_subtype_val)
        continuous_const).inter (isOpen_ne_fun (continuous_snd.comp continuous_subtype_val)
        continuous_const)
      continuousOn_toFun := by
        refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
        have h : Continuous fun p : (Circle × Circle) × ℝ => √(1 + Real.exp p.2 ^ 2) := by fun_prop
        refine Continuous.prodMk (Continuous.mul ?_ ?_) (Continuous.mul ?_ ?_)
        · exact Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun p :
            (Circle × Circle) × ℝ => Real.exp p.2).div h fun p => (hpos p.2).ne')
        · exact continuous_subtype_val.comp (by fun_prop)
        · exact Complex.continuous_ofReal.comp (continuous_const.div h fun p => (hpos p.2).ne')
        · exact continuous_subtype_val.comp (by fun_prop)
      continuousOn_invFun := by
        have h1 : ContinuousOn (fun x : Manifold3.complexUnitSphere => Jordan.dir (x : ℂ × ℂ).1)
            {x | (x : ℂ × ℂ).1 ≠ 0 ∧ (x : ℂ × ℂ).2 ≠ 0} :=
          Jordan.continuousOn_dir.comp (continuous_fst.comp continuous_subtype_val).continuousOn
            fun x hx => hx.1
        have h2 : ContinuousOn (fun x : Manifold3.complexUnitSphere => Jordan.dir (x : ℂ × ℂ).2)
            {x | (x : ℂ × ℂ).1 ≠ 0 ∧ (x : ℂ × ℂ).2 ≠ 0} :=
          Jordan.continuousOn_dir.comp (continuous_snd.comp continuous_subtype_val).continuousOn
            fun x hx => hx.2
        refine ((h1.div' h2).prodMk h2).prodMk (ContinuousOn.log (ContinuousOn.div ?_ ?_ ?_) ?_)
        · exact (continuous_norm.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
        · exact (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
        · exact fun x hx => norm_ne_zero_iff.2 hx.2
        · exact fun x hx => (div_pos (norm_pos_iff.2 hx.1) (norm_pos_iff.2 hx.2)).ne' }
  exact e.isOpenEmbedding rfl

/-- The solid torus `‖u‖ ≤ 4/5` of the three-sphere, parametrised by
`(z, w) ↦ (4/5 z, (1 - 16/25 ‖z‖ ^ 2) ^ (1/2) w)`. -/
noncomputable def sphereTorus (x : closedBall (0 : ℂ) 1 × Circle) : Manifold3.complexUnitSphere :=
  (Manifold3.sphereChart.symm x).1

/-- The parametrisation of the solid torus is injective. -/
theorem sphereTorus_injective : Function.Injective sphereTorus :=
  Subtype.val_injective.comp Manifold3.sphereChart.symm.injective

end Published3.Seifert
