/-
Charts of a surface that straighten a regular level curve, and the fibre charts over them.
-/
import Canon.Lemmas.Skein.Fibred.Charts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Charts that straighten a regular level curve of a surface

Let `φ` be a smooth real function near an interior point `x` of a surface, with `φ x = 0` and
nonzero differential at `x`.  Then there is a chart of the surface around `x`, onto the whole
plane, in which the zero set of `φ` is the line where the first coordinate vanishes
(`Manifold.exists_openPartialHomeomorph_levelSet`): the function `φ`, read in a chart onto the
plane, is completed by a linear form to a local diffeomorphism of the plane (inverse function
theorem), and a small ellipse about the image of `x` is stretched radially to the whole plane,
which does not change the line where the first coordinate vanishes.

Over such a chart the thickened surface has a fibre chart in which the height is the third
coordinate (`Skein.Fibred.exists_isFibreChart_levelSet`).  These are the charts in which a wall
`c × ℝ` over a curve `c` of the surface, locally the zero set of such a function, is the plane
where the first coordinate vanishes.

## Main statements

* `Manifold.exists_continuousLinearEquiv_prod_plane`: a nonzero linear form on the plane is the
  first component of a linear isomorphism of the plane with `ℝ × ℝ`.
* `Manifold.exists_openPartialHomeomorph_levelSet`: the chart of the surface.
* `Skein.Fibred.exists_isFibreChart_height`: fibre charts of the thickened surface, around any
  interior point, in which the height is the third coordinate.
* `Skein.Fibred.exists_isFibreChart_levelSet`: the fibre chart of the thickened surface over a
  chart that straightens a regular level curve.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Manifold

/-- The two coordinates of the plane, as a continuous linear equivalence with `ℝ × ℝ`. -/
def planeProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.piFinTwo ℝ fun _ => ℝ)

/-- The two coordinates of a point of the plane. -/
theorem planeProd_apply (v : EuclideanSpace ℝ (Fin 2)) : planeProd v = (v 0, v 1) :=
  rfl

/-- A nonzero linear form `A` on the plane is the first component of a linear isomorphism of
the plane with `ℝ × ℝ`: the second component is the linear form `v ↦ a₀ v₁ - a₁ v₀`, where
`A v = a₀ v₀ + a₁ v₁`. -/
theorem exists_continuousLinearEquiv_prod_plane {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hA : A ≠ 0) :
    ∃ (l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ),
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) = A.prod l := by
  set a₀ : ℝ := A (EuclideanSpace.single 0 1) with ha₀
  set a₁ : ℝ := A (EuclideanSpace.single 1 1) with ha₁
  have hAv : ∀ v, A v = v 0 * a₀ + v 1 * a₁ := by
    intro v
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    a₀ • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
      a₁ • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) with hl
  have hlv : ∀ v, l v = a₀ * v 1 - a₁ * v 0 := fun v => rfl
  have hpos : a₀ ^ 2 + a₁ ^ 2 ≠ 0 := by
    intro h
    have h0 : a₀ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁]
    have h1 : a₁ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁]
    apply hA
    ext v
    rw [hAv, h0, h1]
    simp
  have hinj : Function.Injective (A.prod l : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : A v = 0 := congrArg Prod.fst hv
    have h2 : l v = 0 := congrArg Prod.snd hv
    rw [hAv] at h1
    rw [hlv] at h2
    have hv0 : v 0 = 0 := by
      have h : (a₀ ^ 2 + a₁ ^ 2) * v 0 = 0 := by linear_combination a₀ * h1 - a₁ * h2
      exact (mul_eq_zero.1 h).resolve_left hpos
    have hv1 : v 1 = 0 := by
      have h : (a₀ ^ 2 + a₁ ^ 2) * v 1 = 0 := by linear_combination a₁ * h1 + a₀ * h2
      exact (mul_eq_zero.1 h).resolve_left hpos
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ (ℝ × ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self]
  refine ⟨l, (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  ext v : 1
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Charts that straighten a regular level curve.**  Let `x` be an interior point of a
surface, and `φ` a real function, smooth on a neighbourhood `U` of `x`, with `φ x = 0` and with
nonzero differential at `x`.  Then there is a chart of the surface onto the whole plane, with
domain inside `U` and consisting of interior points, smooth with smooth inverse, which sends
`x` to the origin and in which the zero set of `φ` is the line where the first coordinate
vanishes. -/
theorem exists_openPartialHomeomorph_levelSet (hE : Module.finrank ℝ E = 2) {x : M}
    (hx : I.IsInteriorPoint x) {U : Set M} (hU : U ∈ 𝓝 x) {φ : M → ℝ}
    (hφ : ContMDiffOn I 𝓘(ℝ) ∞ φ U) (hφx : φ x = 0) (hd : mfderiv I 𝓘(ℝ) φ x ≠ 0) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)), x ∈ e.source ∧ e x = 0 ∧
      e.source ⊆ U ∧ e.target = univ ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ e.symm ∧
      (∀ y ∈ e.source, I.IsInteriorPoint y) ∧ ∀ y ∈ e.source, (φ y = 0 ↔ e y 0 = 0) := by
  obtain ⟨L₀⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, hE])
  obtain ⟨e₀, hxe₀, he₀x, he₀U, he₀t, he₀s, he₀symm, he₀int⟩ :=
    exists_openPartialHomeomorph_of_isInteriorPoint L₀ hx hU
  have hmt : ∀ v, v ∈ e₀.target := fun v => by
    rw [he₀t]
    exact mem_univ v
  have hsrc : ∀ v, e₀.symm v ∈ e₀.source := fun v => e₀.map_target (hmt v)
  have hsymm0 : e₀.symm 0 = x := by rw [← he₀x, e₀.left_inv hxe₀]
  -- the function read in the chart
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => φ (e₀.symm v) with hg_def
  have hg : ContDiff ℝ ∞ g :=
    contMDiff_iff_contDiff.1 (hφ.comp_contMDiff he₀symm fun v => he₀U (hsrc v))
  have hg0 : g 0 = 0 := by
    show φ (e₀.symm 0) = 0
    rw [hsymm0, hφx]
  -- its derivative at the origin is not zero
  have hA : fderiv ℝ g 0 ≠ 0 := by
    intro hA0
    have hd' : mfderiv I 𝓘(ℝ) φ (e₀.symm 0) ≠ 0 := by
      rw [hsymm0]
      exact hd
    have hφd : MDifferentiableAt I 𝓘(ℝ) φ (e₀.symm 0) := by
      rw [hsymm0]
      exact (hφ.contMDiffAt hU).mdifferentiableAt (by simp)
    have hsd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I e₀.symm 0 :=
      (he₀symm 0).mdifferentiableAt (by simp)
    have hed : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₀ (e₀.symm 0) :=
      (he₀s.contMDiffAt (e₀.open_source.mem_nhds (hsrc 0))).mdifferentiableAt (by simp)
    have hbij := Skein.Fibred.bijective_mfderiv_of_leftInverse (I := I)
      (by rw [finrank_euclideanSpace_fin, hE]) hsd hed (fun q => e₀.right_inv (hmt q))
    have hcomp := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2)) hφd hsd
    have hg' : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) (φ ∘ e₀.symm) 0 = 0 := by
      rw [mfderiv_eq_fderiv]
      exact hA0
    rw [hg'] at hcomp
    apply hd'
    ext w
    obtain ⟨v, rfl⟩ := hbij.2 w
    exact (DFunLike.congr_fun hcomp v).symm
  -- completion to a local diffeomorphism of the plane
  obtain ⟨l, L, hL⟩ := exists_continuousLinearEquiv_prod_plane hA
  set G : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v => (g v, l v) with hG_def
  have hG : ContDiff ℝ ∞ G := hg.prodMk l.contDiff
  have hGd : HasFDerivAt G (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) 0 := by
    rw [hL]
    exact ((hg.differentiable (by simp)) 0).hasFDerivAt.prodMk l.hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let Γ₀ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) :=
    hG.contDiffAt.toOpenPartialHomeomorph G hGd hn
  let W : Set (EuclideanSpace ℝ (Fin 2)) := Γ₀.source ∩ fderiv ℝ G ⁻¹'
    range ((↑) : (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)
  have hWopen : IsOpen W :=
    Γ₀.open_source.inter ((hG.continuous_fderiv (by simp)).isOpen_preimage _
      ContinuousLinearEquiv.isOpen)
  have h0W : (0 : EuclideanSpace ℝ (Fin 2)) ∈ W :=
    ⟨hG.contDiffAt.mem_toOpenPartialHomeomorph_source hGd hn, L, hGd.fderiv.symm⟩
  let Γ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) := Γ₀.restrOpen W hWopen
  have hΓsrc : Γ.source = W := by
    simp only [Γ, OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr inter_subset_left
  have hΓsymm : ContDiffOn ℝ ∞ Γ.symm Γ.target := by
    intro y hy
    have hy' : Γ.symm y ∈ W := hΓsrc ▸ Γ.map_target hy
    obtain ⟨f', hf'⟩ := hy'.2
    have hd' : HasFDerivAt Γ (f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) (Γ.symm y) := by
      rw [hf']
      exact ((hG.differentiable (by simp)) _).hasFDerivAt
    exact (Γ.contDiffAt_symm hy hd' hG.contDiffAt).contDiffWithinAt
  have h0Γ : Γ 0 = 0 := by
    show G 0 = 0
    rw [hG_def]
    simp [hg0]
  have h0t : (0 : ℝ × ℝ) ∈ Γ.target := by
    rw [← h0Γ]
    exact Γ.map_source (hΓsrc ▸ h0W)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Γ.open_target.mem_nhds h0t)
  -- a radial compression of the plane onto a small ellipse inside the target
  set a : ℝ := r / (‖(planeProd : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)‖ + 1) with ha_def
  have hLpos : 0 < ‖(planeProd : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)‖ + 1 := by positivity
  have ha : 0 < a := div_pos hr hLpos
  have har : |a| * ‖(planeProd : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)‖ < r := by
    rw [abs_of_pos ha, ha_def, div_mul_eq_mul_div, div_lt_iff₀ hLpos]
    nlinarith [norm_nonneg (planeProd : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)]
  set β : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) :=
    ellipsoidChart planeProd 0 ha.ne' with hβ
  have hβball : ∀ q, β q ∈ ball (0 : ℝ × ℝ) r := fun q =>
    mem_ball.2 ((dist_ellipsoidChart_le planeProd 0 ha.ne' q).trans_lt har)
  have hβmem : ∀ q, β q ∈ β.target := fun q => β.map_source (mem_univ q)
  have hβt : β.target ⊆ Γ.target := fun y hy => by
    rw [← β.right_inv hy]
    exact hball (hβball _)
  have hβ0 : β 0 = 0 := ellipsoidChart_zero planeProd 0 ha.ne'
  let e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun y => β.symm (Γ (e₀ y))
      invFun := fun q => e₀.symm (Γ.symm (β q))
      source := e₀.source ∩ e₀ ⁻¹' (Γ.source ∩ Γ ⁻¹' β.target)
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun q _ => by
        refine ⟨hsrc _, ?_, ?_⟩
        · show e₀ (e₀.symm (Γ.symm (β q))) ∈ Γ.source
          rw [e₀.right_inv (hmt _)]
          exact Γ.map_target (hβt (hβmem q))
        · show Γ (e₀ (e₀.symm (Γ.symm (β q)))) ∈ β.target
          rw [e₀.right_inv (hmt _), Γ.right_inv (hβt (hβmem q))]
          exact hβmem q
      left_inv' := fun y hy => by
        rw [β.right_inv hy.2.2, Γ.left_inv hy.2.1, e₀.left_inv hy.1]
      right_inv' := fun q _ => by
        rw [e₀.right_inv (hmt _), Γ.right_inv (hβt (hβmem q)), β.left_inv (mem_univ q)]
      open_source := e₀.continuousOn.isOpen_inter_preimage e₀.open_source
        (Γ.continuousOn.isOpen_inter_preimage Γ.open_source β.open_target)
      open_target := isOpen_univ
      continuousOn_toFun := β.symm.continuousOn.comp
        (Γ.continuousOn.comp (e₀.continuousOn.mono inter_subset_left) fun y hy => hy.2.1)
        fun y hy => hy.2.2
      continuousOn_invFun := e₀.symm.continuousOn.comp
        (Γ.symm.continuousOn.comp (β.continuousOn.mono (subset_univ _))
          fun q _ => hβt (hβmem q)) fun q _ => hmt _ }
  have hxs : x ∈ e.source := by
    refine ⟨hxe₀, ?_, ?_⟩
    · show e₀ x ∈ Γ.source
      rw [he₀x, hΓsrc]
      exact h0W
    · show Γ (e₀ x) ∈ β.target
      rw [he₀x, h0Γ, ← hβ0]
      exact hβmem 0
  refine ⟨e, hxs, ?_, fun y hy => he₀U hy.1, rfl, ?_, ?_, fun y hy => he₀int y hy.1, ?_⟩
  · change β.symm (Γ (e₀ x)) = 0
    rw [he₀x, h0Γ]
    conv_lhs => rw [← hβ0]
    exact β.left_inv (mem_univ 0)
  · have h1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e₀ e.source :=
      he₀s.mono fun y hy => hy.1
    have h2 : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => G (e₀ y)) e.source :=
      hG.contMDiff.comp_contMDiffOn h1
    exact (contDiffOn_ellipsoidChart_symm planeProd 0 ha.ne').contMDiffOn.comp h2
      fun y hy => hy.2.2
  · have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ) ∞ β :=
      (contDiff_ellipsoidChart planeProd 0 ha.ne').contMDiff
    have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        fun q => Γ.symm (β q) :=
      hΓsymm.contMDiffOn.comp_contMDiff h1 fun q => hβt (hβmem q)
    exact he₀symm.comp h2
  · intro y hy
    set q : EuclideanSpace ℝ (Fin 2) := β.symm (Γ (e₀ y)) with hq
    have h1 : β q = G (e₀ y) := β.right_inv hy.2.2
    have h2 : (β q).1 = a * ((√(1 + ‖q‖ ^ 2))⁻¹ * q 0) := by
      rw [hβ, ellipsoidChart_apply, OpenPartialHomeomorph.univUnitBall_apply, planeProd_apply]
      simp
    have h3 : (G (e₀ y)).1 = φ y := by
      show φ (e₀.symm (e₀ y)) = φ y
      rw [e₀.left_inv hy.1]
    have h4 : φ y = a * ((√(1 + ‖q‖ ^ 2))⁻¹ * q 0) := by rw [← h3, ← h1, h2]
    have hpos : 0 < (√(1 + ‖q‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    show φ y = 0 ↔ q 0 = 0
    rw [h4]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h ha.ne'
      · exact (mul_eq_zero.1 h).resolve_left hpos.ne'
    · intro h
      rw [h, mul_zero, mul_zero]

end Manifold

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- **Fibre charts with the height as third coordinate.**  Around an interior point `x` of the
oriented surface `F`, and inside any neighbourhood `U` of `x`, there is a chart `e` of `F` onto
the plane, sending `x` to the origin, and a fibre chart `ψ` of the thickened surface `F × ℝ`
over `e` in which the height of a point is its third coordinate. -/
theorem exists_isFibreChart_height (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) {x : F} (hx : I.IsInteriorPoint x) {U : Set F}
    (hU : U ∈ 𝓝 x) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ),
      IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ ∧
        (∀ q, (ψ q).2 = q 2) ∧ x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ U := by
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, hE])
  obtain ⟨e, hxe, hex, heU, het, hes, hesymm, heint⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L hx hU
  rcases isFibreChart_fst_or_isFibreChart_mirror hE o het hes hesymm heint with h | h
  · exact ⟨e, _, h, fun q => rfl, hxe, hex, heU⟩
  · refine ⟨_, _, h, fun q => ?_, hxe, ?_, heU⟩
    · show (crossingMirror q) 2 = q 2
      rw [crossingMirror_apply]
      simp
    · show planeMirror (e x) = 0
      rw [hex]
      ext i
      fin_cases i <;> simp [planeMirror]

/-- **Fibre charts that straighten a wall.**  Let `x` be an interior point of the oriented
surface `F`, and `φ` a real function, smooth on a neighbourhood `U` of `x`, with `φ x = 0` and
with nonzero differential at `x`.  Then the thickened surface `F × ℝ` has a fibre chart `ψ` over
a chart `e` of `F` around `x`, sending `x` to the origin and with domain inside `U`, such that
the height of a point is its third coordinate and the zero set of `φ` is the line where the
first coordinate of `e` vanishes: the part of the wall `{φ = 0} × ℝ` over the domain of `e` is
the plane where the first coordinate of `ψ` vanishes. -/
theorem exists_isFibreChart_levelSet (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) {x : F} (hx : I.IsInteriorPoint x) {U : Set F}
    (hU : U ∈ 𝓝 x) {φ : F → ℝ} (hφ : ContMDiffOn I 𝓘(ℝ) ∞ φ U) (hφx : φ x = 0)
    (hd : mfderiv I 𝓘(ℝ) φ x ≠ 0) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ),
      IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ ∧
        (∀ q, (ψ q).2 = q 2) ∧ x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ U ∧
        ∀ y ∈ e.source, (φ y = 0 ↔ e y 0 = 0) := by
  obtain ⟨e, hxe, hex, heU, het, hes, hesymm, heint, hwall⟩ :=
    Manifold.exists_openPartialHomeomorph_levelSet hE hx hU hφ hφx hd
  rcases isFibreChart_fst_or_isFibreChart_mirror hE o het hes hesymm heint with h | h
  · exact ⟨e, _, h, fun q => rfl, hxe, hex, heU, hwall⟩
  · refine ⟨_, _, h, fun q => ?_, hxe, ?_, heU, fun y hy => ?_⟩
    · show (crossingMirror q) 2 = q 2
      rw [crossingMirror_apply]
      simp
    · show planeMirror (e x) = 0
      rw [hex]
      ext i
      fin_cases i <;> simp [planeMirror]
    · have h1 : (e.transHomeomorph planeMirror) y 0 = -e y 0 := by
        show (planeMirror (e y)) 0 = -e y 0
        simp [planeMirror]
      rw [h1, neg_eq_zero]
      exact hwall y hy

end Skein.Fibred
