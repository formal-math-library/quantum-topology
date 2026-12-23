import Canon.Models.TangleStacking.SquareBoundary
import Canon.Models.TangleStacking.StackingUnique

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- Two points of the circle with the same argument are equal. -/
theorem circle_eq_of_arg_eq {u v : Circle} (h : Complex.arg (u : ℂ) = Complex.arg (v : ℂ)) :
    u = v := by
  apply Circle.ext
  apply Complex.ext_norm_arg
  · simp only [Circle.norm_coe]
  · exact h

/-- A homeomorphism of the annulus maps the open annulus into itself. -/
theorem side_mem_Ioo_apply (ρ : Circle × I ≃ₜ Circle × I) {p : Circle × I}
    (hp : (p.2 : ℝ) ∈ Ioo 0 1) : ((ρ p).2 : ℝ) ∈ Ioo 0 1 := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective p.1
  set w₀ : Circle := (ρ p).1
  set R : ℝ × ℝ → Circle × I := fun x => ρ (Circle.exp x.1, projIcc 0 1 zero_le_one x.2)
    with hRdef
  have hR : Continuous R := ρ.continuous.comp ((Circle.exp.continuous.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))
  set u : ℝ × ℝ → ℂ := fun x => ((w₀⁻¹ * (R x).1 : Circle) : ℂ) with hudef
  have hu : Continuous u := continuous_subtype_val.comp
    (continuous_const.mul (continuous_fst.comp hR))
  set f : ℝ × ℝ → ℝ × ℝ := fun x => (Complex.arg (u x), ((R x).2 : ℝ)) with hfdef
  set U : Set (ℝ × ℝ) := (Ioo (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2) ×ˢ Ioo 0 1) ∩
    u ⁻¹' Complex.slitPlane with hUdef
  have hUo : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).inter
    (Complex.isOpen_slitPlane.preimage hu)
  have hx₀ : (θ₀, (p.2 : ℝ)) ∈ U := by
    refine ⟨⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hp⟩, ?_⟩
    show u (θ₀, (p.2 : ℝ)) ∈ Complex.slitPlane
    have : R (θ₀, (p.2 : ℝ)) = ρ p := by
      simp only [hRdef, hθ₀, projIcc_val]
    simp only [hudef, this, w₀, inv_mul_cancel, Circle.coe_one]
    exact Complex.one_mem_slitPlane
  have hcont : ContinuousOn f U := by
    refine ContinuousOn.prodMk (fun x hx => ?_) ?_
    · exact ((Complex.continuousAt_arg hx.2).comp hu.continuousAt).continuousWithinAt
    · exact (continuous_subtype_val.comp (continuous_snd.comp hR)).continuousOn
  have hval : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → ((projIcc 0 1 zero_le_one y : I) : ℝ) = y :=
    fun hy => by rw [projIcc_of_mem _ (Ioo_subset_Icc_self hy)]
  have hinj : InjOn f U := by
    intro x hx y hy hxy
    simp only [hfdef, Prod.mk.injEq] at hxy
    have hcirc : w₀⁻¹ * (R x).1 = w₀⁻¹ * (R y).1 := circle_eq_of_arg_eq hxy.1
    have h1 : (R x).1 = (R y).1 := mul_left_cancel hcirc
    have h2 : (R x).2 = (R y).2 := Subtype.ext hxy.2
    have hRxy : R x = R y := Prod.ext h1 h2
    have hpre := ρ.injective hRxy
    simp only [Prod.mk.injEq] at hpre
    have e2 := congrArg Subtype.val hpre.2
    rw [hval hx.1.2, hval hy.1.2] at e2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hpre.1
    have hb1 := hx.1.1
    have hb2 := hy.1.1
    have hlt : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
    have hm0 : m = 0 := by
      rw [abs_mul, abs_of_pos (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)] at hlt
      have : |(m : ℝ)| < 1 := by
        have hpi := Real.pi_pos
        nlinarith [abs_nonneg (m : ℝ)]
      have : |m| < 1 := by exact_mod_cast this
      have := abs_lt.mp this
      omega
    rw [hm0] at hm
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    exact Prod.ext hm e2
  have hV : IsOpen (f '' U) :=
    InvarianceOfDomain.isOpen_image_of_injOn rfl hUo hcont hinj
  have hsub : f '' U ⊆ univ ×ˢ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨mem_univ _, (R x).2.2⟩
  have hint := interior_maximal hsub hV
  rw [interior_prod_eq, interior_univ, interior_Icc] at hint
  have hmem := (hint ⟨_, hx₀, rfl⟩).2
  have : (R (θ₀, (p.2 : ℝ))).2 = (ρ p).2 := by
    simp only [hRdef, hθ₀, projIcc_val]
  simp only [hfdef, this] at hmem
  exact hmem

/-- A homeomorphism of the annulus keeps the open annulus: `ρ p` is in it exactly when `p` is. -/
theorem side_mem_Ioo_apply_iff (ρ : Circle × I ≃ₜ Circle × I) (p : Circle × I) :
    ((ρ p).2 : ℝ) ∈ Ioo 0 1 ↔ (p.2 : ℝ) ∈ Ioo 0 1 := by
  refine ⟨fun h => ?_, side_mem_Ioo_apply ρ⟩
  have := side_mem_Ioo_apply ρ.symm h
  rwa [Homeomorph.symm_apply_apply] at this

/-- **A homeomorphism of the annulus maps its boundary to its boundary**: the side coordinate of
`ρ p` is `0` or `1` exactly when that of `p` is. -/
theorem side_boundary_apply_iff (ρ : Circle × I ≃ₜ Circle × I) (p : Circle × I) :
    ((ρ p).2 = 0 ∨ (ρ p).2 = 1) ↔ (p.2 = 0 ∨ p.2 = 1) := by
  have h := side_mem_Ioo_apply_iff ρ p
  rw [mem_Ioo_iff_ne, mem_Ioo_iff_ne] at h
  tauto

end TangleStacking
