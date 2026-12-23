/-
The fundamental group of the bundle of nonzero tangent vectors of a surface with a global chart:
a central extension of the fundamental group of the surface by the integers.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold.PuncturedTangentProduct

/-!
# The central extension for nonzero tangent vectors in a global chart

Let `M` be a surface with a global chart in the complex plane.  The foot point and the direction
form a homotopy equivalence from the bundle of nonzero tangent vectors of `M` to the product of
`M` with the circle, so the fundamental group of the bundle is the product of the fundamental
group of `M` and an infinite cyclic group.  This file states the result as an exact sequence
`0 → ℤ → π₁(T′M) → π₁(M) → 0` with central kernel, and identifies the generator of the kernel as
the class of the circle of the vectors `e^{2πit} w` at the base point `(x, w)`.

## Main definitions and results

* `Manifold.PuncturedTangentBundle.fibreLoop v₀`: the loop `t ↦ (x, e^{2πit} w)` at `v₀ = (x, w)`.
* `Manifold.PuncturedTangentBundle.projDirectionMulEquiv v₀`: the isomorphism of the fundamental
  group of the bundle with the product of the fundamental groups of `M` and of the circle.
* `Manifold.PuncturedTangentBundle.exists_fibre_monoidHom`: the central extension.
* `Manifold.PuncturedTangentBundle.fibreLoop_zpow_eq_one`,
  `Manifold.PuncturedTangentBundle.map_proj_eq_one_iff`,
  `Manifold.PuncturedTangentBundle.mul_fibreLoop_comm`: the same in terms of the class of the loop
  `fibreLoop v₀`, which has infinite order, generates the kernel of the projection and is central.
-/

open scoped Manifold
open Real

noncomputable section

namespace Manifold.PuncturedTangentBundle

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ ℂ H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [HasGlobalChart H M]

omit [IsManifold I 1 M] [HasGlobalChart H M] in
/-- The vector `e^{2πit} w` is not zero when `w` is not. -/
theorem exp_mul_vector_ne_zero (v₀ : PuncturedTangentBundle I M) (t : ℝ) :
    Complex.exp (2 * π * t * Complex.I) * vector v₀ ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (vector_ne_zero v₀)

/-- The loop of nonzero tangent vectors at the foot point of `v₀ = (x, w)` formed by the vectors
`e^{2πit} w`, for `t` from `0` to `1`: the vector `w` turned once counterclockwise. -/
def fibreLoop (v₀ : PuncturedTangentBundle I M) : Path v₀ v₀ where
  toFun t := ⟨⟨proj v₀, Complex.exp (2 * π * t * Complex.I) * vector v₀⟩,
    exp_mul_vector_ne_zero v₀ t⟩
  continuous_toFun := continuous_mk continuous_const (by fun_prop) _
  source' := by
    apply Subtype.ext
    simp only [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      one_mul]
    rfl
  target' := by
    apply Subtype.ext
    simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, one_mul]
    rfl

/-- The vectors of the loop `fibreLoop v₀`. -/
theorem fibreLoop_apply (v₀ : PuncturedTangentBundle I M) (t : unitInterval) :
    (fibreLoop v₀ t).1 = ⟨proj v₀, Complex.exp (2 * π * t * Complex.I) * vector v₀⟩ :=
  rfl

/-- The foot point of the loop `fibreLoop v₀` does not move. -/
theorem proj_fibreLoop (v₀ : PuncturedTangentBundle I M) (t : unitInterval) :
    proj (fibreLoop v₀ t) = proj v₀ :=
  rfl

/-- The direction of the loop `fibreLoop v₀` turns once counterclockwise from the direction of
`v₀`. -/
theorem direction_fibreLoop (v₀ : PuncturedTangentBundle I M) (t : unitInterval) :
    direction I M (fibreLoop v₀ t) =
      Circle.exp (Complex.arg (direction I M v₀ : ℂ) + 2 * π * t) := by
  apply Circle.ext
  rw [Circle.exp_add, Circle.coe_mul, Circle.exp_arg, Circle.coe_exp, coe_direction,
    coe_direction]
  show Complex.exp (2 * π * t * Complex.I) * vector v₀ /
      ((‖Complex.exp (2 * π * t * Complex.I) * vector v₀‖ : ℝ) : ℂ) = _
  have h1 : ‖Complex.exp (2 * π * t * Complex.I)‖ = 1 := by
    have h : (2 * π * t * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h1, one_mul]
  push_cast
  ring

variable (I M) in
/-- The isomorphism of the fundamental group of the bundle of nonzero tangent vectors of a surface
with a global chart in the complex plane with the product of the fundamental group of the surface
and the fundamental group of the circle, induced by the foot point and the direction. -/
def projDirectionMulEquiv (v₀ : PuncturedTangentBundle I M) :
    FundamentalGroup (PuncturedTangentBundle I M) v₀ ≃*
      FundamentalGroup M (proj v₀) × FundamentalGroup Circle (direction I M v₀) :=
  (FundamentalGroup.mulEquivOfHomotopyEquiv (projDirectionHomotopyEquiv I M) v₀).trans
    (FundamentalGroup.prodMulEquiv (proj v₀) (direction I M v₀))

/-- The components of `projDirectionMulEquiv` are the maps induced by the projection and by the
direction. -/
theorem projDirectionMulEquiv_apply (v₀ : PuncturedTangentBundle I M)
    (g : FundamentalGroup (PuncturedTangentBundle I M) v₀) :
    projDirectionMulEquiv I M v₀ g =
      (FundamentalGroup.map proj v₀ g, FundamentalGroup.map (direction I M) v₀ g) := by
  induction g using Quotient.inductionOn with
  | _ γ => rfl

/-- The class of the loop `fibreLoop v₀` has trivial foot point class, and its direction is the
generator of the fundamental group of the circle. -/
theorem projDirectionMulEquiv_fibreLoop (v₀ : PuncturedTangentBundle I M) :
    projDirectionMulEquiv I M v₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fibreLoop v₀))) =
      (1, (Circle.fundamentalGroupEquiv (direction I M v₀)).symm (Multiplicative.ofAdd 1)) := by
  rw [projDirectionMulEquiv_apply]
  refine Prod.ext ?_ ?_
  · show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((fibreLoop v₀).map proj.continuous)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (proj v₀)))
    congr 2
  · rw [MulEquiv.eq_symm_apply]
    show Circle.fundamentalGroupEquiv (direction I M v₀)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((fibreLoop v₀).map (direction I M).continuous))) = Multiplicative.ofAdd 1
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun t => Complex.arg (direction I M v₀ : ℂ) + 2 * π * t, by fun_prop⟩
      (fun t => (direction_fibreLoop v₀ t).symm) 1).2 ?_
    simp

/-- **The central extension.**  For a surface `M` with a global chart in the complex plane and a
nonzero tangent vector `v₀ = (x, w)`, the integers map isomorphically onto the kernel of the map
induced on fundamental groups by the projection of the bundle of nonzero tangent vectors to `M`;
this kernel is central, and the image of `1` is the class of the loop `t ↦ (x, e^{2πit} w)`. -/
theorem exists_fibre_monoidHom (v₀ : PuncturedTangentBundle I M) :
    ∃ f : Multiplicative ℤ →* FundamentalGroup (PuncturedTangentBundle I M) v₀,
      Function.Injective f ∧ f.range = (FundamentalGroup.map proj v₀).ker ∧
      f.range ≤ Subgroup.center (FundamentalGroup (PuncturedTangentBundle I M) v₀) ∧
      f (Multiplicative.ofAdd 1) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fibreLoop v₀)) := by
  set Φ := projDirectionMulEquiv I M v₀ with hΦ
  set w := Circle.fundamentalGroupEquiv (direction I M v₀) with hw
  let f : Multiplicative ℤ →* FundamentalGroup (PuncturedTangentBundle I M) v₀ :=
    Φ.symm.toMonoidHom.comp
      ((MonoidHom.inr (FundamentalGroup M (proj v₀))
        (FundamentalGroup Circle (direction I M v₀))).comp w.symm.toMonoidHom)
  have hf : ∀ n, Φ (f n) = (1, w.symm n) := fun n => by
    show Φ (Φ.symm (1, w.symm n)) = _
    rw [MulEquiv.apply_symm_apply]
  refine ⟨f, fun m n h => ?_, ?_, ?_, ?_⟩
  · have h1 := congrArg Φ h
    rw [hf, hf] at h1
    exact w.symm.injective (congrArg Prod.snd h1)
  · ext g
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨n, rfl⟩
      have h1 := congrArg Prod.fst (hf n)
      rw [hΦ, projDirectionMulEquiv_apply] at h1
      exact h1
    · intro hg
      refine ⟨w (Φ g).2, Φ.injective ?_⟩
      rw [hf, MulEquiv.symm_apply_apply]
      refine Prod.ext ?_ rfl
      rw [hΦ, projDirectionMulEquiv_apply]
      exact hg.symm
  · rintro g ⟨n, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro h
    apply Φ.injective
    rw [map_mul, map_mul, hf]
    refine Prod.ext (by simp) ?_
    show (Φ h).2 * w.symm n = w.symm n * (Φ h).2
    apply w.injective
    rw [map_mul, map_mul, mul_comm]
  · apply Φ.injective
    rw [hf, hΦ, projDirectionMulEquiv_fibreLoop]

/-- The class of the loop `fibreLoop v₀` has infinite order. -/
theorem fibreLoop_zpow_eq_one (v₀ : PuncturedTangentBundle I M) {n : ℤ}
    (h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fibreLoop v₀)) ^ n = 1) :
    n = 0 := by
  obtain ⟨f, hinj, -, -, hf⟩ := exists_fibre_monoidHom v₀
  rw [← hf, ← map_zpow, ← map_one f] at h
  have h1 := hinj h
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at h1
  exact h1

/-- Exactness at the fundamental group of the bundle: a class of loops of nonzero tangent vectors
has trivial foot point class exactly when it is a power of the class of the loop `fibreLoop v₀`. -/
theorem map_proj_eq_one_iff (v₀ : PuncturedTangentBundle I M)
    (g : FundamentalGroup (PuncturedTangentBundle I M) v₀) :
    FundamentalGroup.map proj v₀ g = 1 ↔
      ∃ n : ℤ, g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fibreLoop v₀)) ^ n := by
  obtain ⟨f, -, hker, -, hf⟩ := exists_fibre_monoidHom v₀
  rw [← MonoidHom.mem_ker, ← hker, MonoidHom.mem_range, ← hf]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨Multiplicative.toAdd m, ?_⟩
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  · rintro ⟨n, rfl⟩
    exact ⟨Multiplicative.ofAdd 1 ^ n, map_zpow f _ n⟩

/-- The class of the loop `fibreLoop v₀` is central in the fundamental group of the bundle. -/
theorem mul_fibreLoop_comm (v₀ : PuncturedTangentBundle I M)
    (g : FundamentalGroup (PuncturedTangentBundle I M) v₀) :
    g * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fibreLoop v₀)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fibreLoop v₀)) * g := by
  obtain ⟨f, -, -, hcen, hf⟩ := exists_fibre_monoidHom v₀
  rw [← hf]
  exact Subgroup.mem_center_iff.1 (hcen ⟨_, rfl⟩) g

end Manifold.PuncturedTangentBundle
