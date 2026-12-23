import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi

/-!
# The flat torus as a power of the circle

The flat torus `ℝᵈ / ℤᵈ` is identified with the product of `d` unit circles, with the product
model, by `[x] ↦ (exp (2 π i x_j))_j`.

## Main definitions and results

* `Manifold.FlatTorus.piCircle`: the diffeomorphism, with `Manifold.FlatTorus.piCircle_proj`.
* `Manifold.FlatTorus.contMDiff_of_comp_proj`: a map out of the torus is smooth when its
  composite with the projection is.
-/

open scoped Manifold ContDiff
open Set Filter Real

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- A map out of the torus is smooth when its composite with the projection is. -/
theorem contMDiff_of_comp_proj {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {f : FlatTorus d → P}
    (hf : ContMDiff (𝓡 d) J ∞ (f ∘ proj)) : ContMDiff (𝓡 d) J ∞ f := by
  intro q
  obtain ⟨x, rfl⟩ := proj_surjective q
  have hp := isLocalDiffeomorph_proj (d := d) ∞ x
  refine ((hf _).comp (proj x) hp.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hp.localInverse_eventuallyEq_right] with y hy
  exact (congrArg f hy).symm

/-- The circles under the coordinates of a point of the torus. -/
def toPiCircle (q : FlatTorus d) : Fin d → Circle := fun i => AddCircle.toCircle (q i)

/-- The circles under the class of a point of `ℝᵈ`. -/
theorem toPiCircle_proj (x : EuclideanSpace ℝ (Fin d)) :
    toPiCircle (proj x) = fun i => Circle.exp (2 * π * x i) := by
  funext i
  change AddCircle.toCircle ((x i : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]

/-- The circles determine the point of the torus, and every family of circle points occurs. -/
theorem bijective_toPiCircle : Function.Bijective (toPiCircle (d := d)) := by
  refine ⟨fun q q' h => funext fun i => AddCircle.injective_toCircle one_ne_zero (congrFun h i),
    fun z => ?_⟩
  choose t ht using fun i => Circle.exp_surjective (z i)
  refine ⟨proj (WithLp.toLp 2 fun i => t i / (2 * π)), ?_⟩
  rw [toPiCircle_proj]
  funext i
  rw [← ht i]
  exact congrArg Circle.exp (mul_div_cancel₀ (t i) (by positivity))

/-- The map to the circles is smooth. -/
theorem contMDiff_toPiCircle :
    ContMDiff (𝓡 d) (ModelWithCorners.pi fun _ : Fin d => 𝓡 1) ∞ (toPiCircle (d := d)) := by
  refine contMDiff_of_comp_proj ?_
  rw [show toPiCircle (d := d) ∘ proj = _ from funext toPiCircle_proj]
  exact contMDiff_pi _ fun i => (isLocalDiffeomorph_circleExp_mul (n := ∞)
    Real.two_pi_pos.ne').contMDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff

/-- **The torus `ℝᵈ / ℤᵈ` is the product of `d` circles.** -/
def piCircle :
    FlatTorus d ≃ₘ^∞⟮𝓡 d, ModelWithCorners.pi fun _ : Fin d => 𝓡 1⟯ (Fin d → Circle) where
  toEquiv := Equiv.ofBijective toPiCircle bijective_toPiCircle
  contMDiff_toFun := contMDiff_toPiCircle
  contMDiff_invFun := by
    intro z
    choose t ht using fun i => Circle.exp_surjective (z i)
    have hexp : ∀ i, Circle.exp (2 * π * (t i / (2 * π))) = z i := fun i => by
      rw [mul_div_cancel₀ (t i) (by positivity), ht i]
    have h := fun i =>
      isLocalDiffeomorph_circleExp_mul (n := ∞) Real.two_pi_pos.ne' (t i / (2 * π))
    have hG : ContMDiffAt (ModelWithCorners.pi fun _ : Fin d => 𝓡 1) (𝓡 d) ∞
        (fun w : Fin d → Circle =>
          (EuclideanSpace.equiv (Fin d) ℝ).symm fun i => (h i).localInverse (w i)) z := by
      refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.contMDiff.contMDiffAt.comp z
        (contMDiffAt_pi_space.2 fun i => ?_)
      refine ContMDiffAt.comp z ?_
        (contMDiff_pi_apply (M := fun _ : Fin d => Circle) (fun _ : Fin d => 𝓡 1) i).contMDiffAt
      rw [← hexp i]
      exact (h i).localInverse_contMDiffAt
    refine ((contMDiff_proj ∞).contMDiffAt.comp z hG).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ w in nhds z, ∀ i, Circle.exp (2 * π * (h i).localInverse (w i)) = w i :=
      eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually
        (hexp i ▸ (h i).localInverse_eventuallyEq_right)
    filter_upwards [hev] with w hw
    refine bijective_toPiCircle.1 ?_
    rw [Equiv.ofBijective_apply_symm_apply toPiCircle, Function.comp_apply, toPiCircle_proj]
    exact funext fun i => (hw i).symm

/-- The diffeomorphism on the class of a point of `ℝᵈ`. -/
theorem piCircle_proj (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    piCircle (proj x) i = Circle.exp (2 * π * x i) :=
  congrFun (toPiCircle_proj x) i

end Manifold.FlatTorus
