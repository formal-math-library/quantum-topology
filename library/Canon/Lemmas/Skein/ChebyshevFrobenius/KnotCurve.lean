/-
Chebyshev-Frobenius homomorphisms on the loops of a surface given as knots.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.InteriorGenerators
import Canon.Lemmas.Skein.CurveClassPush

/-!
# Chebyshev-Frobenius homomorphisms and loops

A simple loop of a surface given as a knot, possibly touching the boundary, is sent by a
Chebyshev-Frobenius map of degree `N` to `T_N` of its class, and a homomorphism of algebras with
these values on the loops of the interior is equal to every Chebyshev-Frobenius homomorphism.

## Main results

* `Skein.IsChebyshevFrobenius.map_curveClass_carrier`: the value on a loop.
* `Skein.KCF.algHom_eq_of_isChebyshevFrobenius_of_carrier`: uniqueness from the values on loops.
-/

open scoped Manifold ContDiff
open Set Polynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A knot is the image of an injective map of the circle that is smooth and regular as a
function of the angle. -/
theorem exists_circle_of_knot (K : Knot.Link I F 1) :
    ∃ γ : C(Circle, F), Function.Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      range γ = K.carrier := by
  obtain ⟨γ, hγ⟩ := exists_circle_comp_exp_eq (K.contMDiff 0).continuous (K.periodic 0)
  have hfun : (fun t : ℝ => γ (Circle.exp t)) = K 0 := funext hγ
  refine ⟨γ, fun z w h => ?_, hfun ▸ K.contMDiff 0, fun t => ?_, ?_⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective w
    rw [hγ, hγ] at h
    obtain ⟨k, hk⟩ := (K.injective h).2
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  · rw [hfun]
    exact K.mfderiv_ne_zero 0 t
  · refine Subset.antisymm ?_ (fun x hx => ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact mem_iUnion.2 ⟨0, θ, (hγ θ).symm⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      rw [Subsingleton.elim i 0]
      exact ⟨Circle.exp t, hγ t⟩

omit [FiniteDimensional ℝ E] in
/-- An injective map of the circle, smooth and regular as a function of the angle, is a knot. -/
theorem exists_knot_of_circle (γ : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    ∃ K : Knot.Link I F 1, K.carrier = range γ ∧ ∀ t, K 0 t = γ (Circle.exp t) := by
  refine ⟨{ toFun := fun _ t => γ (Circle.exp t)
            contMDiff' := fun _ => hsm
            periodic' := fun _ t => by simp only [Circle.exp_add_two_pi]
            mfderiv_ne_zero' := fun _ => himm
            injective' := fun i j s t h => ?_ }, ?_, fun t => rfl⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hinj h)
    exact ⟨Subsingleton.elim i j, k, by linarith⟩
  · refine Subset.antisymm (iUnion_subset fun _ => ?_) ?_
    · rintro _ ⟨t, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨z, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact mem_iUnion.2 ⟨0, θ, rfl⟩

variable {R : Type*} [CommRing R]

/-- **A Chebyshev-Frobenius map on a loop.**  It sends the class of every simple loop of the
surface, touching the boundary or not, to `T_N` evaluated at the class of the loop. -/
theorem IsChebyshevFrobenius.map_curveClass_carrier {o : Manifold.Orientation I F} {ε ζ : Rˣ}
    {N : ℕ}
    {Ch : SkeinModule (thickenedOrientation o) R ε →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    (h : IsChebyshevFrobenius N Ch) (K : Knot.Link I F 1) :
    Ch (curveClass o R ε K.carrier) =
      aeval (curveClass o R ζ K.carrier) (Chebyshev.C R N) := by
  obtain ⟨Φ, hΦ⟩ := exists_isInwardPush_link K
  obtain ⟨K', hK', hint⟩ := hΦ.exists_link_image K
  obtain ⟨γ, hinj, hsm, himm, hrange⟩ := exists_circle_of_knot K'
  have hγint : ∀ z, I.IsInteriorPoint (γ z) := fun z => by
    have hz : γ z ∈ K'.carrier := hrange ▸ mem_range_self z
    obtain ⟨i, t, hit⟩ := mem_iUnion.1 hz
    exact hit ▸ hint i t
  rw [curveClass_eq_curveClass_image o R ε K hΦ, curveClass_eq_curveClass_image o R ζ K hΦ,
    ← hK', ← hrange]
  exact h.map_curveClass γ hinj hsm himm hγint

namespace KCF

/-- **Uniqueness from the values on loops.**  A homomorphism of skein algebras that sends the
class of every simple loop in the interior of the surface to `T_N` of its class is equal to every
Chebyshev-Frobenius homomorphism of degree `N` between these algebras. -/
theorem algHom_eq_of_isChebyshevFrobenius_of_carrier (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I F} {ε ζ : Rˣ} {N : ℕ}
    {Ch g : SkeinModule (thickenedOrientation o) R ε →ₐ[R]
      SkeinModule (thickenedOrientation o) R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    (hg : ∀ K : Knot.Link I F 1, (∀ t, I.IsInteriorPoint (K 0 t)) →
      g (curveClass o R ε K.carrier) =
        aeval (curveClass o R ζ K.carrier) (Chebyshev.C R N)) :
    g = Ch := by
  refine algHom_eq_of_isChebyshevFrobenius_of_curveClass hE hCh fun γ hinj hsm himm hint => ?_
  obtain ⟨K, hK, hK0⟩ := exists_knot_of_circle γ hinj hsm himm
  rw [← hK]
  exact hg K fun t => hK0 t ▸ hint _

end KCF

end Skein
