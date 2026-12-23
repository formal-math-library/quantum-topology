/-
Chebyshev–Frobenius homomorphisms on simple multicurves.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Skein.CurveClassUnionHom

/-!
# Chebyshev–Frobenius homomorphisms on multicurves

On a surface without boundary the class of a simple multicurve is the product of the classes of
its components, so a Chebyshev–Frobenius homomorphism sends it to the product of the values
`T_N(γ_i)`.

## Main results

* `Skein.exists_circles_of_link`: the components of a multicurve as maps of the circle.
* `Skein.IsChebyshevFrobenius.map_curveClass_multicurve`: the value on a multicurve.
-/

open scoped Manifold ContDiff
open Set Polynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- The components of a multicurve are disjoint injective images of the circle, smooth and
regular as functions of the angle. -/
theorem exists_circles_of_link {k : ℕ} (K : Knot.Link I F k) :
    ∃ γ : Fin k → C(Circle, F), (∀ i, Function.Injective (γ i)) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ i (Circle.exp t)) ∧
      (∀ i (t : ℝ), mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0) ∧
      (∀ i, range (γ i) = range (K i)) ∧
      Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := by
  let γ (i : Fin k) : C(Circle, F) := ⟨Manifold.circleDescent (K i),
    (Manifold.contMDiff_circleDescent (K.contMDiff i) (K.periodic i)).continuous⟩
  have h (i) : (fun t : ℝ => γ i (Circle.exp t)) = K i :=
    funext fun t => Manifold.circleDescent_exp (K.periodic i) t
  have hr (i) : range (γ i) = range (K i) := Manifold.range_circleDescent (K.periodic i)
  refine ⟨γ, fun i => Manifold.injective_circleDescent fun s t e => (K.injective e).2,
    fun i => (h i).symm ▸ K.contMDiff i, fun i => (h i).symm ▸ K.mfderiv_ne_zero i, hr,
    fun i j hij => ?_⟩
  simp only [hr, Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (K.injective ht).1.symm

variable [BoundarylessManifold I F] {R : Type*} [CommRing R]

/-- **A Chebyshev–Frobenius homomorphism on a multicurve.**  It sends the class of a simple
multicurve with components `γ_1, …, γ_k` to the product of the `T_N(γ_i)`, which is `1` for the
empty multicurve. -/
theorem IsChebyshevFrobenius.map_curveClass_multicurve {o : Manifold.Orientation I F} {ε ζ : Rˣ}
    {N : ℕ} {Ch : SkeinModule (thickenedOrientation o) R ε →ₐ[R]
      SkeinModule (thickenedOrientation o) R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) {k : ℕ} (K : Knot.Link I F k) :
    Ch (curveClass o R ε K.carrier) =
      (List.ofFn fun i : Fin k =>
        aeval (curveClass o R ζ (range (K i))) (Chebyshev.C R N)).prod := by
  obtain ⟨γ, hinj, hsm, hreg, hr, hd⟩ := exists_circles_of_link K
  have hint (i) (z : Circle) : I.IsInteriorPoint (γ i z) := BoundarylessManifold.isInteriorPoint
  have hK : K.carrier = ⋃ i, range (γ i) := by simp only [hr]; rfl
  rw [hK, curveClass_iUnion_range_circle o R ε γ hinj hd hsm hreg hint, map_list_prod,
    List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  rw [← hr i]
  exact hCh.map_curveClass (γ i) (hinj i) (hsm i) (hreg i) (hint i)

end Skein
