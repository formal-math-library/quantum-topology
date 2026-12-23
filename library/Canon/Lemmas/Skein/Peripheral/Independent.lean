/-
Independence of the peripheral classes over the image of a Chebyshev-Frobenius homomorphism.
-/
import Canon.Lemmas.Skein.Peripheral.IndependentOfAddLoops
import Canon.Lemmas.Skein.Peripheral.Leading
import Canon.Lemmas.Skein.Peripheral.Transfer

/-!
# The peripheral classes are independent over the Chebyshev-Frobenius image

Let `S` be an oriented punctured surface, of negative Euler characteristic if it has a puncture,
and let `Ch` be a Chebyshev-Frobenius homomorphism of degree `N ≠ 0` between two of its skein
algebras.  The classes `P v` of the small loops around the punctures `v` are central, and the
products `Ch y * ∏ v, P v ^ a v`, for `a v < N`, are independent over the source of `Ch`: the
map sending a finitely supported family `(y_a)` to the sum of the `Ch y_a * ∏ v, P v ^ a v` is
injective.

Over the half-plane, the skein algebras have the bases of the monomials of the diagrams with
positive integers on their curves; the product of such a monomial with a monomial in the `P v` is
again one (`Skein.ThreadedDiagram.exists_monomial_eq_monomialOf_mul_peripheral`), the product of
the `N`-th power of a monomial with the `P v ^ a v`, `a v < N`, determines the diagram and the
exponents (`Skein.ThreadedDiagram.isotopicB_and_eq_of_monomialOf_mul_peripheral_eq`), and `Ch` is
triangular with respect to these bases
(`Skein.ThreadedDiagram.injective_sum_mul_of_forall_exists_monomial`).  The general case follows
by a change of model (`Skein.KCF.injective_sum_mul_peripheral_of_forall_halfSpace`).

## Main results

* `Skein.KCF.injective_sum_mul_peripheral_of_halfSpace`: the independence over the half-plane, for
  a homomorphism with the values `T_N` on the classes of the simple closed curves.
* `Skein.KCF.injective_sum_mul_peripheral`: the independence over any model.
-/

open scoped Manifold ContDiff
open Set Function Polynomial

noncomputable section

namespace Skein.KCF

/-- **Independence of the peripheral classes over the half-plane.**  Let `ι` present the oriented
surface `F`, charted over the half-plane, as a closed surface of genus `g` with `s` points
removed, not the sphere with at most two points removed if there is a puncture.  Let `Ch` be a
homomorphism between two skein algebras of `F` which sends the class of every simple closed curve
to `T_N` of its class, with `N ≠ 0`, and let `P v` be the class of a smooth small loop around
each puncture `v`.  Then the map sending a finitely supported family `(y_a)`, indexed by the
exponents `a v < N`, to the sum of the `Ch y_a * ∏ v, P v ^ a v` is injective. -/
theorem injective_sum_mul_peripheral_of_halfSpace {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {ι : F → Sbar}
    {R : Type*} [CommRing R] {ε ζ : Rˣ} {N : ℕ} (hN : N ≠ 0)
    (o : Manifold.Orientation (𝓡∂ 2) F) (hS : Surface.IsPuncturedSurface ι g s)
    (hgs : (range ι)ᶜ.Nonempty → ¬ (g = 0 ∧ s ≤ 2)) [Fintype ↥(range ι)ᶜ]
    (Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ)
    (hCh : ∀ γ : C(Circle, F), Injective γ →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ (Circle.exp t)) →
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
      (∀ z, (𝓡∂ 2).IsInteriorPoint (γ z)) →
      Ch (curveClass o R ε (range γ)) = aeval (curveClass o R ζ (range γ)) (Chebyshev.C R N))
    (P : ↥(range ι)ᶜ → Subalgebra.center R (SkeinAlgebra o R ζ))
    (hP : ∀ v : ↥(range ι)ᶜ, ∃ γ : C(Circle, F), Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, (𝓡∂ 2).IsInteriorPoint (γ z)) ∧
      Surface.IsPeripheralLoopAround (range ι)ᶜ (v : Sbar) (ι '' range γ) ∧
      (P v : SkeinAlgebra o R ζ) = curveClass o R ζ (range γ)) :
    Injective fun x : (↥(range ι)ᶜ → Fin N) →₀ SkeinAlgebra o R ε =>
      x.sum fun a y => Ch y *
        ((∏ v, P v ^ (a v : ℕ) : Subalgebra.center R (SkeinAlgebra o R ζ)) :
          SkeinAlgebra o R ζ) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (SkeinAlgebra o R ε) := Module.subsingleton R _
    exact injective_of_subsingleton _
  obtain ⟨bε, hbε⟩ := ThreadedDiagram.exists_basis_monomial o R ε
  obtain ⟨bζ, hbζ⟩ := ThreadedDiagram.exists_basis_monomial o R ζ
  have hP' : ∀ v : ↥(range ι)ᶜ, ∃ C : Set F, Surface.IsSmoothSimpleClosedCurve C ∧
      Surface.IsPeripheralLoopAround (range ι)ᶜ (v : Sbar) (ι '' C) ∧
      (P v : SkeinModule (thickenedOrientation o) R ζ) = curveClass o R ζ C := fun v => by
    obtain ⟨γ, hinj, hsm, himm, hint, hper, hPv⟩ := hP v
    exact ⟨range γ, Surface.isSmoothSimpleClosedCurve_iff_exists_circle.2
      ⟨γ, hinj, hsm, himm, hint, rfl⟩, hper, hPv⟩
  refine ThreadedDiagram.injective_sum_mul_of_forall_exists_monomial o hN bε hbε bζ hbζ Ch
    (fun C hC => ?_) P (fun w a _ => ?_) fun w w' a a' hw hw' h => ?_
  · obtain ⟨γ, hinj, hsm, himm, hint, rfl⟩ :=
      Surface.isSmoothSimpleClosedCurve_iff_exists_circle.1 hC
    exact hCh γ hinj hsm himm hint
  · obtain ⟨w', hw', hm, hsum⟩ :=
      ThreadedDiagram.exists_monomial_eq_monomialOf_mul_peripheral o R ζ hS hgs P hP' w
        w.colour a
    refine ⟨w', hw', ?_, ?_⟩
    · rw [hm, ThreadedDiagram.monomial_eq_monomialOf]
    · rw [List.sum_ofFn, List.sum_ofFn, hsum]
  · exact ThreadedDiagram.isotopicB_and_eq_of_monomialOf_mul_peripheral_eq o R ζ hS hgs P hP'
      (Nat.pos_of_ne_zero hN) hw hw' a a' h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {ι : S → Sbar}
  {R : Type*} [CommRing R] {ε ζ : Rˣ} {N : ℕ}

/-- **Independence of the peripheral classes over the Chebyshev-Frobenius image.**  Let `ι`
present the oriented surface `S` as a closed surface of genus `g` with `s` points removed, of
negative Euler characteristic if there is a puncture.  Let `Ch` be a Chebyshev-Frobenius
homomorphism of degree `N ≠ 0` between two skein algebras of `S`, and let `P v` be the class of a
smooth small loop around each puncture `v`.  Then the map sending a finitely supported family
`(y_a)`, indexed by the exponents `a v < N`, to the sum of the `Ch y_a * ∏ v, P v ^ a v` is
injective. -/
theorem injective_sum_mul_peripheral (o : Manifold.Orientation I S)
    (hS : Surface.IsPuncturedSurface ι g s)
    (hχ : (range ι)ᶜ.Nonempty → AlgebraicTopology.eulerCharacteristic S < 0) (hN : N ≠ 0)
    [Fintype ↥(range ι)ᶜ] (Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    (P : ↥(range ι)ᶜ → Subalgebra.center R (SkeinAlgebra o R ζ))
    (hP : ∀ v : ↥(range ι)ᶜ, ∃ γ : C(Circle, S), Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, I.IsInteriorPoint (γ z)) ∧
      Surface.IsPeripheralLoopAround (range ι)ᶜ (v : Sbar) (ι '' range γ) ∧
      (P v : SkeinAlgebra o R ζ) = curveClass o R ζ (range γ)) :
    Injective fun x : (↥(range ι)ᶜ → Fin N) →₀ SkeinAlgebra o R ε =>
      x.sum fun a y => Ch y *
        ((∏ v, P v ^ (a v : ℕ) : Subalgebra.center R (SkeinAlgebra o R ζ)) :
          SkeinAlgebra o R ζ) :=
  injective_sum_mul_peripheral_of_forall_halfSpace
    (fun _ _ _ _ _ o₀ _ hS₀ hgs₀ _ Ch₀ hCh₀ P₀ hP₀ =>
      injective_sum_mul_peripheral_of_halfSpace hN o₀ hS₀ hgs₀ Ch₀ hCh₀ P₀ hP₀)
    o hS hχ Ch hCh P hP

end Skein.KCF
