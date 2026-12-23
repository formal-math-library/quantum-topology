/-
Products with a reversed orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Products with a reversed orientation

* `mfderiv_prod_swap`: the differential of the exchange of factors `M × N → N × M` is the exchange
  of factors of the tangent spaces.
* `Manifold.Orientation.neg_prod`: reversing the first factor reverses the product orientation.
* `Manifold.Orientation.prod_neg`: reversing the second factor reverses the product orientation.
* `Manifold.Orientation.Preserves.prodMap`: a product of differentiable orientation-preserving maps
  preserves the product orientations.
* `Manifold.Orientation.preserves_prod_swap_of_even`: exchanging the factors of a product of
  oriented manifolds preserves the product orientations when `dim M  dim N` is even.
-/

open scoped Manifold Topology
open Module

noncomputable section

section MFDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners 𝕜 F' G'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G' P]

/-- The differential of the exchange of factors `M × N → N × M` is the exchange of factors of
the tangent spaces. -/
theorem mfderiv_prod_swap (p : M × N) (v : TangentSpace (I.prod J) p) :
    mfderiv (I.prod J) (J.prod I) (Prod.swap : M × N → N × M) p v = (v.2, v.1) := by
  have h : HasMFDerivAt (I.prod J) (J.prod I) (Prod.swap : M × N → N × M) p _ :=
    (hasMFDerivAt_snd p).prodMk (hasMFDerivAt_fst p)
  rw [h.mfderiv]
  rfl

end MFDeriv

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

namespace Orientation

/-- Reversing the first factor reverses the product orientation. -/
theorem neg_prod (o : Orientation I M) (o' : Orientation J N) :
    (-o).prod o' = -(o.prod o') :=
  Orientation.ext fun p =>
    _root_.Orientation.prod_neg_left
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun p.1)
      (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o'.toFun p.2)

/-- Reversing the second factor reverses the product orientation. -/
theorem prod_neg (o : Orientation I M) (o' : Orientation J N) :
    o.prod (-o') = -(o.prod o') :=
  Orientation.ext fun p =>
    _root_.Orientation.prod_neg_right
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun p.1)
      (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o'.toFun p.2)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N']

/-- A product of differentiable orientation-preserving maps preserves the product
orientations. -/
theorem Preserves.prodMap {o₁ : Orientation I M} {o₁' : Orientation I' M'}
    {o₂ : Orientation J N} {o₂' : Orientation J' N'} {f : M → M'} {g : N → N'}
    (hf : o₁.Preserves o₁' f) (hg : o₂.Preserves o₂' g)
    (hfd : MDifferentiable I I' f) (hgd : MDifferentiable J J' g) :
    (o₁.prod o₂).Preserves (o₁'.prod o₂') (Prod.map f g) := by
  intro p
  obtain ⟨A, hA, hAo⟩ := hf p.1
  obtain ⟨B, hB, hBo⟩ := hg p.2
  refine ⟨(show E ≃ₗ[ℝ] E' from A).prodCongr (show F ≃ₗ[ℝ] F' from B), fun v => ?_, ?_⟩
  · rw [mfderiv_prodMap (hfd p.1) (hgd p.2)]
    exact Prod.ext (hA v.1) (hB v.2)
  · have key := _root_.Orientation.congr_prodCongr_prod (R := ℝ) (show E ≃ₗ[ℝ] E' from A)
      (show F ≃ₗ[ℝ] F' from B)
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o₁.toFun p.1)
      (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o₂.toFun p.2)
    refine key.trans ?_
    exact congrArg₂ (_root_.Orientation.prod (R := ℝ) (E := E') (F := F')) hAo hBo

/-- Exchanging the factors of a product of oriented manifolds preserves the product orientations
when `dim M * dim N` is even. -/
theorem preserves_prod_swap_of_even (o : Orientation I M) (o' : Orientation J N)
    (h : Even (finrank ℝ E * finrank ℝ F)) :
    (o.prod o').Preserves (o'.prod o) Prod.swap := by
  intro p
  refine ⟨(show (E × F) ≃ₗ[ℝ] (F × E) from LinearEquiv.prodComm ℝ E F), fun v => ?_, ?_⟩
  · rw [mfderiv_prod_swap]
    rfl
  · exact _root_.Orientation.congr_prodComm_prod_of_even (R := ℝ) h
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun p.1)
      (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o'.toFun p.2)

end Orientation

end Manifold
