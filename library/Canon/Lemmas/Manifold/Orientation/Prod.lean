/-
Lemmas on the product orientation of a product manifold.
-/
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.Lemmas.Manifold.Orientation.Prod.Basic

/-!
# Lemmas on `Manifold.Orientation.prod`

The value of the product orientation at a point, its behaviour under reversal of a factor, the
fact that a product of orientation-preserving maps preserves the product orientations, the sign
`(-1) ^ (dim M * dim N)` under exchange of the factors, and associativity.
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

/-- The differential of the reassociation `(M × N) × P → M × (N × P)` is the reassociation of
the tangent spaces. -/
theorem mfderiv_prodAssoc (q : (M × N) × P) (v : TangentSpace ((I.prod J).prod K) q) :
    mfderiv ((I.prod J).prod K) (I.prod (J.prod K)) (Equiv.prodAssoc M N P) q v =
      (v.1.1, (v.1.2, v.2)) := by
  have h : HasMFDerivAt ((I.prod J).prod K) (I.prod (J.prod K))
      (fun q : (M × N) × P => (q.1.1, (q.1.2, q.2))) q _ :=
    ((hasMFDerivAt_fst q.1).comp q (hasMFDerivAt_fst q)).prodMk
      (((hasMFDerivAt_snd q.1).comp q (hasMFDerivAt_fst q)).prodMk (hasMFDerivAt_snd q))
  have h' : mfderiv ((I.prod J).prod K) (I.prod (J.prod K)) (Equiv.prodAssoc M N P) q = _ :=
    h.mfderiv
  rw [h']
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

/-- The product orientation at a point is the product of the orientations of the two tangent
spaces. -/
theorem prod_toFun (o : Orientation I M) (o' : Orientation J N) (p : M × N) :
    (o.prod o').toFun p =
      _root_.Orientation.prod
        (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun p.1)
        (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o'.toFun p.2) :=
  rfl

/-- Reversing both factors leaves the product orientation unchanged. -/
theorem neg_prod_neg (o : Orientation I M) (o' : Orientation J N) :
    (-o).prod (-o') = o.prod o' :=
  Orientation.ext fun p =>
    _root_.Orientation.prod_neg_neg
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun p.1)
      (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o'.toFun p.2)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N']

/-- Exchanging the factors of a product of oriented manifolds reverses the product orientations
when `dim M * dim N` is odd. -/
theorem reverses_prod_swap_of_odd (o : Orientation I M) (o' : Orientation J N)
    (h : Odd (finrank ℝ E * finrank ℝ F)) :
    (o.prod o').Reverses (o'.prod o) Prod.swap := by
  intro p
  refine ⟨(show (E × F) ≃ₗ[ℝ] (F × E) from LinearEquiv.prodComm ℝ E F), fun v => ?_, ?_⟩
  · rw [mfderiv_prod_swap]
    rfl
  · exact _root_.Orientation.congr_prodComm_prod_of_odd (R := ℝ) h
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun p.1)
      (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o'.toFun p.2)

variable {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {K : ModelWithCorners ℝ E₃ H₃}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₃ P] [IsManifold K 1 P]

/-- The product orientation is associative: the reassociation `(M × N) × P → M × (N × P)`
preserves the iterated product orientations. -/
theorem preserves_prodAssoc (o : Orientation I M) (o' : Orientation J N) (o'' : Orientation K P) :
    ((o.prod o').prod o'').Preserves (o.prod (o'.prod o'')) (Equiv.prodAssoc M N P) := by
  intro q
  refine ⟨(show ((E × F) × E₃) ≃ₗ[ℝ] (E × (F × E₃)) from LinearEquiv.prodAssoc ℝ E F E₃),
    fun v => ?_, ?_⟩
  · rw [mfderiv_prodAssoc]
    rfl
  · exact _root_.Orientation.congr_prodAssoc_prod (R := ℝ)
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun q.1.1)
      (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o'.toFun q.1.2)
      (show _root_.Orientation ℝ E₃ (Fin (finrank ℝ E₃)) from o''.toFun q.2)

end Orientation

end Manifold
