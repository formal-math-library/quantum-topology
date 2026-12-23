import Mathlib.RingTheory.LocalRing.Defs
import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.LanglandsSatake.AdjointRealisation
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologySystemSimple

/-!
# The Satake category from its geometric inputs

The clauses on the Satake category, once it is semisimple, convolution of two of its objects lies
in degree zero in it again and convolution makes it monoidal with unit `IC_0`: realisations exist,
and the simple objects are the `IC_μ`, one for each dominant `μ`.

## Main results

* `LanglandsSatake.semisimpleConvolution_clauses`: the clauses of the theorem.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry ClassicalLanglands
  DerivedGeometry

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open LanglandsStatement _root_.LanglandsStatement

/-- **The clauses of the theorem on the Satake category**, from semisimplicity, convolution in
degree zero and the monoidal structure by convolution, for every realisation. -/
theorem semisimpleConvolution_clauses {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X)
    (hss : ∀ ρ : MatrixRealisation k H, IsSemisimpleCategory (ρ.SatakeCategory P))
    (hdegree : ∀ (ρ : MatrixRealisation k H) (A B : ρ.SatakeCategory P), ∃ n₀, ∀ N, n₀ ≤ N →
      letI := HasDerivedCategory.standard
        (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + N) k)))
      ∃ C : ρ.SatakeModule P (N + N), Nonempty
        (((LanglandsSatake.convolution ρ N (N + N)).obj (StableSystem.obj A.obj (N + N))).obj
            (StableSystem.obj B.obj N) ≅ (DerivedCategory.singleFunctor _ 0).obj C.obj))
    (hmon : ∀ ρ : MatrixRealisation k H, ∃ M : MonoidalCategory (ρ.SatakeCategory P),
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P))) :
    Nonempty (MatrixRealisation k H) ∧ ∀ ρ : MatrixRealisation k H,
      IsSemisimpleCategory (ρ.SatakeCategory P) ∧
      (∀ l, P.IsDominant l → ∃ A, ρ.IsIntersectionCohomologySystem P l A) ∧
      (∀ A : ρ.SatakeCategory P,
        Simple A ↔ ∃ l, P.IsDominant l ∧ ρ.IsIntersectionCohomologySystem P l A) ∧
      (∀ l m A B, P.IsDominant l → P.IsDominant m → ρ.IsIntersectionCohomologySystem P l A →
        ρ.IsIntersectionCohomologySystem P m B → (Nonempty (A ≅ B) ↔ l = m)) ∧
      (∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ N, n₀ ≤ N →
        letI := HasDerivedCategory.standard
          (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + N) k)))
        ∃ C : ρ.SatakeModule P (N + N), Nonempty
          (((LanglandsSatake.convolution ρ N (N + N)).obj (StableSystem.obj A.obj (N + N))).obj
              (StableSystem.obj B.obj N) ≅ (DerivedCategory.singleFunctor _ 0).obj C.obj)) ∧
      ∃ M : MonoidalCategory (ρ.SatakeCategory P),
        ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
        ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P)) := by
  obtain ⟨ρ₀, -, -⟩ := exists_isAdjointRepresentation_of_isReductive hG
  exact ⟨⟨ρ₀⟩, fun ρ => ⟨hss ρ,
    fun l hl => MatrixRealisation.exists_isIntersectionCohomologySystem hG P ρ hl,
    fun A => ⟨fun _ => MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG P ρ A,
      fun ⟨l, hl, hA⟩ => MatrixRealisation.simple_intersectionCohomologySystem hG P ρ hl hA⟩,
    fun l m A B hl hm hA hB =>
      MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P ρ hl hm hA hB,
    hdegree ρ, hmon ρ⟩⟩

end SatakePackage.LanglandsSatake

end
