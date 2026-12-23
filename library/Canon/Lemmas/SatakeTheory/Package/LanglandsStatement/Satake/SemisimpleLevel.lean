import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellIntersectionCohomology

/-!
# The Satake category is semisimple when its levels are

If at every level each object of the Satake category is a finite biproduct of intersection
cohomology modules, each object of the category is a finite biproduct of objects `IC_l`: the
decomposition at a level where an object is stable extends to the system. Then the simple
objects are the `IC_l`, a non-zero map of two of them is invertible, being so at a level, and
idempotents split, as a retract of a sum of simple modules is the sum of a subfamily.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {l m : X →+ ℤ} {N : ℕ}

include hG in
/-- A non-zero map of two modules `IC` at a level is an isomorphism. -/
theorem IsIntersectionCohomology.isIso_of_ne_zero (hl : P.IsDominant l) (hm : P.IsDominant m)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsIntersectionCohomology P N l M) (hM' : ρ.IsIntersectionCohomology P N m M')
    {f : M ⟶ M'} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨hq, _⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hl hM
  obtain ⟨hq', _⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hm hM'
  let φ : (⟨M, hq⟩ : DModule _) ⟶ ⟨M', hq'⟩ := ObjectProperty.homMk f
  have : IsIso φ := isIso_of_hom_simple fun h => hf (congrArg (fun q => q.hom) h)
  exact inferInstanceAs (IsIso ((isQuasicoherentDModule _).ι.map φ))

include hG

/-- A non-zero map of two objects `IC` is an isomorphism. -/
theorem isIso_of_ne_zero_intersectionCohomologySystem (hl : P.IsDominant l) (hm : P.IsDominant m)
    {A B : ρ.SatakeCategory P} (hA : ρ.IsIntersectionCohomologySystem P l A)
    (hB : ρ.IsIntersectionCohomologySystem P m B) {f : A ⟶ B} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨a, hA⟩ := hA
  obtain ⟨b, hB⟩ := hB
  obtain ⟨c, hc⟩ := StableSystemCat.exists_eq_extendHom f.hom
  let n := a + b + c + StableSystem.start A.obj + StableSystem.start B.obj
  have hsA : StableSystem.start A.obj ≤ n := by omega
  have hsB : StableSystem.start B.obj ≤ n := by omega
  obtain ⟨g, hg⟩ := hc n (by omega) hsA hsB
  have : IsIso g := IsIntersectionCohomology.isIso_of_ne_zero hG P ρ hl hm (hA n (by omega))
    (hB n (by omega)) fun h => hf (ObjectProperty.hom_ext _ (by rw [hg, h, map_zero]; rfl))
  refine ⟨ObjectProperty.homMk (StableSystemCat.extendHom hsB hsA (inv g)),
    ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩
  · change f.hom ≫ _ = 𝟙 _
    rw [hg]
    exact (StableSystemCat.extendHom_comp ..).trans
      (by rw [IsIso.hom_inv_id, StableSystemCat.extendHom_id])
  · change _ ≫ f.hom = 𝟙 _
    rw [hg]
    exact (StableSystemCat.extendHom_comp ..).trans
      (by rw [IsIso.inv_hom_id, StableSystemCat.extendHom_id])

end SatakePackage.LanglandsStatement.MatrixRealisation

end
