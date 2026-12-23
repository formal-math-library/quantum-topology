/-
The micro-support of an object of the derived category and of its cohomology sheaves.
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.MicrolocalSheaf.LocalModel

/-!
# The micro-support of the cohomology sheaves

A bounded object of the derived category of sheaves on a manifold is built from its cohomology
sheaves by finitely many triangles. So each covector in its micro-support is in that of one of them.

## Main results

* `MicrolocalSheaf.exists_mem_microSupport_homology`
-/

universe w u

open CategoryTheory Limits DerivedCategory ZeroObject TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]

/-- A covector in the micro-support of a bounded object is in that of a cohomology sheaf. -/
theorem exists_mem_microSupport_homology
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))} (hF : HasBoundedStalks F)
    {q : Manifold.CotangentBundle I M} (hq : q ∈ microSupport I F) :
    ∃ i : ℤ, q ∈ microSupport I ((singleFunctor _ 0).obj ((homologyFunctor _ i).obj F)) := by
  by_contra! h
  obtain ⟨a, b, hab⟩ := hF
  have := isGE_of_forall_isZero_stalk F fun x i hi => hab x i (.inl hi)
  have : F.IsLE b := (isLE_iff F b).2 fun i hi =>
    isZero_of_isSupportedIn_empty fun x _ => hab x i (.inr hi)
  let P : ObjectProperty (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))) :=
    fun G => q ∉ microSupport I G
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h hq => h ((microSupport_congr e).superset hq)⟩
  have : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero _, fun h =>
        (microSupport_eq_empty_of_isZero (isZero_zero _)).subset h⟩
      isStableUnderShiftBy n := ⟨fun F hF hq => hF ((microSupport_shift n).subset hq)⟩
      ext₂' T hT h₁ h₃ := P.le_isoClosure _ fun h => (microSupport_obj₂_subset hT h).elim h₁ h₃ }
  refine prop_of_homology_mem P (P.inverseImage (singleFunctor _ 0)) (fun n Y hY => ?_) F a b
    (fun i _ _ => h i) hq
  exact P.prop_of_iso (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app Y)
    (P.le_shift (-n) _ hY)

end MicrolocalSheaf
