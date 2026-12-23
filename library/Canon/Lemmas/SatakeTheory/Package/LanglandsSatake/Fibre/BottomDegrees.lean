import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelGrading
import Mathlib.Algebra.EuclideanDomain.Defs

/-!
# The degrees of the bottom classes

An element of cohomology of degree `e` comes from a level, where its classes have degree `e`; so
they have it on the bottom windows.

## Main results

* `LanglandsSatake.bottomClasses_mem_degreeClasses`: on the bottom windows.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.StableSystemCat
  TopologicalSpace AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

/-- A value in one piece of an independent family is that of an element of the same piece. -/
theorem exists_mem_of_map_mem {R V W ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (p : ι → Submodule R V) {q : ι → Submodule R W}
    (hp : ⨆ i, p i = ⊤) (hq : iSupIndep q) (hf : ∀ i, ∀ z ∈ p i, f z ∈ q i) {e : ι} {y : V}
    (hy : f y ∈ q e) : ∃ a ∈ p e, f a = f y := by
  obtain ⟨a, ha, c, hc, rfl⟩ : ∃ a ∈ p e, ∃ c ∈ ⨆ (i) (_ : i ≠ e), p i, a + c = y :=
    Submodule.mem_sup.1 (by rw [← iSup_split_single p e, hp]; exact Submodule.mem_top)
  have hc' : f c ∈ ⨆ (i) (_ : i ≠ e), q i :=
    (iSup₂_le (a := (⨆ (i) (_ : i ≠ e), q i).comap f) fun i hi z hz =>
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (hf i z hz))) hc
  refine ⟨a, ha, ?_⟩
  rw [map_add, Submodule.disjoint_def.1 (hq e) (f c)
    (by simpa [map_add] using sub_mem hy (hf e a ha)) hc', add_zero]

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {b : ℕ}
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- **The bottom classes of cohomology of degree `e` have degree `e`.** -/
theorem bottomClasses_mem_degreeClasses (A : ρ.SatakeCategory P) {e : ℤ}
    {x : (ρ.cohomology P γ).obj A} (hx : x ∈ (ρ.cohomologyGrading P γ).part A e) :
    bottomClasses ρ θ κ γ hγ A x ∈
      degreeClasses e Z ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b)) := by
  by_cases h : StableSystem.start A.obj ≤ b ∧ supportedModules ρ b (StableSystem.obj A.obj b)
  swap
  · rw [bottomClasses_eq_zero ρ θ κ γ hγ A h]
    exact zero_mem _
  obtain ⟨y, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A h.1).2 x
  obtain ⟨a, ha, hay⟩ := exists_mem_of_map_mem (cohomologyLevel γ A h.1)
    ((totalPointPushforwardGrading (ρ.latticeAmbient b k)).part
      (StableSystem.obj A.obj b))
    ((totalPointPushforwardGrading (ρ.latticeAmbient b k)).iSup_eq_top _)
    ((ρ.cohomologyGrading P γ).independent A)
    (fun i z hz => cohomologyLevel_mem_cohomologyGrading ρ γ A h.1 i hz) hx
  have hb := bottomClasses_cohomologyLevel ρ θ κ γ hγ A h.1 h.2 a
  have hw := windowClasses_mem_degreeClasses ρ θ κ (StableSystem.obj A.obj b) h.2 ha
  refine (congrArg (fun t => bottomClasses ρ θ κ γ hγ A t ∈
    degreeClasses e Z ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b))) hay).mp ?_
  exact (congrArg (fun t => t ∈
    degreeClasses e Z ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b))) hb).mpr hw

end SatakePackage.LanglandsSatake

end
