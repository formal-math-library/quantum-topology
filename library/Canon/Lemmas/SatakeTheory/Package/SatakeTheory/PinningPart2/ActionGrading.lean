import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Levels
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelClassPart

/-!
# The action of a class on graded cohomology

The action of a class of degree `a` on the cohomology of an object of the Satake category raises
the degree by `a`, and on an object that lives on a level it depends only on the class of that
level. Every object lives on all levels from some level on.

## Main results

* `SatakeTheory.Paired.IsActionOf.app_mem_part`: the action raises the degree.
* `SatakeTheory.Paired.IsActionOf.app_eq_of_eq`: it is local in the level.
* `SatakeTheory.exists_forall_isSatakeModule_obj`: objects live on all late levels.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsSatake
  SatakePackage.LanglandsSatake

open scoped DirectSum

noncomputable section

namespace SatakePackage.SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

/-- An object of the Satake category lives on all levels from some level on. -/
theorem exists_forall_isSatakeModule_obj (A : ρ.SatakeCategory P) :
    ∃ N, ∀ n, N ≤ n →
      StableSystem.start A.obj ≤ n ∧ ρ.IsSatakeModule P n (StableSystem.obj A.obj n) := by
  obtain ⟨N, hN⟩ := A.property
  exact ⟨N + StableSystem.start A.obj, fun n hn =>
    ⟨le_of_add_le_right hn, hN n (le_of_add_le_left hn)⟩⟩

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) {a : ℕ} {x y : Paired.LevelClasses ρ a}
  {η θ : ρ.cohomology P γ ⟶ ρ.cohomology P γ}

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hγ in
/-- **The action of a class of degree `a` raises the degree of cohomology by `a`.** -/
theorem Paired.IsActionOf.app_mem_part (hη : Paired.IsActionOf ρ γ P x η)
    (A : ρ.SatakeCategory P) (e : ℤ)
    {z : (ρ.cohomology P γ).obj A} (hz : z ∈ (ρ.cohomologyGrading P γ).part A e) :
    (η.app A).hom z ∈ (ρ.cohomologyGrading P γ).part A (e + a) := by
  obtain ⟨n, hN⟩ := exists_forall_isSatakeModule_obj A
  obtain ⟨hn, hsat⟩ := hN n le_rfl
  obtain ⟨w, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hn).2 z
  have hw : w ∈ (totalPointPushforwardGrading (ρ.latticeAmbient n k)).part
      (StableSystem.obj A.obj n) e :=
    mem_part_of_map_mem (j := cohomologyLevel γ A hn)
      (bijective_cohomologyLevel P ρ γ hγ A hn).1
      ((totalPointPushforwardGrading (ρ.latticeAmbient n k)).iSup_eq_top _)
      ((ρ.cohomologyGrading P γ).independent _)
      (fun i u hu => cohomologyLevel_mem_cohomologyGrading ρ γ A hn i hu) hz
  obtain ⟨h, rfl⟩ := hw
  obtain ⟨h', -, he⟩ := hη A n hn hsat e h
  rw [levelClass_eq_comp, levelClass_eq_comp] at he
  exact he ▸ cohomologyLevel_mem_cohomologyGrading ρ γ A hn (e + a) ⟨h', rfl⟩

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hγ in
/-- **On an object that lives on a level the action depends only on the class of that level.** -/
theorem Paired.IsActionOf.app_eq_of_eq (hη : Paired.IsActionOf ρ γ P x η)
    (hθ : Paired.IsActionOf ρ γ P y θ) {n : ℕ}
    (hxy : x n = y n) (A : ρ.SatakeCategory P) (hn : StableSystem.start A.obj ≤ n)
    (hsat : ρ.IsSatakeModule P n (StableSystem.obj A.obj n)) : η.app A = θ.app A := by
  have hM := livesOnPart_of_isSatakeModule hsat
  have key : (η.app A).hom ∘ₗ cohomologyLevel γ A hn = (θ.app A).hom ∘ₗ cohomologyLevel γ A hn :=
    DirectSum.linearMap_ext k fun e => LinearMap.ext fun v => by
      obtain ⟨u, hu, h₁⟩ := hη A n hn hsat e v
      obtain ⟨u', hu', h₂⟩ := hθ A n hn hsat e v
      rw [levelClass_eq_comp] at h₁ h₂
      rw [← hxy] at hu'
      rw [(existsUnique_isCupProduct hM.1 hM.2 (x n) v).unique hu hu'] at h₁
      exact h₁.trans h₂.symm
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨w, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hn).2 z
  exact LinearMap.congr_fun key w

end SatakePackage.SatakeTheory

end
