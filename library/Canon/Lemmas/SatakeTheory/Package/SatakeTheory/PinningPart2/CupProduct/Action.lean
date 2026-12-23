import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Levels
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelClassPart
import Canon.Lemmas.SatakeTheory.PinningPart2.CupProduct.LevelwiseEndomorphism

/-!
# The action of the cohomology of the affine Grassmannian on the Satake category

Every class on the affine Grassmannian acts on the cohomology functor of the Satake category by
cup product, by exactly one natural endomorphism, which depends linearly on the class.

## Main results

* `SatakeTheory.exists_isActionOf`, `SatakeTheory.Paired.IsActionOf.unique`
* `SatakeTheory.Paired.IsActionOf.add`, `SatakeTheory.Paired.IsActionOf.smul`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsSatake
  SatakePackage.LanglandsSatake

open scoped DirectSum

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

variable {a : ℕ} {x : Paired.LevelClasses ρ a} (hx : x ∈ Paired.grassmannianCohomology ρ γ a)
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hx hγ in
/-- **Every class on the affine Grassmannian acts on cohomology.** -/
theorem exists_isActionOf :
    ∃ η : ρ.cohomology P γ ⟶ ρ.cohomology P γ, Paired.IsActionOf ρ γ P x η := by
  obtain ⟨η, hη⟩ := exists_natTrans_of_levels (K := ρ.cohomology P γ)
    (V := fun A n => (totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj A.obj n))
    (start := fun A => StableSystem.start A.obj)
    (good := fun A n => StableSystem.start A.obj ≤ n ∧
      LivesOnPart ρ n (StableSystem.obj A.obj n))
    (fun A n hn => cohomologyLevel γ A hn)
    (fun A n hn => bijective_cohomologyLevel P ρ γ hγ A hn)
    (fun A n g => g.1)
    (fun A n g => ⟨g.1.trans (Nat.le_succ n),
      livesOnPart_obj A.obj g.1 g.2 (Nat.le_succ n)⟩)
    (fun A => by
      obtain ⟨N, hN⟩ := A.property
      exact ⟨N + StableSystem.start A.obj, fun n hn =>
        ⟨le_of_add_le_right hn, livesOnPart_of_isSatakeModule (hN n (le_of_add_le_left hn))⟩⟩)
    (fun A n hn => levelStep (ρ.levelTransition γ n) (StableSystem.iso A.obj n hn).hom)
    (fun A n hn hn' y => (cohomologyLevel_levelStep γ A hn hn' y).symm)
    (fun A n g => cupTotal g.2 (x n))
    (fun A n g g' y => levelStep_cupTotal hx hγ A g.1 g.2 g'.2 y)
    (fun {A B} i => by
      obtain ⟨f, hfi⟩ := StableSystemCat.exists_germ_eq i.hom
      obtain ⟨m, hf⟩ := f.2
      refine ⟨m, fun n hn => ⟨((totalPointPushforward (ρ.latticeAmbient n k)).map (f.1 n)).hom,
        fun hA hB y => cohomology_map_cohomologyLevel P ρ γ i f hfi (fun r hr => hf r (hn.trans hr))
          hA hB y,
        fun gA gB y => map_cupTotal gA.2 gB.2 (f.1 n) (x n) y⟩⟩)
  refine ⟨η, fun A n hn hsat e h => ?_⟩
  have hM : LivesOnPart ρ n (StableSystem.obj A.obj n) :=
    livesOnPart_of_isSatakeModule hsat
  refine ⟨cupLinear hM.1 hM.2 (x n) e h,
    (isCupProduct_iff_eq_cupLinear hM.1 hM.2 _ _ _).2 rfl, ?_⟩
  rw [levelClass_eq_comp, levelClass_eq_comp]
  exact (hη A n ⟨hn, hM⟩ _).trans (congrArg (cohomologyLevel γ A hn) (cupTotal_lof hM (x n) e h))

omit hx in
include hγ in
/-- **A class has at most one action.** -/
theorem Paired.IsActionOf.unique {η η' : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    (h : Paired.IsActionOf ρ γ P x η) (h' : Paired.IsActionOf ρ γ P x η') : η = η' := by
  refine natTrans_ext_of_levels (K := ρ.cohomology P γ)
    (V := fun A n => (totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj A.obj n))
    (start := fun A => StableSystem.start A.obj)
    (fun A n hn => cohomologyLevel γ A hn)
    (fun A n hn => bijective_cohomologyLevel P ρ γ hγ A hn) fun A => ?_
  obtain ⟨N, hN⟩ := A.property
  have hn : StableSystem.start A.obj ≤
      N + StableSystem.start A.obj := Nat.le_add_left _ _
  have hsat := hN _ (Nat.le_add_right N (StableSystem.start A.obj))
  have hM := livesOnPart_of_isSatakeModule hsat
  refine ⟨_, hn, DirectSum.linearMap_ext k fun e => LinearMap.ext fun v => ?_⟩
  obtain ⟨u, hu, hη⟩ := h A _ hn hsat e v
  obtain ⟨u', hu', hη'⟩ := h' A _ hn hsat e v
  rw [levelClass_eq_comp] at hη hη'
  rw [(existsUnique_isCupProduct hM.1 hM.2 (x _) v).unique hu hu'] at hη
  exact hη.trans hη'.symm

omit hx hγ in
/-- Actions add in the class. -/
theorem Paired.IsActionOf.add {y : Paired.LevelClasses ρ a}
    {η η' : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    (h : Paired.IsActionOf ρ γ P x η) (h' : Paired.IsActionOf ρ γ P y η') :
    Paired.IsActionOf ρ γ P (x + y) (η + η') := fun A n hn hsat e v => by
  obtain ⟨u, hu, hη⟩ := h A n hn hsat e v
  obtain ⟨u', hu', hη'⟩ := h' A n hn hsat e v
  exact ⟨u + u', hu.add hu', (congrArg₂ (· + ·) hη hη').trans (map_add _ u u').symm⟩

omit hx hγ in
/-- Actions scale in the class. -/
theorem Paired.IsActionOf.smul {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    (h : Paired.IsActionOf ρ γ P x η) (c : k) : Paired.IsActionOf ρ γ P (c • x) (c • η) :=
  fun A n hn hsat e v => by
    obtain ⟨u, hu, hη⟩ := h A n hn hsat e v
    exact ⟨c • u, hu.smul c, (congrArg (c • ·) hη).trans (map_smul _ c u).symm⟩

end SatakePackage.SatakeTheory

end
