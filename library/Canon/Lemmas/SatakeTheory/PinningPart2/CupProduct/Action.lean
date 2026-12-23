import Canon.Lemmas.SatakeTheory.PinningPart2.CupProduct.Levels
import Canon.Lemmas.SatakeTheory.PinningPart2.CupProduct.LevelwiseEndomorphism
import Canon.Lemmas.SatakeTheory.PinningPart2.LevelClassPart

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
open scoped DirectSum

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- The class of a level is that of its transition. -/
theorem cohomologyLevel_transition (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n)
    (hn' : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n + 1)
    (y : (totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)) :
    cohomologyLevel γ A hn y =
      cohomologyLevel γ A hn'
        ((StableSystemCat.transition (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
          (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
          ((ρ.IsSatakeSystem P).ι.obj A) n hn).hom y) :=
  apply_eq_apply_of_heq (cohomology_eq_comp P ρ γ) (cohomologyLevel_heq P ρ γ A hn)
    (cohomologyLevel_heq P ρ γ A hn')
    (levelPrecomp_transition (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
      (ρ.IsSatakeSystem P).ι A hn hn' y)

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- A map of objects acts on the classes of a level by a map of that level. -/
theorem cohomologyLevel_map {A B : ρ.SatakeCategory P} (i : A ⟶ B)
    (f : StableSystem.compatibleFamilies k ((ρ.IsSatakeSystem P).ι.obj A)
      ((ρ.IsSatakeSystem P).ι.obj B))
    (hfi : StableSystemCat.germ f = (ρ.IsSatakeSystem P).ι.map i) {n : ℕ}
    (hf : StableSystem.CompatibleFrom ((ρ.IsSatakeSystem P).ι.obj A)
      ((ρ.IsSatakeSystem P).ι.obj B) n f.1)
    (hA : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n)
    (hB : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj B) ≤ n)
    (y : (totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)) :
    ((ρ.cohomology P γ).map i).hom (cohomologyLevel γ A hA y) =
      cohomologyLevel γ B hB
        (((totalPointPushforward (ρ.latticeAmbient n k)).map (f.1 n)).hom y) :=
  map_hom_of_heq (cohomology_eq_comp P ρ γ) i (cohomologyLevel_heq P ρ γ A hA)
    (cohomologyLevel_heq P ρ γ B hB)
    (map_levelPrecomp (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
      (ρ.IsSatakeSystem P).ι i f hfi hf hA hB y)

variable {a : ℕ} {x : Paired.LevelClasses ρ a} (hx : x ∈ Paired.grassmannianCohomology ρ γ a)
  (hγ : ∀ n, IsFundamentalClass (γ n))

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hx hγ in
/-- **Every class on the affine Grassmannian acts on cohomology.** -/
theorem exists_isActionOf :
    ∃ η : ρ.cohomology P γ ⟶ ρ.cohomology P γ, Paired.IsActionOf ρ γ P x η := by
  obtain ⟨η, hη⟩ := exists_natTrans_of_levels (K := ρ.cohomology P γ)
    (V := fun A n => (totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
    (start := fun A => StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A))
    (good := fun A n => StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n ∧
      LivesOnPart ρ n (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
    (fun A n hn => cohomologyLevel γ A hn)
    (fun A n hn => bijective_cohomologyLevel P ρ γ hγ A hn)
    (fun A n g => g.1)
    (fun A n g => ⟨g.1.trans (Nat.le_succ n),
      livesOnPart_obj ((ρ.IsSatakeSystem P).ι.obj A) g.1 g.2 (Nat.le_succ n)⟩)
    (fun A => by
      obtain ⟨N, hN⟩ := A.property
      exact ⟨N + StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A), fun n hn =>
        ⟨le_of_add_le_right hn, livesOnPart_of_isSatakeModule (hN n (le_of_add_le_left hn))⟩⟩)
    (fun A n hn => (StableSystemCat.transition
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
      ((ρ.IsSatakeSystem P).ι.obj A) n hn).hom)
    (fun A n hn hn' y => cohomologyLevel_transition A hn hn' y)
    (fun A n g => cupTotal g.2 (x n))
    (fun A n g g' y => transition_cupTotal hx hγ ((ρ.IsSatakeSystem P).ι.obj A) g.1 g.2 g'.2 y)
    (fun {A B} i => by
      obtain ⟨f, hfi⟩ := StableSystemCat.exists_germ_eq ((ρ.IsSatakeSystem P).ι.map i)
      obtain ⟨m, hf⟩ := f.2
      refine ⟨m, fun n hn => ⟨((totalPointPushforward (ρ.latticeAmbient n k)).map (f.1 n)).hom,
        fun hA hB y => cohomologyLevel_map i f hfi (fun r hr => hf r (hn.trans hr)) hA hB y,
        fun gA gB y => map_cupTotal gA.2 gB.2 (f.1 n) (x n) y⟩⟩)
  refine ⟨η, fun A n hn hsat e h => ?_⟩
  have hM : LivesOnPart ρ n (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n) :=
    livesOnPart_of_isSatakeModule hsat
  refine ⟨cupLinear hM.1 hM.2 (x n) e h,
    (isCupProduct_iff_eq_cupLinear hM.1 hM.2 _ _ _).2 rfl, ?_⟩
  rw [levelClass_eq_comp, levelClass_eq_comp]
  exact (hη A n ⟨hn, hM⟩ _).trans (congrArg (cohomologyLevel γ A hn) (cupTotal_lof hM (x n) e h))

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
omit hx in
include hγ in
/-- **A class has at most one action.** -/
theorem Paired.IsActionOf.unique {η η' : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    (h : Paired.IsActionOf ρ γ P x η) (h' : Paired.IsActionOf ρ γ P x η') : η = η' := by
  refine natTrans_ext_of_levels (K := ρ.cohomology P γ)
    (V := fun A n => (totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
    (start := fun A => StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A))
    (fun A n hn => cohomologyLevel γ A hn)
    (fun A n hn => bijective_cohomologyLevel P ρ γ hγ A hn) fun A => ?_
  obtain ⟨N, hN⟩ := A.property
  have hn : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤
      N + StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) := Nat.le_add_left _ _
  have hsat := hN _ (Nat.le_add_right N (StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A)))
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

end SatakeTheory

end
