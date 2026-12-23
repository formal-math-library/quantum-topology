import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.ModuleGeneration

/-!
# Restriction of scalars of a field

Let `f : R → S` be a map of semifree dg algebras such that `S` is a field up to homology.  The
restriction of `S` to `R` has maps from `R` in degree zero alone; the kernel of `H₀(f)` acts on them
as zero and all other elements act invertibly.

## Main results

* `SatakeTheory.MainEquivalence.exists_prime_module`
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated SSet InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DGModule CommDGAlgCat SatakeTheory.RankOne.DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  (φ : SuspensionIso (moduleCategory R)
    (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
  {f : R.1 ⟶ S.1} {H : hoFunctor.obj (moduleCategory S) ⥤ hoFunctor.obj (moduleCategory R)}
  (adj : (hoFunctor.map (moduleCategoryBaseChange f)).toFunctor ⊣ H)
  [Preadditive (hoFunctor.obj (moduleCategory S))]
  [HasBinaryBiproducts (hoFunctor.obj (moduleCategory S))]

include φ adj

/-- **The restriction of scalars of a field** lies in degree zero, is killed by the kernel and is
invertible under all other elements. -/
theorem exists_prime_module
    (hS : ∀ n : ℤ, n ≠ 0 → (SemifreeModule.unit S.1.obj).toDGModule.HomologyVanishes n)
    (hK : IsField (zeroHomology S.1)) :
    (∀ n : ℤ, n ≠ 0 → ∀ g : (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))⟦n⟧ ⟶
      H.obj (hoObj (moduleObject S (SemifreeModule.unit S.1.obj))), g = 0) ∧
    (∃ g : hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) ⟶
      H.obj (hoObj (moduleObject S (SemifreeModule.unit S.1.obj))), g ≠ 0) ∧
    (∀ a, zeroHomologyMap f a = 0 →
      ∀ g : hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) ⟶
        H.obj (hoObj (moduleObject S (SemifreeModule.unit S.1.obj))), scalarEnd a _ ≫ g = 0) ∧
    ∀ a, zeroHomologyMap f a ≠ 0 → Function.Bijective
      fun g : hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) ⟶
        H.obj (hoObj (moduleObject S (SemifreeModule.unit S.1.obj))) => scalarEnd a _ ≫ g := by
  let F := (hoFunctor.map (moduleCategoryBaseChange f)).toFunctor
  have hF : ∀ n : ℤ, F.obj (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) =
      hoObj (moduleObject S ((SemifreeModule.unit S.1.obj).shift n)) := fun n =>
    (congrArg hoObj (moduleCategoryBaseChange_moduleObject f _)).trans
      (congrArg (fun M => hoObj (moduleObject S M)) (SemifreeModule.baseChange_shift_unit f.hom n))
  have hF₀ := hF 0
  rw [SemifreeModule.unit_shift_zero, SemifreeModule.unit_shift_zero] at hF₀
  let U := (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) : hoFunctor.obj (moduleCategory R))
  let Y := (hoObj (moduleObject S (SemifreeModule.unit S.1.obj)) : hoFunctor.obj (moduleCategory S))
  have hs : ∀ (a : zeroHomology R.1) (g : U ⟶ H.obj Y),
      (adj.homEquiv U Y).symm (scalarEnd a U ≫ g) =
        scalarEnd (zeroHomologyMap f a) (F.obj U) ≫ (adj.homEquiv U Y).symm g := fun a g => by
    rw [adj.homEquiv_naturality_left_symm]
    exact congrArg (· ≫ _) (map_baseChange_scalarEnd f a U)
  have hzero : scalarEnd (0 : zeroHomology S.1) (F.obj U) = 0 :=
    congrArg (fun c : CatCenter (hoFunctor.obj (moduleCategory S)) => c.app (F.obj U))
      (map_zero (scalarCenter S))
  refine ⟨fun n hn g => ?_, ?_, fun a ha g => ?_, fun a ha => ?_⟩
  · obtain ⟨i⟩ := nonempty_shift_int_iso φ (SemifreeModule.unit R.1.obj) n
    refine (cancel_epi i.inv).1 ((adj.homEquiv _ Y).symm.injective ?_)
    have : ∀ (V : hoFunctor.obj (moduleCategory S))
        (_ : V = hoObj (moduleObject S ((SemifreeModule.unit S.1.obj).shift n))) (a : V ⟶ Y),
        a = 0 := by
      rintro _ rfl a
      exact (forall_hom_shift_unit_eq_zero_iff S n _).2 (hS n hn) a
    exact (this _ (hF n) _).trans (this _ (hF n) _).symm
  · by_contra! h
    have key : ∀ V : hoFunctor.obj (moduleCategory S), V = Y → ¬ ∀ a b : V ⟶ Y, a = b := by
      rintro _ rfl h
      obtain ⟨x, y, hxy⟩ := hK.exists_pair_ne
      exact hxy (bijective_scalarEnd_unitObject.1 (h _ _))
    exact key _ hF₀ fun a b => (adj.homEquiv U Y).injective ((h _).trans (h _).symm)
  · refine (adj.homEquiv U Y).symm.injective ?_
    have h0 := hs a 0
    rw [comp_zero, ha, hzero, zero_comp] at h0
    exact (hs a g).trans ((congrArg (· ≫ _) ((congrArg (fun t => scalarEnd t _) ha).trans
      hzero)).trans (zero_comp.trans h0.symm))
  · obtain ⟨b, hb⟩ := hK.mul_inv_cancel ha
    have hm : ∀ x y : zeroHomology S.1, x * y = 1 →
        scalarEnd y (F.obj U) ≫ scalarEnd x (F.obj U) = 𝟙 _ := fun x y h =>
      congrArg (fun c : CatCenter (hoFunctor.obj (moduleCategory S)) => c.app (F.obj U))
        ((map_mul (scalarCenter S) x y).symm.trans ((congrArg _ h).trans (map_one _)))
    have : IsIso (scalarEnd (zeroHomologyMap f a) (F.obj U)) :=
      ⟨scalarEnd b _, hm _ _ ((mul_comm _ _).trans hb), hm _ _ hb⟩
    refine (funext fun g => (adj.homEquiv U Y).symm.injective ((hs a g).trans
      (Equiv.symm_apply_apply _ _).symm) : (fun g : U ⟶ H.obj Y => scalarEnd a U ≫ g) =
        adj.homEquiv U Y ∘ (fun g => scalarEnd (zeroHomologyMap f a) (F.obj U) ≫ g) ∘
          (adj.homEquiv U Y).symm) ▸ ?_
    exact (Equiv.bijective _).comp
      (((isIso_iff_coyoneda_map_bijective _).1 this _).comp (Equiv.bijective _))

end SatakeTheory.MainEquivalence
