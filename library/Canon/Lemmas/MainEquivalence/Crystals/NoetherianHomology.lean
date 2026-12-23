import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Compact complexes over a noetherian ring

The homology of a compact complex of modules over a noetherian ring consists of finite modules, and
is zero in all but finitely many degrees.

## Main results

* `DerivedCategory.noetherianHomology_of_factorsFiniteSums`
-/

universe w' u

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick ZeroObject

noncomputable section

namespace DerivedCategory

/-- A complex without homology is zero. -/
theorem isZero_of_homology {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w'} A]
    {K : DerivedCategory A} (h : ∀ n, IsZero ((homologyFunctor A n).obj K)) : IsZero K :=
  have : K.IsLE 0 := (isLE_iff K 0).2 fun i _ => h i
  have : K.IsGE 1 := (isGE_iff K 1).2 fun i _ => h i
  TStructure.t.isZero K 0 1

variable (R : Type u) [Ring R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- Complexes whose homology modules are noetherian, and zero in all but finitely many degrees. -/
def noetherianHomology : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun K =>
  (∀ n : ℤ, IsNoetherian R ((homologyFunctor (ModuleCat.{u} R) n).obj K)) ∧
    ∃ N : ℤ, ∀ n : ℤ, N < |n| → IsZero ((homologyFunctor (ModuleCat.{u} R) n).obj K)

instance : (noetherianHomology R).IsStableUnderRetracts where
  of_retract {X Y} h hY := by
    refine ⟨fun n => ?_, hY.2.imp fun N hN n hn => ?_⟩
    · have := hY.1 n
      have h' := h.map (homologyFunctor (ModuleCat.{u} R) n)
      exact isNoetherian_of_surjective h'.r.hom (LinearMap.range_eq_top.2 fun x =>
        ⟨h'.i.hom x, DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h'.retract) x⟩)
    · have h' := h.map (homologyFunctor (ModuleCat.{u} R) n)
      exact (IsZero.iff_id_eq_zero _).2 (h'.retract.symm.trans
        (by rw [(hN n hn).eq_of_tgt h'.i 0, zero_comp]))

instance : (noetherianHomology R).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n => by
    have := ModuleCat.subsingleton_of_isZero ((homologyFunctor (ModuleCat.{u} R) n).map_isZero
      (isZero_zero _))
    infer_instance, 0, fun n _ => Functor.map_isZero _ (isZero_zero _)⟩
  isStableUnderShiftBy a := ⟨fun X h => by
    let e (n : ℤ) := ((homologyFunctor (ModuleCat.{u} R) 0).shiftIso a n (a + n) rfl).app X
    obtain ⟨N, hN⟩ := h.2
    refine ⟨fun n => ?_, N + |a|, fun n hn => (hN (a + n) ?_).of_iso (e n)⟩
    · have : IsNoetherian R (((homologyFunctor (ModuleCat.{u} R) 0).shift (a + n)).obj X) :=
        h.1 (a + n)
      exact isNoetherian_of_linearEquiv (e n).symm.toLinearEquiv
    · have := abs_sub_abs_le_abs_sub n (-a)
      rw [abs_neg, sub_neg_eq_add, add_comm n a] at this
      omega⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ (by
    let S (n : ℤ) := (shortComplexOfDistTriangle T hT).map (homologyFunctor (ModuleCat.{u} R) n)
    have hS (n : ℤ) : (S n).Exact := (homologyFunctor _ n).map_distinguished_exact _ _
    obtain ⟨N₁, hN₁⟩ := h₁.2
    obtain ⟨N₃, hN₃⟩ := h₃.2
    refine ⟨fun n => ?_, max N₁ N₃, fun n hn => ?_⟩
    · have : IsNoetherian R (S n).X₁ := h₁.1 n
      have : IsNoetherian R (S n).X₃ := h₃.1 n
      exact isNoetherian_of_range_eq_ker (S n).f.hom (S n).g.hom (hS n).moduleCat_range_eq_ker
    · exact (hS n).isZero_of_both_zeros
        ((hN₁ n ((le_max_left _ _).trans_lt hn)).eq_of_src _ _)
        ((hN₃ n ((le_max_right _ _).trans_lt hn)).eq_of_tgt _ _))

variable {R} in
/-- **Compact complexes over a noetherian ring have finite homology.** -/
theorem noetherianHomology_of_factorsFiniteSums [IsNoetherianRing R]
    {K : DerivedCategory (ModuleCat.{u} R)} (hK : factorsFiniteSums.{u} _ K) :
    noetherianHomology R K := by
  refine prop_of_factorsFiniteSums.{u} (fun _ : PUnit.{u + 1} => (singleFunctor _ 0).obj
    (ModuleCat.of R R)) (noetherianHomology R) (fun _ => factorsFiniteSums_free) (fun _ => ?_)
    (fun X hX => isZero_of_free_shift (hX .unit)) hK
  have h₀ (n : ℤ) (hn : n ≠ 0) : IsZero ((homologyFunctor (ModuleCat.{u} R) n).obj
      ((singleFunctor _ 0).obj (ModuleCat.of R R))) := by
    rcases hn.lt_or_gt with h | h
    · exact isZero_of_isGE _ 0 n h
    · exact isZero_of_isLE _ 0 n h
  refine ⟨fun n => ?_, 0, fun n hn => h₀ n (abs_pos.1 hn)⟩
  by_cases hn : n = 0
  · subst hn
    exact isNoetherian_of_linearEquiv (singleHomologyIso (ModuleCat.of R R)).symm.toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero (h₀ n hn)
    infer_instance

end DerivedCategory

end
