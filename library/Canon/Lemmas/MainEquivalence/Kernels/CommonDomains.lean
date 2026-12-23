import Canon.Lemmas.LanglandsTheory.ChartDetect.Algebra
import Canon.Lemmas.MainEquivalence.Kernels.CommonExtensions
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Common extensions of finitely many smooth domains

## Main results

* `SatakeTheory.MainEquivalence.exists_common_smooth_domain`: finitely many smooth domains that extend
  a smooth domain over a perfect field have a common smooth domain above them.
-/

universe u

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [PerfectField k] {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
  [IsDomain S] {J : Type*} [Finite J] {S' : J → CommAlgCat.{u} k} [∀ j, Algebra.Smooth k (S' j)]
  [∀ j, IsDomain (S' j)]

/-- **Common extensions of finitely many domains** that extend one. -/
theorem exists_common_smooth_domain (q : ∀ j, S ⟶ S' j)
    (hq : ∀ j, Function.Injective (q j).hom) :
    ∃ (T : CommAlgCat.{u} k) (_ : Algebra.Smooth k T) (_ : IsDomain T) (p : S ⟶ T)
      (_ : Function.Injective p.hom), ∀ j, ∃ t : S' j ⟶ T, q j ≫ t = p := by
  classical
  have := Fintype.ofFinite J
  suffices key : ∀ s : Finset J, ∃ (T : CommAlgCat.{u} k) (_ : Algebra.Smooth k T) (_ : IsDomain T)
      (p : S ⟶ T) (_ : Function.Injective p.hom), ∀ j ∈ s, ∃ t : S' j ⟶ T, q j ≫ t = p by
    obtain ⟨T, h₁, h₂, p, hp, h⟩ := key Finset.univ
    exact ⟨T, h₁, h₂, p, hp, fun j => h j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨S, ‹_›, ‹_›, 𝟙 S, fun _ _ h => h, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert j s _ ih =>
    obtain ⟨T, _, _, p, hp, h⟩ := ih
    obtain ⟨Ω, _, _, g, g', e⟩ := LanglandsTheory.exists_extension_pair
      ((IsScalarTower.toAlgHom k T (FractionRing T)).comp p.hom)
      ((IsScalarTower.toAlgHom k (S' j) (FractionRing (S' j))).comp (q j).hom)
      ((IsFractionRing.injective T _).comp hp) ((IsFractionRing.injective (S' j) _).comp (hq j))
    obtain ⟨T', _, _, _, _, _, κ, hκ, i, i', hi, hi', -⟩ :=
      _root_.MainEquivalence.exists_smooth_domain
        (g.comp (IsScalarTower.toAlgHom k T (FractionRing T)))
        (g'.comp (IsScalarTower.toAlgHom k (S' j) (FractionRing (S' j)))) (g := 1)
        (by rw [map_one]; exact one_ne_zero)
    have hi₀ : Function.Injective i := .of_comp (f := κ) (by
      rw [← AlgHom.coe_comp, hi]
      exact g.toRingHom.injective.comp (IsFractionRing.injective T _))
    refine ⟨.of k T', inferInstance, inferInstance, p ≫ CommAlgCat.ofHom i, hi₀.comp hp,
      fun l hl => ?_⟩
    obtain rfl | hl := Finset.mem_insert.1 hl
    · refine ⟨CommAlgCat.ofHom i', CommAlgCat.hom_ext (AlgHom.ext fun s => hκ ?_)⟩
      exact (AlgHom.congr_fun hi' _).trans ((AlgHom.congr_fun e s).symm.trans
        (AlgHom.congr_fun hi _).symm)
    · obtain ⟨t, ht⟩ := h l hl
      exact ⟨t ≫ CommAlgCat.ofHom i, by rw [← ht, Category.assoc]⟩

end SatakeTheory.MainEquivalence
