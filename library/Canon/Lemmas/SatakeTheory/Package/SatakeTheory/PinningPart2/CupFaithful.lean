import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupFaithfulFactor
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.KilledComposites

/-!
# Cup product on holonomic modules is faithful

Let the extensions of `O_n` by itself with supports in a closed `Z` live in even degrees, those of
degree `2 m` coming from closed subsets of dimension at most `n - m`. Then a class on `Z` whose
cup product with every class of every holonomic module on `Z` is zero is zero: an extension of
degree `2 m` is the restriction of a class of such a module followed by another class of it.

## Main results

* `SatakeTheory.closedCohomology_eq_zero_of_closedCup_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.Strata
  SatakePackage.LanglandsStatement.Strata LanglandsSatake

namespace SatakePackage.SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom] {Z : Set X.left}
  {hZ : IsClosed Z}

omit [IsAlgClosed k] in
/-- A class whose cup product kills a class of a module vanishes on the composites of the
restriction of that class. -/
theorem apply_eq_zero_of_closedCup_eq_zero {D : Set X.left} (hD : IsClosed D)
    (η : extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed ⟶
      extendByZero hD.isLocallyClosed)
    {a : ℕ} (x : Paired.closedCohomology X hZ a)
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h0 : ∀ (e : ℤ) (h : (pointPushforward X e).obj L), ((Paired.closedCup x e).app L).hom h = 0)
    {n m : ℕ} (hma : 2 * m + a = 2 * n) (α : Ext.{u} (structureModuleOfDim X n) L m)
    (β : Ext.{u} ((extendByZero hD.isLocallyClosed).obj L) (structureModuleOfDim X n) m)
    (c : IntExt ((extendByZero hZ.isLocallyClosed).obj (structureModuleOfDim X n))
      (structureModuleOfDim X n) ((n : ℤ) - ((a : ℤ) - n)))
    (hc : c ⟨2 * m, by omega⟩ = (Ext.mk₀ (η.app (structureModuleOfDim X n))).comp
      ((restrictedClass hD.isLocallyClosed α).comp β (two_mul m).symm) (zero_add (2 * m))) :
    (x n).1 c = 0 := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  obtain ⟨_, _⟩ := exact_extendByZero X hZ
  obtain ⟨_, _⟩ := exact_extendByZero X hD
  obtain ⟨e, he⟩ : ∃ e : ℤ, (m : ℤ) = (n : ℤ) + e := ⟨(m : ℤ) - n, by omega⟩
  obtain ⟨h, hh⟩ := exists_apply_eq
    (V := fun i : ℕ => IntExt (structureModuleOfDim X i) L ((i : ℤ) + e)) n
    fun r => (show m = r.1 by have := r.2; omega) ▸ α
  exact apply_eq_zero_of_eq_comp η (by omega) (x n).1
    (fun b => LinearMap.congr_fun (congrArg Subtype.val (closedCupPart_apply_eq_zero (h0 e h) n)) b)
    ⟨m, he⟩ (two_mul m).symm β c (by omega) (hc.trans (by rw [hh]; rfl))

/-- **A class that cup product on holonomic modules does not see is zero.** -/
theorem closedCohomology_eq_zero_of_closedCup_eq_zero {a : ℕ} (x : Paired.closedCohomology X hZ a)
    (hgen : ∀ n m, ∃ (D : Set X.left) (hD : IsClosed D), D ⊆ Z ∧ D ⊆ dimensionLocus X n ∧
      topologicalKrullDim ↥D ≤ ((n - m : ℕ) : WithBot ℕ∞) ∧
      ∃ η : extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed ⟶
          extendByZero hD.isLocallyClosed,
        Function.Surjective fun y : Ext.{u}
            ((extendByZero hD.isLocallyClosed).obj (structureModuleOfDim X n))
            (structureModuleOfDim X n) (2 * m) =>
          (Ext.mk₀ (η.app (structureModuleOfDim X n))).comp y (zero_add (2 * m)))
    (hodd : ∀ n r, Odd r → Subsingleton (Ext.{u}
      ((extendByZero hZ.isLocallyClosed).obj (structureModuleOfDim X n))
      (structureModuleOfDim X n) r))
    (h0 : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule M →
      (∀ z, z ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) z).obj M)) →
      ∀ (e : ℤ) (h : (pointPushforward X e).obj M), ((Paired.closedCup x e).app M).hom h = 0) :
    x = 0 := by
  refine funext fun n => Subtype.ext (LinearMap.ext fun c => ?_)
  by_cases hex : ∃ m : ℕ, 2 * m + a = 2 * n
  · obtain ⟨m, hma⟩ := hex
    obtain ⟨D, hD, hDZ, hDn, hdim, η, hsurj⟩ := hgen n m
    obtain ⟨y, hy⟩ := hsurj (c ⟨2 * m, by omega⟩)
    obtain ⟨L, hL, hLD, α, β, rfl⟩ :=
      exists_restrictedClass_comp_eq hD hDn hdim (show n - m + m = n by omega) y
    exact apply_eq_zero_of_closedCup_eq_zero hD η x
      (h0 L hL fun z hz => hLD z fun hzD => hz (hDZ hzD)) hma α β c hy.symm
  · refine apply_eq_zero_of_forall_subsingleton (x n).1 (fun r hr => hodd n r ?_) c
    rcases Nat.even_or_odd r with ⟨l, hl⟩ | h
    · exact absurd ⟨l, by omega⟩ hex
    · exact h

end SatakePackage.SatakeTheory

end
