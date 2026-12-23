import Canon.Lemmas.Supplements.WebsterWilliamson.ExtendedCoefficients
import Canon.Lemmas.Supplements.WebsterWilliamson.OpenDirectImage
import Canon.Lemmas.Supplements.WebsterWilliamson.OpenTorsion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionUnits

/-!
# Torsion elements and torsion cocycles as `ℓ`-adic systems

A resolution of the units by divisible flasque groups gives a resolution of the roots of unity by
the `ℓ`-adic systems of the torsion elements. On the open parts of the charts, these are adic
systems of flat modules, and so are the torsion cocycles where the cohomology vanishes.

## Main definitions

* `Supplements.WebsterWilliamson.torsionModule S F E u J n`: the torsion elements.
* `Supplements.WebsterWilliamson.cycleModule S F E u J n`: the torsion cocycles.

## Main results

* `Supplements.WebsterWilliamson.prop_derivedFunctor_torsionCycles`: the derived functors of the
  sections on the open parts at the torsion cocycles.
* `Supplements.WebsterWilliamson.isAdicFlat_openSections_torsionCycles`
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson FurtherNotions.WebsterWilliamson
open Charts QuotientStack StatementNotions.WebsterWilliamson StatementNotions.EtaleCohomology

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- Extension of scalars keeps constructible members. -/
theorem constructibleMembers_scalarSystem {Y : WeilSheaf S F ℤ_[ℓ]}
    (h : ∀ m, constructibleSheaf S F ℤ_[ℓ] (levelSheaf Y m)) :
    constructibleMembers S F _ ((scalarSystem S F E).obj Y) := fun m ↦
  constructibleSheaf_coextendScalars (IntegerRing E) (h m.unop)

/-- Extension of scalars keeps adic systems of flat modules. -/
theorem isAdicFlat_scalarSystem {Y : WeilSheaf S F ℤ_[ℓ]} (h : IsAdicFlat ℓ (levelSystem Y)) :
    IsAdicFlat ℓ ((scalarSystem S F E).obj Y).obj.a := by
  let adj := sheafComposeAdjunction (lisseEtaleTopology S F)
    (coextendRestrictScalarsAdj.{0} ℤ_[ℓ] (IntegerRing E))
  let adj' := sheafComposeAdjunction (lisseEtaleTopology S F)
    (ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap ℤ_[ℓ] (IntegerRing E)))
  have := adj.leftAdjoint_preservesColimits
  have := adj'.rightAdjoint_preservesLimits
  have := adj'.right_adjoint_additive
  exact h.map (sheafCompose (lisseEtaleTopology S F)
    (ModuleCat.coextendScalars.{0, 0, 0} (algebraMap ℤ_[ℓ] (IntegerRing E))))

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The `m`-th member of the system of torsion elements is killed by `ℓ ^ m`. -/
theorem isModule_scalarSystem (Z : Set (SemiInvariant S)) (J : FlasqueComplex.{0, 0} k) (n : ℕ)
    (u : ℤ_[ℓ]ˣ) :
    Adic.IsModule ℓ ((scalarSystem S F E).obj (torsionSheaf S F Z J n u)) := fun m ↦ by
  have := (sheafComposeAdjunction (lisseEtaleTopology S F)
    (ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0}
      (algebraMap ℤ_[ℓ] (IntegerRing E)))).right_adjoint_additive
  refine (sheafCompose (lisseEtaleTopology S F) (ModuleCat.coextendScalars.{0, 0, 0}
    (algebraMap ℤ_[ℓ] (IntegerRing E)))).nsmul_id_obj_eq_zero
      (X := levelSheaf (torsionSheaf S F Z J n u) m) ?_
  ext p x
  let x' : PowerTorsion ℓ m (J.obj n ((p.unop.toChart m).locusRing Z)) := x
  exact x'.pow_smul

section

variable (S F E)

variable (u : ℤ_[ℓ]ˣ) (J : FlasqueComplex.{0, 0} k) (n : ℕ)

/-- The torsion elements as a system of modules. -/
def torsionModule : Adic.ModuleSystem S F E :=
  ⟨(scalarSystem S F E).obj (torsionSheaf S F ∅ J n u), isModule_scalarSystem ∅ J n u⟩

/-- The torsion cocycles as a system of modules. -/
def cycleModule : Adic.ModuleSystem S F E :=
  ⟨(scalarSystem S F E).obj (torsionCycles S F ∅ u J n), (Adic.IsModule ℓ).prop_of_mono
    ((scalarSystem S F E).map (kernelSheafι _)) (isModule_scalarSystem ∅ J n u)⟩

end

section

variable [NeZero (ℓ : k)] (c : SemiInvariant S) (u : ℤ_[ℓ]ˣ) (J : UnitsResolution.{0, 0} k)

variable (S F) in
/-- The differential from the torsion elements to the torsion cocycles. -/
abbrev toCycles (n : ℕ) : torsionSheaf S F ∅ J.toFlasqueComplex n u ⟶
    torsionCycles S F ∅ u J.toFlasqueComplex (n + 1) :=
  kernelSheafLift (torsionDifferential_comp ∅ u J.toFlasqueComplex n)

omit [NeZero (ℓ : k)] in
/-- The sections on the open parts have no higher derived functors at the torsion elements. -/
theorem isZero_derivedFunctor_torsionSheaf (n j : ℕ) :
    IsZero ((derivedFunctor (openSections S F c) (j + 1)).obj
      (torsionSheaf S F ∅ J.toFlasqueComplex n u)) :=
  isZero_derivedFunctor (isIso_openSections_torsionSheaf c ∅ J.toFlasqueComplex n u) (by lia)

/-- The classes that contain the derived functors at the torsion cocycles. -/
theorem prop_derivedFunctor_torsionCycles {Q : ObjectProperty (WeilSheaf S F ℤ_[ℓ])}
    [Q.IsClosedUnderIsomorphisms] [Q.ContainsZero] {n : ℕ} {j : ℤ}
    (h₀ : j = 0 → Q ((openSections S F c).obj (torsionCycles S F ∅ u J.toFlasqueComplex n)))
    (h : ∀ m : ℕ, j = m + 1 →
      Q (cokernel ((openSections S F c).map (toCycles S F u J (n + m))))) :
    Q ((derivedFunctor (openSections S F c) j).obj
      (torsionCycles S F ∅ u J.toFlasqueComplex n)) :=
  prop_derivedFunctor (shortExact_torsionCycles S F ∅ u J)
    (isZero_derivedFunctor_torsionSheaf c u J) h₀ h

/-- Where the cohomology of the complex of the sections on the open parts vanishes, its cocycles are
an adic system of flat modules. -/
theorem isAdicFlat_openSections_torsionCycles {n : ℕ}
    (h : IsZero (cokernel ((openSections S F c).map (toCycles S F u J n)))) : IsAdicFlat ℓ
      ((scalarSystem S F E).obj ((openSections S F c).obj
        (torsionCycles S F ∅ u J.toFlasqueComplex n))).obj.a := by
  let L := openSections S F c ⋙ scalarSystem S F E ⋙ forgetSystem S F (IntegerRing E)
  let H (m : ℕᵒᵖ) := scalarSystem S F E ⋙ forgetSystem S F (IntegerRing E) ⋙ (evaluation _ _).obj m
  have hT (n : ℕ) : IsAdicFlat ℓ (L.obj (torsionSheaf S F ∅ J.toFlasqueComplex n u)) :=
    isAdicFlat_scalarSystem (isAdicFlat_levelSystem c ∅ J n u)
  have hS (n : ℕ) := shortExact_torsionCycles S F ∅ u J n
  obtain ⟨w, h₁⟩ := exact_map_comp (G := openSections S F c) hS n
  obtain ⟨w', h₂⟩ := exact_map_comp_of_isZero (G := openSections S F c) hS h
  exact isAdicFlat_of_exact (i := L.map (kernelSheafι _))
    (f := L.map (toCycles S F u J n ≫ kernelSheafι _))
    (g := L.map (toCycles S F u J (n + 1) ≫ kernelSheafι _)) (hT n) (hT (n + 1)) (hT (n + 1 + 1))
    (fun m ↦ ((openSections S F c) ⋙ H m).map_mono (kernelSheafι _)) (fun m ↦ ⟨_, h₁.map (H m)⟩)
      (fun m ↦ ((ShortComplex.mk _ _ w').map (H m)).zero) (h₂.map (H (op 1)))

end

end Supplements.WebsterWilliamson
