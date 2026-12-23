import Canon.Lemmas.Supplements.WebsterWilliamson.TorsionModules

/-!
# Derived direct images without maps to null complexes

Let `c` be a semi-invariant. The derived direct images of the torsion cocycles from the open
substack where `c` does not vanish have no maps to complexes whose cohomology is zero in the sense
of Artin and Rees, if almost all cohomology vanishes.

## Main result

* `Supplements.WebsterWilliamson.leftOrthogonal_cycleModule`
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson FurtherNotions.WebsterWilliamson
open Charts QuotientStack StatementNotions.WebsterWilliamson StatementNotions.EtaleCohomology

noncomputable section

namespace Supplements.WebsterWilliamson

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A short exact sequence gives a distinguished triangle of bounded below complexes. -/
theorem exists_distinguished_of_shortExact {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ (f : (Plus.singleFunctor A 0).obj X ⟶ (Plus.singleFunctor A 0).obj Y)
      (g : (Plus.singleFunctor A 0).obj Y ⟶ (Plus.singleFunctor A 0).obj Z)
      (h : (Plus.singleFunctor A 0).obj Z ⟶ ((Plus.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk f g h ∈ distTriang _ := by
  obtain ⟨_, h⟩ := exists_singleFunctor_distinguished h
  exact ⟨_, _, _, h⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- A short exact sequence of sheaves on the charts gives a distinguished triangle of complexes of
`ℓ`-adic systems. -/
theorem exists_distinguished_scalarSystem {T : ShortComplex (WeilSheaf S F ℤ_[ℓ])}
    (hT : T.ShortExact) {X Y Z : Adic.ModuleSystem S F E}
    (i₁ : X.obj ≅ (scalarSystem S F E).obj T.X₁)
    (i₂ : Y.obj ≅ (scalarSystem S F E).obj T.X₂) (i₃ : Z.obj ≅ (scalarSystem S F E).obj T.X₃) :
    ∃ (f : (Plus.singleFunctor (Adic.ModuleSystem S F E) 0).obj X ⟶ (Plus.singleFunctor _ 0).obj Y)
      (g : (Plus.singleFunctor (Adic.ModuleSystem S F E) 0).obj Y ⟶ (Plus.singleFunctor _ 0).obj Z)
      (h : (Plus.singleFunctor (Adic.ModuleSystem S F E) 0).obj Z ⟶
        ((Plus.singleFunctor (Adic.ModuleSystem S F E) 0).obj X)⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk f g h ∈ distTriang _ := by
  have h := hT.map_of_exact (scalarSystem S F E)
  have w : (i₁.hom ≫ (scalarSystem S F E).map T.f ≫ i₂.inv) ≫
      i₂.hom ≫ (scalarSystem S F E).map T.g ≫ i₃.inv = 0 := by
    rw [Category.assoc, Category.assoc, i₂.inv_hom_id_assoc, ← Functor.map_comp_assoc, T.zero,
      Functor.map_zero, zero_comp, comp_zero]
  have h' : (ShortComplex.mk _ _ w).ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk i₁.symm i₂.symm i₃.symm (i₁.inv_hom_id_assoc _) (i₂.inv_hom_id_assoc _)) h
  obtain ⟨_, h'⟩ := exists_shortExact_homMk h'
  exact exists_distinguished_of_shortExact h'

variable (u : ℤ_[ℓ]ˣ) (J : UnitsResolution.{0, 0} k) (n : ℕ)

section

variable (S F E)

omit [FiniteDimensional ℚ_[ℓ] E]

/-- The torsion elements as a Weil system. -/
def torsionModuleIso : (torsionModule S F E u J.toFlasqueComplex n).obj ≅
    (scalarSystem S F E).obj (torsionSheaf S F ∅ J.toFlasqueComplex n u) := .refl _

/-- The torsion cocycles as a Weil system. -/
def cycleModuleIso : (cycleModule S F E u J.toFlasqueComplex n).obj ≅
    (scalarSystem S F E).obj (torsionCycles S F ∅ u J.toFlasqueComplex n) := .refl _

end

variable (c : SemiInvariant S)

/-- The derived direct images of the torsion elements. -/
theorem leftOrthogonal_torsionModule : (nullComplex S F E).leftOrthogonal
    ((adicExtension F E c.openPart true).obj
      ((Plus.singleFunctor _ 0).obj (torsionModule S F E u J.toFlasqueComplex n))) :=
  leftOrthogonal_adicExtension c (torsionModuleIso S F E u J n)
    (fun _ hi ↦ isZero_derivedFunctor
      (isIso_openSections_torsionSheaf c ∅ J.toFlasqueComplex n u) hi)
        (isAdicFlat_scalarSystem (isAdicFlat_levelSystem c ∅ J n u))

section

variable [NeZero (ℓ : k)]

variable {u J n c} in
/-- The derived direct images of the torsion cocycles in high degrees. -/
theorem leftOrthogonal_cycleModule_of_isZero
    (h : ∀ m ≥ n, IsZero (cokernel ((openSections S F c).map (toCycles S F u J m)))) :
    (nullComplex S F E).leftOrthogonal ((adicExtension F E c.openPart true).obj
      ((Plus.singleFunctor _ 0).obj (cycleModule S F E u J.toFlasqueComplex n))) := by
  exact leftOrthogonal_adicExtension c (cycleModuleIso S F E u J n)
    (fun i hi ↦ prop_derivedFunctor_torsionCycles (Q := IsZero) c u J (hi · |>.elim)
      fun m _ ↦ h _ (n.le_add_right m))
        (isAdicFlat_openSections_torsionCycles c u J (h n le_rfl))

variable {u J c} {b : ℕ}
  (hb : ∀ n ≥ b, IsZero (cokernel ((openSections S F c).map (toCycles S F u J n))))

include hb

/-- The derived direct images of the torsion cocycles, if almost all cohomology vanishes. -/
theorem leftOrthogonal_cycleModule (n : ℕ) :
    (nullComplex S F E).leftOrthogonal ((adicExtension F E c.openPart true).obj
      ((Plus.singleFunctor _ 0).obj (cycleModule S F E u J.toFlasqueComplex n))) := by
  suffices h : ∀ m n, b ≤ n + m → (nullComplex S F E).leftOrthogonal
      ((adicExtension F E c.openPart true).obj ((Plus.singleFunctor _ 0).obj
        (cycleModule S F E u J.toFlasqueComplex n))) from h b n (by lia)
  intro m
  induction m with
  | zero => exact fun n hn ↦ leftOrthogonal_cycleModule_of_isZero fun m hm ↦ hb m (by lia)
  | succ m ih =>
    intro n hn
    obtain ⟨_, _⟩ := exists_isTriangulated_adicExtension F E c.openPart true
    obtain ⟨_, _, _, hT⟩ := exists_distinguished_scalarSystem (shortExact_torsionCycles S F ∅ u J n)
      (cycleModuleIso S F E u J n) (torsionModuleIso S F E u J n) (cycleModuleIso S F E u J (n + 1))
    exact (nullComplex S F E).leftOrthogonal.ext_of_isTriangulatedClosed₁ _
      ((adicExtension F E c.openPart true).map_distinguished _ hT)
        (leftOrthogonal_torsionModule u J n c) (ih (n + 1) (by lia))

end

end Supplements.WebsterWilliamson
