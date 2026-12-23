import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightSupported

/-!
# The parity of the second factor

By Poincaré duality the extensions of a holonomic module by `O_n` are dual to its cohomology. So
for a Satake module on the Schubert varieties of one parity, and for its restriction to a closed
set outside which it vanishes, they live in one parity.

## Main results

* `SatakeTheory.subsingleton_ext_structureModuleOfDim_of_pointPushforward`
-/

set_option maxSynthPendingDepth 3

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement SatakePackage.LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake
  SheafOfModules

noncomputable section

namespace SatakePackage.SatakeTheory

attribute [local instance] SheafOfModules.hasExt

section Duality

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **A holonomic module has no extensions by `O_n` in the degree opposite to one without
cohomology.** -/
theorem subsingleton_ext_structureModuleOfDim_of_pointPushforward (hM : IsHolonomicDModule M)
    (n q : ℕ) (h : Subsingleton ((pointPushforward X ((n : ℤ) - q)).obj M)) :
    Subsingleton (Ext M (structureModuleOfDim X n) q) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  rcases lt_or_ge (2 * n) q with hq | hq
  · obtain ⟨Φ, hbij, -⟩ := hasNatDuality_structureModuleOfDim X n
    exact (subsingleton_ext_of_natBijective (structureModuleOfDim X n) (2 * n) Φ hbij M
      (fun a => (holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM)) hq).2
  obtain ⟨τ, hτ⟩ := exists_perfect_trace X n
  have hdeg : ((2 * n - q : ℕ) : ℤ) = n + ((n : ℤ) - q) := by omega
  have : Subsingleton (Ext (structureModuleOfDim X n) M (2 * n - q)) := by
    refine Function.Surjective.subsingleton
        (f := fun x : (pointPushforward X ((n : ℤ) - q)).obj M =>
      x n ⟨2 * n - q, hdeg⟩) fun y => ?_
    classical
    refine ⟨Pi.single n fun m => (show 2 * n - q = m.1 by have := m.2; omega) ▸ y, ?_⟩
    exact congrFun (Pi.single_eq_same
      (M := fun n' : ℕ => IntExt (structureModuleOfDim X n') M ((n' : ℤ) + ((n : ℤ) - q))) n _) _
  have := (hτ M hM _ q (by omega : 2 * n - q + q = 2 * n)).2.subsingleton
  exact subsingleton_of_forall_eq 0 fun a => (Module.forall_dual_apply_eq_zero_iff k a).1
    fun f => congrArg (fun g : Module.Dual k _ => g a) (Subsingleton.elim f 0)

end Duality

end SatakePackage.SatakeTheory

end
