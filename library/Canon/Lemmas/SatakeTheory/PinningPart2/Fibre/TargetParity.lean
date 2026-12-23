import Canon.Lemmas.LanglandsSatake.Fibre.ParityDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.WeightSupported
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece

/-!
# The parity of the second factor

By Poincaré duality the extensions of a holonomic module by `O_n` are dual to its cohomology. So
for a Satake module on the Schubert varieties of one parity, and for its restriction to a closed
set outside which it vanishes, they live in one parity.

## Main results

* `SatakeTheory.subsingleton_ext_structureModuleOfDim_of_pointPushforward`
* `SatakeTheory.subsingleton_ext_extendByZero_of_isParityModule`
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake SheafOfModules

noncomputable section

namespace SatakeTheory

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
    refine Function.Surjective.subsingleton (f := fun x : (pointPushforward X ((n : ℤ) - q)).obj M =>
      x n ⟨2 * n - q, hdeg⟩) fun y => ?_
    classical
    refine ⟨Pi.single n fun m => (show 2 * n - q = m.1 by have := m.2; omega) ▸ y, ?_⟩
    exact congrFun (Pi.single_eq_same
      (M := fun n' : ℕ => IntExt (structureModuleOfDim X n') M ((n' : ℤ) + ((n : ℤ) - q))) n _) _
  have := (hτ M hM _ q (by omega : 2 * n - q + q = 2 * n)).2.subsingleton
  exact subsingleton_of_forall_eq 0 fun a => (Module.forall_dual_apply_eq_zero_iff k a).1
    fun f => congrArg (fun g : Module.Dual k _ => g a) (Subsingleton.elim f 0)

end Duality

section Satake

open MatrixRealisation

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {L : Type u} [AddCommGroup L]
  [Module.Free ℤ L] [Module.Finite ℤ L] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H L) (ρ : MatrixRealisation k H) {N : ℕ} {e : ZMod 2}
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hM : ρ.IsSatakeModule P N M) (he : IsParityModule P ρ N e M)

include hG hM he in
/-- **The restriction of a Satake module of one parity to a closed set that holds its support has
extensions by `O_n` in one parity.** -/
theorem subsingleton_ext_extendByZero_of_isParityModule {Z : Set (ρ.latticeAmbient N k).left}
    (hZ : IsClosed Z)
    (hsupp : ∀ x, x ∉ Z →
      IsZero ((stalkAb (differentialOperatorSheaf (ρ.latticeAmbient N k)) x).obj M))
    {n c : ℕ} (hc : (c : ZMod 2) = n + e) {q : ℕ} (hq : Odd (q + c)) :
    Subsingleton (Ext ((extendByZero hZ.isLocallyClosed).obj M)
      (structureModuleOfDim (ρ.latticeAmbient N k) n) q) := by
  have := subsingleton_ext_structureModuleOfDim_of_pointPushforward
    hM.1 n q
    (subsingleton_pointPushforward_of_isParityModule hG P ρ hM he fun h => by
      rw [← ZMod.natCast_eq_one_iff_odd, Nat.cast_add, hc, ← h] at hq
      push_cast at hq
      rw [show (q : ZMod 2) + ((n : ZMod 2) + ((n : ZMod 2) - q)) = n + n by ring,
        CharTwo.add_self_eq_zero] at hq
      exact zero_ne_one hq)
  have : IsIso (restrictToClosed M hZ) := isIso_restrictToClosed hZ fun x hx => hsupp x hx
  exact Function.Injective.subsingleton (f := fun a : Ext ((extendByZero hZ.isLocallyClosed).obj M)
    (structureModuleOfDim (ρ.latticeAmbient N k) n) q =>
      (Ext.mk₀ (restrictToClosed M hZ)).comp a (zero_add q)) fun a b h => by
    simpa using congrArg (fun z => (Ext.mk₀ (inv (restrictToClosed M hZ))).comp z (zero_add q)) h

end Satake

end SatakeTheory

end
