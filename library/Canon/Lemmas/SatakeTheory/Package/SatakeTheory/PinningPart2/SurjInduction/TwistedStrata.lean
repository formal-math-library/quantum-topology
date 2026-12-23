import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Layers
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.ProductSupport

/-!
# Reaching on twisted pairs from the strata of the first Schubert variety

The closure of the twisted pairs lies over the Schubert variety of the first cocharacter. So a
class reaches the classes with supports in it when, over every stratum that is not empty, it
reaches and parity holds.

## Main results

* `SatakeTheory.reaches_pairPoints_of_strata`
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe t u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace HopfAlgebra DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.Strata LanglandsSatake
  SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  SheafOfModules.hasExt smooth_ambientPair

/-- Every class out of an extension from the empty set vanishes. -/
theorem subsingleton_ext_extendByZero_of_empty {X : Scheme.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Z : Set X} (hZ : IsLocallyClosed Z)
    (he : Z = ∅) (M Y : SheafOfModules.{u} R) (q : ℕ) :
    Subsingleton (Ext ((zeroExtension hZ).obj M) Y q) :=
  subsingleton_of_forall_eq 0 fun a => by
    have h : IsZero ((zeroExtension hZ).obj M) := isZero_extendByZero_of_empty hZ he M
    rw [← Ext.mk₀_id_comp a, h.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : BorelTorus k H X) (ρ : MatrixRealisation k H) {a b : ℕ} {θ μ : X →+ ℤ}

/-- **A class reaches on the closed twisted pairs as soon as it does so over the strata.** -/
theorem reaches_pairPoints_of_strata {Λ : Type t} [PartialOrder Λ] [Finite Λ]
    (S : Strata (ρ.latticeAmbient a k).left.toPresheafedSpace.carrier Λ) (T : LowerSet Λ)
    (hT : S.closedUnion T = ρ.schubertVariety P a θ)
    {B M Y : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient b k))}
    {p : ℕ} (v : Ext B M p) (c : ℕ)
    (hlayer : ∀ l ∈ T, (S.stratum l).Nonempty →
      (∀ q, Odd (q + c) → Subsingleton (Ext ((zeroExtension (((S.isLocallyClosed l).preimage
        (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient b k ⟶ _).left.continuous).inter
          (isClosed_closure (s := pairPoints ρ P a b θ μ)).isLocallyClosed)).obj M) Y q)) ∧
      Reaches (((S.isLocallyClosed l).preimage
        (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient b k ⟶ _).left.continuous).inter
          (isClosed_closure (s := pairPoints ρ P a b θ μ)).isLocallyClosed) v Y) :
    Reaches (isClosed_closure (s := pairPoints ρ P a b θ μ)).isLocallyClosed v Y := by
  let f : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient b k ⟶ ρ.latticeAmbient a k := prod.fst
  have hempty : ∀ l, ¬(S.stratum l).Nonempty →
      f.left ⁻¹' S.stratum l ∩ closure (pairPoints ρ P a b θ μ) = ∅ := fun l hl => by
    rw [Set.not_nonempty_iff_eq_empty.1 hl, Set.preimage_empty, Set.empty_inter]
  refine reaches_of_layers S ⟨f.left, f.left.continuous⟩ isClosed_closure v c T
    (fun x hx => hT.ge (fst_mem_schubertVariety_of_mem_closure_pairPoints P ρ hx))
    (fun l hl => ?_) fun l hl => ?_
  · by_cases hne : (S.stratum l).Nonempty
    · exact (hlayer l hl hne).1
    · exact fun q _ => subsingleton_ext_extendByZero_of_empty _ (hempty l hne) M Y q
  · by_cases hne : (S.stratum l).Nonempty
    · exact (hlayer l hl hne).2
    · intro q r hqr
      have := subsingleton_ext_extendByZero_of_empty (((S.isLocallyClosed l).preimage
        f.left.continuous).inter (isClosed_closure (s := pairPoints ρ P a b θ μ)).isLocallyClosed)
        (hempty l hne) B Y r
      exact fun x => ⟨0, Subsingleton.elim _ _⟩

end SatakePackage.SatakeTheory

end
