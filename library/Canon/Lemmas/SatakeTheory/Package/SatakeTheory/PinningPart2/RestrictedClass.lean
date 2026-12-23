import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stratification
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedClasses
import Canon.Lemmas.SatakeTheory.PinningPart2.ParityStrata

/-!
# The restrictions of a class to the pieces of a stratification

A class `v ∈ Ext^p(A, M)` restricts to every piece by the exact functors of extension by zero,
compatibly with the maps between the pieces. So when the extensions of `M` on the strata by `Y`
live in one parity and composition with the restrictions of `v` is surjective on each stratum,
composition with the restriction of `v` is surjective on each closed union.

## Main results

* `LanglandsStatement.Strata.surjective_restrictedClass_comp`
-/

noncomputable section

universe s u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace

open LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.LanglandsStatement.Strata

open _root_.LanglandsStatement

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {Λ : Type s} [PartialOrder Λ] (S : Strata X Λ)

/-- The restriction of a class to a locally closed subset. -/
def restrictedClass {Z : Set X} (hZ : IsLocallyClosed Z) {A M : SheafOfModules.{u} R} {p : ℕ}
    (v : Ext A M p) : Ext ((extendByZero hZ).obj A) ((extendByZero hZ).obj M) p :=
  letI := (preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ).1
  letI := (preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ).2
  v.mapExactFunctor (extendByZero hZ)

/-- Restrictions of a class commute with the natural maps between extensions by zero. -/
theorem restrictedClass_comp {Z Z' : Set X} (hZ : IsLocallyClosed Z) (hZ' : IsLocallyClosed Z')
    (η : extendByZero (R := R) hZ ⟶ extendByZero hZ') {A M : SheafOfModules.{u} R} {p : ℕ}
    (v : Ext A M p) :
    (restrictedClass hZ v).comp (Ext.mk₀ (η.app M)) (add_zero p) =
      (Ext.mk₀ (η.app A)).comp (restrictedClass hZ' v) (zero_add p) := by
  have := SheafOfModules.isGrothendieckAbelian R
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ'
  exact ExtExternal.mapExactFunctor_naturality η v

/-- Restriction between closed unions is a value of a natural map. -/
theorem exists_natural_restr {C D : LowerSet Λ} (h : D ≤ C) :
    ∃ η : extendByZero (R := R) (S.isClosed_closedUnion C).isLocallyClosed ⟶
      extendByZero (S.isClosed_closedUnion D).isLocallyClosed,
      ∀ M, S.restr M h = η.app M :=
  have hc : coborder (S.closedUnion C) ⊆ coborder (S.closedUnion D) := by
    rw [coborder_eq_univ_iff.2 (S.isClosed_closedUnion C),
      coborder_eq_univ_iff.2 (S.isClosed_closedUnion D)]
  ⟨extendByZeroTrans _ _ hc (closure_mono (S.closedUnion_mono h)),
    fun M => (S.isCanonical_restr M h).eq (isCanonical_extendByZeroTrans hc _)⟩

/-- The inclusion of an open stratum is a value of a natural map. -/
theorem exists_natural_incl {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) :
    ∃ η : extendByZero (R := R) (S.isLocallyClosed a) ⟶
      extendByZero (S.isClosed_closedUnion C).isLocallyClosed,
      ∀ M, S.incl M h = η.app M :=
  have hopen : IsClosed (S.closedUnion C \ S.stratum a) := by
    rw [← S.stratum_union_erase h, Set.union_sdiff_left,
      (S.disjoint_stratum_erase C a).symm.sdiff_eq_left]
    exact S.isClosed_closedUnion _
  ⟨extendByZeroOpen _ (S.isClosed_closedUnion C) hopen,
    fun M => (S.isCanonical_incl M h).eq (isCanonical_extendByZeroOpen _ _ hopen)⟩

variable [Finite Λ] {A M : SheafOfModules.{u} R} (Y : SheafOfModules.{u} R) (e : ℕ) {p : ℕ}

/-- **Classes on closed unions lift.** When the extensions of `M` on the strata live in one parity
and composition with the restrictions of `v` is surjective on each stratum, it is surjective on
each closed union. -/
theorem surjective_restrictedClass_comp (v : Ext A M p) (C : LowerSet Λ)
    (hpar : ∀ a ∈ C, ∀ q, Odd (q + e) →
      Subsingleton (Ext ((extendByZero (S.isLocallyClosed a)).obj M) Y q))
    (hsurj : ∀ a ∈ C, ∀ q r (hqr : p + q = r), Function.Surjective
      fun b : Ext ((extendByZero (S.isLocallyClosed a)).obj M) Y q =>
        (restrictedClass (S.isLocallyClosed a) v).comp b hqr)
    {q r : ℕ} (hqr : p + q = r) :
    Function.Surjective
      fun b : Ext ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj M) Y q =>
        (restrictedClass (S.isClosed_closedUnion C).isLocallyClosed v).comp b hqr :=
  (S.toExtStratification M).surjective_comp_of_parity Y e (S.toExtStratification A)
    (fun C => restrictedClass (S.isClosed_closedUnion C).isLocallyClosed v)
    (fun a => restrictedClass (S.isLocallyClosed a) v)
    (fun {C D} h => by
      obtain ⟨η, hη⟩ := S.exists_natural_restr (R := R) h
      change (restrictedClass _ v).comp (Ext.mk₀ (S.restr M h)) _ =
        (Ext.mk₀ (S.restr A h)).comp _ _
      rw [hη, hη]
      exact restrictedClass_comp _ _ η v)
    (fun {C a} h => by
      obtain ⟨η, hη⟩ := S.exists_natural_incl (R := R) h
      change (Ext.mk₀ (S.incl A h)).comp _ _ =
        (restrictedClass _ v).comp (Ext.mk₀ (S.incl M h)) _
      rw [hη, hη]
      exact (restrictedClass_comp _ _ η v).symm)
    C hpar hsurj hqr

end SatakePackage.LanglandsStatement.Strata

end
