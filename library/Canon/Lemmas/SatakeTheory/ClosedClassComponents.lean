import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.ClosedClassWhole

/-!
# Classes of a closed subset on the components of the variety

A class of a closed subset sees only the components of the variety that meet the subset.

## Main results

* `SatakeTheory.closedCohomology_apply_eq_zero_of_disjoint`
* `SatakeTheory.exists_closedCohomology_apply_ne_zero`: for the whole variety it is otherwise.
-/

universe u

noncomputable section

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

/-- A class of a closed subset is zero on the components of a dimension that the subset misses. -/
theorem closedCohomology_apply_eq_zero_of_disjoint [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom] {Z : Set X.left}
    (hZ : IsClosed Z) {n a : ℕ} (h : Disjoint Z (dimensionLocus X n : Set X.left))
    (x : Paired.closedCohomology X hZ a) : x n = 0 := by
  have h0 : IsZero ((extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed).obj
      (structureModuleOfDim X n)) := isZero_of_stalkAb _ fun y => by
    by_cases hy : y ∈ Z
    · exact IsZero.of_iso (isZero_stalkAb_sectionsSupportedIn _ (Set.disjoint_left.1 h hy))
        (stalkExtendByZeroIso hZ.isLocallyClosed _ hy)
    · exact isZero_stalkAb_extendByZero hZ.isLocallyClosed _ hy
  refine Subtype.ext (LinearMap.ext fun b => ?_)
  suffices hb : b = 0 by subst hb; exact (map_zero _).trans (map_zero _).symm
  funext m
  rw [← Ext.mk₀_id_comp (b m), h0.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
  rfl

/-- A class of the whole variety need not vanish on the components of any dimension that occurs. -/
theorem exists_closedCohomology_apply_ne_zero [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom] {Z : Set X.left}
    (hZ : IsClosed Z) (hZu : Z = Set.univ) {n : ℕ} {x : X.left} (hx : x ∈ dimensionLocus X n) :
    ∃ c : Paired.closedCohomology X hZ 0, c n ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  let U := dimensionLocus X n
  have h0 : 𝟙 (structureModuleOfDim X n) ≠ 0 := fun h => by
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun f : structureModuleOfDim X n ⟶ structureModuleOfDim X n =>
        f.val.app (Opposite.op U)) h)
      (⟨(1 : Γ(X.left, U)), fun y hy hyU => absurd hy hyU⟩)
    exact one_ne_zero (α := Γ(X.left, U)) (congrArg Subtype.val h1)
  let ι : Ext (structureModuleOfDim X n) (structureModuleOfDim X n) 0 :=
    Ext.mk₀ (𝟙 (structureModuleOfDim X n))
  have hι : ι ≠ 0 := fun h => h0 ((Ext.mk₀_bijective _ _).1 (h.trans (Ext.mk₀_zero _ _).symm))
  let b : IntExt (structureModuleOfDim X n) (structureModuleOfDim X n)
      ((n : ℤ) + ((((0 : ℕ) : ℤ)) - n)) :=
    fun m => (show 0 = m.1 by have := m.2; omega) ▸ ι
  let r := ((SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X)
    (structureModuleOfDim X n) hZ n (((0 : ℕ) : ℤ) - n)).app (structureModuleOfDim X n)).hom
  let G : ℕ → Type u := fun p => (SupportDual.equivariantFunctor
    (R := differentialOperatorSheaf X) k (structureModuleOfDim X p) hZ.isLocallyClosed p
    (((0 : ℕ) : ℤ) - p)).obj (structureModuleOfDim X p)
  have h1 : r b = 0 :=
    (Pi.single_eq_same (M := G) n (r b)).symm.trans (hc (Pi.single n (r b) : ∀ p, G p))
  have h2 : b = 0 :=
    (bijective_equivariantOfExt_univ X hZ hZu n _).1 (h1.trans (map_zero r).symm)
  have h3 : b ⟨0, by omega⟩ = 0 := by rw [h2]; rfl
  exact hι h3

end SatakeTheory

end
