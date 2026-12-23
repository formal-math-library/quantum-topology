import Canon.Lemmas.LanglandsSatake.CompactFinrankEq
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.SatakeTheory.SchubertCells.PavedUnion

/-!
# Compactly supported cohomology of cells and of their closed unions

On a smooth proper variety, the compactly supported cohomology in degree `j` of a subset of the
part of dimension `n` is dual to the extensions in degree `n - j`, and zero above `n`. So for a
cell of codimension `m`, an affine space, the cohomology in the structure module is a line in
degree `n - 2 m` and zero in all others, and the dimensions of a closed union of cells are those of
its cells.

## Main results

* `SatakeTheory.nonempty_linearEquiv_compactDeRham`
* `SatakeTheory.IsCellChart.finrank_compactDeRham`
* `SatakeTheory.finrank_compactDeRham_cells`
-/

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Y : Set X.left}
  (hY : IsLocallyClosed Y) {n : ℕ} (hn : Y ⊆ dimensionLocus X n) {j : ℤ}

include hn in
/-- Compactly supported cohomology vanishes above the dimension. -/
theorem subsingleton_compactDeRham_of_lt (hj : (n : ℤ) < j) :
    Subsingleton ((compactDeRham X hY j).obj M) := by
  refine ⟨fun φ ψ => funext fun p => Subtype.ext (LinearMap.ext fun a => ?_)⟩
  obtain rfl : a = 0 := funext fun ⟨q, hq⟩ =>
    (Semipurity.subsingleton_ext_structureModuleOfDim_of_disjoint hY (Set.disjoint_left.2
      fun x hx hxp => by have := dimensionLocus_unique hxp (hn hx); omega) q).elim _ _
  exact (map_zero _).trans (map_zero _).symm

variable [IsAlgClosed k]

include hn in
/-- **Compactly supported cohomology is dual to extensions by the structure module.** -/
theorem nonempty_linearEquiv_compactDeRham {q : ℕ} (hq : (q : ℤ) = n - j) :
    Nonempty ((compactDeRham X hY j).obj M ≃ₗ[k]
      Module.Dual k (Ext.{u} ((extendByZero hY).obj M) (structureModule X) q)) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨e⟩ := LanglandsSatake.nonempty_linearEquiv_compactDeRham_dual (M := M) hY
    (holonomicComplexes X) (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X)
    (LanglandsSatake.hasNatDuality_structureModuleOfDim X) hq fun p q hp _ =>
      Semipurity.subsingleton_ext_structureModuleOfDim_of_disjoint hY
        (Set.disjoint_left.2 fun x hx hxp => hp (dimensionLocus_unique hxp (hn hx))) q
  obtain ⟨e'⟩ := Semipurity.nonempty_linearEquiv_ext_structureModuleOfDim (M := M) hY hn q
  exact ⟨e.trans e'.symm.dualMap⟩

include hn in
/-- The dimension of compactly supported cohomology. -/
theorem finrank_compactDeRham_eq_of_ext {d : ℕ → ℕ} (h : ∀ q,
    FiniteDimensional k (Ext.{u} ((extendByZero hY).obj M) (structureModule X) q) ∧
      Module.finrank k (Ext.{u} ((extendByZero hY).obj M) (structureModule X) q) = d q) (j : ℤ) :
    FiniteDimensional k ((compactDeRham X hY j).obj M) ∧
      Module.finrank k ((compactDeRham X hY j).obj M) =
        if j ≤ n then d (n - j).toNat else 0 := by
  obtain hj | hj := lt_or_ge (n : ℤ) j
  · have := subsingleton_compactDeRham_of_lt (M := M) hY hn hj
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton, if_neg hj.not_ge]⟩
  · obtain ⟨e⟩ := nonempty_linearEquiv_compactDeRham (M := M) hY hn
      (Int.toNat_of_nonneg (sub_nonneg.2 hj))
    obtain ⟨hfin, hrank⟩ := h (n - j).toNat
    exact ⟨Module.Finite.equiv e.symm,
      by rw [e.finrank_eq, Subspace.dual_finrank_eq, hrank, if_pos hj]⟩

/-- **The compactly supported cohomology of a cell** of codimension `m` in a variety of dimension
`n` is a line in degree `n - 2 m` and zero in all others. -/
theorem IsCellChart.finrank_compactDeRham {m : ℕ} (h : IsCellChart X Y m)
    (hY : IsLocallyClosed Y) (hn : Y ⊆ dimensionLocus X n) (j : ℤ) :
    FiniteDimensional k ((compactDeRham X hY j).obj (structureModule X)) ∧
      Module.finrank k ((compactDeRham X hY j).obj (structureModule X)) =
        if j = n - 2 * m then 1 else 0 := by
  refine (finrank_compactDeRham_eq_of_ext hY hn (fun q => (h.ext_eq hY q).2) j).imp_right
    fun h => h.trans ?_
  split_ifs <;> omega

/-- **The compactly supported cohomology of a closed union of cells** in a variety of dimension
`n`: the dimension in degree `j` is the number of cells of codimension `m` with `j = n - 2 m`. -/
theorem finrank_compactDeRham_cells {Λ : Type*} [PartialOrder Λ] [Finite Λ]
    (S : Strata X.left.toPresheafedSpace.carrier Λ) {m : Λ → ℕ}
    (hm : ∀ a, IsCellChart X (S.stratum a) (m a)) (C : LowerSet Λ)
    (hn : S.closedUnion C ⊆ dimensionLocus X n) (j : ℤ) :
    FiniteDimensional k ((compactDeRham X (S.isClosed_closedUnion C).isLocallyClosed j).obj
      (structureModule X)) ∧
    Module.finrank k ((compactDeRham X (S.isClosed_closedUnion C).isLocallyClosed j).obj
      (structureModule X)) = Nat.card {a // a ∈ C ∧ j = n - 2 * m a} := by
  refine (finrank_compactDeRham_eq_of_ext (S.isClosed_closedUnion C).isLocallyClosed hn
    (fun q => (finrank_ext_cells S hm C q).imp_right And.right) j).imp_right fun h => h.trans ?_
  split_ifs with hj
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun a => and_congr_right fun _ => by omega)
  · have : IsEmpty {a // a ∈ C ∧ j = n - 2 * m a} := ⟨fun a => by have := a.2.2; omega⟩
    exact Nat.card_of_isEmpty.symm

end SatakeTheory

end
