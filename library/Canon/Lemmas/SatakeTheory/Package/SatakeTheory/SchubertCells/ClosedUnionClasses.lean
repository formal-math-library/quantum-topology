import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.CellClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.PavedUnion

/-!
# The cohomology of a closed union of cells

Let a smooth proper variety have strata that are cells, the stratum `b` of codimension `m b` in
the components of dimension `d b`.  The extensions of the parts `O_n` of the structure module by
themselves with supports in a stratum are a line in degree `2 m b` for `n = d b` and zero
otherwise, so `H^a` of a closed union has one dimension for each stratum with `a = 2 (d b - m b)`,
and its classes are detected on any closed unions that cover it.

## Main results

* `SatakeTheory.IsCellChart.finrank_ext_ofDim`: the extensions with supports in a cell.
* `SatakeTheory.finrank_closedCohomology_cells`: the count of classes.
* `SatakeTheory.closedCohomology_eq_zero_of_restr`: covering closed unions detect classes.
-/

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement Semipurity SheafOfModules

noncomputable section

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- An affine open with `n` coordinates lies in the part of dimension `n`. -/
theorem le_dimensionLocus_of_coordinateSystem [Smooth X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    U ≤ dimensionLocus X n := fun x hx => by
  obtain ⟨m, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) hx
  obtain rfl : n = m := coordinateSystem_card_eq hU c hx (hV hxV).2
  exact (hV hxV).2

/-- On a subset of the part of dimension `n` the extension by zero of `O_n` is that of `O`. -/
theorem isIso_map_sectionsSupportedInι {P : Set X.left} (hP : IsLocallyClosed P) {n : ℕ}
    (hPn : P ⊆ dimensionLocus X n) :
    IsIso ((extendByZero (R := differentialOperatorSheaf X) hP).map
      (sectionsSupportedInι (structureModule X) (dimensionLocus X n))) := by
  refine isIso_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ P
  · have := isIso_stalkAb_sectionsSupportedInι (structureModule X) (hPn hx)
    have h := stalkExtendByZeroIso_naturality hP
      (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) hx
    rw [← Iso.eq_comp_inv, Category.assoc] at h
    rw [h]
    infer_instance
  · exact ⟨0, (isZero_stalkAb_extendByZero hP _ hx).eq_of_src _ _,
      (isZero_stalkAb_extendByZero hP _ hx).eq_of_src _ _⟩

variable [CharZero k] [Smooth X.hom]

/-- **The extensions of `O_n` by itself with supports in a cell.** -/
theorem IsCellChart.finrank_ext_ofDim [IsAlgClosed k] {Y : Set X.left} {m : ℕ}
    (h : IsCellChart X Y m) (hY : IsLocallyClosed Y) {d : ℕ} (hd : Y ⊆ dimensionLocus X d)
    (n q : ℕ) :
    (¬(d = n ∧ q = 2 * m) → Subsingleton (Ext.{u}
      ((extendByZero hY).obj (structureModuleOfDim X n)) (structureModuleOfDim X n) q)) ∧
    FiniteDimensional k (Ext.{u}
      ((extendByZero hY).obj (structureModuleOfDim X n)) (structureModuleOfDim X n) q) ∧
    Module.finrank k (Ext.{u}
      ((extendByZero hY).obj (structureModuleOfDim X n)) (structureModuleOfDim X n) q) =
        if d = n ∧ q = 2 * m then 1 else 0 := by
  by_cases hn : d = n
  · subst hn
    obtain ⟨hsub, hfin, hrank⟩ := h.ext_eq hY q
    obtain ⟨e₁⟩ := nonempty_linearEquiv_ext_structureModuleOfDim
      (M := structureModuleOfDim X d) hY hd q
    have := isIso_map_sectionsSupportedInι hY hd
    let i := (extendByZero hY).map (sectionsSupportedInι (structureModule X) (dimensionLocus X d))
    let e₂ : Ext.{u} ((extendByZero hY).obj (structureModule X)) (structureModule X) q ≃ₗ[k]
        Ext.{u} ((extendByZero hY).obj (structureModuleOfDim X d)) (structureModule X) q :=
      LinearEquiv.ofLinearMap (LanglandsStatement.extPrecomp i _ q)
        (LanglandsStatement.extPrecomp (inv i) _ q)
        (LinearMap.ext fun β => by simp [LanglandsStatement.extPrecomp, Ext.mk₀_comp_mk₀_assoc])
        (LinearMap.ext fun β => by simp [LanglandsStatement.extPrecomp, Ext.mk₀_comp_mk₀_assoc])
    let e := e₂.trans e₁.symm
    refine ⟨fun hq => @Equiv.subsingleton _ _ e.symm.toEquiv (hsub fun h => hq ⟨rfl, h⟩),
      Module.Finite.equiv e, ?_⟩
    rw [← e.finrank_eq, hrank]
    simp
  · have := subsingleton_ext_structureModuleOfDim_of_disjoint
      (M := structureModuleOfDim X n) hY (n := n)
      (Set.disjoint_left.2 fun x hx hxn => hn (dimensionLocus_unique (hd hx) hxn)) q
    exact ⟨fun _ => this, inferInstance, by
      rw [Module.finrank_zero_of_subsingleton, if_neg fun h => hn h.1]⟩

variable [IsAlgClosed k] {Λ : Type*} [PartialOrder Λ] [Finite Λ]
  (S : Strata X.left.toPresheafedSpace.carrier Λ) {m d : Λ → ℕ}
  (hm : ∀ b, IsCellChart X (S.stratum b) (m b))
  (hd : ∀ b, S.stratum b ⊆ dimensionLocus X (d b))

omit [Finite Λ] in
include hm hd in
/-- The strata have one class each. -/
theorem hasCellClasses : HasCellClasses k S (structureModuleOfDim X) m d where
  subsingleton_ext b n q := ((hm b).finrank_ext_ofDim (S.isLocallyClosed b) (hd b) n q).1
  finite_ext b n q := ((hm b).finrank_ext_ofDim (S.isLocallyClosed b) (hd b) n q).2.1
  finrank_ext_stratum b n q := ((hm b).finrank_ext_ofDim (S.isLocallyClosed b) (hd b) n q).2.2

omit [Finite Λ] in
include hm hd in
/-- The strata have extensions of `O_n` by itself in even degrees only. -/
theorem subsingleton_ext_stratum_ofDim (n : ℕ) (b : Λ) (q : ℕ) (hq : q ≠ 2 * m b) :
    Subsingleton (Ext.{u} ((S.toExtStratification (structureModuleOfDim X n)).stratumObj b)
      (structureModuleOfDim X n) q) :=
  (hasCellClasses S hm hd).subsingleton_stratum n b q hq

include hm hd in
/-- The dimensions of the extensions with supports in a closed union of cells. -/
theorem finrank_ext_cells_ofDim (n : ℕ) (C : LowerSet Λ) (q : ℕ) :
    FiniteDimensional k (Ext.{u} ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) q) ∧
    Module.finrank k (Ext.{u} ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) q) =
      Nat.card {b // b ∈ C ∧ d b = n ∧ q = 2 * m b} :=
  (hasCellClasses S hm hd).finrank_ext n C q

variable [IsProper X.hom]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The Yoneda pairing of the functions of one dimension on a proper variety is perfect. -/
theorem hasPerfectTrace_structureModuleOfDim (n : ℕ) :
    HasPerfectTrace k (structureModuleOfDim X n) (2 * n) :=
  (exists_perfect_yonedaMap (holonomicComplexes X)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X)
    (LanglandsSatake.hasNatDuality_structureModuleOfDim X)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X n) n).imp fun _ h => h.1

include hm hd in
/-- **The count of the classes of a closed union of cells.** -/
theorem finrank_closedCohomology_cells (C : LowerSet Λ) (a : ℕ) :
    FiniteDimensional k (Paired.closedCohomology X (S.isClosed_closedUnion C) a) ∧
    Module.finrank k (Paired.closedCohomology X (S.isClosed_closedUnion C) a) =
      Nat.card {b // b ∈ C ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} :=
  (hasCellClasses S hm hd).finrank_pi hasPerfectTrace_structureModuleOfDim C a rfl

omit [IsProper X.hom]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
include hm hd in
/-- **Classes of a closed union of cells are detected on closed unions that cover it.** -/
theorem closedCohomology_eq_zero_of_restr {C : LowerSet Λ} {ι : Type*}
    (E : ι → LowerSet Λ) (hE : ∀ i, E i ≤ C) (hcov : ∀ b ∈ C, ∃ i, b ∈ E i)
    (η : ∀ i, extendByZero (R := differentialOperatorSheaf X)
        (S.isClosed_closedUnion C).isLocallyClosed ⟶
      extendByZero (S.isClosed_closedUnion (E i)).isLocallyClosed)
    (hη : ∀ i n, IsCanonical ((η i).app (structureModuleOfDim X n))) {a : ℕ}
    (x : Paired.closedCohomology X (S.isClosed_closedUnion C) a)
    (hx : ∀ i n, ((SupportDual.equivariantMap (k := k) (structureModuleOfDim X n) (η i) n
      ((a : ℤ) - n)).app (structureModuleOfDim X n)).hom (x n) = 0) : x = 0 :=
  funext fun n => (hasCellClasses S hm hd).eq_zero_of_equivariantMap E hE hcov η hη (x n)
    fun i => hx i n

end SatakePackage.SatakeTheory

end
