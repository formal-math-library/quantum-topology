import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Canon.Lemmas.LanglandsSatake.CompactFinrankEq
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.Lemmas.SatakeTheory.SchubertCells.ParitySpan
import Canon.Lemmas.SatakeTheory.SchubertCells.PavedUnion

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
  ClassicalLanglands LanglandsStatement Semipurity SheafOfModules

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

/-- Precomposition commutes with reading extensions in an integer degree. -/
theorem precomp_intExtEquiv_symm {R : Type*} [Field R] {C : Type*} [Category C] [Abelian C]
    [Linear R C] [HasExt.{w} C] {A A' Y : C} (f : A' ⟶ A) {i : ℤ} {q : ℕ} (h : (q : ℤ) = i)
    (y : Ext A Y q) :
    IntExt.precomp (k := R) f Y i ((intExtEquiv (k := R) A Y h).symm y) =
      (intExtEquiv (k := R) A' Y h).symm ((Ext.mk₀ f).comp y (zero_add q)) := by
  refine (intExtEquiv (k := R) A' Y h).injective
    (Eq.trans ?_ (LinearEquiv.apply_symm_apply _ _).symm)
  exact congrArg (fun z => (Ext.mk₀ f).comp z (zero_add q))
    ((intExtEquiv (k := R) A Y h).apply_symm_apply y)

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
/-- The strata have extensions of `O_n` by itself in even degrees only. -/
theorem subsingleton_ext_stratum_ofDim (n : ℕ) (b : Λ) (q : ℕ) (hq : q ≠ 2 * m b) :
    Subsingleton (Ext.{u} ((S.toExtStratification (structureModuleOfDim X n)).stratumObj b)
      (structureModuleOfDim X n) q) :=
  ((hm b).finrank_ext_ofDim (S.isLocallyClosed b) (hd b) n q).1 fun h => hq h.2

include hm hd in
/-- The dimensions of the extensions with supports in a closed union of cells. -/
theorem finrank_ext_cells_ofDim (n : ℕ) (C : LowerSet Λ) (q : ℕ) :
    FiniteDimensional k (Ext.{u} ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) q) ∧
    Module.finrank k (Ext.{u} ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) q) =
      Nat.card {b // b ∈ C ∧ d b = n ∧ q = 2 * m b} := by
  classical
  let T := S.toExtStratification (structureModuleOfDim X n)
  have (b : Λ) (q : ℕ) :
      FiniteDimensional k (Ext.{u} (T.stratumObj b) (structureModuleOfDim X n) q) :=
    ((hm b).finrank_ext_ofDim (S.isLocallyClosed b) (hd b) n q).2.1
  obtain ⟨hfin, hdim⟩ := T.finrank_ext_eq_sum (k := k) (structureModuleOfDim X n)
    (subsingleton_ext_stratum_ofDim S hm hd n) C q
  refine ⟨hfin, hdim.trans ?_⟩
  refine (Finset.sum_congr rfl fun b _ =>
    ((hm b).finrank_ext_ofDim (S.isLocallyClosed b) (hd b) n q).2.2).trans ?_
  rw [Finset.sum_boole, Nat.cast_id]
  exact (Nat.card_eq_finsetCard _).symm.trans
    (Nat.card_congr (Equiv.subtypeEquivRight fun b => by simp))

include hm hd in
/-- The dimensions of the extensions with supports in a closed union of cells, in integer
degrees. -/
theorem finrank_intExt_cells (C : LowerSet Λ) (a n : ℕ) :
    FiniteDimensional k (IntExt ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) ((n : ℤ) - ((a : ℤ) - n))) ∧
    Module.finrank k (IntExt ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) ((n : ℤ) - ((a : ℤ) - n))) =
      Nat.card {b // b ∈ C ∧ d b = n ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := by
  by_cases hna : a ≤ 2 * n
  · obtain ⟨hf, hr⟩ := finrank_ext_cells_ofDim S hm hd n C (2 * n - a)
    let e := intExtEquiv (k := k)
      ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj (structureModuleOfDim X n))
      (structureModuleOfDim X n) (i := (n : ℤ) - ((a : ℤ) - n)) (m := 2 * n - a) (by omega)
    refine ⟨Module.Finite.equiv e.symm, (e.finrank_eq.trans hr).trans ?_⟩
    exact Nat.card_congr (Equiv.subtypeEquivRight fun b => by
      constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, h₂, by omega⟩)
  · have : Subsingleton (IntExt ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
        (structureModuleOfDim X n)) (structureModuleOfDim X n) ((n : ℤ) - ((a : ℤ) - n))) :=
      ⟨fun _ _ => funext fun i => absurd i.2 (by omega)⟩
    refine ⟨inferInstance, Module.finrank_zero_of_subsingleton.trans ?_⟩
    have : IsEmpty {b // b ∈ C ∧ d b = n ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} :=
      ⟨fun b => by have := b.2.2.1; have := b.2.2.2; omega⟩
    exact (Nat.card_of_isEmpty).symm

variable [IsProper X.hom]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

include hm hd in
/-- The dimensions of the equivariant functionals of a closed union of cells. -/
theorem finrank_equivariant_cells (C : LowerSet Λ) (a n : ℕ) :
    FiniteDimensional k ((SupportDual.equivariantFunctor (R := differentialOperatorSheaf X) k
      (structureModuleOfDim X n) (S.isClosed_closedUnion C).isLocallyClosed n
        ((a : ℤ) - n)).obj (structureModuleOfDim X n)) ∧
    Module.finrank k ((SupportDual.equivariantFunctor (R := differentialOperatorSheaf X) k
      (structureModuleOfDim X n) (S.isClosed_closedUnion C).isLocallyClosed n
        ((a : ℤ) - n)).obj (structureModuleOfDim X n)) =
      Nat.card {b // b ∈ C ∧ d b = n ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := by
  obtain ⟨τ, hτ, -⟩ := exists_perfect_yonedaMap (holonomicComplexes X)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X)
    (LanglandsSatake.hasNatDuality_structureModuleOfDim X)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X n) n
  obtain ⟨e, -⟩ := LanglandsSatake.exists_linearEquiv_equivariant_dual
    (M := structureModuleOfDim X n) (S.isClosed_closedUnion C).isLocallyClosed
    ((a : ℤ) - n) τ hτ
  obtain ⟨hf, hr⟩ := finrank_intExt_cells S hm hd C a n
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Subspace.dual_finrank_eq.trans hr)⟩

include hm hd in
/-- **The count of the classes of a closed union of cells.** -/
theorem finrank_closedCohomology_cells (C : LowerSet Λ) (a : ℕ) :
    FiniteDimensional k (Paired.closedCohomology X (S.isClosed_closedUnion C) a) ∧
    Module.finrank k (Paired.closedCohomology X (S.isClosed_closedUnion C) a) =
      Nat.card {b // b ∈ C ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := by
  classical
  have := Fintype.ofFinite Λ
  have hV := finrank_equivariant_cells S hm hd C a
  let E := fun n : ℕ => (SupportDual.equivariantFunctor (R := differentialOperatorSheaf X) k
    (structureModuleOfDim X n) (S.isClosed_closedUnion C).isLocallyClosed n
      ((a : ℤ) - n)).obj (structureModuleOfDim X n)
  let s := Finset.univ.image d
  have hzero : ∀ n, n ∉ s → Subsingleton (E n) := fun n hn => by
    have := (hV n).1
    refine Module.finrank_zero_iff.1 ((hV n).2.trans ?_)
    have : IsEmpty {b // b ∈ C ∧ d b = n ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} :=
      ⟨fun b => hn (Finset.mem_image.2 ⟨b.1, Finset.mem_univ _, b.2.2.1⟩)⟩
    exact Nat.card_of_isEmpty
  let res : (∀ n, E n) →ₗ[k] ∀ n : s, E n :=
    LinearMap.pi fun n => LinearMap.proj (R := k) (φ := fun n => E n) n.1
  have hres : Function.Bijective res := by
    refine ⟨fun x y hxy => funext fun n => ?_, fun z =>
      ⟨fun n => if hn : n ∈ s then z ⟨n, hn⟩ else 0, funext fun n => dif_pos n.2⟩⟩
    by_cases hn : n ∈ s
    · exact congrFun hxy ⟨n, hn⟩
    · exact (hzero n hn).elim _ _
  let e : (Paired.closedCohomology X (S.isClosed_closedUnion C) a) ≃ₗ[k] ∀ n : s, E n :=
    LinearEquiv.ofBijective res hres
  have := fun n : s => (hV n).1
  refine ⟨Module.Finite.equiv e.symm, (e.finrank_eq.trans (Module.finrank_pi_fintype k)).trans ?_⟩
  rw [Finset.sum_congr rfl fun n _ => (hV n.1).2, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun b => ⟨b.2.1, b.2.2.1, b.2.2.2.2⟩
      invFun := fun b => ⟨⟨d b.1, Finset.mem_image.2 ⟨b.1, Finset.mem_univ _, rfl⟩⟩,
        ⟨b.1, b.2.1, rfl, b.2.2⟩⟩
      left_inv := fun ⟨n, b⟩ => Sigma.subtype_ext (Subtype.ext b.2.2.1) rfl
      right_inv := fun _ => rfl }

omit [IsProper X.hom]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
include hm hd in
/-- A map out of the extensions with supports in a closed union of cells is zero if it vanishes on
those from closed unions that cover it. -/
theorem eq_zero_of_forall_restr_cells (n : ℕ) {C : LowerSet Λ} {ι : Type*}
    (E : ι → LowerSet Λ) (hE : ∀ i, E i ≤ C) (hcov : ∀ b ∈ C, ∃ i, b ∈ E i) {q : ℕ}
    {W : Type*} [AddCommGroup W]
    (φ : Ext.{u} ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) q →+ W)
    (h : ∀ i y, φ ((Ext.mk₀ (S.restr (structureModuleOfDim X n) (hE i))).comp y (zero_add q)) = 0) :
    φ = 0 :=
  (S.toExtStratification (structureModuleOfDim X n)).eq_zero_of_forall_restr
    (structureModuleOfDim X n) 0 C
    (fun b _ => (S.toExtStratification (structureModuleOfDim X n)).subsingleton_stratum_of_odd
      (structureModuleOfDim X n) (subsingleton_ext_stratum_ofDim S hm hd n) b) E hE hcov φ h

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
      ((a : ℤ) - n)).app (structureModuleOfDim X n)).hom (x n) = 0) : x = 0 := by
  refine funext fun n => Subtype.ext (LinearMap.ext fun b => ?_)
  by_cases hna : a ≤ 2 * n
  swap
  · obtain rfl : b = 0 := funext fun i => absurd i.2 (by omega)
    exact map_zero _
  have hq : ((2 * n - a : ℕ) : ℤ) = (n : ℤ) - ((a : ℤ) - n) := by omega
  let e := intExtEquiv (k := k)
    ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj (structureModuleOfDim X n))
    (structureModuleOfDim X n) hq
  have hφ := eq_zero_of_forall_restr_cells S hm hd n E hE hcov
    ((x n).1.toAddMonoidHom.comp e.symm.toAddEquiv.toAddMonoidHom) fun i y => by
      have hr : (η i).app (structureModuleOfDim X n) =
          S.restr (structureModuleOfDim X n) (hE i) :=
        (hη i n).eq (S.isCanonical_restr _ (hE i))
      have h := precomp_intExtEquiv_symm (R := k) ((η i).app (structureModuleOfDim X n))
        (Y := structureModuleOfDim X n) hq y
      rw [hr] at h
      refine (congrArg (x n).1 h.symm).trans ?_
      rw [← hr]
      exact LinearMap.congr_fun (congrArg Subtype.val (hx i n)) _
  have h := DFunLike.congr_fun hφ (e b)
  exact (congrArg (x n).1 (e.symm_apply_apply b)).symm.trans h

end SatakeTheory

end
