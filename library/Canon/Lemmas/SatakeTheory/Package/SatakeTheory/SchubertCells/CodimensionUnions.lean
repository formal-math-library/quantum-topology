import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeltaCount
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.ClosedUnionClasses

/-!
# The classes of one codimension come from the cells of that codimension

Let strata be cells, smaller ones in the closures of larger ones. The extensions of degree `2 q` of
`O_n` by itself with supports in a closed union come from a closed union inside the part of
dimension `n` of dimension at most `n - q`: the one spanned by the cells of codimension `q` there.

## Main results

* `SatakeTheory.IsCellChart.topologicalKrullDim_closure_le`: closures of cells.
* `SatakeTheory.exists_restr_eq_of_codimension`: the classes.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Semipurity SatakePackage.Semipurity SheafOfModules

noncomputable section

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- **The closure of a cell of codimension `m`** in the part of dimension `d` has dimension at most
`d - m`. -/
theorem IsCellChart.topologicalKrullDim_closure_le {Y : Set X.left} {m d : ℕ}
    (h : IsCellChart X Y m) (hd : Y ⊆ dimensionLocus X d) :
    topologicalKrullDim ↥(closure Y) ≤ ((d - m : ℕ) : WithBot ℕ∞) := by
  obtain ⟨U, hU, n, c, hpoly, e, rfl⟩ := h
  let f : PrimeSpectrum Γ(X.left, U) → X.left := fun p => hU.fromSpec p
  let I := Ideal.span (Set.range fun j => c.coord (e j))
  have hI : I.IsPrime := isPrime_span_coord c hpoly e
  have hY : (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))) =
      f '' PrimeSpectrum.zeroLocus (I : Set Γ(X.left, U)) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, I, PrimeSpectrum.zeroLocus_span,
      Set.mem_image, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff]
    constructor
    · rintro ⟨hx, hxc⟩
      exact ⟨hU.primeIdealOf ⟨x, hx⟩, fun j => by_contra fun hj => hxc j
        ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x, hx⟩ _).2 hj),
        hU.fromSpec_primeIdealOf _⟩
    · rintro ⟨p, hp, rfl⟩
      have hx : f p ∈ U := hU.range_fromSpec.le ⟨p, rfl⟩
      refine ⟨hx, fun j hj => (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨f p, hx⟩ _).1 hj ?_⟩
      have hq : hU.primeIdealOf ⟨f p, hx⟩ = p :=
        hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
      rw [hq]
      exact hp j
  have hirr : IsIrreducible ((U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) := by
    rw [hY]
    exact ((PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical _ hI.isRadical).2 hI).image _
      hU.fromSpec.continuous.continuousOn
  obtain ⟨x, hx⟩ := hirr.nonempty
  obtain rfl : d = n :=
    dimensionLocus_unique (hd hx) (le_dimensionLocus_of_coordinateSystem hU c hx.1)
  have hclosed : closure ((U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) ∩ U ⊆
      (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))) := fun y hy =>
    ⟨hy.2, closure_minimal (Set.sdiff_subset_sdiff (Set.subset_univ _) subset_rfl)
      (isClosed_univ.sdiff (isOpen_iUnion fun _ => Opens.isOpen _)) hy.1 |>.2⟩
  refine (AlgebraicGeometry.topologicalKrullDim_le_inter_of_isOpen X.hom isClosed_closure
    hirr.closure U.2 ⟨x, subset_closure hx, hx.1⟩).trans
      ((topologicalKrullDim_mono hclosed).trans ?_)
  exact topologicalKrullDim_coordinateSubspace_le hU c e hI

variable [IsAlgClosed k] {Λ : Type*} [PartialOrder Λ] [Finite Λ]
  (S : Strata X.left.toPresheafedSpace.carrier Λ) {m d : Λ → ℕ}
  (hm : ∀ b, IsCellChart X (S.stratum b) (m b))
  (hd : ∀ b, S.stratum b ⊆ dimensionLocus X (d b))
  (horder : ∀ a b, a ≤ b → S.stratum a ⊆ closure (S.stratum b))

include hm hd horder in
/-- **The extensions of degree `2 q`** with supports in a closed union of cells come from a closed
union in the part of dimension `n` of dimension at most `n - q`. -/
theorem exists_restr_eq_of_codimension (n q : ℕ) (C : LowerSet Λ) :
    ∃ (D : LowerSet Λ) (h : D ≤ C), S.closedUnion D ⊆ dimensionLocus X n ∧
      topologicalKrullDim ↥(S.closedUnion D) ≤ ((n - q : ℕ) : WithBot ℕ∞) ∧
      Function.Surjective fun y : Ext.{u}
          ((extendByZero (S.isClosed_closedUnion D).isLocallyClosed).obj (structureModuleOfDim X n))
          (structureModuleOfDim X n) (2 * q) =>
        (Ext.mk₀ (S.restr (structureModuleOfDim X n) h)).comp y (zero_add (2 * q)) := by
  classical
  let D : LowerSet Λ := lowerClosure {b | b ∈ C ∧ d b = n ∧ m b = q}
  have hmem : ∀ {b'}, b' ∈ D → ∃ b, b ∈ C ∧ d b = n ∧ m b = q ∧ b' ≤ b := fun hb => by
    obtain ⟨b, ⟨h₁, h₂, h₃⟩, hle⟩ := mem_lowerClosure.1 hb
    exact ⟨b, h₁, h₂, h₃, hle⟩
  have hDC : D ≤ C := fun b' hb' => by
    obtain ⟨b, hb, -, -, hle⟩ := hmem hb'
    exact C.lower hle hb
  have hsub : ∀ {b b'}, b' ≤ b → S.stratum b' ⊆ dimensionLocus X (d b) := fun {b b'} hle x hx => by
    obtain ⟨y, hy, hyb⟩ := mem_closure_iff.1 (horder _ _ hle hx) _ (Opens.isOpen _) (hd b' hx)
    exact (dimensionLocus_unique hy (hd b hyb)) ▸ hd b' hx
  refine ⟨D, hDC, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨b', hb', hxb⟩ := S.mem_closedUnion.1 hx
    obtain ⟨b, -, rfl, -, hle⟩ := hmem hb'
    exact hsub hle hxb
  · refine AlgebraicGeometry.topologicalKrullDim_le_of_closedPoints_subset_iUnion X.hom
      (fun b : {b // b ∈ C ∧ d b = n ∧ m b = q} => closure (S.stratum b))
      (fun b => isClosed_closure.isLocallyClosed) (S.isClosed_closedUnion D) (fun x hx => ?_)
      fun b => ?_
    · obtain ⟨b', hb', hxb⟩ := S.mem_closedUnion.1 hx.1
      obtain ⟨b, h₁, h₂, h₃, hle⟩ := hmem hb'
      exact Set.mem_iUnion.2 ⟨⟨b, h₁, h₂, h₃⟩, horder _ _ hle hxb⟩
    · obtain ⟨b, -, rfl, rfl⟩ := b
      exact (hm b).topologicalKrullDim_closure_le (hd b)
  · have hgen : ∀ b ∈ C, d b = n → m b = q → b ∈ D := fun b h₁ h₂ h₃ =>
      subset_lowerClosure ⟨h₁, h₂, h₃⟩
    clear_value D
    let T := S.toExtStratification (structureModuleOfDim X n)
    rcases hDC.eq_or_lt with h | h
    · subst h
      intro z
      refine ⟨z, ?_⟩
      have hid : T.restr (le_refl D) = 𝟙 _ := (S.isCanonical_restr _ le_rfl).eq isCanonical_id
      exact (congrArg (fun f => (Ext.mk₀ f).comp z (zero_add _)) hid).trans (Ext.mk₀_id_comp z)
    · obtain ⟨hfD, hrD⟩ := finrank_ext_cells_ofDim S hm hd n D (2 * q)
      obtain ⟨hfC, hrC⟩ := finrank_ext_cells_ofDim S hm hd n C (2 * q)
      have : FiniteDimensional k
          (Ext.{u} (T.closedObj D) (structureModuleOfDim X n) (2 * q)) := hfD
      have : FiniteDimensional k
          (Ext.{u} (T.closedObj C) (structureModuleOfDim X n) (2 * q)) := hfC
      let L := LanglandsStatement.extPrecomp (k := k) (T.restr hDC) (structureModuleOfDim X n)
        (2 * q)
      change Function.Surjective L
      have hinj : Function.Injective L := T.injective_restr_of_parity _ 0 C
        (fun b _ => T.subsingleton_stratum_of_odd _ (subsingleton_ext_stratum_ofDim S hm hd n) b)
        h _
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
      refine (hrD.trans ?_).trans hrC.symm
      refine Nat.card_congr (Equiv.subtypeEquivRight fun b => ?_)
      exact ⟨fun hb => ⟨hDC hb.1, hb.2⟩, fun hb => ⟨hgen b hb.1 hb.2.1 (by omega), hb.2⟩⟩

end SatakePackage.SatakeTheory

end
