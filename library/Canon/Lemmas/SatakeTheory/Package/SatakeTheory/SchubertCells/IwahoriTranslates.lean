import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellStrata

/-!
# Iwahori cells at a level of the lattice model

The closed points of level `N` of the lattice model fall into the cells `I t^l G(k⟦t⟧)` of the
finitely many translations `t^l` of level `N`.  Each cell lies in the orbit of its translation under
the arcs, and the jets of the Iwahori arcs act by homeomorphisms of the ambient variety that keep
every cell and move any point of one to any other.

## Main results

* `SatakeTheory.levelPoints_univ_eq_iUnion_cells`, `SatakeTheory.disjoint_levelPoints_cell`,
  `SatakeTheory.levelPoints_cell_nonempty_iff`: the partition.
* `SatakeTheory.image_cell_subset_iff`: the orbit that contains a cell.
* `SatakeTheory.exists_homeomorph_of_mem_cell`: the translations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

open Multiplicative (ofAdd)

namespace SatakePackage.SatakeTheory

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}
  {ι : Type u} [Finite ι] {D : HopfAlgebra.CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base}
  [D.P.IsReduced]

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] in
/-- Two loops with one class lie in the same cells. -/
theorem mem_cell_of_class_eq {g g' : LoopGroup k H k} {l : X →+ ℤ}
    (h : loopQuotientPoint k H (CommAlgCat.of k k) g =
      loopQuotientPoint k H (CommAlgCat.of k k) g')
    (hg : g ∈ (D.iwahoriDatum b).cell l) : g' ∈ (D.iwahoriDatum b).cell l := by
  have ha := loopQuotientPoint_ground_eq_iff.1 h
  obtain ⟨i, hi, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg
  exact DoubleCoset.mem_doubleCoset.2 ⟨i, hi, _, mul_mem hc ha, by group⟩

section Translation

variable (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)

include hev htor

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The class of a translation is in its cell. -/
theorem loopPoint_mem_cell (l : X →+ ℤ) : P.loopPoint l ∈ (D.iwahoriDatum b).cell l := by
  rw [HopfAlgebra.BorelTorus.loopPoint_eq_tpow hev htor]
  exact DoubleCoset.mem_doubleCoset.2
    ⟨1, one_mem _, 1, one_mem _, by simp [HopfAlgebra.CellDatum.iwahoriDatum]⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- An element of the cell of `l` has the class of an Iwahori arc times `t^l`. -/
theorem exists_arc_of_mem_cell {g : LoopGroup k H k} {l : X →+ ℤ}
    (hg : g ∈ (D.iwahoriDatum b).cell l) :
    ∃ a : ArcGroup k H k, ArcGroup.toLoopGroup k H k a ∈ D.iwahori b ∧
      loopQuotientPoint k H (CommAlgCat.of k k) g =
        loopQuotientPoint k H (CommAlgCat.of k k)
          (ArcGroup.toLoopGroup k H k a * P.loopPoint l) := by
  obtain ⟨i, hi, c, ⟨c', rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg
  obtain ⟨a, rfl⟩ := D.iwahori_le_range b hi
  refine ⟨a, hi, loopQuotientPoint_ground_eq_iff.2 ⟨c'⁻¹, ?_⟩⟩
  rw [HopfAlgebra.BorelTorus.loopPoint_eq_tpow hev htor, map_inv]
  simp [HopfAlgebra.CellDatum.iwahoriDatum, mul_assoc]

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hG in
/-- A loop of level `N` in a cell gives its translation that level. -/
theorem isBounded_loopPoint_of_mem_cell {g : LoopGroup k H k} {l : X →+ ℤ}
    (hg : g ∈ (D.iwahoriDatum b).cell l) (hb : ρ.IsBounded N g) :
    ρ.IsBounded N (P.loopPoint l) := by
  obtain ⟨a, -, ha⟩ := exists_arc_of_mem_cell P hev htor hg
  have h := ρ.isBounded_toLoopGroup_mul (ρ.isBounded_of_class_eq hG P ha hb) a⁻¹
  rwa [map_inv, inv_mul_cancel_left] at h

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hG in
/-- **The cell of `l` has a point of level `N` exactly when `t^l` has that level.** -/
theorem levelPoints_cell_nonempty_iff {l : X →+ ℤ} :
    (ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
      (D.iwahoriDatum b).cell l)).Nonempty ↔ ρ.IsBounded N (P.loopPoint l) := by
  refine ⟨?_, fun h => ⟨_, P.loopPoint l, ⟨h, _, loopPoint_mem_cell P hev htor l, rfl⟩, rfl⟩⟩
  rintro ⟨_, g, ⟨hb, g', hg', he⟩, rfl⟩
  exact isBounded_loopPoint_of_mem_cell hG P ρ hev htor (mem_cell_of_class_eq he hg') hb

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hG in
/-- **The cells cover the points of level `N`.** -/
theorem levelPoints_univ_eq_iUnion_cells :
    ρ.levelPoints N Set.univ = ⋃ l ∈ {l | ρ.IsBounded N (P.loopPoint l)},
      ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
        (D.iwahoriDatum b).cell l) := by
  refine subset_antisymm ?_ (Set.iUnion₂_subset fun _ _ => Set.image_mono fun _ h => ⟨h.1, trivial⟩)
  rintro _ ⟨g, ⟨hb, -⟩, rfl⟩
  obtain ⟨l, hl⟩ := (D.iwahoriDatum b).exists_cell g
  exact Set.mem_biUnion (isBounded_loopPoint_of_mem_cell hG P ρ hev htor hl hb)
    ⟨g, ⟨hb, g, hl, rfl⟩, rfl⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **A cell lies in an orbit of the arcs exactly when its translation does.** -/
theorem image_cell_subset_iff {l m : X →+ ℤ} :
    loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l ⊆ P.arcOrbit m ↔
      P.grassmannianPoint l ∈ P.arcOrbit m := by
  refine ⟨fun h => h ⟨_, loopPoint_mem_cell P hev htor l, rfl⟩, ?_⟩
  rintro ⟨c, hc⟩ _ ⟨g, hg, rfl⟩
  obtain ⟨a, -, ha⟩ := exists_arc_of_mem_cell P hev htor hg
  refine ⟨a * c, ha ▸ ?_⟩
  obtain ⟨e, he⟩ := loopQuotientPoint_ground_eq_iff.1 hc
  refine loopQuotientPoint_ground_eq_iff.2 ⟨e, ?_⟩
  rw [map_mul, he]
  group

omit hev htor in
include hG P in
/-- **Different cells are disjoint.** -/
theorem disjoint_levelPoints_cell (hsurj : Function.Surjective D.torus) {l l' : X →+ ℤ}
    (hne : l ≠ l') :
    Disjoint (ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
        (D.iwahoriDatum b).cell l))
      (ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
        (D.iwahoriDatum b).cell l')) := by
  have := hG.1
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨n, -, V, -⟩ := HopfAlgebra.exists_weightRep D.torus
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨g, ⟨hb, g₁, hg₁, he₁⟩, rfl⟩ ⟨g', ⟨hb', g₂, hg₂, he₂⟩, he⟩
  have hc := (ρ.loopClosedPoint_eq_iff_class hG P hb' hb).1 he
  exact hne (HopfAlgebra.CellDatum.cell_unique V b hsurj hg₁
    (mem_cell_of_class_eq (he₂.trans (hc.trans he₁.symm)) hg₂))

include hG in
/-- **The jets of Iwahori arcs move any point of a cell to any other and keep every cell.** -/
theorem exists_homeomorph_of_mem_cell {l : X →+ ℤ} {x y : (ρ.latticeAmbient N k).left}
    (hx : x ∈ ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
      (D.iwahoriDatum b).cell l))
    (hy : y ∈ ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
      (D.iwahoriDatum b).cell l)) :
    ∃ e : (ρ.latticeAmbient N k).left ≃ₜ (ρ.latticeAmbient N k).left, e x = y ∧
      ∀ l', e '' ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
          (D.iwahoriDatum b).cell l') ⊆
        ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
          (D.iwahoriDatum b).cell l') := by
  obtain ⟨g, ⟨hb, g₁, hg₁, hg⟩, rfl⟩ := hx
  obtain ⟨g', ⟨hb', g₂, hg₂, hg'⟩, rfl⟩ := hy
  obtain ⟨a, ha, hga⟩ := exists_arc_of_mem_cell P hev htor (mem_cell_of_class_eq hg hg₁)
  obtain ⟨a', ha', hga'⟩ := exists_arc_of_mem_cell P hev htor (mem_cell_of_class_eq hg' hg₂)
  let h : ArcGroup k H k := a' * a⁻¹
  have hh : ArcGroup.toLoopGroup k H k h ∈ D.iwahori b := by
    rw [map_mul, map_inv]
    exact mul_mem ha' (inv_mem ha)
  let σ := ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))
  have : IsIso σ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map σ.hom))
  have hσ : ∀ {z : LoopGroup k H k}, ρ.IsBounded N z → σ.hom.left (ρ.loopClosedPoint N z) =
      ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * z) := fun hz =>
    ρ.jetTranslation_loopClosedPoint N h fun j => ((ρ.isBounded_iff N).1 hz j).1
  refine ⟨σ.hom.left.homeomorph, ?_, fun l' => ?_⟩
  · change σ.hom.left _ = _
    rw [hσ hb]
    refine (ρ.loopClosedPoint_eq_iff_class hG P (ρ.isBounded_toLoopGroup_mul hb h) hb').2 ?_
    obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hga
    rw [hga']
    refine loopQuotientPoint_ground_eq_iff.2 ⟨c, ?_⟩
    rw [hc, map_mul, map_inv]
    group
  · rintro _ ⟨_, ⟨z, ⟨hz, z', hz', he⟩, rfl⟩, rfl⟩
    refine ⟨ArcGroup.toLoopGroup k H k h * z, ⟨ρ.isBounded_toLoopGroup_mul hz h, ?_⟩, (hσ hz).symm⟩
    obtain ⟨i, hi, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 (mem_cell_of_class_eq he hz')
    exact ⟨_, DoubleCoset.mem_doubleCoset.2
      ⟨ArcGroup.toLoopGroup k H k h * i, mul_mem hh hi, c, hc, by group⟩, rfl⟩

end Translation

end SatakePackage.SatakeTheory
