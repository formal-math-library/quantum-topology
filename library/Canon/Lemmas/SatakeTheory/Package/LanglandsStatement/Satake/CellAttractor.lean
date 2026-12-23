import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsStatement.Satake.CellWindow
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints
import Canon.Lemmas.LanglandsStatement.Satake.LongestArc
import Canon.Lemmas.LanglandsStatement.Satake.SlotWeight
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.TorusMonodromic

/-!
# Attracting and repelling loci

Let `t^l` have level `N` and give the coordinates of its chart in weight bases the weights of
`M γ` and rotation, `γ` positive on the positive roots and separating the weights, `2 N ≤ M`. In
the closed set of the loops of level `N` the locus where the coordinates of negative weight vanish
is the semi-infinite cell of `l`, and the locus where those of positive weight vanish is carried
by an arc of the longest Weyl element into a cell of degree `-⟨2ρ, l⟩`, so it meets the Schubert
cell of `ν` in dimension at most half of `⟨2ρ, ν - l⟩`.

## Main definitions

* `MatrixRealisation.frameZeroLocus`: the points of a chart where some coordinates vanish.

## Main results

* `MatrixRealisation.exists_latticeColumns`: the columns of the chart of `t^l`.
* `MatrixRealisation.semiInfiniteCell_eq_attractingLocus`: the attracting locus; the cell is
  empty where `t^l` has not level `N` (`MatrixRealisation.semiInfiniteCell_eq_empty`).
* `MatrixRealisation.exists_repellingLocus_subset`: the repelling locus.
* `MatrixRealisation.topologicalKrullDim_repellingLocus_inter_schubertCell_le`: its dimension.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry HopfAlgebra Topology

namespace SatakePackage

/-- A locally closed set whose closed points lie in a locally closed set lies in it. -/
theorem IsLocallyClosed.subset_of_closedPoints {α : Type*} [TopologicalSpace α] [JacobsonSpace α]
    {A B : Set α} (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (h : A ∩ closedPoints α ⊆ B) : A ⊆ B := by
  intro x hx
  obtain ⟨_, -, hx'⟩ := Set.mem_iUnion₂.1 (IsLocallyClosed.subset_biUnion_of_closedPoints
    (s := ({()} : Finset Unit)) (f := fun _ => B) (fun _ _ => hB) hA
    (h.trans fun y hy => Set.mem_iUnion₂.2 ⟨(), Finset.mem_singleton_self _, hy⟩) hx)
  exact hx'

end SatakePackage

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

attribute [local instance] sectionsAlgebra zariskiTopologyPoints

open _root_.Grassmannian (ProductVariables)
open SatakePackage.Grassmannian (variableWeight)

section Locus

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
  (hJ : ∀ j, Function.Injective (J j)) (g : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)

/-- The points of a chart where the coordinates in `S` vanish. -/
def frameZeroLocus (S : Set (ProductVariables J)) : Set (ρ.latticeAmbient N k).left :=
  ((ρ.frameChart N k hJ g).opensRange : Set (ρ.latticeAmbient N k).left) \
    ⋃ i ∈ S, ((ρ.latticeAmbient N k).left.basicOpen
      (ρ.frameChartEquiv N k hJ g (MvPolynomial.X i)) : Set (ρ.latticeAmbient N k).left)

theorem isLocallyClosed_frameZeroLocus (S : Set (ProductVariables J)) :
    IsLocallyClosed (ρ.frameZeroLocus N hJ g S) :=
  (ρ.frameChart N k hJ g).opensRange.2.isLocallyClosed.inter
    (isOpen_biUnion fun _ _ => TopologicalSpace.Opens.isOpen _).isClosed_compl.isLocallyClosed

theorem frameChart_pointToPoint_mem_frameZeroLocus_iff (S : Set (ProductVariables J))
    (y : ProductVariables J → k) :
    ρ.frameChart N k hJ g (MvPolynomial.pointToPoint y) ∈ ρ.frameZeroLocus N hJ g S ↔
      ∀ i ∈ S, y i = 0 := by
  simp only [frameZeroLocus, Set.mem_sdiff, Set.mem_iUnion, SetLike.mem_coe,
    ρ.frameChart_pointToPoint_mem_basicOpen_iff hJ g, exists_prop, not_exists, not_and, not_not]
  exact and_iff_right ⟨_, rfl⟩

/-- The locus in the coordinates of the chart in any order of the entries. -/
theorem frameZeroLocus_eq_diff_iUnion {n r : ℕ} (e : ProductVariables J ≃ Fin n)
    (ε : Fin r ↪ Fin n) {S : Set (ProductVariables J)}
    (hε : ∀ i, i ∈ Set.range ε ↔ e.symm i ∈ S) :
    ρ.frameZeroLocus N hJ g S =
      ((ρ.frameChart N k hJ g).opensRange : Set (ρ.latticeAmbient N k).left) \
        ⋃ j, ((ρ.latticeAmbient N k).left.basicOpen
          ((ρ.frameCoordinates N k hJ g e).coord (ε j)) : Set (ρ.latticeAmbient N k).left) := by
  refine congrArg (_ \ ·) (Set.ext fun z => ?_)
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi, hz⟩
    obtain ⟨j, hj⟩ := (hε (e i)).2 (by rwa [e.symm_apply_apply])
    exact ⟨j, by rwa [hj, ρ.frameCoordinates_coord N k hJ g e]⟩
  · rintro ⟨j, hz⟩
    refine ⟨e.symm (ε j), (hε _).1 ⟨j, rfl⟩, ?_⟩
    rwa [← ρ.frameCoordinates_coord N k hJ g e, e.apply_symm_apply]

end Locus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {ρ : MatrixRealisation k H} (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {N : ℕ}
  {l : X →+ ℤ}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The lattice slots of `t^l` are the columns of a chart. -/
theorem exists_latticeColumns (N : ℕ) (l : X →+ ℤ) :
    ∃ (d : ρ.AmbientDim N) (J : ∀ j, Fin (d j) → ρ.Slots j N),
      (∀ j, Function.Injective (J j)) ∧
        ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot l (F j).weight N p := by
  classical
  let S := fun j => {p : ρ.Slots j N // InLatticeSlot l (F j).weight N p}
  refine ⟨fun j => ⟨Fintype.card (S j), Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩,
    fun j a => ((Fintype.equivFin (S j)).symm a).1,
    fun j => Subtype.val_injective.comp (Equiv.injective _), fun j p => ⟨?_, fun hp => ?_⟩⟩
  · rintro ⟨a, rfl⟩
    exact ((Fintype.equivFin (S j)).symm a).2
  · exact ⟨Fintype.equivFin (S j) ⟨p, hp⟩, by simp⟩

include F in
/-- The cell of a translation that has not level `N` is empty. -/
theorem semiInfiniteCell_eq_empty (hG : IsReductive k H) {γ : X →+ ℤ}
    (hγ : ∀ α ∈ P.positiveRoots, 0 < γ α) (hl : ¬ρ.IsBounded N (P.loopPoint l)) :
    ρ.semiInfiniteCell P N l = ∅ := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  refine Set.not_nonempty_iff_eq_empty.1 fun h => hl ?_
  obtain ⟨z, hz⟩ := nonempty_inter_closedPoints h (ρ.isLocallyClosed_semiInfiniteCell P N l)
  obtain ⟨g, ⟨hg, u, hu, hgu⟩, -⟩ := (ρ.semiInfiniteCell_inter_closedPoints hG P l).subset hz
  exact isBounded_loopPoint_of_isRaising F
    (fun j => (F j).isRaising_pointMatrix hG (ρ.isComatrix j) hγ hu)
    (ρ.isBounded_of_class_eq hG P hgu.symm hg)

variable {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Windows are row spans in the frames exactly when the windows in the weight bases are those of
the matrices. -/
theorem window_eq_span_iff {x : LoopGroup k H k} {j : Fin ρ.count} {m : Type*}
    (B : m → ρ.Slots j N → k) :
    ρ.window N x j = Submodule.span k (Set.range fun a =>
        Matrix.vecMul (B a) (slotShift N (F j).basis 0)) ↔
      frameWindow F N x j = Submodule.span k (Set.range B) := by
  have hB : Submodule.span k (Set.range fun a =>
      Matrix.vecMul (B a) (slotShift N (F j).basis 0)) =
      (Submodule.span k (Set.range B)).map (slotShift N (F j).basis 0).vecMulLinear := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hB, window_eq_map_frameWindow F N x j]
  refine (Submodule.map_injective_of_injective fun v w h => ?_).eq_iff
  have := congrArg (fun z => Matrix.vecMul z (slotShift N (F j).inv 0)) h
  simpa [Matrix.vecMul_vecMul, slotShift_inv_mul_basis] using this

variable (hJ : ∀ j, Function.Injective (J j))
  (hJl : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot l (F j).weight N p)

include hJ hJl

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The point of a loop in the chart, by matrices indexed by the lattice slots. -/
theorem loopClosedPoint_eq_chart_of_cellMatrix {x : LoopGroup k H k}
    (B : ∀ j, {p : ρ.Slots j N // InLatticeSlot l (F j).weight N p} → ρ.Slots j N → k)
    (h1 : ∀ j p, B j p p.1 = 1) (h0 : ∀ j p q, p ≠ q → B j p q.1 = 0)
    (hspan : ∀ j, frameWindow F N x j = Submodule.span k (Set.range (B j))) :
    ρ.loopClosedPoint N x = ρ.frameChart N k hJ (weightSlotFrame F N)
      (MvPolynomial.pointToPoint fun i : ProductVariables J =>
        B i.1 ⟨J i.1 i.2.1, (hJl _ _).1 ⟨_, rfl⟩⟩ i.2.2.1) := by
  classical
  refine (ρ.loopClosedPoint_eq_frameChart_iff hJ _ x _).2 fun j => ?_
  have hM : ρ.pointMatrix J (fun i : ProductVariables J =>
      B i.1 ⟨J i.1 i.2.1, (hJl _ _).1 ⟨_, rfl⟩⟩ i.2.2.1) j =
      Matrix.of fun a => B j ⟨J j a, (hJl _ _).1 ⟨_, rfl⟩⟩ := by
    refine Grassmannian.map_productNormal J hJ _ (Matrix.ext fun a b => ?_) fun p => by simp
    rcases eq_or_ne a b with rfl | hab
    · rw [Matrix.one_apply_eq]
      exact h1 j ⟨J j a, (hJl _ _).1 ⟨_, rfl⟩⟩
    · rw [Matrix.one_apply_ne hab]
      exact h0 j _ ⟨J j b, (hJl _ _).1 ⟨_, rfl⟩⟩ fun e =>
        hab (hJ j (congrArg Subtype.val e))
  rw [hM]
  refine (window_eq_span_iff F fun a => B j ⟨J j a, (hJl _ _).1 ⟨_, rfl⟩⟩).2 ?_
  rw [hspan j]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    obtain ⟨a, rfl⟩ := (hJl j p).2 hp
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩

variable {M : ℤ} {γ : X →+ ℤ} (hG : IsReductive k H) (hl : ρ.IsBounded N (P.loopPoint l))

include hG hl

/-- A bounded `u t^ν` at a point of the chart of `t^l` whose entries do not lower `f`, which `u`
raises strictly, has `ν = l`. -/
theorem eq_of_loopClosedPoint_eq_chart {u : LoopGroup k H k} {ν f : X →+ ℤ}
    (hu : ∀ j, ((F j).pointMatrix u).IsRaising (fun a => f ((F j).weight a)) ∧
      ((F j).pointMatrix u⁻¹).IsRaising (fun a => f ((F j).weight a)))
    (hg : ρ.IsBounded N (u * P.loopPoint ν)) {y : ProductVariables J → k}
    (hy : ρ.loopClosedPoint N (u * P.loopPoint ν) =
      ρ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint y))
    (hf : ∀ j a (q : {p // p ∉ Set.range (J j)}), y ⟨j, (a, q)⟩ ≠ 0 →
      f ((F j).weight (J j a).down.1) ≤ f ((F j).weight q.1.down.1)) : ν = l := by
  classical
  have hwin := (ρ.loopClosedPoint_eq_frameChart_iff hJ _ _ y).1 hy
  have hν := isBounded_loopPoint_of_isRaising F hu hg
  have hiff : ∀ j p, InLatticeSlot ν (F j).weight N p ↔ InLatticeSlot l (F j).weight N p := by
    intro j p
    obtain ⟨B, h1, h0, hs, hspan⟩ := exists_cellMatrix F hu hg j
    have h := (window_eq_span_iff F (fun a => ρ.pointMatrix J y j a)).1 (hwin j)
    choose e he using fun p : {p : ρ.Slots j N // InLatticeSlot l (F j).weight N p} =>
      (hJl j p.1).2 p.2
    have hrange : Set.range (fun p => ρ.pointMatrix J y j (e p)) =
        Set.range fun a => ρ.pointMatrix J y j a := by
      refine Set.Subset.antisymm (Set.range_comp_subset_range e _) ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨⟨J j a, (hJl _ _).1 ⟨_, rfl⟩⟩, congrArg _ (hJ j (he _))⟩
    have hone := fun a b => congrFun (congrFun (ρ.pointMatrix_submatrix hJ y j) a) b
    simp only [Matrix.submatrix_apply, id] at hone
    refine Submodule.leading_unique (f := fun p : ρ.Slots j N => f ((F j).weight p.down.1))
      (M' := fun p => ρ.pointMatrix J y j (e p)) h1 h0 hs (fun p => ?_) (fun p q hpq => ?_)
      (fun p q hq hne => ?_) (by rw [← hspan, h, hrange]) p
    · rw [← he p, hone, Matrix.one_apply_eq]
    · rw [← he q, hone, Matrix.one_apply_ne fun e' =>
        hpq (Subtype.ext (by rw [← he p, ← he q, e']))]
    · have hq' : q ∉ Set.range (J j) := fun hq' => hq ((hJl j q).1 hq')
      have e1 : ρ.pointMatrix J y j (e p) q = y ⟨j, (e p, ⟨q, hq'⟩)⟩ := by
        rw [MatrixRealisation.pointMatrix, Matrix.map_apply,
          Grassmannian.productNormal_apply J j _ hq', MvPolynomial.eval_X]
      have h2 := hf j (e p) ⟨q, hq'⟩ (e1 ▸ hne)
      rwa [he p] at h2
  have hpt := (ρ.loopClosedPoint_eq_iff_window_eq (N := N)).2 fun j =>
    window_eq_of_inLatticeSlot_iff F hν hl j (hiff j)
  obtain ⟨R, hR⟩ := P.exists_radicalLoops
  have hmem : ∀ m : X →+ ℤ, loopQuotientPoint k H (CommAlgCat.of k k) (P.loopPoint m) ∈
      P.semiInfiniteOrbit m := fun m => ⟨1, (hR 1).1 R.one_mem, by simp⟩
  exact P.eq_of_mem_semiInfiniteOrbit hG
    ((ρ.loopClosedPoint_eq_iff_class hG P hν hl).1 hpt ▸ hmem ν) (hmem l)

variable (hM : 2 * (N : ℤ) ≤ M) (hγ : ∀ α ∈ P.positiveRoots, 0 < γ α)
  (hχ : ∀ j, Set.InjOn γ (Set.range (F j).weight))

include hM hγ hχ

/-- **The attracting locus of `t^l` is its semi-infinite cell.** -/
theorem semiInfiniteCell_eq_attractingLocus :
    ρ.semiInfiniteCell P N l = ρ.frameZeroLocus N hJ (weightSlotFrame F N)
        {i | variableWeight J (fun j => slotWeight γ M (F j).weight) i < 0} ∩
      closure (ρ.levelPoints N Set.univ) := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hZ := (ρ.isLocallyClosed_frameZeroLocus N hJ (weightSlotFrame F N)
    {i | variableWeight J (fun j => slotWeight γ M (F j).weight) i < 0}).inter
    (isClosed_closure (s := ρ.levelPoints N Set.univ)).isLocallyClosed
  refine subset_antisymm
    ((ρ.isLocallyClosed_semiInfiniteCell P N l).subset_of_closedPoints hZ ?_)
    (hZ.subset_of_closedPoints (ρ.isLocallyClosed_semiInfiniteCell P N l) ?_)
  · intro z hz
    obtain ⟨g, ⟨hg, u, hu, hgu⟩, rfl⟩ :=
      (ρ.semiInfiniteCell_inter_closedPoints hG P l).subset hz
    have hraise := fun j => (F j).isRaising_pointMatrix hG (ρ.isComatrix j) hγ hu
    have hb : ρ.IsBounded N (u * P.loopPoint l) := ρ.isBounded_of_class_eq hG P hgu.symm hg
    choose B h1 h0 hs hspan using fun j => exists_cellMatrix F hraise hb j
    refine ⟨?_, subset_closure ⟨g, ⟨hg, trivial⟩, rfl⟩⟩
    rw [(ρ.loopClosedPoint_eq_iff_class hG P hg hb).2 hgu.symm,
      loopClosedPoint_eq_chart_of_cellMatrix F hJ hJl B h1 h0 hspan,
      ρ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ]
    rintro ⟨j, a, q, hq⟩ hneg
    by_contra hne
    have hp : InLatticeSlot l (F j).weight N (J j a) := (hJl _ _).1 ⟨_, rfl⟩
    have hq' : ¬InLatticeSlot l (F j).weight N q := fun h => hq ((hJl _ _).2 h)
    exact ((coordinateWeight_neg_iff hM (hχ j) hp hq').1 hneg).not_gt (hs j _ q hq' hne)
  · rintro z ⟨⟨hz, hcl⟩, hc⟩
    obtain ⟨y, rfl⟩ := ρ.exists_eq_frameChart_pointToPoint hJ _ hc hz.1
    obtain ⟨g, ⟨hg, -⟩, he⟩ :=
      (ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_univ).subset ⟨hcl, hc⟩
    obtain ⟨ν, u, hu, hgu⟩ :=
      P.exists_mem_semiInfiniteOrbit hG (loopQuotientPoint k H (CommAlgCat.of k k) g)
    have hraise := fun j => (F j).isRaising_pointMatrix hG (ρ.isComatrix j) hγ hu
    have hb : ρ.IsBounded N (u * P.loopPoint ν) := ρ.isBounded_of_class_eq hG P hgu.symm hg
    have hνl : ν = l := by
      refine eq_of_loopClosedPoint_eq_chart F hJ hJl hG hl hraise hb
        ((ρ.loopClosedPoint_eq_iff_class hG P hb hg).2 hgu |>.trans he) fun j a q hne => ?_
      by_contra hlt
      have hp : InLatticeSlot l (F j).weight N (J j a) := (hJl _ _).1 ⟨_, rfl⟩
      have hq' : ¬InLatticeSlot l (F j).weight N q.1 := fun h => q.2 ((hJl _ _).2 h)
      exact hne ((ρ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ _ _ y).1 hz ⟨j, (a, q)⟩
        ((coordinateWeight_neg_iff hM (hχ j) hp hq').2 (not_le.1 hlt).le))
    subst hνl
    exact ((ρ.semiInfiniteCell_inter_closedPoints hG P ν).superset
      ⟨g, ⟨hg, u, hu, hgu⟩, he⟩).1

/-- **The repelling locus of `t^l` is carried by a jet into a cell of degree `-⟨2ρ, l⟩`.** -/
theorem exists_repellingLocus_subset :
    ∃ (a : ArcGroup k H k) (μ : X →+ ℤ), μ P.twoRho = -l P.twoRho ∧
      ρ.frameZeroLocus N hJ (weightSlotFrame F N)
          {i | 0 < variableWeight J (fun j => slotWeight γ M (F j).weight) i} ∩
          closure (ρ.levelPoints N Set.univ) ⊆
        (ρ.jetTranslation N (ArcGroup.jetPoint a (2 * N))).hom.left ⁻¹'
          ρ.semiInfiniteCell P N μ := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨a, w, ha, hrho, hw⟩ := P.exists_longestArc hG
  set A := ArcGroup.toLoopGroup k H k a with hA
  refine ⟨a, w l, hrho l, IsLocallyClosed.subset_of_closedPoints ?_
    ((ρ.isLocallyClosed_semiInfiniteCell P N (w l)).preimage
      (ρ.jetTranslation N (ArcGroup.jetPoint a (2 * N))).hom.left.continuous) ?_⟩
  · exact (ρ.isLocallyClosed_frameZeroLocus N hJ _ _).inter isClosed_closure.isLocallyClosed
  rintro z ⟨⟨hz, hcl⟩, hc⟩
  obtain ⟨y, rfl⟩ := ρ.exists_eq_frameChart_pointToPoint hJ _ hc hz.1
  obtain ⟨g, ⟨hg, -⟩, he⟩ :=
    (ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_univ).subset ⟨hcl, hc⟩
  obtain ⟨μ, u, hu, hgu⟩ :=
    P.exists_mem_semiInfiniteOrbit hG (loopQuotientPoint k H (CommAlgCat.of k k) (A * g))
  obtain ⟨c, hcu⟩ := loopQuotientPoint_ground_eq_iff.1 hgu
  obtain ⟨ν, rfl⟩ := w.surjective μ
  -- `g` is the class of `(a⁻¹ u a) t^ν`
  set v := A⁻¹ * u * A with hv
  have hclass : loopQuotientPoint k H (CommAlgCat.of k k) (v * P.loopPoint ν) =
      loopQuotientPoint k H (CommAlgCat.of k k) g := by
    refine loopQuotientPoint_ground_eq_iff.2 ⟨a⁻¹ * c, ?_⟩
    rw [map_mul, map_inv, hcu, ← hA, hv, ha]
    group
  have hb : ρ.IsBounded N (v * P.loopPoint ν) := ρ.isBounded_of_class_eq hG P hclass.symm hg
  -- `a` permutes the weight spaces
  have hperm : ∀ (j : Fin ρ.count) (p q : Fin (ρ.size j)),
      ((F j).pointMatrix A p q ≠ 0 →
        -w γ ((F j).weight p) = (-γ) ((F j).weight q)) ∧
      ((F j).pointMatrix A⁻¹ p q ≠ 0 →
        (-γ) ((F j).weight p) = -w γ ((F j).weight q)) := by
    intro j p q
    have hc' := ρ.isComatrix j
    have h1 : (F j).pointMatrix (P.loopPoint (w γ) * A) =
        (F j).pointMatrix (A * P.loopPoint γ) := by
      rw [ha]; simp [hA]
    have h2 : (F j).pointMatrix (A⁻¹ * P.loopPoint (w γ)) =
        (F j).pointMatrix (P.loopPoint γ * A⁻¹) := by
      rw [ha, hA]; group
    rw [(F j).pointMatrix_mul hc', (F j).pointMatrix_mul hc',
      (F j).pointMatrix_loopPoint, (F j).pointMatrix_loopPoint] at h1 h2
    have key : ∀ {s : LaurentSeries k} {m n : ℤ}, s ≠ 0 →
        HahnSeries.single m 1 * s = s * HahnSeries.single n 1 → m = n := by
      intro s m n hs h
      rw [mul_comm s] at h
      have h' := congrArg HahnSeries.order (mul_right_cancel₀ hs h)
      simpa using h'
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · have h := congrFun (congrFun h1 p) q
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      rw [key hne h, AddMonoidHom.neg_apply]
    · have h := congrFun (congrFun h2 p) q
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      rw [← key hne h.symm, AddMonoidHom.neg_apply]
  have hraise : ∀ j, ((F j).pointMatrix v).IsRaising (fun b => (-γ) ((F j).weight b)) ∧
      ((F j).pointMatrix v⁻¹).IsRaising (fun b => (-γ) ((F j).weight b)) := by
    intro j
    have hc' := ρ.isComatrix j
    obtain ⟨h1, h2⟩ := (F j).isRaising_pointMatrix hG hc' (γ := -w γ)
      (fun α hα => by have := hw γ hγ α hα; simp only [AddMonoidHom.neg_apply]; omega) hu
    have hinv : v⁻¹ = A⁻¹ * u⁻¹ * A := by rw [hv]; group
    rw [hinv, hv]
    simp only [(F j).pointMatrix_mul hc']
    exact ⟨h1.conj (fun p q => (hperm j p q).1) (fun p q => (hperm j p q).2)
        ((F j).pointMatrix_inv_mul hc' A),
      h2.conj (fun p q => (hperm j p q).1) (fun p q => (hperm j p q).2)
        ((F j).pointMatrix_inv_mul hc' A)⟩
  have hνl : ν = l := by
    refine eq_of_loopClosedPoint_eq_chart F hJ hJl hG hl hraise hb
      ((ρ.loopClosedPoint_eq_iff_class hG P hb hg).2 hclass |>.trans he) fun j b q hne => ?_
    simp only [AddMonoidHom.neg_apply, neg_le_neg_iff]
    by_contra hlt
    have hp : InLatticeSlot l (F j).weight N (J j b) := (hJl _ _).1 ⟨_, rfl⟩
    have hq' : ¬InLatticeSlot l (F j).weight N q.1 := fun h => q.2 ((hJl _ _).2 h)
    exact hne ((ρ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ _ _ y).1 hz ⟨j, (b, q)⟩
      ((coordinateWeight_pos_iff hM (hχ j) hp hq').2 (not_le.1 hlt)))
  subst hνl
  rw [Set.mem_preimage, ← he, ρ.jetTranslation_loopClosedPoint N a
    fun j => ((ρ.isBounded_iff N).1 hg j).1]
  exact ((ρ.semiInfiniteCell_inter_closedPoints hG P (w ν)).superset
    ⟨A * g, ⟨ρ.isBounded_toLoopGroup_mul hg a, u, hu, hgu⟩, rfl⟩).1

/-- **The repelling locus meets the cell of `ν` in dimension at most half of `⟨2ρ, ν - l⟩`.** -/
theorem topologicalKrullDim_repellingLocus_inter_schubertCell_le {ν : X →+ ℤ}
    (hν : P.IsDominant ν) {e : ℕ} (he : (ν - l) P.twoRho ≤ 2 * e) :
    topologicalKrullDim ↥(ρ.frameZeroLocus N hJ (weightSlotFrame F N)
      {i | 0 < variableWeight J (fun j => slotWeight γ M (F j).weight) i} ∩
        ρ.schubertCell P N ν) ≤ e := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨a, μ, hμ, hsub⟩ := exists_repellingLocus_subset F hJ hJl hG hl hM hγ hχ
  set σ := ρ.jetTranslation N (ArcGroup.jetPoint a (2 * N)) with hσ
  set Z := ρ.frameZeroLocus N hJ (weightSlotFrame F N)
    {i | 0 < variableWeight J (fun j => slotWeight γ M (F j).weight) i} ∩ ρ.schubertCell P N ν
  have hmaps : Z ⊆ σ.hom.left ⁻¹' (ρ.semiInfiniteCell P N μ ∩ ρ.schubertCell P N ν) := by
    refine ((ρ.isLocallyClosed_frameZeroLocus N hJ _ _).inter
      (ρ.isLocallyClosed_schubertCell P ν)).subset_of_closedPoints
      ((ρ.isLocallyClosed_semiInfiniteCell_inter_schubertCell P μ ν).preimage
        σ.hom.left.continuous) ?_
    rintro z ⟨⟨hz, hzν⟩, hc⟩
    obtain ⟨g, ⟨hg, b, hb⟩, rfl⟩ := (ρ.schubertCell_inter_closedPoints hG P hν).subset ⟨hzν, hc⟩
    refine ⟨hsub ⟨hz, subset_closure ⟨g, ⟨hg, trivial⟩, rfl⟩⟩, ?_⟩
    rw [hσ, ρ.jetTranslation_loopClosedPoint N a fun j => ((ρ.isBounded_iff N).1 hg j).1]
    obtain ⟨c, hc'⟩ := loopQuotientPoint_ground_eq_iff.1 hb
    exact ((ρ.schubertCell_inter_closedPoints hG P hν).superset
      ⟨_, ⟨ρ.isBounded_toLoopGroup_mul hg a, a * b, loopQuotientPoint_ground_eq_iff.2
        ⟨c, by rw [map_mul, hc']; group⟩⟩, rfl⟩).1
  have : IsIso σ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map σ.hom))
  have hind : IsInducing (Set.MapsTo.restrict σ.hom.left Z _ hmaps) :=
    IsInducing.subtypeVal.of_comp_iff.1
      (σ.hom.left.isOpenEmbedding.isInducing.comp IsInducing.subtypeVal)
  refine hind.topologicalKrullDim_le.trans
    (ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hG P hν ?_)
  rw [AddMonoidHom.sub_apply] at he
  rw [AddMonoidHom.add_apply, hμ]
  omega

end SatakePackage.LanglandsStatement.MatrixRealisation

end
