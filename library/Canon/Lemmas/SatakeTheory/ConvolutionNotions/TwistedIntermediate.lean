/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Image
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.TwistedLocal
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.IntermediateProducts
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ProductCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.OpenIntermediate
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.TwistedLayer
import Canon.Lemmas.SatakeCategory.PushforwardIntermediate

/-!
# Twisted products of intersection cohomology modules

The twisted exterior product of `IC_l` and `IC_m` is the intersection cohomology module of the
twisted product of their orbits: the intermediate extension of the structure sheaf of the pairs
`(g Λ₀, g h Λ₀)` with `g` in the orbit of `l` and `h` in the orbit of `m`.

## Main results

* `SatakeTheory.exists_isIntermediateExtensionOfStructure_twistedProduct`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace HopfAlgebra DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakeTheory

section Topology

variable {Z ι : Type*} [TopologicalSpace Z]

/-- **Locally closed subsets of charts are glued on closed points.** -/
theorem exists_isLocallyClosed_of_charts [JacobsonSpace Z] {V : ι → Type*}
    [∀ i, TopologicalSpace (V i)] {j : ∀ i, V i → Z} (hj : ∀ i, IsOpenEmbedding (j i))
    {T : ∀ i, Set (V i)} (hT : ∀ i, IsLocallyClosed (T i)) {Q : Set Z} (hQ : Q ⊆ closedPoints Z)
    (hcov : Q ⊆ ⋃ i, Set.range (j i)) (hTQ : ∀ i, ∀ z ∈ closedPoints (V i), z ∈ T i ↔ j i z ∈ Q) :
    ∃ S, IsLocallyClosed S ∧ S ∩ closedPoints Z = Q ∧ ∀ i, j i ⁻¹' S = T i := by
  have hpre (i) : j i ⁻¹' (⋃ i, j i '' T i) = T i := by
    refine subset_antisymm ?_ ((Set.subset_preimage_image _ _).trans
      (Set.preimage_mono (Set.subset_iUnion (fun i => j i '' T i) i)))
    have : JacobsonSpace (V i) := .of_isOpenEmbedding (hj i)
    rw [Set.preimage_iUnion]
    refine Set.iUnion_subset fun i' => (((hT i').image (hj i').isInducing
      (hj i').isOpen_range.isLocallyClosed).preimage
        (hj i).continuous).subset_of_inter_closedPoints_subset (hT i) ?_
    rintro z ⟨⟨z', hz', e⟩, hz⟩
    refine (hTQ i z hz).2 (e ▸ (hTQ i' z' ?_).1 hz')
    rw [← (hj i).preimage_closedPoints, Set.mem_preimage, ← e] at hz
    rwa [← (hj i').preimage_closedPoints]
  refine ⟨⋃ i, j i '' T i, ?_, subset_antisymm ?_ fun q hq => ⟨?_, hQ hq⟩, hpre⟩
  · refine ⟨⋃ i, j i '' coborder (T i), closure (⋃ i, j i '' T i),
      isOpen_iUnion fun i => (hj i).isOpenMap _ (hT i).isOpen_coborder, isClosed_closure,
      subset_antisymm (Set.subset_inter (Set.iUnion_mono fun i => Set.image_mono subset_coborder)
        subset_closure) ?_⟩
    rintro _ ⟨h, hcl⟩
    obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.1 h
    refine Set.mem_iUnion.2 ⟨i, z, closure_inter_coborder.subset ⟨?_, hz⟩, rfl⟩
    rw [← hpre i]
    exact (hj i).isOpenMap.preimage_closure_subset_closure_preimage hcl
  · rintro _ ⟨h, hc⟩
    obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.1 h
    exact (hTQ i z ((hj i).preimage_closedPoints.subset hc)).1 hz
  · obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.1 (hcov hq)
    exact Set.mem_iUnion.2 ⟨i, z, (hTQ i z ((hj i).preimage_closedPoints.subset (hQ hq))).2 hq, rfl⟩

/-- A set is irreducible if its parts in the members of an open cover are and any two of them that
are not empty meet. -/
theorem isIrreducible_of_isOpen_cover {S : Set Z} (hne : S.Nonempty) {U : ι → Set Z}
    (hU : ∀ i, IsOpen (U i)) (hS : S ⊆ ⋃ i, U i) (hirr : ∀ i, IsPreirreducible (S ∩ U i))
    (hmeet : ∀ i i', (S ∩ U i).Nonempty → (S ∩ U i').Nonempty → (S ∩ (U i ∩ U i')).Nonempty) :
    IsIrreducible S := by
  refine ⟨hne, fun O O' hO hO' ⟨x, hx, hxO⟩ ⟨y, hy, hyO⟩ => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hS hx)
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 (hS hy)
  obtain ⟨z, hz, hzi, hzi'⟩ := hmeet i i' ⟨x, hx, hi⟩ ⟨y, hy, hi'⟩
  obtain ⟨w, ⟨hw, -⟩, hwO, hwi⟩ :=
    hirr i O (U i') hO (hU i') ⟨x, ⟨hx, hi⟩, hxO⟩ ⟨z, ⟨hz, hzi⟩, hzi'⟩
  obtain ⟨v, ⟨hv, -⟩, hvO⟩ := hirr i' O O' hO hO' ⟨w, ⟨hw, hwi⟩, hwO⟩ ⟨y, ⟨hy, hi'⟩, hyO⟩
  exact ⟨v, hv, hvO⟩

end Topology

/-- The zero module is the intermediate extension of the empty set. -/
theorem isIntermediateExtensionOfStructure_empty {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsZero M) :
    IsIntermediateExtensionOfStructure X ∅ M :=
  isIntermediateExtensionOfStructure_iff.2 ⟨isHolonomicDModule_of_isZero hM,
    isZeroOn_of_isZero_stalkAb fun x _ => (SheafOfModules.stalkAb _ x).map_isZero hM,
    fun _ _ _ => ⟨fun _ => hM.eq_of_tgt _ _, fun _ => hM.eq_of_src _ _⟩, fun _ hx => hx.elim⟩

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.BorelTorus k H X}
  {ρ : MatrixRealisation k H} {a N : ℕ} {l m : X →+ ℤ} (hl : P.IsDominant l) (hm : P.IsDominant m)
  (hbl : ρ.IsBounded N (P.loopPoint l)) (hbm : ρ.IsBounded a (P.loopPoint m))

section Chart

variable {U : Over (Spec (CommRingCat.of k))} {u : U ⟶ ρ.latticeAmbient (a + N) k}
  {e : ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (a + N) k} [IsClosedImmersion e.left]
  {j : U ⨯ ρ.latticeAmbient (a + N) k ⟶ ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient (a + N) k}
  [IsOpenImmersion j.left] (hju : j ≫ prod.fst = prod.fst ≫ u)
  (hloop : ∀ p : baseOver k k ⟶ U, (p ≫ u).left (IsLocalRing.closedPoint k) ∈
      closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}) →
    ∃ y, ρ.IsBounded N y ∧ p ≫ u = ρ.loopPoint (a + N) y ∧ ∀ h, ρ.IsBounded a h →
      prod.lift p (ρ.loopPoint a h ≫ e) ≫ j =
        prod.lift (ρ.loopPoint (a + N) y) (ρ.loopPoint (a + N) (y * h)))

variable (P l m u e) in
/-- The points of a chart over the cells of `l` and `m`. -/
def chartCells : Set (U ⨯ ρ.latticeAmbient (a + N) k).left :=
  (prod.fst : U ⨯ ρ.latticeAmbient (a + N) k ⟶ _).left ⁻¹'
      (u.left ⁻¹' ρ.schubertCell P (a + N) l) ∩
    (prod.snd : U ⨯ ρ.latticeAmbient (a + N) k ⟶ _).left ⁻¹' (e.left '' ρ.schubertCell P a m)

include hG hl hm hbl hbm hju hloop in
/-- The closed points over the cells are the pairs over the orbits. -/
theorem mem_chartCells_iff (x : baseOver k k ⟶ U ⨯ ρ.latticeAmbient (a + N) k) :
    x.left (IsLocalRing.closedPoint k) ∈ chartCells P l m u e ↔
      (x ≫ j).left (IsLocalRing.closedPoint k) ∈ pairPoints ρ P (a + N) (a + N) l m := by
  have hN {g : LoopGroup k H k} (hg : ρ.IsBounded N g) : ρ.IsBounded (a + N) g :=
    isBounded_mono ρ (Nat.le_add_left N a) hg
  have hcl := ρ.schubertCell_inter_closedPoints hG P (N := a + N) hl
  have hcm := ρ.schubertCell_inter_closedPoints hG P (N := a) hm
  constructor
  · rintro ⟨h₁, w, hw, hwx⟩
    have h₁ : ((x ≫ prod.fst) ≫ u).left (IsLocalRing.closedPoint k) ∈
        ρ.schubertCell P (a + N) l := h₁
    obtain ⟨y, hy, hyu, hval⟩ := hloop (x ≫ prod.fst)
      (schubertVariety_subset_closure_bounded hG P ρ hbl h₁.1)
    rw [hyu] at h₁
    have hyl := (ρ.loopClosedPoint_mem_levelPoints hG P (hN hy)).1
      (hcl.subset ⟨h₁, closedPoint_mem_closedPoints (ρ.loopPoint (a + N) y)⟩)
    have hwc : w ∈ closedPoints (ρ.latticeAmbient a k).left := by
      rw [← e.left.isClosedEmbedding.preimage_closedPoints, Set.mem_preimage, hwx]
      exact closedPoint_mem_closedPoints (x ≫ prod.snd)
    obtain ⟨h, ⟨hh, hhm⟩, rfl⟩ := hcm.subset ⟨hw, hwc⟩
    have hx : ρ.loopPoint a h ≫ e = x ≫ prod.snd := eq_of_closedPoint_eq hwx
    have hv := hval h hh
    rw [hx, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id] at hv
    exact ⟨⟨y, h⟩, ⟨hN hy, Nat.add_comm N a ▸ isBounded_mul ρ hy hh, hyl, hhm⟩,
      congrArg (fun f => f.left (IsLocalRing.closedPoint k)) hv.symm⟩
  · rintro ⟨⟨g, h⟩, ⟨hg, hgh, hgl, hhm⟩, hx⟩
    have hx : prod.lift (ρ.loopPoint (a + N) g) (ρ.loopPoint (a + N) (g * h)) = x ≫ j :=
      eq_of_closedPoint_eq hx
    have hxu : (x ≫ prod.fst) ≫ u = ρ.loopPoint (a + N) g := by
      rw [Category.assoc, ← hju, ← Category.assoc, ← hx, prod.lift_fst]
    obtain ⟨y, hy, hyu, hval⟩ := hloop (x ≫ prod.fst) (by
      rw [hxu]
      exact subset_closure ⟨g, isBounded_of_mem_closure_arcOrbit hG P ρ hbl (subset_closure hgl),
        rfl⟩)
    obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 ((ρ.loopClosedPoint_eq_iff_class hG P
      (hN hy) hg).1 (congrArg (fun f => f.left (IsLocalRing.closedPoint k)) (hyu.symm.trans hxu)))
    have hcm' := P.arc_mul_mem_arcOrbit m c hhm
    have hca := isBounded_of_mem_closure_arcOrbit hG P ρ hbm (subset_closure hcm')
    have hyc : y * (ArcGroup.toLoopGroup k H k c * h) = g * h := by
      rw [hc, mul_assoc, mul_inv_cancel_left]
    have : Mono j := Over.mono_of_mono_left _
    have hv := hval _ hca
    rw [← hyu, hxu, hyc, hx, cancel_mono] at hv
    refine ⟨?_, _, (hcm.superset ⟨_, ⟨hca, hcm'⟩, rfl⟩).1,
      congrArg (fun f => f.left (IsLocalRing.closedPoint k))
        ((prod.lift_snd _ _).symm.trans (congrArg (· ≫ prod.snd) hv))⟩
    have : ((x ≫ prod.fst) ≫ u).left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P (a + N) l := by
      rw [hxu]
      exact (hcl.superset ⟨g, ⟨hg, hgl⟩, rfl⟩).1
    exact this

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The points over the cells are locally closed. -/
theorem isLocallyClosed_chartCells : IsLocallyClosed (chartCells P l m u e) :=
  ((ρ.isLocallyClosed_schubertCell P l).preimage u.left.continuous).preimage
      (Scheme.Hom.continuous _) |>.inter
    (((ρ.isLocallyClosed_schubertCell P m).image e.left.isClosedEmbedding.isInducing
      e.left.isClosedEmbedding.isClosed_range.isLocallyClosed).preimage (Scheme.Hom.continuous _))

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
  (hA : ρ.IsIntersectionCohomology P (a + N) l A)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hB : ρ.IsIntersectionCohomology P a m B)

include hG hl hm hA hB in
/-- On a chart the exterior product of `IC_l` and `IC_m` is the intermediate extension of the points
over the cells. -/
theorem isIntermediateExtensionOfStructure_chartCells [Smooth U.hom] [IsOpenImmersion u.left]
    [CompactSpace (U ⨯ ρ.latticeAmbient (a + N) k).left] :
    IsIntermediateExtensionOfStructure (U ⨯ ρ.latticeAmbient (a + N) k) (chartCells P l m u e)
        (((externalProduct U (ρ.latticeAmbient (a + N) k)).obj ((restrictDModules u).obj A)).obj
          ((pushforwardDModule e).obj B)) ∧
      IsPreirreducible (chartCells P l m u e) := by
  have hSl := (ρ.isLocallyClosed_schubertCell P (N := a + N) l).preimage u.left.continuous
  have hSm := (ρ.isLocallyClosed_schubertCell P (N := a) m)
  have he := e.left.isClosedEmbedding
  have : CompactSpace (ρ.latticeAmbient (a + N) k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient (a + N) k).hom
  by_cases h : (u.left ⁻¹' ρ.schubertCell P (a + N) l).Nonempty
  · have hirr := ρ.isIrreducible_schubertCell hG P hl hA.1
    have := isIntermediateExtensionOfStructure_externalProduct hSl
      ⟨h, hirr.isPreirreducible.preimage u.left.isOpenEmbedding⟩
      (hSm.image he.isInducing he.isClosed_range.isLocallyClosed)
      ((ρ.isIrreducible_schubertCell hG P hm hB.1).image _ he.continuous.continuousOn)
      (isIntermediateExtensionOfStructure_restrictDModules u hA.2)
      (hB.2.pushforwardDModule e hSm)
    exact ⟨this.1, this.2.isPreirreducible⟩
  · have hz : IsZero ((restrictDModules u).obj A) :=
      (isZero_restrictDModules_iff u A).2 fun W hW s => by
        have := isZeroOn_of_isIntermediateExtension hA.2 W fun y hy hyc => by
          obtain ⟨z, hz, hzl⟩ := mem_closure_iff.1 hyc u.left.opensRange u.left.opensRange.isOpen
            (hW hy)
          obtain ⟨w, rfl⟩ := hz
          exact h ⟨w, hzl⟩
        exact Subsingleton.elim (α := dSections A W) _ _
    rw [chartCells, Set.not_nonempty_iff_eq_empty.1 h, Set.preimage_empty, Set.empty_inter]
    exact ⟨isIntermediateExtensionOfStructure_empty
      (((externalProduct U _).flip.obj _).map_isZero hz), isPreirreducible_empty⟩

end Chart

include hG hl hm hbl in
/-- **The twisted exterior product of `IC_l` and `IC_m`** is the intermediate extension of the
structure sheaf of the twisted product of the orbits of `l` and `m`, the irreducible locally closed
set whose closed points are the pairs `(g Λ₀, g h Λ₀)` with `g` in the orbit of `l` and `h` in that
of `m`. -/
theorem exists_isIntermediateExtensionOfStructure_twistedProduct
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : ρ.IsIntersectionCohomology P (a + N) l A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : ρ.IsIntersectionCohomology P a m B) :
    ∃ S : Set (pairAmbient ρ (a + N)).left, IsLocallyClosed S ∧ IsIrreducible S ∧
      S ∩ closedPoints (pairAmbient ρ (a + N)).left = pairPoints ρ P (a + N) (a + N) l m ∧
      IsIntermediateExtensionOfStructure (pairAmbient ρ (a + N)) S
        (((twistedProduct ρ a (a + N)).obj A).obj B) := by
  choose U hU u hu e he j hj hgu hju hr hloop hprod using
    fun g : {g : LoopGroup k H k // ρ.IsBounded N g} => exists_chart_twistedProduct_iso hG P ρ a g.2
  have : JacobsonSpace (pairAmbient ρ (a + N)).left :=
    LocallyOfFiniteType.jacobsonSpace (pairAmbient ρ (a + N)).hom
  let Q := pairPoints ρ P (a + N) (a + N) l m
  have hbN {g : LoopGroup k H k} (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l) :
      ρ.IsBounded N g := isBounded_of_mem_closure_arcOrbit hG P ρ hbl (subset_closure hg)
  have hj' (g) : IsOpenEmbedding (j g).left := (j g).left.isOpenEmbedding
  have hQ : Q ⊆ closedPoints (pairAmbient ρ (a + N)).left := by
    rintro _ ⟨p, -, rfl⟩
    exact closedPoint_mem_closedPoints _
  have hcov : Q ⊆ ⋃ g, Set.range (j g).left := by
    rintro _ ⟨⟨g, h⟩, ⟨hg, hgh, hgl, hhm⟩, rfl⟩
    refine Set.mem_iUnion.2 ⟨⟨g, hbN hgl⟩, (hr _).superset ?_⟩
    exact (congrArg (fun f => f.left (IsLocalRing.closedPoint k) ∈ Set.range (u _).left)
      (prod.lift_fst (ρ.loopPoint (a + N) g) (ρ.loopPoint (a + N) (g * h)))).mpr (hgu ⟨g, hbN hgl⟩)
  obtain ⟨S, hS, hSQ, hST⟩ := exists_isLocallyClosed_of_charts hj'
    (T := fun g => chartCells P l m (u g) (e g)) (fun g => isLocallyClosed_chartCells) hQ hcov
    fun g z hz => by
      obtain ⟨x, rfl⟩ : ∃ x : baseOver k k ⟶ U g ⨯ ρ.latticeAmbient (a + N) k,
          x.left (IsLocalRing.closedPoint k) = z :=
        ⟨Over.homMk (pointOfClosedPoint _ z hz)
          ((pointOfClosedPoint_comp _ z hz).trans rationalPointObj_hom.symm),
            pointOfClosedPoint_apply _ z hz _⟩
      exact mem_chartCells_iff hG hl hm hbl hB.1 (hju g) (hloop g) x
  have hSU : S ⊆ ⋃ g, Set.range (j g).left := hS.subset_of_inter_closedPoints_subset
    (isOpen_iUnion fun g => (hj' g).isOpen_range).isLocallyClosed (hSQ.subset.trans hcov)
  have := isProper_ambientPair ρ (a + N) (a + N)
  have := LocallyOfFiniteType.isLocallyNoetherian (pairAmbient ρ (a + N)).hom
  have : CompactSpace (pairAmbient ρ (a + N)).left :=
    QuasiCompact.compactSpace_of_compactSpace (pairAmbient ρ (a + N)).hom
  have : IsNoetherian (pairAmbient ρ (a + N)).left := { }
  have hchart (g) : IsIntermediateExtensionOfStructure (U g ⨯ ρ.latticeAmbient (a + N) k)
        ((j g).left ⁻¹' S)
        ((restrictDModules (j g)).obj (((twistedProduct ρ a (a + N)).obj A).obj B)) ∧
      IsPreirreducible ((j g).left ⁻¹' S) := by
    have := (hj' g).isInducing.noetherianSpace
    have h := isIntermediateExtensionOfStructure_chartCells hG hl hm hA hB (u := u g) (e := e g)
    rw [hST]
    exact ⟨h.1.of_iso (hprod g A B hA.2.1 (isZeroOn_compl_closure_bounded hG P ρ hl hbl hA) hB.2.1
      (MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P ρ hm hB).2.2).some.symm, h.2⟩
  have hpair {y : LoopGroup k H k}
      (hy : loopQuotientPoint k H (CommAlgCat.of k k) y ∈ P.arcOrbit l) :
      ∃ q ∈ S, (prod.fst : pairAmbient ρ (a + N) ⟶ _).left q = ρ.loopClosedPoint (a + N) y :=
    ⟨_, (hSQ.superset ⟨⟨y, P.loopPoint m⟩, ⟨isBounded_mono ρ (Nat.le_add_left N a) (hbN hy),
      Nat.add_comm N a ▸ isBounded_mul ρ (hbN hy) hB.1, hy, 1, by simp⟩, rfl⟩).1,
        congrArg (fun f => f.left (IsLocalRing.closedPoint k))
          (prod.lift_fst (ρ.loopPoint (a + N) y) (ρ.loopPoint (a + N) (y * P.loopPoint m)))⟩
  refine ⟨S, hS, isIrreducible_of_isOpen_cover ?_ (fun g => (hj' g).isOpen_range) hSU (fun g => ?_)
    fun g g' h h' => ?_, hSQ, isIntermediateExtensionOfStructure_of_forall_exists
    (isHolonomicDModule_twistedProduct hG P ρ hl hm hA hB) fun x => ?_⟩
  · obtain ⟨q, hq, -⟩ := hpair (y := P.loopPoint l) ⟨1, by simp⟩
    exact ⟨q, hq⟩
  · rw [← Set.image_preimage_eq_inter_range]
    exact (hchart g).2.image _ (hj' g).continuous.continuousOn
  · have hne {g} (h : (S ∩ Set.range (j g).left).Nonempty) :
        (ρ.schubertCell P (a + N) l ∩ Set.range (u g).left).Nonempty := by
      obtain ⟨_, hz, z, rfl⟩ := h
      exact ⟨_, ((hST g).subset hz).1, ⟨_, rfl⟩⟩
    have hu' (g) : IsOpen (Set.range (u g).left) := (u g).left.isOpenEmbedding.isOpen_range
    have := jacobsonSpace_latticeAmbient ρ (N := a + N)
    obtain ⟨_, ⟨hx, hxg, hxg'⟩, hxc⟩ := nonempty_inter_closedPoints
      ((ρ.isIrreducible_schubertCell hG P hl hA.1).isPreirreducible _ _ (hu' g) (hu' g') (hne h)
        (hne h')) ((ρ.isLocallyClosed_schubertCell P l).inter
          ((hu' g).inter (hu' g')).isLocallyClosed)
    obtain ⟨y, ⟨hy, hyl⟩, rfl⟩ := (ρ.schubertCell_inter_closedPoints hG P hl).subset ⟨hx, hxc⟩
    obtain ⟨q, hq, hqy⟩ := hpair hyl
    rw [← hqy] at hxg hxg'
    exact ⟨q, hq, (hr g).superset hxg, (hr g').superset hxg'⟩
  · by_cases hx : x ∈ closure Q
    · obtain ⟨g, hg, h⟩ := exists_loopClosedPoint_of_mem_closure ρ hG P
        (schubertVariety_subset_closure_bounded hG P ρ hbl
          (fst_mem_schubertVariety_of_mem_closure_pairPoints P ρ hx))
      exact ⟨_, j ⟨g, hg⟩, hj _, (hr _).superset (h (u _).left.opensRange (hgu ⟨g, hg⟩)),
        (hchart _).1⟩
    · let W : (pairAmbient ρ (a + N)).left.Opens := ⟨(closure Q)ᶜ, isClosed_closure.isOpen_compl⟩
      let i : Over.mk (W.ι ≫ (pairAmbient ρ (a + N)).hom) ⟶ pairAmbient ρ (a + N) :=
        Over.homMk W.ι rfl
      have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion W.ι)
      have : Smooth (Over.mk (W.ι ≫ (pairAmbient ρ (a + N)).hom)).hom :=
        inferInstanceAs (Smooth (W.ι ≫ (pairAmbient ρ (a + N)).hom))
      have hiW : i.left.opensRange = W := W.opensRange_ι
      refine ⟨_, i, hi, hiW.ge hx, ?_⟩
      have hSi : i.left ⁻¹' S = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z hz => hiW.le ⟨z, rfl⟩ ?_
        rw [← hSQ, JacobsonSpace.closure_inter_closedPoints_eq_closure hS]
        exact subset_closure hz
      rw [hSi]
      refine isIntermediateExtensionOfStructure_empty ((isZero_restrictDModules_iff i _).2
        fun V hV s => ?_)
      have := isZeroOn_of_isZero_stalkAb (V := W) (fun x hx =>
        isZero_stalkAb_twistedProduct hG P ρ hl hm hbl hB.1 hA hB x hx) V (hV.trans hiW.le)
      exact Subsingleton.elim (α := dSections _ V) _ _

end SatakeTheory

end
