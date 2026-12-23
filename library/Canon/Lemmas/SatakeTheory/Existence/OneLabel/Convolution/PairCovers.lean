import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedPairs

/-!
# Framed chains cover the pairs of lattices

Lattices in the locus of a level, graphs in the locus of loops and pairs of lattices in the closure
of the pairs `(g Λ₀, g h Λ₀)` come from loops locally.  For the pairs this is seen on charts over
which the locus is a product.

## Main results

* `SatakeTheory.OneLabel.preimage_framedPairLocus`: the pairs of lattices on a chart.
* `SatakeTheory.OneLabel.coversLocus_loopPoints`: loops cover the points with graphs and lattices in
  the loci.
* `SatakeTheory.OneLabel.coversLocus_framedLinePoint`,
  `SatakeTheory.OneLabel.coversLocus_framedPairPoint`: framed chains of one or two bundles cover the
  lattices and the pairs of lattices.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
open DerivedGeometry DerivedGeometry.ClosedSupport
open DerivedGeometry.ClassicalPrestack (restrictPointsι)

namespace SatakeTheory.OneLabel

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_prod

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a N : ℕ}

/-- The first lattices of the pairs in the locus have level `N`. -/
theorem framedPairLocus_subset : (framedPairLocus ρ a N : Set (pairAmbient ρ (a + N)).left) ⊆
    (prod.fst : pairAmbient ρ (a + N) ⟶ _).left ⁻¹' latticeLocus ρ N (a + N) := by
  refine closure_minimal ?_ (isClosed_closure.preimage (Scheme.Hom.continuous _))
  rintro _ ⟨g, h, hg, -, rfl⟩
  refine subset_closure ⟨g, hg, ?_⟩
  exact congrArg (fun f => f.left (IsLocalRing.closedPoint k))
    (prod.lift_fst (ρ.loopPoint (a + N) g) (ρ.loopPoint (a + N) (g * h))).symm

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (P : BorelTorus k H X)

include hH P

section Chart

variable (c : PairChart ρ a N)

/-- At a rational point over a lattice of level `N`, that of a loop `y`, a chart carries the lattice
of `h` in the fibre to that of `y h`. -/
theorem exists_loop_pairs (p : rationalPointObj ⟶ c.base)
    (hp : (p ≫ c.lattice).left (IsLocalRing.closedPoint k) ∈ latticeLocus ρ N (a + N)) :
    ∃ y : LoopGroup k H k, ρ.IsBounded N y ∧ p ≫ c.lattice = ρ.loopPoint (a + N) y ∧
      ∀ h : LoopGroup k H k, ρ.IsBounded a h →
        prod.lift p (ρ.loopPoint a h ≫ c.fibre) ≫ c.pairs =
          prod.lift (ρ.loopPoint (a + N) y) (ρ.loopPoint (a + N) (y * h)) := by
  have hmem : (p ≫ c.graph).left (IsLocalRing.closedPoint k) ∈ loopGraphLocus ρ a N ∩
      closedPoints (graphAmbient ρ a (a + N)).left :=
    ⟨c.subset_preimage hp, closedPoint_mem_closedPoints (p ≫ c.graph)⟩
  rw [loopGraphLocus_inter_closedPoints ρ hH P] at hmem
  obtain ⟨⟨y, hy⟩, e⟩ := hmem
  have e : graphPoint ρ a N y hy = p ≫ c.graph := eq_of_closedPoint_eq e
  refine ⟨y, hy, ?_, fun h hh => ?_⟩
  · rw [← c.graph_comp, ← Category.assoc, ← e, graphPoint_graphLattice]
  · rw [← graphPoint_graphPair ρ hy hh, e]
    have := congrArg (prod.lift p (ρ.loopPoint a h) ≫ ·) c.map_fibre_pairs
    simpa using this

/-- Rational points of a chart over the pairs of lattices of loops. -/
theorem exists_fibre_loop {g h : LoopGroup k H k} (hg : ρ.IsBounded N g) (hh : ρ.IsBounded a h)
    {x : rationalPointObj ⟶ c.base ⨯ ρ.latticeAmbient (a + N) k}
    (hx : x ≫ c.pairs = prod.lift (ρ.loopPoint (a + N) g) (ρ.loopPoint (a + N) (g * h))) :
    (x ≫ prod.fst) ≫ c.lattice = ρ.loopPoint (a + N) g ∧
      ∃ h', ρ.IsBounded a h' ∧ x ≫ prod.snd = ρ.loopPoint a h' ≫ c.fibre := by
  have : Mono c.pairs := Over.mono_of_mono_left _
  have hfst : (x ≫ prod.fst) ≫ c.lattice = ρ.loopPoint (a + N) g := by
    rw [Category.assoc, ← c.pairs_fst, ← Category.assoc, hx, prod.lift_fst]
  refine ⟨hfst, ?_⟩
  obtain ⟨y, hy, e', hval⟩ := exists_loop_pairs hH P c (x ≫ prod.fst) (by
    rw [hfst]
    exact subset_closure ⟨g, hg, rfl⟩)
  have hN := Nat.le_add_left N a
  obtain ⟨d, hd⟩ := loopQuotientPoint_ground_eq_iff.1 ((ρ.loopClosedPoint_eq_iff_class hH P
    (isBounded_mono ρ hN hy) (isBounded_mono ρ hN hg)).1
      (congrArg (fun f => f.left (IsLocalRing.closedPoint k)) (e'.symm.trans hfst)))
  have hdh : ρ.IsBounded a (ArcGroup.toLoopGroup k H k d * h) := by
    simpa using hh.arc_mul_mul_arc d 1
  have e := hval _ hdh
  rw [hd, ← mul_assoc, mul_inv_cancel_left, ← e', hfst, ← hx, cancel_mono] at e
  exact ⟨_, hd ▸ hdh, (congrArg (· ≫ prod.snd) e).symm.trans (prod.lift_snd _ _)⟩

/-- **The pairs of lattices on a chart** are a product. -/
theorem preimage_framedPairLocus :
    c.pairs.left ⁻¹' framedPairLocus ρ a N =
      (prod.fst : c.base ⨯ ρ.latticeAmbient (a + N) k ⟶ _).left ⁻¹'
          (c.lattice.left ⁻¹' latticeLocus ρ N (a + N)) ∩
        (prod.snd : c.base ⨯ ρ.latticeAmbient (a + N) k ⟶ _).left ⁻¹'
          (c.fibre.left '' latticeLocus ρ a a) := by
  have hR := (((latticeLocus ρ N (a + N)).isClosed.preimage c.lattice.left.continuous).preimage
    (prod.fst : c.base ⨯ ρ.latticeAmbient (a + N) k ⟶ _).left.continuous).inter
      ((c.fibre.left.isClosedEmbedding.isClosedMap _ (latticeLocus ρ a a).isClosed).preimage
        (prod.snd : c.base ⨯ ρ.latticeAmbient (a + N) k ⟶ _).left.continuous)
  refine subset_antisymm ?_ ?_
  · refine c.pairs.left.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage.trans
      (closure_minimal ?_ hR)
    rintro z ⟨g, h, hg, hh, e⟩
    have hz : z ∈ closedPoints (c.base ⨯ ρ.latticeAmbient (a + N) k).left := by
      refine preimage_closedPoints_subset c.pairs.left.isOpenEmbedding.injective
        c.pairs.left.continuous ?_
      rw [Set.mem_preimage, e]
      exact closedPoint_mem_closedPoints _
    obtain ⟨x, rfl⟩ : ∃ x : rationalPointObj ⟶ c.base ⨯ ρ.latticeAmbient (a + N) k,
        x.left (IsLocalRing.closedPoint k) = z :=
      ⟨Over.homMk (pointOfClosedPoint _ z hz)
        ((pointOfClosedPoint_comp _ z hz).trans rationalPointObj_hom.symm),
          pointOfClosedPoint_apply _ z hz _⟩
    obtain ⟨e₁, h', hh', e₂⟩ := exists_fibre_loop hH P c hg hh (eq_of_closedPoint_eq e)
    refine ⟨?_, ρ.loopClosedPoint a h', subset_closure ⟨h', hh', rfl⟩, ?_⟩
    · have : ((x ≫ prod.fst) ≫ c.lattice).left (IsLocalRing.closedPoint k) ∈
          latticeLocus ρ N (a + N) := by
        rw [e₁]
        exact subset_closure ⟨g, hg, rfl⟩
      exact this
    · have : (x ≫ prod.snd).left (IsLocalRing.closedPoint k) =
          (ρ.loopPoint a h' ≫ c.fibre).left (IsLocalRing.closedPoint k) := by
        rw [e₂]
      exact this.symm
  · refine subset_of_forall_point hR (isClosed_closure.preimage c.pairs.left.continuous) ?_
    rintro x ⟨h₁, w, hw, hwx⟩
    obtain ⟨y, hy, -, hval⟩ := exists_loop_pairs hH P c (x ≫ prod.fst) h₁
    have hwc : w ∈ closedPoints (ρ.latticeAmbient a k).left := by
      rw [← c.fibre.left.isClosedEmbedding.preimage_closedPoints, Set.mem_preimage, hwx]
      exact closedPoint_mem_closedPoints (x ≫ prod.snd)
    obtain ⟨h, hh, rfl⟩ := (closure_boundedPoints_inter_closedPoints hH P ρ le_rfl).subset ⟨hw, hwc⟩
    have e : ρ.loopPoint a h ≫ c.fibre = x ≫ prod.snd := eq_of_closedPoint_eq hwx
    refine subset_closure ⟨y, h, hy, hh, ?_⟩
    rw [← hval h hh, e, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
    rfl

end Chart

/-- The lattices of loops of a level lie in the locus of this level. -/
theorem range_loopPointOver_subset {R : CommAlgCat.{u} k} {b : ℕ} {g : LoopGroup k H R}
    (hg : HasLevel ρ N g) (hN : N ≤ b) :
    Set.range (loopPointOver (hg.mono hN)).left ⊆ latticeLocus ρ N b := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [← graphPointOver_graphLattice hg (hg.mono hN) le_rfl]
  rintro _ ⟨t, rfl⟩
  exact graphLattice_mem_closure ρ a N ((coe_graphLocus ρ a N).subset
    (range_graphPointOver_subset hH P hg le_rfl ⟨t, rfl⟩))

/-- Lattices in the locus of a level come from loops locally. -/
theorem exists_loop_of_lattice {b : ℕ} (hN : N ≤ b) {R : CommAlgCat.{u} k} [_root_.IsReduced R]
    (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient b k)
    (hx : Set.range x.left ⊆ latticeLocus ρ N b) (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, ∃ (g : LoopGroup k H (CommAlgCat.of k (Localization.Away f)))
      (hg : HasLevel ρ N g), loopPointOver (hg.mono hN) = (algSpec (.of k)).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f)) :
          R ⟶ CommAlgCat.of k (Localization.Away f)).op ≫ x := by
  have := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_closedPoints hμ hN isClosed_closure
    (closure_boundedPoints_inter_closedPoints hH P ρ hN).subset (Over.w x) hx p
  exact ⟨f, hf, g, hg, Over.OverMorphism.ext e⟩

/-- **Framed chains of one bundle cover the lattices of their level.** -/
theorem coversLocus_framedLinePoint :
    CoversLocus (framedLinePoint ρ N).functor {x | pointRange x ⊆ latticeLocus ρ N N} where
  mem b _ := range_loopPointOver_subset hH P b.property le_rfl
  exists_smooth x hx hred p := by
    have : _root_.IsReduced x.1 := hred
    obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_lattice hH P le_rfl (R := x.1) x.2 hx p
    have hm : (algebraMap x.1 (Localization.Away f)).Smooth :=
      RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away f)
    exact ⟨⟨(⟨_, fun _ => g⟩ : FramedChain k H 1), hg⟩,
      ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom k x.1 (Localization.Away f)), e.symm⟩, hm,
      (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf⟩

/-- A graph and a lattice in the loci come from loops locally. -/
theorem exists_loops_of_graph_lattice {R : CommAlgCat.{u} k} [_root_.IsReduced R]
    (x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a (a + N))
    (y : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient a k)
    (hx : Set.range x.left ⊆ graphLocus ρ a (a + N)) (hy : Set.range y.left ⊆ latticeLocus ρ a a)
    (p : PrimeSpectrum R) : ∃ (S : CommAlgCat.{u} k) (m : R ⟶ S),
      (∃ (g h : LoopGroup k H S) (hg : HasLevel ρ N g) (hh : HasLevel ρ a h),
        (algSpec (.of k)).map m.op ≫ x = graphPointOver hg le_rfl ∧
          (algSpec (.of k)).map m.op ≫ y = loopPointOver hh) ∧
      m.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap m.hom.toRingHom) := by
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_graph hH P rfl x hx p
  let m : R ⟶ CommAlgCat.of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  obtain ⟨q, rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf
  obtain ⟨f', hf', h, hh, e'⟩ := exists_loop_of_lattice hH P le_rfl
    (R := CommAlgCat.of k (Localization.Away f)) ((algSpec (.of k)).map m.op ≫ y) (by
      rintro _ ⟨t, rfl⟩
      exact hy ⟨((algSpec (.of k)).map m.op).left t, rfl⟩) q
  let m' : CommAlgCat.of k (Localization.Away f) ⟶ CommAlgCat.of k (Localization.Away f') :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Localization.Away f) (Localization.Away f'))
  obtain ⟨r, rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away f') f').ge hf'
  refine ⟨_, m ≫ m', ⟨_, h, hg.push m', hh, ?_, ?_⟩,
    (RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away f)).comp
      (RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away f')), r, rfl⟩
  · rw [← map_graphPointOver hg le_rfl m', e, op_comp, Functor.map_comp, Category.assoc]
  · rw [op_comp, Functor.map_comp, Category.assoc, e']

/-- **Loops cover the points with graphs and lattices in the loci.** -/
theorem coversLocus_loopPoints {V : Over (Spec (.of k))} (σ : V ⟶ graphAmbient ρ a (a + N))
    (τ : V ⟶ ρ.latticeAmbient a k) :
    CoversLocus (restrictPointsι (schemeFunctor V) (isLoopPoint σ τ) isLoopPoint_of_hom)
      {x | pointRange x ⊆ σ.left ⁻¹' graphLocus ρ a (a + N) ∩ τ.left ⁻¹' latticeLocus ρ a a} where
  mem b _ := by
    obtain ⟨g, h, hg, hh, e, e'⟩ := b.property
    rintro _ ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · have := range_graphPointOver_subset hH P hg (le_refl (a + N)) ⟨t, rfl⟩
      rwa [← e] at this
    · have := range_loopPointOver_subset hH P hh (le_refl a) ⟨t, rfl⟩
      rwa [← e'] at this
  exists_smooth x hx hred p := by
    have : _root_.IsReduced x.1 := hred
    obtain ⟨S, m, ⟨g, h, hg, hh, e, e'⟩, hm⟩ := exists_loops_of_graph_lattice hH P (R := x.1)
      (x.2 ≫ σ) (x.2 ≫ τ) (by
        rintro _ ⟨t, rfl⟩
        exact (hx ⟨t, rfl⟩).1) (by
        rintro _ ⟨t, rfl⟩
        exact (hx ⟨t, rfl⟩).2) p
    exact ⟨⟨⟨S, (algSpec (.of k)).map m.op ≫ x.2⟩, g, h, hg, hh, (Category.assoc _ _ _).trans e,
      (Category.assoc _ _ _).trans e'⟩, ⟨m, rfl⟩, hm⟩

/-- The pairs of lattices of loops over an algebra lie in the locus. -/
theorem range_lift_subset {R : CommAlgCat.{u} k} {g g' : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hh : HasLevel ρ a (g⁻¹ * g')) (hg₁ : HasLevel ρ (a + N) g) (hg₂ : HasLevel ρ (a + N) g') :
    Set.range (prod.lift (loopPointOver hg₁) (loopPointOver hg₂)).left ⊆ framedPairLocus ρ a N := by
  obtain ⟨h, rfl⟩ : ∃ h, g' = g * h := ⟨_, (mul_inv_cancel_left g g').symm⟩
  rw [inv_mul_cancel_left] at hh
  let x := prod.lift (graphPointOver hg (le_refl (a + N))) (loopPointOver hh)
  rw [lift_loopPointOver_eq hg hh hg₁ hg₂ (x := x) (prod.lift_fst _ _) (prod.lift_snd _ _),
    prod.lift_fst_snd, Category.id_comp]
  rintro _ ⟨t, rfl⟩
  refine image_prod_subset (graphPair ρ a (a + N))
    (fun g : {g // ρ.IsBounded N g} => graphPoint ρ a N g.1 g.2)
    (fun h : {h // ρ.IsBounded a h} => ρ.loopPoint a h.1) (framedPairLocus ρ a N).isClosed
    (fun i j => subset_closure ⟨i.1, j.1, i.2, j.2, by rw [graphPoint_graphPair ρ i.2 j.2]⟩)
    (p := x.left t) ?_ ?_
  · have := range_graphPointOver_subset hH P hg (le_refl (a + N)) ⟨t, rfl⟩
    rw [← prod.lift_fst (graphPointOver hg (le_refl (a + N))) (loopPointOver hh)] at this
    exact (coe_graphLocus ρ a N).subset this
  · have := range_loopPointOver_subset hH P hh (le_refl a) ⟨t, rfl⟩
    rw [← prod.lift_snd (graphPointOver hg (le_refl (a + N))) (loopPointOver hh)] at this
    exact closure_mono (Set.image_eq_range _ _).subset this

/-- Pairs of lattices in the locus locally lie in a chart, with a graph and a lattice in the
loci. -/
theorem exists_chart_of_pair {R : CommAlgCat.{u} k} [_root_.IsReduced R]
    (x : (algSpec (.of k)).obj (op R) ⟶ pairAmbient ρ (a + N))
    (hx : Set.range x.left ⊆ framedPairLocus ρ a N) (p : PrimeSpectrum R) :
    ∃ c : PairChart ρ a N, ∃ f ∉ p.asIdeal,
      ∃ y : (algSpec (.of k)).obj (op (CommAlgCat.of k (Localization.Away f))) ⟶
        c.base ⨯ ρ.latticeAmbient a k, y ≫ prod.map (𝟙 _) c.fibre ≫ c.pairs = (algSpec (.of k)).map
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f)) :
            R ⟶ CommAlgCat.of k (Localization.Away f)).op ≫ x ∧
        Set.range (y ≫ prod.fst ≫ c.graph).left ⊆ graphLocus ρ a (a + N) ∧
          Set.range (y ≫ prod.snd).left ⊆ latticeLocus ρ a a := by
  obtain ⟨g, hg, h⟩ := exists_loopClosedPoint_of_mem_closure ρ hH P
    (framedPairLocus_subset (hx ⟨p, rfl⟩))
  obtain ⟨c, hc, -⟩ := exists_pairChart ρ a hH P hg
  have hp : x.left p ∈ Set.range c.pairs.left := by
    rw [c.range_pairs]
    exact h c.lattice.left.opensRange hc
  obtain ⟨f, hf, hfc⟩ : ∃ f : R, f ∉ p.asIdeal ∧
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆
        x.left ⁻¹' Set.range c.pairs.left := by
    obtain ⟨_, ⟨f, rfl⟩, hf, hfc⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
      |>.exists_subset_of_mem_open hp
        (c.pairs.left.isOpenEmbedding.isOpen_range.preimage x.left.continuous)
    exact ⟨f, hf, hfc⟩
  let T := (algSpec (.of k)).obj (op (CommAlgCat.of k (Localization.Away f)))
  have : AlgebraicGeometry.IsReduced T.left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Localization.Away f))))
  let m : R ⟶ CommAlgCat.of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  let l : T ⟶ pairAmbient ρ (a + N) := (algSpec (.of k)).map m.op ≫ x
  have hl : Set.range l.left ⊆ Set.range c.pairs.left := by
    rintro _ ⟨q, rfl⟩
    exact hfc ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩)
  let w : T ⟶ c.base ⨯ ρ.latticeAmbient (a + N) k :=
    Over.homMk (IsOpenImmersion.lift c.pairs.left l.left hl) (by
      rw [← Over.w c.pairs, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hw : w ≫ c.pairs = l := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hwr (t : T.left) := (preimage_framedPairLocus hH P c).subset
    (show (w ≫ c.pairs).left t ∈ framedPairLocus ρ a N from
      hw ▸ hx ⟨((algSpec (.of k)).map m.op).left t, rfl⟩)
  obtain ⟨v₀, hv₀⟩ := exists_lift_of_range_subset c.fibre.left (w ≫ prod.snd).left (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨z, -, hz⟩ := (hwr t).2
    exact ⟨z, hz⟩)
  let v : T ⟶ ρ.latticeAmbient a k :=
    Over.homMk v₀ (by rw [← Over.w c.fibre, ← Category.assoc, hv₀, Over.w])
  have hv : v ≫ c.fibre = w ≫ prod.snd := Over.OverMorphism.ext hv₀
  refine ⟨c, f, hf, prod.lift (w ≫ prod.fst) v, ?_, ?_, ?_⟩
  · rw [prod.lift_map_assoc, Category.comp_id, hv, ← prod.comp_lift, prod.lift_fst_snd,
      Category.comp_id, hw]
  · rw [prod.lift_fst_assoc, coe_graphLocus]
    rintro _ ⟨t, rfl⟩
    exact c.subset_preimage (hwr t).1
  · rw [prod.lift_snd]
    rintro _ ⟨t, rfl⟩
    obtain ⟨z, hz, e⟩ := (hwr t).2
    have : c.fibre.left z = c.fibre.left (v.left t) :=
      e.trans (congrArg (fun f => f.left t) hv).symm
    exact c.fibre.left.isClosedEmbedding.injective this ▸ hz

/-- Pairs of lattices in the locus come from loops locally. -/
theorem exists_loops_of_pair {R : CommAlgCat.{u} k} [_root_.IsReduced R]
    (x : (algSpec (.of k)).obj (op R) ⟶ pairAmbient ρ (a + N))
    (hx : Set.range x.left ⊆ framedPairLocus ρ a N) (p : PrimeSpectrum R) :
    ∃ (S : CommAlgCat.{u} k) (m : R ⟶ S),
      (∃ (g h : LoopGroup k H S) (_ : HasLevel ρ N g) (_ : HasLevel ρ a h),
        ∀ (hg : HasLevel ρ (a + N) g) (hgh : HasLevel ρ (a + N) (g * h)),
          (algSpec (.of k)).map m.op ≫ x = prod.lift (loopPointOver hg) (loopPointOver hgh)) ∧
      m.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap m.hom.toRingHom) := by
  obtain ⟨c, f, hf, y, e, h₁, h₂⟩ := exists_chart_of_pair hH P x hx p
  obtain ⟨q, rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf
  let m : R ⟶ CommAlgCat.of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  obtain ⟨S, m', ⟨g, h, hg, hh, e₁, e₂⟩, hm, r, rfl⟩ := exists_loops_of_graph_lattice hH P
    (R := CommAlgCat.of k (Localization.Away f)) _ _ h₁ h₂ q
  refine ⟨S, m ≫ m', ⟨g, h, hg, hh, fun hg' hgh => ?_⟩,
    (RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away f)).comp hm, r, rfl⟩
  rw [← Category.assoc] at e₁ e₂
  have e₃ : prod.lift (prod.fst ≫ c.graph) prod.snd = prod.map c.graph (𝟙 (ρ.latticeAmbient a k)) :=
    by rw [← prod.lift_fst_comp_snd_comp, Category.comp_id]
  rw [lift_loopPointOver_eq hg hh hg' hgh e₁ e₂, e₃, ← c.map_fibre_pairs, Category.assoc, e,
    op_comp, Functor.map_comp, Category.assoc]

/-- **Framed chains of two bundles cover the pairs of lattices.** -/
theorem coversLocus_framedPairPoint :
    CoversLocus (framedPairPoint ρ a N).functor {x | pointRange x ⊆ framedPairLocus ρ a N} where
  mem b _ := range_lift_subset hH P b.property.1 b.property.2 (b.property.hasLevel 0)
    (b.property.hasLevel 1)
  exists_smooth x hx hred p := by
    have : _root_.IsReduced x.1 := hred
    obtain ⟨S, m, ⟨g, h, hg, hh, e⟩, hm⟩ := exists_loops_of_pair hH P (R := x.1) x.2 hx p
    let Q : FramedChain k H 2 := ⟨S, ![g, g * h]⟩
    have hQ : pairLevel ρ a N Q := ⟨hg, (inv_mul_cancel_left g h).symm ▸ hh⟩
    exact ⟨⟨Q, hQ⟩, ⟨m, e (hQ.hasLevel 0) (hQ.hasLevel 1)⟩, hm⟩

end SatakeTheory.OneLabel

end
