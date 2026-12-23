import Canon.LanglandsStatement.Satake.IntersectionCohomology
import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.BoundedPoints

/-!
# Strata of semi-infinite orbits in Schubert varieties

In the lattice ambient of level `N` the closed points of a semi-infinite cell and of a Schubert
cell are the points of the loops of level `N` in the orbit, as the classes of these loops form a
closed subspace of the closed points. So a Schubert variety is cut into the cells of the dominant
cocharacters below, and a semi-infinite cell meets the cell of `ν` in dimension at most half of
`⟨2ρ, l + ν⟩`.

## Main results

* `MatrixRealisation.semiInfiniteCell_inter_schubertCell_inter_closedPoints`: the closed points.
* `MatrixRealisation.isLocallyClosed_semiInfiniteCell_inter_schubertCell`,
  `MatrixRealisation.disjoint_schubertCell`,
  `MatrixRealisation.exists_finset_schubertVariety_eq`: the stratification.
* `MatrixRealisation.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le`: the dimension.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Topology

open Multiplicative (ofAdd)

universe u

section Topology

variable {α : Type*} [TopologicalSpace α]

namespace SatakePackage

/-- A locally closed set with closed points in finitely many locally closed sets lies in their
union. -/
theorem IsLocallyClosed.subset_biUnion_of_closedPoints [JacobsonSpace α] {κ : Type*}
    {s : Finset κ} {f : κ → Set α} (hf : ∀ i ∈ s, IsLocallyClosed (f i)) {A : Set α}
    (hA : IsLocallyClosed A) (h : A ∩ closedPoints α ⊆ ⋃ i ∈ s, f i) : A ⊆ ⋃ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    intro x hx
    obtain ⟨y, hy⟩ := nonempty_inter_closedPoints ⟨x, hx⟩ hA
    exact absurd (h hy) (by simp)
  | insert a s _ ih =>
    obtain ⟨U, Z, hU, hZ, hUZ⟩ := hf a (Finset.mem_insert_self a s)
    rw [Finset.set_biUnion_insert] at h ⊢
    have key : ∀ W : Set α, IsLocallyClosed W → Disjoint W (f a) →
        A ∩ W ⊆ ⋃ i ∈ s, f i := fun W hW hdis =>
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (hA.inter hW) fun y hy =>
        (h ⟨hy.1.1, hy.2⟩).resolve_left fun ha => Set.disjoint_left.1 hdis hy.1.2 ha
    intro x hx
    by_cases hxa : x ∈ f a
    · exact Or.inl hxa
    refine Or.inr ?_
    by_cases hxU : x ∈ U
    · refine key Zᶜ hZ.isOpen_compl.isLocallyClosed (Set.disjoint_left.2 fun y hy hya => ?_)
        ⟨hx, fun hxZ => hxa (hUZ ▸ ⟨hxU, hxZ⟩)⟩
      exact hy (hUZ ▸ hya : y ∈ U ∩ Z).2
    · refine key Uᶜ hU.isClosed_compl.isLocallyClosed (Set.disjoint_left.2 fun y hy hya => ?_)
        ⟨hx, hxU⟩
      exact hy (hUZ ▸ hya : y ∈ U ∩ Z).1

end SatakePackage

end Topology

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG P

/-- Two loops of level `N` give one point exactly when they have one class. -/
theorem loopClosedPoint_eq_iff_class {g g' : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hg' : ρ.IsBounded N g') :
    ρ.loopClosedPoint N g = ρ.loopClosedPoint N g' ↔
      loopQuotientPoint k H (CommAlgCat.of k k) g =
        loopQuotientPoint k H (CommAlgCat.of k k) g' := by
  have := hG.1
  obtain ⟨ι, _, D, b, F, -, -, -, μ, -, -, -, -, -, -, -, -, -, -, -, hμ⟩ :=
    P.exists_latticeModel hG
  obtain ⟨n, _, V, hgen, hband, hwin⟩ := ρ.exists_windowModel D.torus
  exact IsModel.loopClosedPoint_eq_iff ⟨hgen, hμ, hband, hwin⟩ hg hg'

/-- The point of a loop of level `N` is a level point of a set exactly when its class is in the
set. -/
theorem loopClosedPoint_mem_levelPoints {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ρ.loopClosedPoint N g ∈ ρ.levelPoints N s ↔
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s :=
  ⟨fun ⟨_, ⟨hb, hs⟩, he⟩ => (ρ.loopClosedPoint_eq_iff_class hG P hb hg).1 he ▸ hs,
    fun hs => ⟨g, ⟨hg, hs⟩, rfl⟩⟩

/-- Closed sets of classes give closed sets of closed points. -/
theorem closure_levelPoints_inter_closedPoints_eq
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} (hs : IsClosed s) :
    closure (ρ.levelPoints N s) ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.levelPoints N s := by
  have := hG.1
  have := hG.2
  obtain ⟨ι, _, D, b, F, -, -, -, μ, -, -, -, _, -, -, -, -, -, -, -, hμ⟩ :=
    P.exists_latticeModel hG
  obtain ⟨n, _, V, hgen, hband, hwin⟩ := ρ.exists_windowModel D.torus
  exact IsModel.closure_levelPoints_inter_closedPoints ⟨hgen, hμ, hband, hwin⟩ b hs

/-- Closed sets of the ambient give closed sets of classes. -/
theorem isClosed_image_loopClosedPoint_mem {Z : Set (ρ.latticeAmbient N k).left}
    (hZ : IsClosed Z) :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) ''
      {g | ρ.IsBounded N g ∧ ρ.loopClosedPoint N g ∈ Z}) := by
  have := hG.1
  have := hG.2
  obtain ⟨ι, _, D, b, F, -, -, -, μ, -, -, -, _, -, -, -, -, -, -, -, hμ⟩ :=
    P.exists_latticeModel hG
  obtain ⟨n, _, V, hgen, hband, hwin⟩ := ρ.exists_windowModel D.torus
  exact IsModel.isClosed_image_preimage ⟨hgen, hμ, hband, hwin⟩ b hZ

/-- An orbit of the arc group is open in its closure. -/
theorem isClosed_closure_diff_arcOrbit {m : X →+ ℤ} (hm : P.IsDominant m) :
    IsClosed (closure (P.arcOrbit m) \ P.arcOrbit m) := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  rw [HopfAlgebra.BorelTorus.arcOrbit_eq_image_arcCell hev htor]
  exact V.isClosed_closure_diff_image_arcCell b hsurj
    ((HopfAlgebra.BorelTorus.isDominant_iff hev hpos).1 hm) hgen hμ

/-- **The closed points of a semi-infinite cell are the points of its orbit.** -/
theorem semiInfiniteCell_inter_closedPoints (l : X →+ ℤ) :
    ρ.semiInfiniteCell P N l ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.levelPoints N (P.semiInfiniteOrbit l) := by
  have hbd : IsClosed (closure (P.semiInfiniteOrbit l) \ P.semiInfiniteOrbit l) :=
    isLocallyClosed_iff_isOpen_coborder.1
      (P.isLocallyClosed_semiInfiniteOrbit_of_isReductive hG l) |> fun h => by
      simpa [coborder, isOpen_compl_iff] using h
  ext x
  constructor
  · rintro ⟨⟨hx, hxb⟩, hxc⟩
    obtain ⟨g, ⟨hg, hcl⟩, rfl⟩ :=
      (ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_closure).subset ⟨hx, hxc⟩
    exact ⟨g, ⟨hg, by_contra fun h => hxb (subset_closure ⟨g, ⟨hg, hcl, h⟩, rfl⟩)⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hgs⟩, rfl⟩
    refine ⟨⟨subset_closure ⟨g, ⟨hg, subset_closure hgs⟩, rfl⟩, fun h => ?_⟩,
      ρ.isClosed_loopClosedPoint g⟩
    have h1 := (ρ.closure_levelPoints_inter_closedPoints_eq hG P hbd).subset
      ⟨h, ρ.isClosed_loopClosedPoint g⟩
    exact ((ρ.loopClosedPoint_mem_levelPoints hG P hg).1 h1).2 hgs

omit hG [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Schubert cells are locally closed. -/
theorem isLocallyClosed_schubertCell (ν : X →+ ℤ) : IsLocallyClosed (ρ.schubertCell P N ν) :=
  isClosed_closure.isLocallyClosed.inter isClosed_closure.isOpen_compl.isLocallyClosed

omit hG [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The strata are locally closed. -/
theorem isLocallyClosed_semiInfiniteCell_inter_schubertCell (l ν : X →+ ℤ) :
    IsLocallyClosed (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν) :=
  (ρ.isLocallyClosed_semiInfiniteCell P N l).inter (ρ.isLocallyClosed_schubertCell P ν)

omit hG [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A Schubert variety lies in the closed set of the closure of its orbit. -/
theorem schubertVariety_subset_closure_levelPoints (m : X →+ ℤ) :
    ρ.schubertVariety P N m ⊆ closure (ρ.levelPoints N (closure (P.arcOrbit m))) :=
  closure_mono (Set.image_mono fun _ hg => ⟨hg.1, subset_closure hg.2⟩)

/-- **The closed points of a Schubert cell are the points of its orbit.** -/
theorem schubertCell_inter_closedPoints {ν : X →+ ℤ} (hν : P.IsDominant ν) :
    ρ.schubertCell P N ν ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.levelPoints N (P.arcOrbit ν) := by
  have hbd := ρ.closure_levelPoints_inter_closedPoints_eq hG P (N := N)
    (isClosed_closure_diff_arcOrbit hG P hν)
  ext x
  constructor
  · rintro ⟨⟨hx, hxb⟩, hxc⟩
    obtain ⟨g, ⟨hg, hcl⟩, rfl⟩ :=
      (ρ.closure_levelPoints_inter_closedPoints_eq hG P
        (isClosed_closure (s := P.arcOrbit ν))).subset
        ⟨ρ.schubertVariety_subset_closure_levelPoints P ν hx, hxc⟩
    exact ⟨g, ⟨hg, by_contra fun h => hxb (subset_closure ⟨g, ⟨hg, hcl, h⟩, rfl⟩)⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hgs⟩, rfl⟩
    refine ⟨⟨subset_closure ⟨g, ⟨hg, hgs⟩, rfl⟩, fun h => ?_⟩, ρ.isClosed_loopClosedPoint g⟩
    exact ((ρ.loopClosedPoint_mem_levelPoints hG P hg).1
      (hbd.subset ⟨h, ρ.isClosed_loopClosedPoint g⟩)).2 hgs

/-- **The closed points of a stratum.** -/
theorem semiInfiniteCell_inter_schubertCell_inter_closedPoints (l : X →+ ℤ) {ν : X →+ ℤ}
    (hν : P.IsDominant ν) :
    ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.loopClosedPoint N '' {g | ρ.IsBounded N g ∧
        loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit l ∩ P.arcOrbit ν} := by
  rw [Set.inter_inter_distrib_right, ρ.semiInfiniteCell_inter_closedPoints hG P,
    ρ.schubertCell_inter_closedPoints hG P hν]
  ext x
  constructor
  · rintro ⟨⟨g, ⟨hg, hgs⟩, rfl⟩, hx⟩
    exact ⟨g, ⟨hg, hgs, (ρ.loopClosedPoint_mem_levelPoints hG P hg).1 hx⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hgs, hgν⟩, rfl⟩
    exact ⟨⟨g, ⟨hg, hgs⟩, rfl⟩, ⟨g, ⟨hg, hgν⟩, rfl⟩⟩

/-- **The cells of different dominant cocharacters are disjoint.** -/
theorem disjoint_schubertCell {ν ν' : X →+ ℤ} (hν : P.IsDominant ν) (hν' : P.IsDominant ν')
    (hne : ν ≠ ν') : Disjoint (ρ.schubertCell P N ν) (ρ.schubertCell P N ν') := by
  refine Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 fun h => ?_)
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨x, ⟨h1, h2⟩, hc⟩ := nonempty_inter_closedPoints h
    ((ρ.isLocallyClosed_schubertCell P ν).inter (ρ.isLocallyClosed_schubertCell P ν'))
  obtain ⟨g, ⟨hg, hgν⟩, rfl⟩ := (ρ.schubertCell_inter_closedPoints hG P hν).subset ⟨h1, hc⟩
  have hgν' := (ρ.loopClosedPoint_mem_levelPoints hG P hg).1
    ((ρ.schubertCell_inter_closedPoints hG P hν').subset ⟨h2, hc⟩)
  exact hne ((P.existsUnique_mem_arcOrbit hG _).unique ⟨hν, hgν⟩ ⟨hν', hgν'⟩)

omit hG P [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Arcs on the left keep the level. -/
theorem isBounded_toLoopGroup_mul {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (a : ArcGroup k H k) : ρ.IsBounded N (ArcGroup.toLoopGroup k H k a * g) := by
  have harc : ∀ (b : ArcGroup k H k) (h : H),
      (ArcGroup.toLoopGroup k H k b).val.ofConv h ∈ LaurentSeries.degreeGE 0 :=
    fun b h => LaurentSeries.mem_degreeGE_zero_iff.2 ⟨_, rfl⟩
  intro j c d m hm
  have hmul : ∀ (x y : LoopGroup k H k) (i l : Fin (ρ.size j)), (x * y).val.ofConv (ρ.coeff j i l) =
      ∑ q, x.val.ofConv (ρ.coeff j i q) * y.val.ofConv (ρ.coeff j q l) := fun x y i l => by
    have h := congrFun (congrFun
      (HopfAlgebra.map_comatrix_convMul (ρ.isComatrix j) x.val y.val) i) l
    rw [Matrix.mul_apply] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [hmul, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    exact LaurentSeries.mul_mem_degreeGE (m := 0) (n := (-N : ℤ)) (harc a _)
      (fun l hl => (hg j q d l hl).1) m (by omega)
  · rw [← MatrixRealisation.inv_apply, mul_inv_rev, hmul, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    refine LaurentSeries.mul_mem_degreeGE (m := (-N : ℤ)) (n := 0) (fun l hl => ?_) ?_ m (by omega)
    · rw [MatrixRealisation.inv_apply]
      exact (hg j c q l hl).2
    · rw [← map_inv]
      exact harc _ _

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The level of a loop depends only on its class. -/
theorem isBounded_of_class_eq {g g' : LoopGroup k H k}
    (h : loopQuotientPoint k H (CommAlgCat.of k k) g =
      loopQuotientPoint k H (CommAlgCat.of k k) g') (hg : ρ.IsBounded N g) :
    ρ.IsBounded N g' := by
  have := hG.1
  obtain ⟨n, _, V, -, hband, -⟩ := ρ.exists_windowModel P.torus
  rw [← hband] at hg ⊢
  rwa [← V.lattice_eq_iff_loopQuotientPoint.2 h]

/-- If an orbit of a dominant cocharacter has a point of level `N`, so has each point of its
closure. -/
theorem exists_isBounded_of_mem_closure {m : X →+ ℤ} (hne : (ρ.schubertPoints P N m).Nonempty)
    {y : (loopQuotient k H).obj (CommAlgCat.of k k)} (hy : y ∈ closure (P.arcOrbit m)) :
    ∃ g, ρ.IsBounded N g ∧ loopQuotientPoint k H (CommAlgCat.of k k) g = y := by
  obtain ⟨_, g₀, ⟨hg₀, a₀, ha₀⟩, -⟩ := hne
  have hl : ρ.IsBounded N (ArcGroup.toLoopGroup k H k a₀ * P.loopPoint m) :=
    ρ.isBounded_of_class_eq hG P ha₀.symm hg₀
  have hQ := ρ.isClosed_image_loopClosedPoint_mem hG P (N := N) isClosed_univ
  have hsub : P.arcOrbit m ⊆ loopQuotientPoint k H (CommAlgCat.of k k) ''
      {g | ρ.IsBounded N g ∧ ρ.loopClosedPoint N g ∈ Set.univ} := by
    rintro _ ⟨a, rfl⟩
    refine ⟨_, ⟨?_, trivial⟩, rfl⟩
    have h := ρ.isBounded_toLoopGroup_mul hl (a * a₀⁻¹)
    rwa [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] at h
  obtain ⟨g, ⟨hg, -⟩, rfl⟩ := closure_minimal hsub hQ hy
  exact ⟨g, hg, rfl⟩

/-- The closed points of a Schubert variety with a point of level `N`. -/
theorem schubertVariety_inter_closedPoints {m : X →+ ℤ}
    (hne : (ρ.schubertPoints P N m).Nonempty) :
    ρ.schubertVariety P N m ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.levelPoints N (closure (P.arcOrbit m)) := by
  refine subset_antisymm (fun x hx => (ρ.closure_levelPoints_inter_closedPoints_eq hG P
    (isClosed_closure (s := P.arcOrbit m))).subset ⟨
      ρ.schubertVariety_subset_closure_levelPoints P m hx.1, hx.2⟩) ?_
  rintro _ ⟨g, ⟨hg, hgc⟩, rfl⟩
  refine ⟨?_, ρ.isClosed_loopClosedPoint g⟩
  have hcl := ρ.isClosed_image_loopClosedPoint_mem hG P
    (isClosed_closure (s := ρ.schubertPoints P N m))
  have hsub : P.arcOrbit m ⊆ loopQuotientPoint k H (CommAlgCat.of k k) ''
      {g | ρ.IsBounded N g ∧ ρ.loopClosedPoint N g ∈ closure (ρ.schubertPoints P N m)} := by
    intro z hz
    obtain ⟨g'', hg'', rfl⟩ := ρ.exists_isBounded_of_mem_closure hG P hne (subset_closure hz)
    exact ⟨g'', ⟨hg'', subset_closure ⟨g'', ⟨hg'', hz⟩, rfl⟩⟩, rfl⟩
  obtain ⟨g', ⟨hg', hmem⟩, he⟩ := closure_minimal hsub hcl hgc
  rw [(ρ.loopClosedPoint_eq_iff_class hG P hg hg').2 he.symm]
  exact hmem

/-- Finitely many cocharacters have a point of level `N`. -/
theorem finite_setOf_isBounded_loopPoint :
    {l : X →+ ℤ | ρ.IsBounded N (P.loopPoint l)}.Finite := by
  have := hG.1
  have := hG.2
  obtain ⟨ι, _, D, b, F, -, -, -, -, htor, -, hsurj, _, hev, -, -, -, -, -, -, -⟩ :=
    P.exists_latticeModel hG
  obtain ⟨n, _, V, -, hband, -⟩ := ρ.exists_windowModel D.torus
  refine ((Set.Finite.pi fun _ : Fin n => Set.finite_Icc (-(N : ℤ)) N).preimage
    (V.exps_injective b hsurj).injOn).subset fun l hl => ?_
  rw [Set.mem_ofPred_eq, HopfAlgebra.BorelTorus.loopPoint_eq_tpow hev htor, ← hband] at hl
  exact fun i _ => V.exps_bound_of_inBand b (one_mem _) (by rwa [one_mul]) i

/-- **A Schubert variety with a point of level `N` is the union of finitely many cells.** -/
theorem exists_finset_schubertVariety_eq {m : X →+ ℤ} (hm : P.IsDominant m)
    (hne : (ρ.schubertPoints P N m).Nonempty) :
    ∃ s : Finset (X →+ ℤ), (∀ ν, ν ∈ s ↔ P.IsDominant ν ∧ P.DominanceLE ν m) ∧
      ρ.schubertVariety P N m = ⋃ ν ∈ s, ρ.schubertCell P N ν := by
  have hcl := P.closure_arcOrbit_eq hG hm
  have hfin : {ν | P.IsDominant ν ∧ P.DominanceLE ν m}.Finite := by
    refine (ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).subset fun ν hν => ?_
    have hgp : P.grassmannianPoint ν ∈ closure (P.arcOrbit m) :=
      hcl ▸ Set.mem_biUnion hν ⟨1, by simp [HopfAlgebra.BorelTorus.grassmannianPoint]⟩
    obtain ⟨g, hg, he⟩ := ρ.exists_isBounded_of_mem_closure hG P hne hgp
    exact ρ.isBounded_of_class_eq hG P he hg
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  refine ⟨hfin.toFinset, fun ν => hfin.mem_toFinset, subset_antisymm ?_ ?_⟩
  · refine IsLocallyClosed.subset_biUnion_of_closedPoints
      (fun ν _ => ρ.isLocallyClosed_schubertCell P ν) isClosed_closure.isLocallyClosed ?_
    intro x hx
    obtain ⟨g, ⟨hg, hgc⟩, rfl⟩ := (ρ.schubertVariety_inter_closedPoints hG P hne).subset hx
    rw [hcl, Set.mem_iUnion₂] at hgc
    obtain ⟨ν, hν, hgν⟩ := hgc
    exact Set.mem_biUnion (hfin.mem_toFinset.2 hν)
      ((ρ.schubertCell_inter_closedPoints hG P hν.1).superset ⟨g, ⟨hg, hgν⟩, rfl⟩).1
  · refine Set.iUnion₂_subset fun ν hν => Set.sdiff_subset.trans ?_
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨g, ⟨hg, hgν⟩, rfl⟩
    exact ((ρ.schubertVariety_inter_closedPoints hG P hne).superset
      ⟨g, ⟨hg, hcl ▸ Set.mem_biUnion (hfin.mem_toFinset.1 hν) hgν⟩, rfl⟩).1

/-- The closed points of a stratum, with their topology in the ambient, are a subspace of the
intersection of the orbits. -/
theorem exists_isInducing_closedPoints_stratum (l : X →+ ℤ) {ν : X →+ ℤ} (hν : P.IsDominant ν) :
    ∃ f : ↥(ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν ∩
          closedPoints (ρ.latticeAmbient N k).left) →
        ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit ν)), IsInducing f := by
  choose g hg hgx using fun x : ↥(ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν ∩
      closedPoints (ρ.latticeAmbient N k).left) =>
    (ρ.semiInfiniteCell_inter_schubertCell_inter_closedPoints hG P l hν).subset x.2
  refine ⟨fun x => ⟨_, (hg x).2.1, subset_closure (hg x).2.2⟩,
    (IsInducing.subtypeVal.of_comp_iff).1 ((isInducing_iff _).2
      (TopologicalSpace.ext_iff_isClosed.2 fun C => ?_))⟩
  rw [isClosed_induced_iff, isClosed_induced_iff]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨_, ρ.isClosed_image_loopClosedPoint_mem hG P hZ, Set.ext fun x => ?_⟩
    refine ⟨fun ⟨g', ⟨hg', hmem⟩, he⟩ => ?_,
      fun hx => ⟨g x, ⟨(hg x).1, by rw [hgx]; exact hx⟩, rfl⟩⟩
    rw [Set.mem_preimage, ← hgx x,
      ← (ρ.loopClosedPoint_eq_iff_class hG P hg' (hg x).1).2 he]
    exact hmem
  · rintro ⟨s, hs, rfl⟩
    refine ⟨closure (ρ.levelPoints N s), isClosed_closure, Set.ext fun x => ?_⟩
    refine ⟨fun hx => ?_, fun hx => subset_closure ⟨g x, ⟨(hg x).1, hx⟩, hgx x⟩⟩
    exact (ρ.loopClosedPoint_mem_levelPoints hG P (hg x).1).1 (by
      rw [hgx]
      exact (ρ.closure_levelPoints_inter_closedPoints_eq hG P hs).subset ⟨hx, x.2.2⟩)

/-- A non-empty stratum lies under a point `t^l` of the closure of its orbit. -/
theorem grassmannianPoint_mem_of_stratum_nonempty {l ν : X →+ ℤ} (hν : P.IsDominant ν)
    (hne : (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν).Nonempty) :
    P.grassmannianPoint l ∈ closure (P.arcOrbit ν) := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨x, hx⟩ := nonempty_inter_closedPoints hne
    (ρ.isLocallyClosed_semiInfiniteCell_inter_schubertCell P l ν)
  obtain ⟨g, ⟨-, hgs, hgν⟩, -⟩ :=
    (ρ.semiInfiniteCell_inter_schubertCell_inter_closedPoints hG P l hν).subset hx
  exact (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hν).1.1 ⟨_, hgs, subset_closure hgν⟩

/-- **A stratum has dimension at most half of `⟨2ρ, l + ν⟩`.** -/
theorem topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le {l ν : X →+ ℤ}
    (hν : P.IsDominant ν) {e : ℕ} (he : (l + ν) P.twoRho ≤ 2 * e) :
    topologicalKrullDim ↥(ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν) ≤ e := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  rcases (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν).eq_empty_or_nonempty with h | h
  · rw [h]
    exact (Order.krullDim_eq_bot_iff.2 ⟨fun C =>
      C.isIrreducible'.nonempty.elim fun x _ => x.2.elim⟩).trans_le bot_le
  obtain ⟨d, hd, hcomp⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hν).2
    (ρ.grassmannianPoint_mem_of_stratum_nonempty hG P hν h)
  have hde : (d : WithBot ℕ∞) ≤ (e : WithBot ℕ∞) := by exact_mod_cast (show d ≤ e by omega)
  refine le_trans ?_ hde
  obtain ⟨f, hf⟩ := ρ.exists_isInducing_closedPoints_stratum hG P (N := N) l hν
  rw [← JacobsonSpace.topologicalKrullDim_inter_closedPoints
    (ρ.isLocallyClosed_semiInfiniteCell_inter_schubertCell P l ν)]
  refine hf.topologicalKrullDim_le.trans
    (topologicalKrullDim_le_of_forall_irreducibleComponents fun C hC => ?_)
  rw [← hcomp C hC, pointsDimension]
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (IsEmbedding.subtypeVal.homeomorphImage C).isHomeomorph).le

end SatakePackage.LanglandsStatement.MatrixRealisation

end
