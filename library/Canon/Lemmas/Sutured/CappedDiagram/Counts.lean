/-
The counted discs of a capped balanced diagram.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.MappedDisc
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.Sutured.CappedDiagram.Paths
import Canon.Sutured.FloerModTwo

/-!
# The complex of a capped balanced diagram

Let every point outside the compact set `K` and off the circles lie in a region that reaches the
boundary, and let the data be standard at the tuples with a point outside `K`.  A disc of
multiplicity zero in those regions then avoids the points outside the domain of the capping, and a
disc on the closed surface of multiplicity zero at the basepoint avoids the cap.  So the orbits
of counted discs correspond, and when they are finite in number the complex over `F₂` of the
diagram is the hat complex of the capped one.

## Main results

* `Sutured.BalancedDiagram.exists_compact_inner`: such compact sets exist.
* `Sutured.BalancedDiagram.Capping.generatorEquiv`: the generators correspond.
* `Sutured.BalancedDiagram.Capping.bijOn_image_pushDisk`: the orbits correspond.
* `Sutured.BalancedDiagram.Capping.nonempty_homologyModTwo_equiv`,
  `nonempty_homologyModTwoOn_equiv`: the homologies are isomorphic.
-/

noncomputable section

open Set Metric Topology Function SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.Stab

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d : ℕ}

/-- The disc with the image under `e` of every point of every value; a constant one when a value
has a point outside the domain of `e`. -/
def pushDisk (e : OpenPartialHomeomorph S S') (c : SymmetricProductSpace S' d)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d) :=
  open Classical in
  if h : ∀ z, u z ∈ (mapPoints d e).source then
    ⟨fun z => mapPoints d e (u z),
      (mapPoints d e).continuousOn.comp_continuous u.continuous h⟩
  else ContinuousMap.const _ c

variable {e : OpenPartialHomeomorph S S'} {c : SymmetricProductSpace S' d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The values of the pushed disc. -/
theorem pushDisk_apply (h : ∀ z, u z ∈ (mapPoints d e).source) (z : closedBall (0 : ℂ) 1) :
    pushDisk e c u z = mapPoints d e (u z) := by
  rw [pushDisk, dif_pos h]
  rfl

/-- Pushing takes an orbit of translations to the orbit of the pushed disc. -/
theorem image_pushDisk_orbit (h : ∀ z, u z ∈ (mapPoints d e).source) :
    pushDisk e c '' {f | IsTranslate u f} = {f | IsTranslate (pushDisk e c u) f} := by
  ext f'
  constructor
  · rintro ⟨f, ⟨r, hr, hr'⟩, rfl⟩
    refine ⟨r, hr, fun z z' hz => ?_⟩
    rw [pushDisk_apply (forall_mem_of_isTranslate (U := e.source) h ⟨r, hr, hr'⟩),
      pushDisk_apply h, hr' z z' hz]
  · rintro ⟨r, hr, hr'⟩
    have hf : IsTranslate u (u.comp (diskTranslation r hr)) := ⟨r, hr, fun z z' hz => by
      rw [ContinuousMap.comp_apply, (eq_diskTranslation_iff hr z z').2 hz]⟩
    refine ⟨_, hf, ContinuousMap.ext fun z => ?_⟩
    rw [pushDisk_apply (forall_mem_of_isTranslate (U := e.source) h hf),
      ContinuousMap.comp_apply, hr' z _ ((eq_diskTranslation_iff hr z _).1 rfl), pushDisk_apply h]

/-- A biholomorphism of open sets takes the torus of curves in its domain to that of the images,
and back. -/
theorem mapsTo_mapPoints_torus {a : Fin d → Set S} {a' : Fin d → Set S'}
    (ha : ∀ i, a i ⊆ e.source) (ha' : ∀ i, a' i = e '' a i) :
    MapsTo (mapPoints d e) (torus a) (torus a') ∧
      MapsTo (mapPoints d e).symm (torus a') (torus a) ∧
      torus a ⊆ (mapPoints d e).source ∧ torus a' ⊆ (mapPoints d e).target := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨e ∘ q, fun k => ha' k ▸ mem_image_of_mem e (hq k), (map_mk e q).symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨fun k => e.symm (q k), fun k => ?_, (map_mk e.symm q).symm⟩
    obtain ⟨z, hz, hzq⟩ := (ha' k) ▸ hq k
    show e.symm (q k) ∈ a k
    rw [← hzq, e.left_inv (ha k hz)]
    exact hz
  · rintro _ ⟨q, hq, rfl⟩ x hx
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    exact ha k (hq k)
  · rintro _ ⟨q, hq, rfl⟩ x hx
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    obtain ⟨z, hz, hzq⟩ := (ha' k) ▸ hq k
    exact hzq ▸ e.map_source (ha k hz)

end FloerAnalysis.Stab

namespace Sutured.BalancedDiagram

open FloerAnalysis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- The union of all circles, written in the two ways. -/
theorem circleSet_union_eq : Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper =
    ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
  simp [Manifold3.circleSet, iUnion_union_distrib]

variable [Nonempty D.Surface]

/-- **There is a compact set outside of which the data are standard and every region reaches
the boundary.** -/
theorem exists_compact_inner (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ K : Set D.Surface, IsCompact K ∧
      (∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal) ∧
      ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
        p ∈ D.outerRegions := by
  obtain ⟨K₀, hK₀, hstd⟩ := T.exists_compact
  obtain ⟨F, hF⟩ := id T.exists_isNearlySymmetric
  set U := Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper with hU
  set I : Set D.Surface := {p | p ∉ U ∧ p ∉ D.outerRegions}
  have hcpt : ∀ p ∈ I, IsCompact (closure (connectedComponentIn Uᶜ p)) := by
    rintro p ⟨hpU, hp⟩
    set Z := closure (D.inclusion '' connectedComponentIn Uᶜ p) with hZ
    have hempty : Z ∩ (𝓡∂ 3).boundary M = ∅ := not_nonempty_iff_eq_empty.1 fun h => hp ⟨hpU, h⟩
    have hZr : Z ⊆ range D.inclusion := fun z hz => by
      rw [D.range_inclusion]
      refine ⟨?_, ?_⟩
      · refine ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint z).resolve_right fun hb => ?_
        exact (hempty.subset ⟨hz, hb⟩ : z ∈ (∅ : Set M))
      · refine closure_minimal ?_ ((isClosed_singleton (x := (0 : ℝ))).preimage
          D.isGradientLike.2.1.continuous) hz
        rintro _ ⟨q, -, rfl⟩
        exact (D.range_inclusion.subset (mem_range_self q)).2
    rw [D.isEmbedding.toIsInducing.isCompact_iff,
      D.isEmbedding.toIsInducing.closure_eq_preimage_closure_image, image_preimage_eq_inter_range,
      inter_eq_left.2 hZr]
    exact isClosed_closure.isCompact
  set B' : Set D.Surface := T.marked ∩ I
  have hB' : B'.Finite := hF.1.1.inter_of_left _
  refine ⟨K₀ ∪ ⋃ b ∈ B', closure (connectedComponentIn Uᶜ b),
    hK₀.union (hB'.isCompact_biUnion fun b hb => hcpt b hb.2), ?_, fun p hp hpU => ?_⟩
  · rintro x ⟨a, ha, haK⟩
    obtain ⟨q, rfl⟩ := mk_surjective x
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact hstd q ⟨k, fun h => haK (Or.inl h)⟩
  · by_contra hpo
    have hU' : U = ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := circleSet_union_eq
    obtain ⟨b, hb, hbp⟩ := T.meetsEveryRegion p (hU' ▸ hpU)
    rw [← hU'] at hbp
    refine hp (Or.inr (mem_iUnion₂.2 ⟨b, ⟨hb, connectedComponentIn_subset _ _ hbp, fun hbo => ?_⟩,
      subset_closure ?_⟩))
    · refine hpo ⟨hpU, ?_⟩
      have h := hbo.2
      rwa [← connectedComponentIn_eq hbp] at h
    · rw [← connectedComponentIn_eq hbp]
      exact mem_connectedComponentIn hpU

namespace Capping

variable {K : Set D.Surface} (C : D.Capping K)

omit [Nonempty D.Surface] in
/-- The moved lower circles are embedded curves. -/
theorem isCurveFamily_lower' : CurveFamily.IsCurveFamily C.lower :=
  Diag.isCurveFamily_of_isSmoothEmbedding C.lower_isSmoothEmbedding C.lower_disjoint

omit [Nonempty D.Surface] in
/-- The moved upper circles are embedded curves. -/
theorem isCurveFamily_upper' : CurveFamily.IsCurveFamily C.upper :=
  Diag.isCurveFamily_of_isSmoothEmbedding C.upper_isSmoothEmbedding C.upper_disjoint

omit [Nonempty D.Surface] in
/-- The moved circles are the images of the circles. -/
theorem range_lower_upper (i : Fin D.size) :
    (range ∘ C.lower) i = C.map '' (range ∘ D.lower) i ∧
      (range ∘ C.upper) i = C.map '' (range ∘ D.upper) i :=
  ⟨range_comp C.map (D.lower i), range_comp C.map (D.upper i)⟩

omit [Nonempty D.Surface] in
/-- The generators lie in the domain and go to the moved generators, and back. -/
theorem torus_facts :
    (MapsTo (Stab.mapPoints D.size C.map) (torus (range ∘ D.lower)) (torus (range ∘ C.lower)) ∧
      MapsTo (Stab.mapPoints D.size C.map).symm (torus (range ∘ C.lower))
        (torus (range ∘ D.lower)) ∧
      torus (range ∘ D.lower) ⊆ (Stab.mapPoints D.size C.map).source ∧
      torus (range ∘ C.lower) ⊆ (Stab.mapPoints D.size C.map).target) ∧
    (MapsTo (Stab.mapPoints D.size C.map) (torus (range ∘ D.upper)) (torus (range ∘ C.upper)) ∧
      MapsTo (Stab.mapPoints D.size C.map).symm (torus (range ∘ C.upper))
        (torus (range ∘ D.upper)) ∧
      torus (range ∘ D.upper) ⊆ (Stab.mapPoints D.size C.map).source ∧
      torus (range ∘ C.upper) ⊆ (Stab.mapPoints D.size C.map).target) :=
  ⟨Stab.mapsTo_mapPoints_torus C.lower_mem_source fun i => (C.range_lower_upper i).1,
    Stab.mapsTo_mapPoints_torus C.upper_mem_source fun i => (C.range_lower_upper i).2⟩

/-- The generators of the diagram are those of the capped diagram. -/
def generatorEquiv :
    D.Generator ≃ ↥(torus (range ∘ C.lower) ∩ torus (range ∘ C.upper)) where
  toFun x := ⟨Stab.mapPoints D.size C.map x.1, C.torus_facts.1.1 x.2.1, C.torus_facts.2.1 x.2.2⟩
  invFun y := ⟨(Stab.mapPoints D.size C.map).symm y.1, C.torus_facts.1.2.1 y.2.1,
    C.torus_facts.2.2.1 y.2.2⟩
  left_inv x := Subtype.ext ((Stab.mapPoints D.size C.map).left_inv (C.torus_facts.1.2.2.1 x.2.1))
  right_inv y := Subtype.ext
    ((Stab.mapPoints D.size C.map).right_inv (C.torus_facts.1.2.2.2 y.2.1))

omit [Nonempty D.Surface] in
/-- A generator goes to its image. -/
@[simp]
theorem coe_generatorEquiv (x : D.Generator) :
    (C.generatorEquiv x : SymmetricProductSpace C.Closed D.size) =
      Stab.mapPoints D.size C.map x.1 :=
  rfl

omit [Nonempty D.Surface] in
/-- The region of an outer point leaves the domain. -/
theorem exists_notMem_source_of_mem_outerRegions {p : D.Surface} (hp : p ∈ D.outerRegions) :
    ∃ q ∉ C.map.source,
      p ∈ connectedComponentIn (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)ᶜ q := by
  obtain ⟨hpU, z, hz, hzb⟩ := hp
  rw [circleSet_union_eq] at hpU hz
  by_contra! hne
  refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint z).1
    (D.range_inclusion.subset (image_subset_range _ _ (closure_minimal
      (image_mono (subset_trans (fun q hq => ?_) subset_closure))
      (C.isCapOff.isCompact_closure.image D.isEmbedding.continuous).isClosed hz))).1 hzb
  by_contra hqs
  exact hne q hqs (by rw [← connectedComponentIn_eq hq]; exact mem_connectedComponentIn hpU)

omit [Nonempty D.Surface] in
/-- The base point lies off the moved circles. -/
theorem base_off (k : Fin D.size) :
    C.base ∉ (range ∘ C.lower) k ∧ C.base ∉ (range ∘ C.upper) k :=
  ⟨fun h => C.base_notMem_circles (Or.inl (mem_iUnion.2 ⟨k, h⟩)),
    fun h => C.base_notMem_circles (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩

omit [Nonempty D.Surface] in
/-- A disc with values in the target has multiplicity zero at the basepoint, and only this one. -/
theorem hasClassMultiplicity_base_iff {x y : SymmetricProductSpace C.Closed D.size}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed D.size)}
    (hv : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y v)
    (hvt : ∀ z, v z ∈ (Stab.mapPoints D.size C.map).target) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ C.lower) (range ∘ C.upper) C.base
      (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y) n ↔
      n = 0 := by
  have hz := Stab.hasClassMultiplicity_zero_of_notMem_points hv
    fun z h => C.base_notMem (hvt z _ h)
  exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique (fun k => (C.base_off k).1)
    (fun k => (C.base_off k).2) h hz, fun h => h ▸ hz⟩

/-- A disc with values in the domain has multiplicity zero at the outer points, and only this
one. -/
theorem hasClassMultiplicity_outer_iff {x y : D.SymProduct}
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u)
    (hus : ∀ z, u z ∈ (Stab.mapPoints D.size C.map).source) {p : D.Surface}
    (hp : p ∈ D.outerRegions) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) n ↔
      n = 0 := by
  obtain ⟨q, hq, hpq⟩ := C.exists_notMem_source_of_mem_outerRegions hp
  have hqU : q ∈ (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)ᶜ :=
    connectedComponentIn_nonempty_iff.1 ⟨p, hpq⟩
  have hz := CLS.hasClassMultiplicity_of_mem_connectedComponentIn
    (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
    (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed) hqU hpq
    (Stab.hasClassMultiplicity_zero_of_notMem_points hu fun z h => hq (hus z _ h))
  have hpU := connectedComponentIn_subset _ _ hpq
  simp only [mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hpU
  exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique (fun k => (hpU k).1)
    (fun k => (hpU k).2) h hz, fun h => h ▸ hz⟩

variable {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  (hK : IsCompact K) (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
  (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
    p ∈ D.outerRegions)
  (J : T.Path)

include hVK hout in
/-- The discs of a class counted by the diagram stay in the domain. -/
theorem forall_mem_source {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin D.size → ℂ) J.1 u)
    (hφ : D.IsCounted x y (Quot.mk _ ⟨u, hu⟩)) (z : closedBall (0 : ℂ) 1) :
    u z ∈ (Stab.mapPoints D.size C.map).source := by
  intro p hp
  by_contra hps
  have hpK : p ∉ K := fun h => hps (C.subset_source h)
  have hpl : ∀ k, p ∉ range (D.lower k) := fun k h => hps (C.lower_mem_source k h)
  have hpu : ∀ k, p ∉ range (D.upper k) := fun k h => hps (C.upper_mem_source k h)
  have hpo := hout p hpK (by simp [Manifold3.circleSet, hpl, hpu])
  exact Stab.notMem_points_of_multiplicity_zero hpl hpu
    ⟨T.nearDiagonal, T.exists_isNearlySymmetric.choose_spec.1.2.2.1,
      fun s hs => hVK s ⟨p, hs, hpK⟩, J.2.1.1.2.1⟩ hu hol ((hφ.2 p hpo 0).2 rfl) z hp

include hK hVK in
/-- The discs on the closed surface of multiplicity zero at the basepoint stay in the target. -/
theorem forall_mem_target {x y : SymmetricProductSpace C.Closed D.size}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed D.size)}
    (hv : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y v)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin D.size → ℂ) (C.pushPath J.1) v)
    (h0 : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ C.lower) (range ∘ C.upper) C.base
      (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y) 0)
    (z : closedBall (0 : ℂ) 1) : v z ∈ (Stab.mapPoints D.size C.map).target := by
  refine Stab.forall_mem_of_multiplicity_zero (w := ![C.base]) (U := C.map.target)
    (fun k => (isCompact_range (C.isCurveFamily_lower'.continuous k)).isClosed)
    (fun k => (isCompact_range (C.isCurveFamily_upper'.continuous k)).isClosed)
    (fun p hp => ⟨⟨0, ?_⟩, C.nearDiagonal T.nearDiagonal,
      C.isOpen_nearDiagonal hK T.exists_isNearlySymmetric.choose_spec.1.2.2.1,
      fun s hs => Or.inr fun h => ?_, fun t ht s hs w =>
        C.pushPath_of_mem hVK (J.2.1.1.2.1 t ht) hs w⟩)
    hv hol (fun i => by rw [Matrix.cons_val_fin_one]; exact h0) z
  · rw [Matrix.cons_val_fin_one]
    refine C.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn
      (show C.base ∈ C.map.targetᶜ from C.base_notMem) ?_ hp
    refine fun q hq hqU => hq ?_
    simp only [mem_iUnion, mem_union] at hqU
    obtain ⟨k, ⟨s, rfl⟩ | ⟨s, rfl⟩⟩ := hqU
    · exact C.map.map_source (C.lower_mem_source k (mem_range_self s))
    · exact C.map.map_source (C.upper_mem_source k (mem_range_self s))
  · obtain ⟨b, hb, rfl⟩ := h p hs
    exact hp (C.map.map_source (C.subset_source hb))

/-- A class on the closed surface is counted by the hat differential. -/
def IsCountedHat {x y : SymmetricProductSpace C.Closed D.size}
    (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y) : Prop :=
  HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ C.lower) (range ∘ C.upper) φ 1 ∧
    (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ C.lower) (range ∘ C.upper) φ μ →
      μ = 1) ∧
    ∀ (i : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ C.lower)
      (range ∘ C.upper) (![C.base] i) φ n ↔ n = 0

/-- The counted discs on the closed surface are finite in number. -/
abbrev FiniteCounted
    (J' : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))
    (x y : D.Generator) : Prop :=
  Finite (Σ φ : {φ // C.IsCountedHat (x := (C.generatorEquiv x).1)
      (y := (C.generatorEquiv y).1) φ},
    unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J' (torus (range ∘ C.lower))
      (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 φ.1)

include hK hVK hout

/-- **The orbits of the counted discs correspond.** -/
theorem bijOn_image_pushDisk (x y : D.Generator) :
    BijOn (fun O => Stab.pushDisk C.map (C.generatorEquiv x).1 '' O)
      {O | ∃ φ, (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ 1 ∧ D.IsCounted x y φ) ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ}
      {O | ∃ φ, C.IsCountedHat φ ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) (C.pushPath J.1) (torus (range ∘ C.lower))
          (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 φ} := by
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  set e := Stab.mapPoints D.size C.map
  set c := (C.generatorEquiv x).1 with hc
  obtain ⟨⟨hla, hla', hls, -⟩, ⟨hua, hua', -, -⟩⟩ := C.torus_facts
  obtain ⟨g', hgg, -⟩ := C.isNearlySymmetric_capped hK T.exists_isNearlySymmetric.choose_spec hVK
    T.disjoint_closure
  have hacs : IsAlmostComplexPath 𝓘(ℝ, Fin D.size → ℂ) (C.pushPath J.1) :=
    (C.isNearlySymmetricPathFor_pushPath hK hVK hgg J.2.1.1).1
  have hint : ∀ s, ∀ p ∈ e.source, ∀ w : Fin D.size → ℂ,
      mfderiv 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) e p (J.1 s p w) =
        C.pushPath J.1 s (e p) (mfderiv 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) e p w) :=
    fun s p hp w => Stab.mfderiv_apply_pushPath C.mapPoints_smooth.1 s hp w
  have hindex : ∀ {u : C(closedBall (0 : ℂ) 1, D.SymProduct)} (hus : ∀ z, u z ∈ e.source)
      (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
      (hu' : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (e x.1) (e y.1)
        (Stab.pushDisk C.map c u)) (μ : ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ C.lower) (range ∘ C.upper)
          (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
            (e x.1) (e y.1)) μ ↔
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            x.1 y.1) μ := fun hus hu hu' μ =>
    OneHandle.hasClassMaslovIndex_mapped_iff he hes hus (fun z => Stab.pushDisk_apply hus z)
      D.isCurveFamily_lower D.isCurveFamily_upper D.transverse C.isCurveFamily_lower'
      C.isCurveFamily_upper' C.transverse C.lower_mem_source C.upper_mem_source
      (fun k => by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩)
      (fun k => by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩)
      hu hu' μ
  refine ⟨?_, ?_, ?_⟩
  · rintro - ⟨φ, ⟨hμ, hφ⟩, u, ⟨-, hu, rfl, hol⟩, rfl⟩
    have hus := C.forall_mem_source hVK hout J hu hol hφ
    have hu' : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (e x.1) (e y.1)
        (Stab.pushDisk C.map c u) := by
      obtain ⟨h1, h2, h3, h4⟩ := hu
      exact ⟨fun z hz => (Stab.pushDisk_apply hus z).trans (congrArg e (h1 z hz)),
        fun z hz => (Stab.pushDisk_apply hus z).trans (congrArg e (h2 z hz)),
        fun z hz hre => Stab.pushDisk_apply (c := c) hus z ▸ hla (h3 z hz hre),
        fun z hz hre => Stab.pushDisk_apply (c := c) hus z ▸ hua (h4 z hz hre)⟩
    have hol' := Stab.isHolomorphicDisk_of_intertwinesOn (Stab.contMDiffOn_mapPoints_real he hes)
      hint hus (fun z => Stab.pushDisk_apply (c := c) hus z) hol
    refine ⟨_, ⟨(hindex hus hu hu' 1).2 hμ, fun μ h => (hφ.1 μ).1 ((hindex hus hu hu' μ).1 h),
      fun i n => ?_⟩, _, ⟨hacs, hu', rfl, hol'⟩, Stab.image_pushDisk_orbit hus⟩
    rw [Matrix.cons_val_fin_one]
    exact C.hasClassMultiplicity_base_iff hu'
      (fun z => Stab.pushDisk_apply (c := c) hus z ▸ e.map_source (hus z)) n
  · rintro - ⟨φ, ⟨-, hφ⟩, u, ⟨-, hu, rfl, hol⟩, rfl⟩ - ⟨ψ, ⟨-, hψ⟩, v, ⟨-, hv, rfl, hol'⟩, rfl⟩ heq
    have hus := C.forall_mem_source hVK hout J hu hol hφ
    have hvs := C.forall_mem_source hVK hout J hv hol' hψ
    have hinj : ∀ {f f' : C(closedBall (0 : ℂ) 1, D.SymProduct)}, (∀ z, f z ∈ e.source) →
        (∀ z, f' z ∈ e.source) → Stab.pushDisk C.map c f = Stab.pushDisk C.map c f' → f = f' :=
      fun hf hf' h => ContinuousMap.ext fun z => e.injOn (hf z) (hf' z) (by
        rw [← Stab.pushDisk_apply (c := c) hf, ← Stab.pushDisk_apply (c := c) hf', h])
    refine Subset.antisymm (fun f hf => ?_) fun f hf => ?_
    · obtain ⟨g, hg, hgf⟩ := (Set.ext_iff.1 heq (Stab.pushDisk C.map c f)).1 ⟨f, hf, rfl⟩
      exact hinj (Stab.forall_mem_of_isTranslate (U := C.map.source) hvs hg)
        (Stab.forall_mem_of_isTranslate (U := C.map.source) hus hf) hgf ▸ hg
    · obtain ⟨g, hg, hgf⟩ := (Set.ext_iff.1 heq (Stab.pushDisk C.map c f)).2 ⟨f, hf, rfl⟩
      exact hinj (Stab.forall_mem_of_isTranslate (U := C.map.source) hus hg)
        (Stab.forall_mem_of_isTranslate (U := C.map.source) hvs hf) hgf ▸ hg
  · rintro - ⟨φ, ⟨hμ, huniq, hm⟩, v, ⟨-, hv, rfl, hol⟩, rfl⟩
    have hvt : ∀ z, v z ∈ e.target := C.forall_mem_target hK hVK J hv hol
      (((Matrix.cons_val_fin_one C.base _ (0 : Fin 1)) ▸ hm 0 0).2 rfl)
    let u : C(closedBall (0 : ℂ) 1, D.SymProduct) :=
      ⟨fun z => e.symm (v z), e.continuousOn_symm.comp_continuous v.continuous hvt⟩
    have hus : ∀ z, u z ∈ e.source := fun z => e.map_target (hvt z)
    have hpush : Stab.pushDisk C.map c u = v := ContinuousMap.ext fun z =>
      (Stab.pushDisk_apply hus z).trans (e.right_inv (hvt z))
    have hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u := by
      obtain ⟨h1, h2, h3, h4⟩ := hv
      refine ⟨fun z hz => (congrArg e.symm (h1 z hz)).trans (e.left_inv (hls x.2.1)),
        fun z hz => (congrArg e.symm (h2 z hz)).trans (e.left_inv (hls y.2.1)),
        fun z hz hre => hla' (h3 z hz hre), fun z hz hre => hua' (h4 z hz hre)⟩
    have hol' : IsHolomorphicDisk 𝓘(ℝ, Fin D.size → ℂ) J.1 u := by
      refine Stab.isHolomorphicDisk_of_intertwinesOn (Φ := e.symm)
        (Stab.contMDiffOn_mapPoints_symm_real he hes) (fun s q hq w => ?_) hvt (fun z => rfl) hol
      refine (Stab.mfderiv_apply_pushPath (Φ := e.symm) (c := complexStructurePath _)
        C.mapPoints_smooth.1.symm s hq w).trans ?_
      exact ContinuousLinearMap.ext_iff.1
        (Stab.pushPath_symm_pushPath C.mapPoints_smooth.1 _ s (e.map_target hq)) _
    have hv' : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (e x.1) (e y.1)
        (Stab.pushDisk C.map c u) := hpush.symm ▸ hv
    have key : (Quot.mk _ ⟨_, hv'⟩ : WhitneyClass (torus (range ∘ C.lower))
        (torus (range ∘ C.upper)) (e x.1) (e y.1)) = Quot.mk _ ⟨v, hv⟩ :=
      congrArg _ (Subtype.ext hpush)
    refine ⟨{f | IsTranslate u f}, ⟨_, ⟨(hindex hus hu hv' 1).1 (key.symm ▸ hμ), ?_, ?_⟩, u,
      ⟨J.2.1.1.1, hu, rfl, hol'⟩, rfl⟩, ?_⟩
    · exact fun μ => ⟨fun h => huniq μ (key ▸ (hindex hus hu hv' μ).2 h), fun h => h ▸
        (hindex hus hu hv' 1).1 (key.symm ▸ hμ)⟩
    · exact fun p hp n => C.hasClassMultiplicity_outer_iff hu hus hp n
    · show Stab.pushDisk C.map c '' {f | IsTranslate u f} = {f | IsTranslate v f}
      rw [Stab.image_pushDisk_orbit hus, hpush]

/-- **The coefficients agree**, when the counted discs on the closed surface are finite in
number. -/
theorem diskCount_eq (x y : D.Generator)
    (hfin : C.FiniteCounted (C.pushPath J.1) x y) :
    diskCount SymmetricProductSpace.mk (range ∘ C.lower) (range ∘ C.upper) (C.pushPath J.1)
        (C.generatorEquiv x).1 (C.generatorEquiv y).1 (fun φ =>
          (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ C.lower) (range ∘ C.upper)
            φ μ → μ = 1) ∧
          ∀ (i : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ C.lower)
            (range ∘ C.upper) (![C.base] i) φ n ↔ n = 0) =
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1 x.1 y.1
        (D.IsCounted x y) := by
  obtain ⟨f⟩ := Stab.nonempty_sigma_equiv (J := J.1)
    (fun φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 =>
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        D.IsCounted x y φ)
  obtain ⟨g⟩ := Stab.nonempty_sigma_equiv (J := C.pushPath J.1)
    (C.IsCountedHat (x := (C.generatorEquiv x).1) (y := (C.generatorEquiv y).1))
  have F := f.trans ((C.bijOn_image_pushDisk hK hVK hout J x y).equiv.trans g.symm)
  exact (HatDifferential.diskCount_eq_natCard hfin).trans
    ((congrArg Nat.cast (Nat.card_congr F.symm)).trans
      (HatDifferential.diskCount_eq_natCard (Finite.of_equiv _ F.symm)).symm)

/-- **The homology of the diagram is that of the hat complex of the capped diagram.** -/
theorem nonempty_homologyModTwo_equiv (hfin : ∀ x y, C.FiniteCounted (C.pushPath J.1) x y) :
    Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] differentialHomology
      (hatFloerDifferential SymmetricProductSpace.mk (range ∘ C.lower) (range ∘ C.upper)
        ![C.base] ![C.base] (C.pushPath J.1))) := by
  unfold BalancedDiagram.homologyModTwo
  refine ComplexTransport.nonempty_differentialHomology_equiv
    (Finsupp.domLCongr C.generatorEquiv) fun v => ?_
  refine (LinearMap.congr_fun (HatDifferential.hatFloerDifferential_eq _ _ _ _ _) _).trans ?_
  refine ComplexTransport.linearCombination_domLCongr C.generatorEquiv (fun x y => ?_) v
  exact C.diskCount_eq hK hVK hout J x y (hfin x y)

/-- **The same for the generators in a set.** -/
theorem nonempty_homologyModTwoOn_equiv (G : Set D.Generator)
    (hfin : ∀ x ∈ G, ∀ y ∈ G, C.FiniteCounted (C.pushPath J.1) x y) :
    Nonempty (D.homologyModTwoOn T J G ≃ₗ[ZMod 2] differentialHomology
      (Finsupp.linearCombination (ZMod 2) fun x : ↥(C.generatorEquiv '' G) =>
        ∑ᶠ y : ↥(C.generatorEquiv '' G), Finsupp.single y
          (diskCount SymmetricProductSpace.mk (range ∘ C.lower) (range ∘ C.upper)
            (C.pushPath J.1) x.1.1 y.1.1 fun φ =>
              (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ C.lower)
                (range ∘ C.upper) φ μ → μ = 1) ∧
              ∀ (i : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ C.lower)
                (range ∘ C.upper) (![C.base] i) φ n ↔ n = 0))) :=
  by
  unfold BalancedDiagram.homologyModTwoOn
  refine ComplexTransport.nonempty_differentialHomology_equiv
    (Finsupp.domLCongr (C.generatorEquiv.image G)) fun v => ?_
  refine ComplexTransport.linearCombination_domLCongr (C.generatorEquiv.image G) (fun x y => ?_) v
  exact C.diskCount_eq hK hVK hout J x.1 y.1 (hfin x.1 x.2 y.1 y.2)

end Capping

end Sutured.BalancedDiagram
