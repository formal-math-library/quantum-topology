/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FoundationalLemmas.FixedPoints.EuclideanRetract
import Canon.Lemmas.FoundationalLemmas.FixedPoints.SlicePairs
import Canon.Lemmas.KTheory.FHT.GroupChart
import Canon.Lemmas.Topology.CubeGauge
import Canon.Lemmas.Topology.CubeLifts
import Canon.Lemmas.Topology.GSpace.SmallObject
import Canon.Topology.GSpace.UniversalFree

/-!
# Existence of the universal free space of a compact Lie group

For a compact group `G` that is a Euclidean neighbourhood retract, such as a compact group of
unitary matrices, there is a free `G`-cell complex `EG` whose underlying space is contractible.

The small object argument gives a free `G`-cell complex `E` to which every map from the boundary of
a disk extends to the disk, so that `E` is weakly equivalent to a point.  The maps from spheres to
the space of maps `G → E` extend to the ball as well, because `G` is a neighbourhood retract, and so
a contraction of `E` can be constructed over one cell `G × Dⁿ` after the other.

## Main results

* `Supplements.exists_isUniversalFree_of_retract`: existence for neighbourhood retracts.
* `Supplements.exists_isUniversalFree`: existence for compact groups of unitary matrices.
-/

universe u v

open CategoryTheory HomotopicalAlgebra Topology TopCat TopGSpace Metric
open FoundationalLemmas.FixedPoints DeltaGeneratedQuillen
open scoped unitInterval

namespace Supplements

/-- If every map from the boundary of a disk to `E` extends to the disk, then the map from `E` to
the point is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_const {E : Type u} [TopologicalSpace E]
    (hE : ∀ (n : ℕ) (h : C(diskBoundary.{u} n, E)),
      ∃ l : C(disk.{u} n, E), ∀ a, l (diskBoundaryInclusion n a) = h a) :
    (ContinuousMap.const E PUnit.unit.{u + 1}).IsWeakHomotopyEquiv := by
  refine isPiBijective_of_hasCubeLifts fun n a _ _ => ?_
  obtain ⟨e, he⟩ := Cube.exists_homeomorph_closedBall (EuclideanSpace.equiv (Fin n) ℝ).symm
  obtain ⟨l, hl⟩ := hE n ⟨fun x => a ⟨e.symm ⟨x.down.1, sphere_subset_closedBall x.down.2⟩,
    (he _).2 (by rw [e.apply_symm_apply]; exact norm_eq_of_mem_sphere x.down)⟩, by fun_prop⟩
  refine ⟨⟨fun s => l ⟨e s⟩, l.continuous.comp (continuous_uliftUp.comp e.continuous)⟩,
    fun z => ?_, rfl⟩
  exact (hl ⟨⟨e z, mem_sphere_zero_iff_norm.2 ((he _).1 z.2)⟩⟩).trans
    (congrArg a (Subtype.ext (e.symm_apply_apply z.1)))

/-- A weak homotopy equivalence to the point extends maps of the boundary of a cube to the space of
maps from a compact Euclidean neighbourhood retract. -/
theorem exists_extend_cube_maps {E : Type u} [TopologicalSpace E]
    (hE : (ContinuousMap.const E PUnit.unit.{u + 1}).IsWeakHomotopyEquiv) {K : Type v}
    [TopologicalSpace K] [CompactSpace K] (hK : IsEuclideanNeighborhoodRetract K) (k : ℕ)
    (a : C(Cube.boundary (Fin k), C(K, E))) :
    ∃ c : C(Fin k → I, C(K, E)), ∀ z : Cube.boundary (Fin k), c z = a z := by
  obtain ⟨d, i, hi, U, hU, hiU, r, hr, hrm, hrid⟩ := hK
  have : T2Space K := hi.t2Space
  let Q : Set (Fin k → ℝ) := {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}
  let dQ : Set (Fin k → ℝ) := {x | (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ∧ ∃ j, x j = 0 ∨ x j = 1}
  let T : Set (Fin d → ℝ) := WithLp.toLp 2 ⁻¹' Set.range i
  have hl := PiLp.continuous_toLp 2 fun _ : Fin d => ℝ
  have hl' := PiLp.continuous_ofLp 2 fun _ : Fin d => ℝ
  have hT : RealAlgebraic.IsNbhdRetract T := ⟨_, hU.preimage hl, Set.preimage_mono hiU,
    fun v => (r (WithLp.toLp 2 v)).ofLp,
    hl'.comp_continuousOn (hr.comp hl.continuousOn fun _ h => h), fun _ h => hrm h,
    fun _ h => congrArg WithLp.ofLp (hrid _ h)⟩
  let e : (Fin k → I) × K → Fin k ⊕ Fin d → ℝ := fun p => Sum.elim (fun j => p.1 j) (i p.2).ofLp
  have he : Continuous e := continuous_pi fun j => by
    cases j with
    | inl j => exact continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
    | inr j => exact (continuous_apply j).comp (hl'.comp (hi.continuous.comp continuous_snd))
  have hB : sumSet Q T = Set.range e := by
    ext z
    constructor
    · rintro ⟨hz, x, hx⟩
      refine ⟨(fun j => ⟨z (Sum.inl j), hz j⟩, x), funext fun j => ?_⟩
      cases j with
      | inl j => rfl
      | inr j => exact congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp j) hx
    · rintro ⟨p, rfl⟩
      exact ⟨fun j => (p.1 j).2, p.2, rfl⟩
  have hA : IsClosed (sumSet dQ T) := by
    have h : dQ = (fun (c : Fin k → I) j => (c j : ℝ)) '' Cube.boundary (Fin k) := by
      ext x
      constructor
      · exact fun ⟨h, j, hj⟩ => ⟨fun j => ⟨x j, h j⟩, ⟨j, hj.imp Subtype.ext Subtype.ext⟩, rfl⟩
      · rintro ⟨c, ⟨j, hj⟩, rfl⟩
        exact ⟨fun j => (c j).2, j, hj.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    exact isClosed_sumSet (h ▸ ((isClosed_boundary k).isCompact.image (by fun_prop)).isClosed)
      ((isCompact_range hi.continuous).isClosed.preimage hl)
  let s (z : {z : sumSet Q T | z.1 ∈ sumSet dQ T}) : Cube.boundary (Fin k) :=
    ⟨fun j => ⟨z.1.1 (Sum.inl j), z.1.2.1 j⟩, z.2.1.2.imp fun _ h => h.imp Subtype.ext Subtype.ext⟩
  let t (z : {z : sumSet Q T | z.1 ∈ sumSet dQ T}) : K :=
    hi.toHomeomorph.symm ⟨WithLp.toLp 2 (z.1.1 ∘ Sum.inr), z.1.2.2⟩
  have hs : Continuous s := by
    refine Continuous.subtype_mk (continuous_pi fun j => Continuous.subtype_mk ?_ _) _
    exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
  have ht : Continuous t := by
    refine hi.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (hl.comp ?_) _)
    exact continuous_pi fun j =>
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
  let a' : C({z : sumSet Q T | z.1 ∈ sumSet dQ T}, E) :=
    ⟨fun z => a (s z) (t z), (a.continuous.comp hs).eval ht⟩
  obtain ⟨c, -, hc, -⟩ := liftsUpToHomotopy_of_isNbhdRetract hE (hB ▸ isCompact_range he) hA
    (show sumSet dQ T ⊆ sumSet Q T from fun z hz => ⟨hz.1.1, hz.2⟩)
    (isNbhdRetract_sumSet (isNbhdRetract_unitCube k) hT)
    (isNbhdRetract_sumSet (isNbhdRetract_cubeBoundary k) hT) a' (ContinuousMap.const _ PUnit.unit)
    (ContinuousMap.const _ PUnit.unit) (fun _ => rfl) fun _ => rfl
  let c' : C((Fin k → I) × K, E) :=
    c.comp ⟨fun p => ⟨e p, hB ▸ Set.mem_range_self p⟩, he.subtype_mk _⟩
  refine ⟨c'.curry, fun z => ContinuousMap.ext fun x => ?_⟩
  have hz : e (z.1, x) ∈ sumSet dQ T :=
    ⟨⟨fun j => (z.1 j).2, z.2.imp fun _ h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩,
      x, rfl⟩
  refine (hc ⟨⟨e (z.1, x), hB ▸ Set.mem_range_self _⟩, hz⟩).trans ?_
  exact congrArg (a z) (hi.toHomeomorph.symm_apply_apply x)

/-- A weak homotopy equivalence to the point extends maps of the unit sphere of a finite-dimensional
normed space to the space of maps from a compact Euclidean neighbourhood retract. -/
theorem exists_extend_sphere_maps {E : Type u} [TopologicalSpace E]
    (hE : (ContinuousMap.const E PUnit.unit.{u + 1}).IsWeakHomotopyEquiv) {K : Type v}
    [TopologicalSpace K] [CompactSpace K] (hK : IsEuclideanNeighborhoodRetract K)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (φ : C(sphere (0 : V) 1, C(K, E))) :
    ∃ g : C(closedBall (0 : V) 1, C(K, E)),
      ∀ x : sphere (0 : V) 1, g ⟨x.1, sphere_subset_closedBall x.2⟩ = φ x := by
  obtain ⟨e, he⟩ := Cube.exists_homeomorph_closedBall (ContinuousLinearEquiv.ofFinrankEq
    (𝕜 := ℝ) (E := Fin (Module.finrank ℝ V) → ℝ) (F := V) (by simp))
  obtain ⟨c, hc⟩ := exists_extend_cube_maps hE hK _
    (φ.comp ⟨fun z => ⟨e z.1, mem_sphere_zero_iff_norm.2 ((he _).1 z.2)⟩, by fun_prop⟩)
  refine ⟨c.comp e.symm, fun x => ?_⟩
  have hx : e.symm ⟨x.1, sphere_subset_closedBall x.2⟩ ∈ Cube.boundary _ :=
    (he _).2 (by rw [e.apply_symm_apply]; exact norm_eq_of_mem_sphere x)
  exact (hc ⟨_, hx⟩).trans (congrArg φ (Subtype.ext (by simp)))

/-- A compact group of unitary matrices is a Euclidean neighbourhood retract. -/
theorem isEuclideanNeighborhoodRetract_of_unitary {n : Type u} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] :
    IsEuclideanNeighborhoodRetract G := by
  let L := KTheory.ConjugationTwisting.lieSubmodule G
  refine isEuclideanNeighborhoodRetract_of_exists_chart G (Module.finrank ℝ L) fun g => ?_
  obtain ⟨φ, hφ⟩ := KTheory.ConjugationTwisting.exists_groupChart g
  exact ⟨φ.transHomeomorph (toEuclidean (E := L)).toHomeomorph, hφ⟩

/-- Let `G` be a compact group that is a Euclidean neighbourhood retract. A free `G`-cell complex to
which every map from the boundary of a disk extends to the disk is contractible. -/
theorem contractibleSpace_of_extends {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : IsEuclideanNeighborhoodRetract G)
    {E : TopGSpace G} (hE : IsFreeCellComplex G E)
    (h : ∀ (n : ℕ) (h : C(diskBoundary.{u} n, E.obj.V)),
      ∃ l : C(disk.{u} n, E.obj.V), ∀ a, l (diskBoundaryInclusion n a) = h a) :
    ContractibleSpace E.obj.V := by
  have : T2Space G := by
    obtain ⟨_, i, hi, -⟩ := hG
    exact hi.t2Space
  have hc := transfiniteCompositions_pushouts_coproducts_map (fun n => freeCell G n)
    (fun n => (toSpace G).map (freeCell G n)) (toSpace G) id (fun _ => Iso.refl _) _
    ((exists_relativeCellComplex_iff _ _).1 hE)
  let V : Type u := E.obj.V
  let p : TopCat.of C(I, V) ⟶ TopCat.of (V × V) :=
    TopCat.ofHom ⟨fun γ => (γ 0, γ 1), by fun_prop⟩
  have hp := hasLiftingProperty_of_transfiniteCompositions _ hc p fun n => ?_
  · obtain ⟨l, -⟩ := h 0 ⟨fun a => isEmptyElim a, continuous_of_discreteTopology⟩
    let v : V := l (Classical.arbitrary _)
    have : IsEmpty ((toSpace G).obj (empty G)) := inferInstanceAs (IsEmpty PEmpty)
    have sq : CommSq (TopCat.ofHom ⟨fun a => isEmptyElim a, continuous_of_discreteTopology⟩ :
        (toSpace G).obj (empty G) ⟶ TopCat.of C(I, V)) ((toSpace G).map (emptyHom G E)) p
      (TopCat.ofHom ⟨fun x => (x, v), by fun_prop⟩) := ⟨TopCat.ext fun a => isEmptyElim a⟩
    obtain ⟨k', -, hk'⟩ := (hp.sq_hasLift sq).exists_lift
    let k : C(V, C(I, V)) := k'.hom
    have hk (x : V) : ((k x) 0, (k x) 1) = (x, v) :=
      congrArg (fun φ : TopCat.of V ⟶ TopCat.of (V × V) => φ.hom x) hk'
    refine (contractible_iff_id_nullhomotopic V).2 ⟨v, ⟨{
      toFun := fun q => k q.2 q.1
      continuous_toFun := (k.continuous.comp continuous_snd).eval continuous_fst
      map_zero_left := fun x => congrArg Prod.fst (hk x)
      map_one_left := fun x => congrArg Prod.snd (hk x) }⟩⟩
  · refine ⟨fun {t b} sq => ?_⟩
    let t' : C(G × diskBoundary.{u} n, C(I, V)) := t.hom
    let b' : C(G × disk.{u} n, V × V) := b.hom
    have hb (g : G) (a : diskBoundary.{u} n) :
        (t' (g, a) 0, t' (g, a) 1) = b' (g, diskBoundaryInclusion n a) :=
      congrArg (fun φ : TopCat.of (G × diskBoundary.{u} n) ⟶ TopCat.of (V × V) => φ.hom (g, a)) sq.w
    let f (π : C(V × V, V)) : C(disk.{u} n, C(G, V)) :=
      ContinuousMap.curry ⟨fun q => π (b' (q.2, q.1)), by fun_prop⟩
    let k : C(diskBoundary.{u} n, C(I, C(G, V))) :=
      ContinuousMap.curry (ContinuousMap.curry
        ⟨fun q : (diskBoundary.{u} n × I) × G => t' (q.2, q.1.1) q.1.2, by fun_prop⟩)
    obtain ⟨l, hl, hl₀, hl₁⟩ := exists_extend_cylinder_of_sphere n
      (exists_extend_sphere_maps (isWeakHomotopyEquiv_const h) hG _) (f ⟨Prod.fst, continuous_fst⟩)
      (f ⟨Prod.snd, continuous_snd⟩) k
      (fun a => ContinuousMap.ext fun g => congrArg Prod.fst (hb g a))
      (fun a => ContinuousMap.ext fun g => congrArg Prod.snd (hb g a))
    let L : C(G × disk.{u} n, C(I, V)) :=
      ContinuousMap.curry ⟨fun q => l q.1.2 q.2 q.1.1, by fun_prop⟩
    exact ⟨⟨{
      l := TopCat.ofHom L
      fac_left := TopCat.ext fun q => ContinuousMap.ext fun s =>
        congrArg (fun m : C(I, C(G, V)) => m s q.1) (hl q.2)
      fac_right := TopCat.ext fun q => Prod.ext
        (congrArg (fun m : C(G, V) => m q.1) (hl₀ q.2))
        (congrArg (fun m : C(G, V) => m q.1) (hl₁ q.2)) }⟩⟩

/-- For a compact group `G` that is a Euclidean neighbourhood retract there is a free `G`-cell
complex whose underlying space is contractible. -/
theorem exists_isUniversalFree_of_retract {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : IsEuclideanNeighborhoodRetract G) :
    ∃ E : TopGSpace G, IsUniversalFree G E := by
  have : T2Space G := by
    obtain ⟨_, i, hi, -⟩ := hG
    exact hi.t2Space
  obtain ⟨E, hE, h⟩ := exists_isFreeCellComplex_extends G
  exact ⟨E, hE, contractibleSpace_of_extends hG hE h⟩

/-- **Existence of the universal free space.** For a compact group `G` of unitary matrices there is
a free `G`-cell complex whose underlying space is contractible. -/
theorem exists_isUniversalFree {n : Type u} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] :
    ∃ E : TopGSpace G, IsUniversalFree G E :=
  exists_isUniversalFree_of_retract (isEuclideanNeighborhoodRetract_of_unitary G)

end Supplements
