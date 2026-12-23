/-
The CW structure of a covering space of a CW complex.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Covering spaces of CW complexes are CW complexes

Let `p : E → X` be a covering map onto a CW complex. The lifts of the characteristic maps of the
cells of `X` are the characteristic maps of a CW structure on `E`, whose skeleta are the preimages
of those of `X`.

## Main definitions

* `SharedLemmasB.CoveringCW.cwComplex`: the CW structure.

## Main results

* `SharedLemmasB.CoveringCW.coe_skeletonLT`: its skeleta.
-/

open Set Metric Topology Filter
open Topology.RelCWComplex (cell map)

universe u

noncomputable section

namespace SharedLemmasB.CoveringCW

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [CWComplex (univ : Set X)]
  {p : E → X}

/-- Every point over a point of a closed cell lies on a lift of the characteristic map. -/
theorem exists_lift (hp : IsCoveringMap p) {n : ℕ} (i : cell (univ : Set X) n)
    (v : closedBall (0 : Fin n → ℝ) 1) {e : E} (he : p e = map n i v) :
    ∃ F : C(closedBall (0 : Fin n → ℝ) 1, E), F v = e ∧ ∀ w, p (F w) = map n i w := by
  have : ContractibleSpace (closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨v, v.2⟩
  have : LocallyPathConnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall 0 1).locallyPathConnectedSpace
  obtain ⟨F, ⟨h₁, h₂⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (⟨fun v => map n i v, (RelCWComplex.continuousOn (C := (univ : Set X)) n i).domRestrict⟩ :
      C(closedBall (0 : Fin n → ℝ) 1, X)) v e he
  exact ⟨F, h₁, fun w => congrFun h₂ w⟩

/-- Two lifts of a characteristic map that agree at one point are equal. -/
theorem lift_unique (hp : IsCoveringMap p) {n : ℕ} {i : cell (univ : Set X) n}
    {F G : C(closedBall (0 : Fin n → ℝ) 1, E)} (hF : ∀ w, p (F w) = map n i w)
    (hG : ∀ w, p (G w) = map n i w) (v : closedBall (0 : Fin n → ℝ) 1) (h : F v = G v) : F = G := by
  have : PreconnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  exact DFunLike.coe_injective (hp.eq_of_comp_eq F.continuous G.continuous
    (funext fun w => (hF w).trans (hG w).symm) v h)

variable (p) in
/-- The cells of the covering space: a cell of `X` with a lift of its characteristic map. -/
structure Cell (n : ℕ) : Type u where
  /-- The cell below. -/
  base : cell (univ : Set X) n
  /-- The lift of its characteristic map. -/
  lift : C(closedBall (0 : Fin n → ℝ) 1, E)
  /-- It lies over the characteristic map. -/
  apply_lift (w : closedBall (0 : Fin n → ℝ) 1) : p (lift w) = map n base w

namespace Cell

variable {n : ℕ} (c : Cell p n)

/-- The lift of the characteristic map, extended to all vectors. -/
def extend (v : Fin n → ℝ) : E :=
  open scoped Classical in
  if h : v ∈ closedBall (0 : Fin n → ℝ) 1 then c.lift ⟨v, h⟩ else
    c.lift ⟨0, mem_closedBall_self zero_le_one⟩

/-- On the closed ball the extended map is the lift. -/
theorem extend_of_mem {v : Fin n → ℝ} (h : v ∈ closedBall (0 : Fin n → ℝ) 1) :
    c.extend v = c.lift ⟨v, h⟩ :=
  dif_pos h

/-- On the closed ball the extended map lies over the characteristic map. -/
theorem apply_extend {v : Fin n → ℝ} (h : v ∈ closedBall (0 : Fin n → ℝ) 1) :
    p (c.extend v) = map n c.base v := by
  rw [c.extend_of_mem h]
  exact c.apply_lift ⟨v, h⟩

/-- On the open ball the inverse of the characteristic map gives back the vector. -/
theorem symm_apply_extend {v : Fin n → ℝ} (h : v ∈ ball (0 : Fin n → ℝ) 1) :
    (map n c.base).symm (p (c.extend v)) = v := by
  rw [c.apply_extend (ball_subset_closedBall h)]
  exact (map n c.base).left_inv (by rwa [RelCWComplex.source_eq])

/-- The characteristic map of a cell of the covering space. -/
def charMap : PartialEquiv (Fin n → ℝ) E where
  toFun := c.extend
  invFun e := (map n c.base).symm (p e)
  source := ball 0 1
  target := c.extend '' ball 0 1
  map_source' _ h := mem_image_of_mem _ h
  map_target' := by
    rintro _ ⟨v, hv, rfl⟩
    rwa [c.symm_apply_extend hv]
  left_inv' _ h := c.symm_apply_extend h
  right_inv' := by
    rintro _ ⟨v, hv, rfl⟩
    rw [c.symm_apply_extend hv]

/-- On the closed ball the characteristic map of a cell of the covering space is the lift. -/
theorem charMap_of_mem {v : Fin n → ℝ} (h : v ∈ closedBall (0 : Fin n → ℝ) 1) :
    c.charMap v = c.lift ⟨v, h⟩ :=
  c.extend_of_mem h

/-- On the closed ball the characteristic map of a cell of the covering space lies over that of the
cell below. -/
theorem apply_charMap {v : Fin n → ℝ} (h : v ∈ closedBall (0 : Fin n → ℝ) 1) :
    p (c.charMap v) = map n c.base v :=
  c.apply_extend h

/-- The closed cell is the range of the lift. -/
theorem image_closedBall : c.charMap '' closedBall 0 1 = range c.lift := by
  ext e
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, (c.charMap_of_mem hv).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, v.2, c.charMap_of_mem v.2⟩

/-- The characteristic map of a cell of the covering space is continuous on the closed ball. -/
theorem continuousOn_charMap : ContinuousOn c.charMap (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact c.lift.continuous.congr fun v => (c.charMap_of_mem v.2).symm

end Cell

omit [CWComplex (univ : Set X)] in
/-- A point has an open neighbourhood on which the covering map is injective. -/
theorem exists_sheet (hp : IsCoveringMap p) (e : E) :
    ∃ U : Set E, IsOpen U ∧ e ∈ U ∧ InjOn p U := by
  obtain ⟨φ, hφ, rfl⟩ := hp.isLocalHomeomorph e
  exact ⟨φ.source, φ.open_source, hφ, φ.injOn⟩

/-- A set is closed when its intersections with all lifted cells are. -/
theorem isClosed_of_inter_range [T2Space X] (hp : IsCoveringMap p) (A : Set E)
    (hA : ∀ n (c : Cell p n), IsClosed (A ∩ range c.lift)) : IsClosed A := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun e he => ?_)
  obtain ⟨U, hU, heU, hinj⟩ := exists_sheet hp e
  -- the image of the rest of the sheet is open, cell by cell
  have hW : IsOpen (p '' (U \ A)) := by
    refine isClosed_compl_iff.1 ((CWComplex.closed univ _ (subset_univ _)).2 fun m j => ?_)
    have h : (p '' (U \ A))ᶜ ∩ RelCWComplex.closedCell m j =
        (fun v : closedBall (0 : Fin m → ℝ) 1 => map m j v) ''
          (⋃ c : {c : Cell p m // c.base = j}, c.1.lift ⁻¹' (U \ A))ᶜ := by
      ext x
      constructor
      · rintro ⟨hx, v, hv, rfl⟩
        refine ⟨⟨v, hv⟩, fun h => ?_, rfl⟩
        obtain ⟨⟨c, rfl⟩, hc⟩ := mem_iUnion.1 h
        exact hx ⟨_, hc, c.apply_lift _⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨?_, v, v.2, rfl⟩
        rintro ⟨u, hu, h⟩
        obtain ⟨F, rfl, hF⟩ := exists_lift hp j v h
        exact hv (mem_iUnion.2 ⟨⟨⟨j, F, hF⟩, rfl⟩, hu⟩)
    rw [h]
    refine (IsClosed.isCompact ?_).image
      (RelCWComplex.continuousOn (C := (univ : Set X)) m j).domRestrict |>.isClosed
    refine isClosed_compl_iff.2 (isOpen_iUnion fun c => ?_)
    have h' : c.1.lift ⁻¹' (U \ A) = c.1.lift ⁻¹' U \ c.1.lift ⁻¹' (A ∩ range c.1.lift) := by
      ext v
      simp
    rw [h']
    exact (hU.preimage c.1.lift.continuous).sdiff ((hA m c.1).preimage c.1.lift.continuous)
  have h : U ∩ p ⁻¹' (p '' (U \ A)) ⊆ Aᶜ := by
    rintro u ⟨hu, u', ⟨hu', hA'⟩, h⟩
    rwa [mem_compl_iff, ← hinj hu' hu h]
  exact Filter.mem_of_superset ((hU.inter (hW.preimage hp.continuous)).mem_nhds
    ⟨heU, e, ⟨heU, he⟩, rfl⟩) h

/-- A lifted cell meets the part over a closed cell in finitely many lifts of that cell. -/
theorem exists_finset_lift [T2Space X] (hp : IsCoveringMap p) {n : ℕ} (c : Cell p n) (m : ℕ)
    (j : cell (univ : Set X) m) : ∃ J : Finset (Cell p m),
      ∀ v, p (c.lift v) ∈ RelCWComplex.closedCell m j → ∃ c' ∈ J, c.lift v ∈ range c'.lift := by
  classical
  let S : Set (closedBall (0 : Fin n → ℝ) 1 × closedBall (0 : Fin m → ℝ) 1) :=
    {q | p (c.lift q.1) = map m j q.2}
  have hS : IsClosed S := isClosed_eq (hp.continuous.comp (c.lift.continuous.comp continuous_fst))
    ((RelCWComplex.continuousOn (C := (univ : Set X)) m j).domRestrict.comp continuous_snd)
  choose F hF hF' using fun q : S => exists_lift hp j q.1.2 q.2
  have hU : ∀ q (hq : q ∈ S), {q' | F ⟨q, hq⟩ q'.2 = c.lift q'.1} ∈ 𝓝[S] q := fun q hq => by
    obtain ⟨U, hU, heU, hinj⟩ := exists_sheet hp (c.lift q.1)
    have h₁ : ∀ᶠ q' in 𝓝 q, c.lift q'.1 ∈ U :=
      (c.lift.continuous.comp continuous_fst).continuousAt (hU.mem_nhds heU)
    have h₂ : ∀ᶠ q' in 𝓝 q, F ⟨q, hq⟩ q'.2 ∈ U :=
      ((F ⟨q, hq⟩).continuous.comp continuous_snd).continuousAt
        (hU.mem_nhds (mem_of_eq_of_mem (hF ⟨q, hq⟩) heU))
    filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with q' h₁ h₂ h₃
    exact hinj h₂ h₁ ((hF' ⟨q, hq⟩ _).trans h₃.symm)
  obtain ⟨t, ht⟩ := hS.isCompact.elim_nhdsWithin_subcover' _ hU
  refine ⟨t.image fun q => ⟨j, F q, hF' q⟩, ?_⟩
  rintro v ⟨w, hw, h⟩
  obtain ⟨q, hq, h'⟩ := mem_iUnion₂.1 (ht (show (v, (⟨w, hw⟩ : closedBall _ _)) ∈ S from h.symm))
  exact ⟨_, Finset.mem_image_of_mem _ hq, ⟨w, hw⟩, h'⟩

/-- The open cells of the covering space are disjoint. -/
theorem eq_of_charMap_eq (hp : IsCoveringMap p) {n m : ℕ} {c : Cell p n} {c' : Cell p m}
    {v : Fin n → ℝ} {w : Fin m → ℝ} (hv : v ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (h : c.charMap v = c'.charMap w) : (⟨n, c⟩ : Σ n, Cell p n) = ⟨m, c'⟩ := by
  have hv' := ball_subset_closedBall hv
  have hw' := ball_subset_closedBall hw
  have h₁ : map n c.base v = map m c'.base w := by
    rw [← c.apply_charMap hv', h, c'.apply_charMap hw']
  have h₂ : (⟨n, c.base⟩ : Σ n, cell (univ : Set X) n) = ⟨m, c'.base⟩ := by
    by_contra hne
    exact disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne) ⟨v, hv, rfl⟩ ⟨w, hw, h₁.symm⟩
  obtain ⟨i, F, hF⟩ := c
  obtain ⟨i', F', hF'⟩ := c'
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl : v = w := by
    rw [← (map n i).left_inv (by rwa [RelCWComplex.source_eq] : v ∈ _), h₁,
      (map n i).left_inv (by rwa [RelCWComplex.source_eq])]
  rw [Cell.charMap_of_mem _ hv', Cell.charMap_of_mem _ hv'] at h
  obtain rfl := lift_unique hp hF hF' _ h
  rfl

/-- **A covering space of a CW complex is a CW complex**, with the lifts of the characteristic
maps as characteristic maps. -/
@[reducible]
def cwComplex [T2Space X] (hp : IsCoveringMap p) : CWComplex (univ : Set E) where
  cell := Cell p
  map n c := c.charMap
  source_eq _ _ := rfl
  continuousOn _ c := c.continuousOn_charMap
  continuousOn_symm n c := by
    refine (RelCWComplex.continuousOn_symm (C := (univ : Set X)) n c.base).comp
      hp.continuous.continuousOn ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [c.apply_extend (ball_subset_closedBall hv)]
    exact (map n c.base).map_source (by rwa [RelCWComplex.source_eq])
  pairwiseDisjoint' := by
    rintro ⟨n, c⟩ - ⟨m, c'⟩ - hne
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    exact hne (eq_of_charMap_eq hp hv hw h.symm)
  mapsTo' n c := by
    classical
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell n c.base
    choose J hJ using exists_finset_lift hp c
    refine ⟨fun m => (I m).biUnion (J m), fun v hv => ?_⟩
    have hv' := sphere_subset_closedBall hv
    obtain ⟨m, hm, j, hj, h⟩ : ∃ m, ∃ _ : m < n, ∃ j, ∃ _ : j ∈ I m,
        map n c.base v ∈ RelCWComplex.closedCell m j := by
      simpa using hI (mem_image_of_mem _ hv)
    obtain ⟨c', hc', h'⟩ := hJ m j ⟨v, hv'⟩ (by rwa [c.apply_lift])
    refine mem_iUnion₂.2 ⟨m, hm, mem_iUnion₂.2 ⟨c', Finset.mem_biUnion.2 ⟨j, hj, hc'⟩, ?_⟩⟩
    rw [c'.image_closedBall, c.charMap_of_mem hv']
    exact h'
  closed' A _ hA := isClosed_of_inter_range hp A fun n c => by
    rw [← c.image_closedBall]
    exact hA n c
  union' := eq_univ_of_forall fun e => by
    obtain ⟨n, i, v, hv, h⟩ :
        ∃ n, ∃ i, p e ∈ RelCWComplex.closedCell (C := (univ : Set X)) n i := by
      have := mem_univ (p e)
      rw [← CWComplex.union (C := (univ : Set X))] at this
      simpa using this
    obtain ⟨F, h', hF⟩ := exists_lift hp i ⟨v, hv⟩ h.symm
    refine mem_iUnion₂.2 ⟨n, ⟨i, F, hF⟩, ?_⟩
    rw [Cell.image_closedBall]
    exact ⟨_, h'⟩

/-- The skeleta of the covering space are the preimages of the skeleta. -/
theorem coe_skeletonLT [T2Space X] (hp : IsCoveringMap p) (n : ℕ∞) :
    haveI := hp.t2Space
    letI := cwComplex hp
    (RelCWComplex.skeletonLT (univ : Set E) n : Set E) =
      p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) n : Set X) := by
  have := hp.t2Space
  let := cwComplex hp
  ext e
  rw [mem_preimage, SetLike.mem_coe, SetLike.mem_coe, CWComplex.mem_skeletonLT_iff,
    CWComplex.mem_skeletonLT_iff]
  constructor
  · rintro ⟨m, hm, c, v, hv, rfl⟩
    exact ⟨m, hm, c.base, v, hv, (c.apply_charMap (ball_subset_closedBall hv)).symm⟩
  · rintro ⟨m, hm, i, v, hv, h⟩
    obtain ⟨F, h', hF⟩ := exists_lift hp i ⟨v, ball_subset_closedBall hv⟩ h.symm
    exact ⟨m, hm, ⟨i, F, hF⟩, v, hv, (Cell.charMap_of_mem _ _).trans h'⟩

end SharedLemmasB.CoveringCW
