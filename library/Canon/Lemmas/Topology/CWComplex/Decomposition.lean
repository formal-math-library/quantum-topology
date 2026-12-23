import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.CWComplex.Decomposition
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# CW spaces and Whitehead's partitions into cells

Whitehead defines a CW complex as a Hausdorff space with a partition into cells that have
characteristic maps, subject to closure finiteness and to the weak topology; this is
`Topology.IsCWDecomposition`.  A `Topology.CWSpace` carries Mathlib's cells and characteristic maps
instead, on the cubes `[-1, 1]ⁿ`.  The two agree: a family of subsets is such a partition exactly
when it is the family of the open cells of a CW space.

## Main results

* `Topology.IsCWDecomposition.of_cwComplex`: the open cells of a CW complex in Mathlib's sense are a
  partition in the sense of Whitehead.
* `Topology.isCWDecomposition_iff_exists_cwSpace`: the families of the cells of the CW complexes on
  a Hausdorff space `K` in the sense of Whitehead are the families of the open cells of the CW space
  structures on `K`.
* `Topology.nonempty_cwSpace_iff_exists_isCWDecomposition`: a space is a CW space exactly when it is
  a Hausdorff space with a partition into cells in the sense of Whitehead.
* `Topology.nonempty_cwSpace_iff_exists_cells`: the same with the partition written out.
-/

open Set Metric

namespace Topology

universe u v

variable {K : Type u} [TopologicalSpace K]

/-- A homeomorphism of the Euclidean space of dimension `n` with `Fin n → ℝ` that carries the
round unit balls onto the unit balls of the supremum norm, which Mathlib's CW complexes use. -/
theorem exists_homeomorph_image_ball (n : ℕ) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ),
      ψ '' ball 0 1 = ball 0 1 ∧ ψ '' closedBall 0 1 = closedBall 0 1 := by
  let φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hs : Convex ℝ (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall 0 1).linear_preimage φ.toLinearMap
  have hcl : IsClosed (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1) :=
    isClosed_closedBall.preimage φ.continuous
  have hint : interior (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1) = φ ⁻¹' ball 0 1 := by
    rw [← interior_closedBall (0 : Fin n → ℝ) one_ne_zero]
    exact (φ.toHomeomorph.preimage_interior _).symm
  have hne : (interior (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1)).Nonempty :=
    ⟨0, by rw [hint]; simp⟩
  have hb : Bornology.IsBounded (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1) := by
    rw [← φ.image_symm_eq_preimage]
    exact φ.symm.lipschitz.isBounded_image isBounded_closedBall
  obtain ⟨g, hg1, hg2, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs hne hb
  rw [hint] at hg1
  rw [hcl.closure_eq] at hg2
  have hcoe : ⇑(g.symm.trans φ.toHomeomorph) = φ ∘ g.symm := rfl
  refine ⟨g.symm.trans φ.toHomeomorph, ?_, ?_⟩
  · rw [hcoe, image_comp, ← hg1, ← image_comp g.symm g, g.symm_comp_self, image_id]
    exact image_preimage_eq _ φ.surjective
  · rw [hcoe, image_comp, ← hg2, ← image_comp g.symm g, g.symm_comp_self, image_id]
    exact image_preimage_eq _ φ.surjective

/-- A characteristic map of a subset `s` on the round unit ball gives one on the unit ball of the
supremum norm, in Mathlib's form of a partial equivalence; it sends the boundary of the ball into
the closure of `s` and outside `s`. -/
private theorem exists_partialEquiv {n : ℕ} {s : Set K}
    (hs : ∃ f : EuclideanSpace ℝ (Fin n) → K, ContinuousOn f (closedBall 0 1) ∧
      ∃ h : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ s, ∀ x, (h x : K) = f x) :
    ∃ p : PartialEquiv (Fin n → ℝ) K, p.source = ball 0 1 ∧ p.target = s ∧
      ContinuousOn p (closedBall 0 1) ∧ ContinuousOn p.symm s ∧
      MapsTo p (sphere 0 1) (closure s \ s) := by
  classical
  obtain ⟨f, hf, h, hh⟩ := hs
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_homeomorph_image_ball n
  have hball : ∀ y, ψ.symm y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ y ∈ ball (0 : Fin n → ℝ) 1 :=
    fun y => by rw [← hψ1, ← ψ.preimage_symm, mem_preimage]
  have hclosed : ∀ y, ψ.symm y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      y ∈ closedBall (0 : Fin n → ℝ) 1 := fun y => by rw [← hψ2, ← ψ.preimage_symm, mem_preimage]
  let g : K → Fin n → ℝ := fun z => if hz : z ∈ s then ψ (h.symm ⟨z, hz⟩) else 0
  have hg : ∀ (z : K) (hz : z ∈ s), g z = ψ (h.symm ⟨z, hz⟩) := fun z hz => dif_pos hz
  have hgf : ∀ y ∈ ball (0 : Fin n → ℝ) 1, f (ψ.symm y) ∈ s ∧ g (f (ψ.symm y)) = y := by
    intro y hy
    have hfy : (h ⟨ψ.symm y, (hball y).2 hy⟩ : K) = f (ψ.symm y) := hh _
    have hys : f (ψ.symm y) ∈ s := hfy ▸ (h _).2
    refine ⟨hys, ?_⟩
    rw [hg _ hys, (Subtype.ext hfy.symm : (⟨f (ψ.symm y), hys⟩ : s) = h _), h.symm_apply_apply]
    exact ψ.apply_symm_apply y
  have hgc : ContinuousOn g s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (ψ.continuous.comp (continuous_subtype_val.comp h.symm.continuous)).congr
      fun z => (hg z z.2).symm
  have hgb : ∀ z ∈ s, g z ∈ ball (0 : Fin n → ℝ) 1 := fun z hz => by
    rw [hg z hz, ← hball, ψ.symm_apply_apply]
    exact (h.symm ⟨z, hz⟩).2
  have hfc : ContinuousOn (fun y => f (ψ.symm y)) (closedBall (0 : Fin n → ℝ) 1) :=
    hf.comp ψ.symm.continuous.continuousOn fun y hy => (hclosed y).2 hy
  refine ⟨{ toFun := fun y => f (ψ.symm y)
            invFun := g
            source := ball 0 1
            target := s
            map_source' := fun y hy => (hgf y hy).1
            map_target' := hgb
            left_inv' := fun y hy => (hgf y hy).2
            right_inv' := fun z hz => by
              rw [hg z hz, ψ.symm_apply_apply, ← hh, h.apply_symm_apply] }, rfl, rfl, hfc, hgc, ?_⟩
  intro x hx
  have hne : (nhdsWithin x (ball (0 : Fin n → ℝ) 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hx
  have hfx : Filter.Tendsto (fun y => f (ψ.symm y)) (nhdsWithin x (ball (0 : Fin n → ℝ) 1))
      (nhds (f (ψ.symm x))) :=
    (hfc x (sphere_subset_closedBall hx)).mono_left (nhdsWithin_mono x ball_subset_closedBall)
  have hms : ∀ᶠ y in nhdsWithin x (ball (0 : Fin n → ℝ) 1), f (ψ.symm y) ∈ s := by
    filter_upwards [self_mem_nhdsWithin] with y hy using (hgf y hy).1
  refine ⟨mem_closure_of_tendsto hfx hms, fun hxs => ?_⟩
  -- the inverse of the homeomorphism brings the points near `x` back to a point of the open ball
  have hlim : Filter.Tendsto (fun y : Fin n → ℝ => y) (nhdsWithin x (ball (0 : Fin n → ℝ) 1))
      (nhds (g (f (ψ.symm x)))) :=
    ((hgc _ hxs).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hfx, hms⟩)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (hgf y hy).2)
  have hxb : g (f (ψ.symm x)) ∈ ball (0 : Fin n → ℝ) 1 := hgb _ hxs
  rw [← tendsto_nhds_unique (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) hlim, mem_ball,
    mem_sphere.1 hx] at hxb
  exact lt_irrefl _ hxb

namespace IsCWDecomposition

section General

variable [T2Space K] {ι : Type v} {e : ι → Set K} {dim : ι → ℕ}

/-- A cell is not empty. -/
theorem nonempty_cell (h : IsCWDecomposition e dim) (i : ι) : (e i).Nonempty := by
  obtain ⟨f, -, g, -⟩ := h.exists_characteristicMap i
  exact ⟨g ⟨0, mem_ball_self one_pos⟩, (g _).2⟩

/-- Closure finiteness in Whitehead's form: the closure of a cell lies in a finite subcomplex. -/
theorem exists_finite_subcomplex_closure_cell (h : IsCWDecomposition e dim) (i : ι) :
    ∃ s : Set ι, s.Finite ∧ IsClosed (⋃ j ∈ s, e j) ∧ closure (e i) ⊆ ⋃ j ∈ s, e j := by
  obtain ⟨x, hx⟩ := nonempty_cell h i
  obtain ⟨s, hs, hcl, hxs⟩ := h.exists_finite_subcomplex x
  refine ⟨s, hs, hcl, closure_minimal ?_ hcl⟩
  obtain ⟨j, hj, hxj⟩ : ∃ j ∈ s, x ∈ e j := by simpa using hxs
  have hji : j = i := by
    by_contra hne
    exact (h.disjoint j i hne).le_bot ⟨hxj, hx⟩
  subst hji
  exact subset_biUnion_of_mem (u := e) hj

/-- The closure of a cell meets only finitely many cells. -/
theorem finite_setOf_inter_closure_nonempty (h : IsCWDecomposition e dim) (i : ι) :
    {j | (e j ∩ closure (e i)).Nonempty}.Finite := by
  obtain ⟨s, hs, -, hsub⟩ := exists_finite_subcomplex_closure_cell h i
  refine hs.subset fun j hj => ?_
  obtain ⟨x, hxj, hxi⟩ := hj
  obtain ⟨k, hk, hxk⟩ : ∃ k ∈ s, x ∈ e k := by simpa using hsub hxi
  have hkj : k = j := by
    by_contra hne
    exact (h.disjoint k j hne).le_bot ⟨hxk, hxj⟩
  exact hkj ▸ hk

/-- The cells of a partition into cells may be indexed by any set of the same size. -/
theorem comp_equiv {ι : Type v} {κ : Type*} {e : κ → Set K} {dim : κ → ℕ}
    (h : IsCWDecomposition e dim) (f : ι ≃ κ) :
    IsCWDecomposition (fun i => e (f i)) fun i => dim (f i) := by
  have hs : ∀ s : Set κ, ⋃ i ∈ f ⁻¹' s, e (f i) = ⋃ k ∈ s, e k := fun s => by
    rw [← biUnion_image (g := e), f.image_preimage]
  exact
    { disjoint := fun i j hij => h.disjoint _ _ (f.injective.ne hij)
      exists_mem := fun x => f.surjective.exists.1 (h.exists_mem x)
      exists_characteristicMap := fun i => h.exists_characteristicMap (f i)
      exists_dim_lt := fun i x hx hx' => f.surjective.exists.1 (h.exists_dim_lt (f i) x hx hx')
      exists_finite_subcomplex := fun x => by
        obtain ⟨s, hfin, hcl, hx⟩ := h.exists_finite_subcomplex x
        exact ⟨f ⁻¹' s, hfin.preimage f.injective.injOn, (hs s).symm ▸ hcl, (hs s).symm ▸ hx⟩
      isClosed_of_forall_inter := fun A hA => h.isClosed_of_forall_inter A fun s hfin hcl => by
        rw [← hs s] at hcl ⊢
        exact hA _ (hfin.preimage f.injective.injOn) hcl }

end General

section Mathlib

open RelCWComplex

variable [T2Space K]

/-- Every cell of a CW complex in Mathlib's sense lies in a finite subcomplex: a finite set of
cells whose union is closed. -/
theorem exists_finite_isClosed_of_cwComplex [CWComplex (univ : Set K)] (n : ℕ)
    (i : cell (univ : Set K) n) :
    ∃ s : Set (Σ n, cell (univ : Set K) n), s.Finite ∧
      IsClosed (⋃ c ∈ s, openCell c.1 c.2) ∧ ⟨n, i⟩ ∈ s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set K)) n i
    choose! S hSfin hScl hSmem using ih
    refine ⟨{⟨n, i⟩} ∪ ⋃ m ∈ Finset.range n, ⋃ j ∈ I m, S m j, ?_, ?_, Or.inl rfl⟩
    · exact (finite_singleton _).union ((Finset.range n).finite_toSet.biUnion fun m hm =>
        (I m).finite_toSet.biUnion fun j _ => hSfin m (Finset.mem_range.1 hm) j)
    · have key : (⋃ c ∈ ({⟨n, i⟩} ∪ ⋃ m ∈ Finset.range n, ⋃ j ∈ I m, S m j :
            Set (Σ n, cell (univ : Set K) n)), openCell c.1 c.2) =
          closedCell n i ∪ ⋃ m ∈ Finset.range n, ⋃ j ∈ I m, ⋃ c ∈ S m j, openCell c.1 c.2 := by
        rw [biUnion_union, biUnion_singleton]
        have h1 : (⋃ c ∈ (⋃ m ∈ Finset.range n, ⋃ j ∈ I m, S m j :
            Set (Σ n, cell (univ : Set K) n)), openCell c.1 c.2) =
            ⋃ m ∈ Finset.range n, ⋃ j ∈ I m, ⋃ c ∈ S m j, openCell c.1 c.2 := by
          ext x
          simp only [mem_iUnion, exists_prop]
          constructor
          · rintro ⟨c, ⟨m, hm, j, hj, hc⟩, hx⟩
            exact ⟨m, hm, j, hj, c, hc, hx⟩
          · rintro ⟨m, hm, j, hj, c, hc, hx⟩
            exact ⟨c, ⟨m, hm, j, hj, hc⟩, hx⟩
        rw [h1, ← cellFrontier_union_openCell_eq_closedCell, union_comm (cellFrontier n i),
          union_assoc]
        congr 1
        refine (union_eq_self_of_subset_left fun x hx => ?_).symm
        obtain ⟨m, hm, j, hj, hx'⟩ : ∃ m, m < n ∧ ∃ j ∈ I m, x ∈ openCell m j := by
          simpa using hI hx
        simp only [mem_iUnion, exists_prop]
        exact ⟨m, Finset.mem_range.2 hm, j, hj, ⟨m, j⟩, hSmem m hm j, hx'⟩
      rw [key]
      exact isClosed_closedCell.union ((Finset.range n).finite_toSet.isClosed_biUnion fun m hm =>
        (I m).finite_toSet.isClosed_biUnion fun j _ => hScl m (Finset.mem_range.1 hm) j)

/-- The open cells of a CW complex in Mathlib's sense whose underlying set is a whole Hausdorff
space form a CW decomposition, the dimension of a cell being its index. -/
theorem of_cwComplex [CWComplex (univ : Set K)] :
    IsCWDecomposition (fun c : Σ n, cell (univ : Set K) n => openCell c.1 c.2) fun c => c.1 :=
  { disjoint := fun c d hcd => disjoint_openCell_of_ne hcd
    exists_mem := fun x => by
      have hx : x ∈ ⋃ n, ⋃ j : cell (univ : Set K) n, openCell n j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        exact mem_univ x
      obtain ⟨n, j, hj⟩ : ∃ n, ∃ j : cell (univ : Set K) n, x ∈ openCell n j := by
        simpa using hx
      exact ⟨⟨n, j⟩, hj⟩
    exists_characteristicMap := fun c => by
      obtain ⟨n, i⟩ := c
      obtain ⟨ψ, hψ1, hψ2⟩ := exists_homeomorph_image_ball n
      have hball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ψ y ∈ ball (0 : Fin n → ℝ) 1 :=
        fun y hy => hψ1 ▸ mem_image_of_mem ψ hy
      have hclosed : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ψ y ∈ closedBall (0 : Fin n → ℝ) 1 := fun y hy => hψ2 ▸ mem_image_of_mem ψ hy
      have hsymm : ∀ z ∈ ball (0 : Fin n → ℝ) 1,
          ψ.symm z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        intro z hz
        rw [← hψ1] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        simpa using hy
      have hsrc : (map (C := (univ : Set K)) n i).source = ball 0 1 := source_eq n i
      have htgt : ∀ z ∈ openCell (C := (univ : Set K)) n i,
          z ∈ (map (C := (univ : Set K)) n i).target := by
        intro z hz
        rw [← PartialEquiv.image_source_eq_target, hsrc]
        exact hz
      refine ⟨fun y => map (C := (univ : Set K)) n i (ψ y),
        (continuousOn n i).comp ψ.continuous.continuousOn hclosed,
        { toFun := fun y => ⟨map (C := (univ : Set K)) n i (ψ y), ψ y, hball y y.2, rfl⟩
          invFun := fun z => ⟨ψ.symm ((map (C := (univ : Set K)) n i).symm z),
            hsymm _ (hsrc ▸ (map (C := (univ : Set K)) n i).map_target (htgt z z.2))⟩
          left_inv := fun y => by
            apply Subtype.ext
            have := (map (C := (univ : Set K)) n i).left_inv (hsrc ▸ hball y y.2)
            simp [this]
          right_inv := fun z => by
            apply Subtype.ext
            simp [(map (C := (univ : Set K)) n i).right_inv (htgt z z.2)]
          continuous_toFun := Continuous.subtype_mk
            (((continuousOn n i).mono ball_subset_closedBall).comp_continuous
              (ψ.continuous.comp continuous_subtype_val) fun y => hball y y.2) _
          continuous_invFun := Continuous.subtype_mk (ψ.symm.continuous.comp
            ((continuousOn_symm n i).comp_continuous continuous_subtype_val
              fun z => htgt z z.2)) _ }, fun y => rfl⟩
    exists_dim_lt := fun c x hx hx' => by
      obtain ⟨n, i⟩ := c
      rw [closure_openCell_eq_closedCell, ← cellFrontier_union_openCell_eq_closedCell] at hx
      obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set K)) n i
      obtain ⟨m, hm, j, -, hj⟩ : ∃ m, m < n ∧ ∃ j ∈ I m, x ∈ openCell m j := by
        simpa using hI (hx.resolve_right hx')
      exact ⟨⟨m, j⟩, hm, hj⟩
    exists_finite_subcomplex := fun x => by
      have hx : x ∈ ⋃ n, ⋃ j : cell (univ : Set K) n, openCell n j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        exact mem_univ x
      obtain ⟨n, j, hj⟩ : ∃ n, ∃ j : cell (univ : Set K) n, x ∈ openCell n j := by
        simpa using hx
      obtain ⟨s, hs, hcl, hmem⟩ := exists_finite_isClosed_of_cwComplex n j
      exact ⟨s, hs, hcl, mem_biUnion hmem hj⟩
    isClosed_of_forall_inter := fun A hA => by
      refine (CWComplex.closed (univ : Set K) A (subset_univ A)).2 fun n j => ?_
      obtain ⟨s, hs, hcl, hmem⟩ := exists_finite_isClosed_of_cwComplex n j
      have hsub : closedCell n j ⊆ ⋃ c ∈ s, openCell c.1 c.2 := by
        rw [← closure_openCell_eq_closedCell]
        exact closure_minimal (subset_biUnion_of_mem (u := fun c : Σ n, cell (univ : Set K) n =>
          openCell c.1 c.2) hmem) hcl
      have : A ∩ closedCell n j = (A ∩ ⋃ c ∈ s, openCell c.1 c.2) ∩ closedCell n j := by
        rw [inter_assoc, inter_eq_self_of_subset_right hsub]
      rw [this]
      exact (hA s hs hcl).inter isClosed_closedCell }

end Mathlib

end IsCWDecomposition

/-- A partition into cells in the sense of Whitehead gives a CW structure in Mathlib's sense whose
open cells are the cells of the partition. -/
private theorem exists_cwComplex [T2Space K] {ι : Type v} {e : ι → Set K} {dim : ι → ℕ}
    (h : IsCWDecomposition e dim) :
    ∃ (c : CWComplex (univ : Set K)) (f : ι ≃ Σ n, c.cell n),
      ∀ i, dim i = (f i).1 ∧ e i = RelCWComplex.openCell (C := univ) (f i).1 (f i).2 := by
  have he : Function.Injective e := fun i j hij => by
    by_contra hne
    obtain ⟨x, hx⟩ := IsCWDecomposition.nonempty_cell h i
    exact (h.disjoint i j hne).le_bot ⟨hx, hij ▸ hx⟩
  have hp : ∀ (n : ℕ) (s : {s : Set K // ∃ i, dim i = n ∧ e i = s}),
      ∃ p : PartialEquiv (Fin n → ℝ) K, p.source = ball 0 1 ∧ p.target = s ∧
        ContinuousOn p (closedBall 0 1) ∧ ContinuousOn p.symm s ∧
        MapsTo p (sphere 0 1) (closure s \ s) := by
    rintro n ⟨s, i, rfl, rfl⟩
    exact exists_partialEquiv (h.exists_characteristicMap i)
  choose p hsource htarget hcont hsymm hsphere using hp
  have hball : ∀ n s, p n s '' ball 0 1 = s := fun n s => by
    rw [← hsource n s, (p n s).image_source_eq_target, htarget]
  have hclosed : ∀ n s, p n s '' closedBall 0 1 = closure s := fun n s => by
    refine Subset.antisymm ?_ (closure_minimal ?_
      ((isCompact_closedBall 0 1).image_of_continuousOn (hcont n s)).isClosed)
    · rw [← sphere_union_ball, image_union, hball]
      exact union_subset (fun x ⟨y, hy, hyx⟩ => hyx ▸ (hsphere n s hy).1) subset_closure
    · rw [← hball n s]
      exact image_mono ball_subset_closedBall
  refine ⟨{ cell := fun n => {s : Set K // ∃ i, dim i = n ∧ e i = s}
            map := p
            source_eq := hsource
            continuousOn := hcont
            continuousOn_symm := fun n s => by rw [htarget]; exact hsymm n s
            pairwiseDisjoint' := ?_
            mapsTo' := ?_
            closed' := ?_
            union' := ?_ }, Equiv.ofBijective (fun i => ⟨dim i, e i, i, rfl, rfl⟩) ⟨?_, ?_⟩,
    fun i => ⟨rfl, (hball (dim i) ⟨e i, i, rfl, rfl⟩).symm⟩⟩
  · rintro ⟨n, s, i, rfl, rfl⟩ - ⟨m, t, j, rfl, rfl⟩ - hne
    simp only [Function.onFun, hball]
    exact h.disjoint i j fun hij => hne (by subst hij; rfl)
  · rintro n ⟨s, i, rfl, rfl⟩
    have hfin := (IsCWDecomposition.finite_setOf_inter_closure_nonempty h i).image e
    have hfin' : ∀ m, {t : {s : Set K // ∃ i, dim i = m ∧ e i = s} |
        (t : Set K) ∈ e '' {j | (e j ∩ closure (e i)).Nonempty}}.Finite := fun m =>
      hfin.preimage Subtype.val_injective.injOn
    refine ⟨fun m => (hfin' m).toFinset, fun y hy => ?_⟩
    obtain ⟨hcl, hnot⟩ := hsphere (dim i) ⟨e i, i, rfl, rfl⟩ hy
    obtain ⟨j, hj, hyj⟩ := h.exists_dim_lt i _ hcl hnot
    simp only [mem_iUnion, Finite.mem_toFinset, exists_prop]
    refine ⟨dim j, hj, ⟨e j, j, rfl, rfl⟩, ⟨j, ⟨_, hyj, hcl⟩, rfl⟩, ?_⟩
    rw [hclosed]
    exact subset_closure hyj
  · rintro A - hA
    refine h.isClosed_of_forall_inter A fun s hs hscl => ?_
    have hsub : ∀ i ∈ s, closure (e i) ⊆ ⋃ i ∈ s, e i := fun i hi =>
      closure_minimal (subset_biUnion_of_mem (u := e) hi) hscl
    have heq : A ∩ ⋃ i ∈ s, e i = ⋃ i ∈ s, A ∩ closure (e i) := by
      rw [← inter_iUnion₂]
      exact congrArg (A ∩ ·) (Subset.antisymm (iUnion₂_mono fun i _ => subset_closure)
        (iUnion₂_subset hsub))
    rw [heq]
    refine hs.isClosed_biUnion fun i _ => ?_
    have := hA (dim i) ⟨e i, i, rfl, rfl⟩
    rwa [hclosed] at this
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := h.exists_mem x
    simp only [mem_iUnion]
    exact ⟨dim i, ⟨e i, i, rfl, rfl⟩, by rw [hclosed]; exact subset_closure hi⟩
  · exact fun i j hij => he (congrArg (fun x : Σ n, {s : Set K // ∃ i, dim i = n ∧ e i = s} =>
      (x.2 : Set K)) hij)
  · rintro ⟨n, s, i, rfl, rfl⟩
    exact ⟨i, rfl⟩

/-- **Whitehead's CW complexes are the CW spaces.**  A family of subsets of a Hausdorff space, with
dimensions, is the partition into cells of a CW complex exactly when it is the family of the open
cells of a CW space structure on the space. -/
theorem isCWDecomposition_iff_exists_cwSpace [T2Space K] {ι : Type v} (e : ι → Set K)
    (dim : ι → ℕ) :
    IsCWDecomposition e dim ↔ ∃ (c : CWSpace K) (f : ι ≃ Σ n, c.cell n),
      ∀ i, dim i = (f i).1 ∧ e i = RelCWComplex.openCell (C := univ) (f i).1 (f i).2 := by
  refine ⟨fun h => ?_, fun ⟨c, f, hf⟩ => ?_⟩
  · obtain ⟨c, f, hf⟩ := exists_cwComplex h
    exact ⟨{ toCWComplex := c }, f, hf⟩
  · rw [funext fun i => (hf i).1, funext fun i => (hf i).2]
    exact IsCWDecomposition.comp_equiv IsCWDecomposition.of_cwComplex f

/-- A space is a CW space exactly when it is a Hausdorff space with a partition into cells in the
sense of Whitehead. -/
theorem nonempty_cwSpace_iff_exists_isCWDecomposition :
    Nonempty (CWSpace K) ↔ ∃ (_ : T2Space K) (ι : Type u) (e : ι → Set K) (dim : ι → ℕ),
      IsCWDecomposition e dim :=
  ⟨fun ⟨_⟩ => ⟨inferInstance, _, _, _, IsCWDecomposition.of_cwComplex⟩,
    fun ⟨_, _, e, dim, h⟩ => ((isCWDecomposition_iff_exists_cwSpace e dim).1 h).nonempty⟩

/-- **CW spaces by partitions into cells**, written out.  A Hausdorff space is a CW space exactly
when it is the disjoint union of subsets `e i` with dimensions `dim i` such that each `e i` has a
characteristic map, its boundary lies in cells of lower dimension, every point lies in a finite
subcomplex and the topology is coherent with the finite subcomplexes. -/
theorem nonempty_cwSpace_iff_exists_cells [T2Space K] : Nonempty (CWSpace K) ↔
    ∃ (ι : Type u) (e : ι → Set K) (dim : ι → ℕ),
      (∀ i j, i ≠ j → Disjoint (e i) (e j)) ∧ ⋃ i, e i = univ ∧
      (∀ i, ∃ f : EuclideanSpace ℝ (Fin (dim i)) → K, ContinuousOn f (closedBall 0 1) ∧
        ∃ h : ball (0 : EuclideanSpace ℝ (Fin (dim i))) 1 ≃ₜ e i, ∀ x, (h x : K) = f x) ∧
      (∀ i, closure (e i) \ e i ⊆ ⋃ (j) (_ : dim j < dim i), e j) ∧
      (∀ x, ∃ s : Set ι, s.Finite ∧ IsClosed (⋃ i ∈ s, e i) ∧ x ∈ ⋃ i ∈ s, e i) ∧
      ∀ A : Set K, IsClosed A ↔
        ∀ s : Set ι, s.Finite → IsClosed (⋃ i ∈ s, e i) → IsClosed (A ∩ ⋃ i ∈ s, e i) := by
  rw [nonempty_cwSpace_iff_exists_isCWDecomposition]
  constructor
  · rintro ⟨_, ι, e, dim, h⟩
    exact ⟨ι, e, dim, h.disjoint, eq_univ_of_forall fun x => mem_iUnion.2 (h.exists_mem x),
      h.exists_characteristicMap, fun i x hx => by simpa using h.exists_dim_lt i x hx.1 hx.2,
      h.exists_finite_subcomplex, fun A => ⟨fun hA s _ hs => hA.inter hs,
        h.isClosed_of_forall_inter A⟩⟩
  · rintro ⟨ι, e, dim, h1, h2, h3, h4, h5, h6⟩
    exact ⟨‹_›, ι, e, dim, h1, fun x => mem_iUnion.1 (h2 ▸ mem_univ x), h3,
      fun i x hx hx' => by simpa using h4 i ⟨hx, hx'⟩, h5, fun A => (h6 A).2⟩

end Topology
