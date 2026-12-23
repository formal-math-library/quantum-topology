/-
A model of a piece of space as a list of tetrahedra.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.TetrahedronList
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Models of pieces as lists of tetrahedra

A union of hulls of at most four points that is homeomorphic to a set of space which is the closure
of its interior is, by invariance of domain, the union of the four-point simplices of its
triangulation.  So it is the linear image of the space of a list of tetrahedra, each of whose faces
is cut out by boundedly many functions.

## Main results

* `LowDimensionalTopology.Tower.not_mapsTo_low_simplices`: no open set of space lies in triangles.
* `LowDimensionalTopology.Tower.exists_model_list`: the list.
-/

open Set Function NormalSurfaces NormalSurfaces.Conjugacy Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **No open set of space lies in triangles.**  A continuous map one to one on a non-empty open
set of space does not take it into finitely many hulls of at most three points. -/
theorem not_mapsTo_low_simplices [FiniteDimensional ℝ W] {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : IsOpen O) (hne : O.Nonempty) {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : ContinuousOn φ O)
    (hinj : InjOn φ O) (T : Finset (Finset W)) (hT : ∀ s ∈ T, s.card ≤ 3) :
    ¬ MapsTo φ O (⋃ s ∈ T, convexHull ℝ (s : Set W)) := by
  classical
  intro hmaps
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO x hx
  set K := Metric.closedBall x (r / 2)
  have hKO : K ⊆ O := (Metric.closedBall_subset_ball (by linarith)).trans hball
  -- each triangle meets the open set in a set without interior
  have hcl : ∀ s ∈ T, IsClosed (K ∩ φ ⁻¹' convexHull ℝ (s : Set W)) ∧
      interior (K ∩ φ ⁻¹' convexHull ℝ (s : Set W)) = ∅ := by
    intro s hs
    refine ⟨(hφ.mono hKO).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (s.finite_toSet.isCompact_convexHull ℝ).isClosed, not_nonempty_iff_eq_empty.1 fun hint => ?_⟩
    obtain ⟨U, hUdef⟩ : ∃ U, U = interior (K ∩ φ ⁻¹' convexHull ℝ (s : Set W)) := ⟨_, rfl⟩
    rw [← hUdef] at hint
    have hU : U ⊆ K ∩ φ ⁻¹' convexHull ℝ (s : Set W) := hUdef ▸ interior_subset
    obtain ⟨c, hc⟩ : s.Nonempty := by
      by_contra hne
      obtain ⟨z, hz⟩ := hint
      have := (hU hz).2
      simp [Finset.not_nonempty_iff_eq_empty.1 hne] at this
    -- the triangle goes one to one into a plane of space
    set D := vectorSpan ℝ (s : Set W)
    have hdim : Module.finrank ℝ D ≤ 2 := by
      have := finrank_vectorSpan_image_finset_le (k := ℝ) (p := id) s (n := s.card - 1)
        (Nat.sub_add_cancel (Finset.card_pos.2 ⟨c, hc⟩)).symm
      rw [Finset.coe_image, image_id] at this
      exact this.trans (by have := hT s hs; omega)
    obtain ⟨L, hL⟩ := (finrank_le_iff_exists_linearMap
      (R := ℝ) (M := D) (M' := EuclideanSpace ℝ (Fin 3))).1
      (hdim.trans (by rw [finrank_euclideanSpace_fin]; norm_num))
    obtain ⟨L', hL'⟩ := LinearMap.exists_extend L
    have hmem : ∀ w ∈ convexHull ℝ (s : Set W), w - c ∈ D := fun w hw => by
      have := AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan (s : Set W) hw)
        (convexHull_subset_affineSpan (s : Set W) (subset_convexHull ℝ _ hc))
      rwa [direction_affineSpan] at this
    have hLD : ∀ v (hv : v ∈ D), L' v = L ⟨v, hv⟩ := fun v hv => DFunLike.congr_fun hL' ⟨v, hv⟩
    have hopen : IsOpen ((fun z => L' (φ z - c)) '' U) := by
      refine Brouwer.isOpen_image_of_injOn (hUdef ▸ isOpen_interior)
        (L'.continuous_of_finiteDimensional.comp_continuousOn
          (((hφ.mono hKO).mono fun z hz => (hU hz).1).sub continuousOn_const))
        fun a ha b hb he => ?_
      have ha' := hmem _ (hU ha).2
      have hb' := hmem _ (hU hb).2
      simp only [hLD _ ha', hLD _ hb'] at he
      exact hinj (hKO (hU ha).1) (hKO (hU hb).1) (sub_left_inj.1 (congrArg Subtype.val (hL he)))
    refine ((LinearMap.range L).eq_top_of_nonempty_interior' ?_ ▸ ?_ : Module.finrank ℝ
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤ 2).not_gt ?_
    · refine ⟨_, interior_maximal ?_ hopen (mem_image_of_mem _ hint.some_mem)⟩
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨_, hmem _ (hU hz).2⟩, (hLD _ _).symm⟩
    · exact (LinearMap.finrank_range_le L).trans hdim
    · rw [finrank_top, finrank_euclideanSpace_fin]
      norm_num
  have hcov : K ⊆ ⋃ s ∈ T, K ∩ φ ⁻¹' convexHull ℝ (s : Set W) := fun z hz => by
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hmaps (hKO hz))
    exact mem_iUnion₂.2 ⟨s, hs, hz, hzs⟩
  have hempty : interior (⋃ s ∈ T, K ∩ φ ⁻¹' convexHull ℝ (s : Set W)) = ∅ := by
    clear hcov hmaps hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T _ ih =>
      rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty
        (hcl a (Finset.mem_insert_self _ _)).1 (ih fun s hs => hcl s (Finset.mem_insert_of_mem hs))]
      exact (hcl a (Finset.mem_insert_self _ _)).2
  have hxK : x ∈ interior K := interior_mono Metric.ball_subset_closedBall
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (by linarith))
  exact notMem_empty x (hempty ▸ interior_mono hcov hxK)

open scoped Classical in
/-- **A model as a list of tetrahedra.**  A union of at most `t` hulls of at most four points of a
space of dimension at most `t` that is homeomorphic to the closure of an open set of space is the
image of the space of a list under a linear map, one to one there, and the faces of the tetrahedra
are cut out by `(list length) * (t + 1)` functions. -/
theorem exists_model_list [FiniteDimensional ℝ W] {t : ℕ} {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hreg : A ⊆ closure (interior A)) {Y : Set W} {S : Finset (Finset W)}
    (hn : Module.finrank ℝ W ≤ t) (hS : S.card ≤ t) (hS4 : ∀ s ∈ S, s.card ≤ 4)
    (hY : Y = ⋃ s ∈ S, convexHull ℝ (s : Set W)) (Ψ : A ≃ₜ Y) :
    ∃ (dY : ℕ × List (List ℕ)) (R : (Fin (dY.1 + 1) → ℝ) →ₗ[ℝ] W) (N : ℕ)
      (ψ : Fin N → W →ᵃ[ℝ] ℝ),
      IsTetrahedronList dY ∧
      dY.2.length ≤ ((2 * (t * (2 ^ 4 * (t + 1))) + 1) ^ t + 1) ^ (t + 1) ∧
      dY.1 ≤ 4 * ((2 * (t * (2 ^ 4 * (t + 1))) + 1) ^ t + 1) ^ (t + 1) ∧
      InjOn R (tetrahedraSpace dY) ∧ R '' tetrahedraSpace dY = Y ∧
      N ≤ ((2 * (t * (2 ^ 4 * (t + 1))) + 1) ^ t + 1) ^ (t + 1) * (t + 1) ∧
      ∀ m ∈ dY.2, IsSignClosed ψ (R '' faceSet dY.1 m) := by
  obtain ⟨T, hcard, hT, hglue, hun, hsub, -⟩ :=
    exists_complex_of_hulls (d := 4) (fun j : S => (j : Finset W)) (fun j => hS4 _ j.2)
      (fun q : Fin 0 => q.elim0)
  have hun' : Y = ⋃ s ∈ T, convexHull ℝ (s : Set W) := by
    rw [hY, ← hun]
    simp [iUnion_subtype]
  set G := T.filter fun s : Finset W =>
    s.card = 4 ∧ ∃ j : S, convexHull ℝ (s : Set W) ⊆ convexHull ℝ ((j : Finset W) : Set W)
  set T' := T.filter fun s => s.card ≤ 3
  have hcl : ∀ s : Finset W, IsClosed (convexHull ℝ (s : Set W)) := fun s =>
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hsmall : ∀ y ∈ Y, y ∈ (⋃ s ∈ G, convexHull ℝ (s : Set W)) ∨
      y ∈ ⋃ s ∈ T', convexHull ℝ (s : Set W) := by
    intro y hy
    rw [hY] at hy
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
    obtain ⟨s, hs, hsj, hys⟩ := hsub ⟨j, hj⟩ y hyj
    have h4 : s.card ≤ 4 := by
      have h1 : (s : Set W) ⊆ affineSpan ℝ (j : Set W) :=
        (subset_convexHull ℝ _).trans (hsj.trans (convexHull_subset_affineSpan _))
      have h2 : s.card ≤ Module.finrank ℝ (vectorSpan ℝ (s : Set W)) + 1 := by
        have h := (hT s hs).2.2.1.card_le_finrank_succ
        have hr : range (Subtype.val : {x // x ∈ s} → W) = (s : Set W) := Subtype.range_coe
        rw [Fintype.card_coe] at h
        exact hr ▸ h
      have h3 : vectorSpan ℝ (s : Set W) ≤ vectorSpan ℝ (j : Set W) := by
        rw [← direction_affineSpan, ← direction_affineSpan]
        exact AffineSubspace.direction_le (affineSpan_le.2 h1)
      have h5 := Submodule.finrank_mono (t := vectorSpan ℝ (j : Set W)) h3
      obtain ⟨c, hc⟩ : (j : Set W).Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty.1 hne, convexHull_empty] at hyj
        exact hyj
      have h6 := finrank_vectorSpan_image_finset_le (k := ℝ) (p := id) j (n := j.card - 1)
        (Nat.sub_add_cancel (Finset.card_pos.2 ⟨c, hc⟩)).symm
      rw [Finset.coe_image, image_id] at h6
      have := hS4 j hj
      omega
    by_cases hs4 : s.card = 4
    · exact .inl (mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, hs4, ⟨j, hj⟩, hsj⟩, hys⟩)
    · exact .inr (mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, by omega⟩, hys⟩)
  -- the triangles add nothing
  have hG : Y = ⋃ s ∈ G, convexHull ℝ (s : Set W) := by
    refine subset_antisymm (fun y hy => by_contra fun hyG => ?_) (iUnion₂_subset fun s hs =>
      hun'.symm ▸ subset_iUnion₂_of_subset s (Finset.mem_filter.1 hs).1 subset_rfl)
    have hGcl : IsClosed (⋃ s ∈ G, convexHull ℝ (s : Set W)) :=
      G.finite_toSet.isClosed_biUnion fun s _ => hcl s
    let φ : EuclideanSpace ℝ (Fin 3) → W := fun x => if h : x ∈ A then (Ψ ⟨x, h⟩ : W) else 0
    have hφ : ContinuousOn φ A := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert continuous_subtype_val.comp Ψ.continuous using 1
      funext x
      simp [φ, Set.domRestrict, x.2]
    obtain ⟨U, hU, hUA⟩ := (continuousOn_iff'.1 hφ) _ hGcl.isOpen_compl
    have hxU : (Ψ.symm ⟨y, hy⟩ : EuclideanSpace ℝ (Fin 3)) ∈ U := by
      refine (hUA.subset ⟨?_, (Ψ.symm ⟨y, hy⟩).2⟩).1
      simpa [φ] using hyG
    obtain ⟨z, hzU, hzA⟩ := mem_closure_iff.1 (hreg (Ψ.symm ⟨y, hy⟩).2) U hU hxU
    refine not_mapsTo_low_simplices (O := U ∩ interior A) (hU.inter isOpen_interior)
      ⟨z, hzU, hzA⟩ (hφ.mono fun w hw => interior_subset hw.2) (fun a ha b hb he => ?_) T'
      (fun s hs => (Finset.mem_filter.1 hs).2) fun w hw => ?_
    · simp only [φ, dif_pos (interior_subset ha.2), dif_pos (interior_subset hb.2)] at he
      exact congrArg Subtype.val (Ψ.injective (Subtype.ext he))
    · have hwA := interior_subset hw.2
      refine (hsmall (φ w) ?_).resolve_left (hUA.symm.subset ⟨hw.1, hwA⟩).1
      simp only [φ, dif_pos hwA]
      exact (Ψ ⟨w, hwA⟩).2
  obtain ⟨dY, R, hlist, hd1, hd2, hinj, himg, hface, -⟩ := exists_tetrahedronList G
    (fun s hs => (Finset.mem_filter.1 hs).2.1) (fun s hs => (hT s (Finset.mem_filter.1 hs).1).2.2.1)
    fun s hs u hu => hglue s (Finset.mem_filter.1 hs).1 u (Finset.mem_filter.1 hu).1
  choose ψ hψ using fun s : G => exists_coords (hT s.1 (Finset.mem_filter.1 s.2).1).2.2.1
  have hB : G.card ≤ ((2 * (t * (2 ^ 4 * (t + 1))) + 1) ^ t + 1) ^ (t + 1) := by
    refine ((Finset.card_filter_le _ _).trans hcard).trans ?_
    simp only [Fintype.card_coe, Fintype.card_fin, add_zero]
    refine (Nat.pow_le_pow_left (Nat.add_le_add_right ((Nat.pow_le_pow_left ?_ _).trans
      (Nat.pow_le_pow_right (by omega) hn)) 1) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    gcongr
  let e : G × Fin (Module.finrank ℝ W + 1) ≃ Fin (G.card * (Module.finrank ℝ W + 1)) :=
    (Fintype.equivFinOfCardEq (by simp))
  refine ⟨dY, R, _, fun q => ψ (e.symm q).1 (e.symm q).2, hlist, hd2.le.trans hB,
    hd1.trans (Nat.mul_le_mul_left 4 hB), hinj, himg.trans hG.symm,
    Nat.mul_le_mul hB (by omega), fun m hm => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := hface m hm
  rw [show R '' faceSet dY.1 m = convexHull ℝ (s : Set W) from
    subset_antisymm (image_subset_iff.2 h1) h2]
  refine IsSignClosed.of_comp (e := fun i => e (⟨s, hs⟩, i)) ?_
  convert hψ ⟨s, hs⟩ using 1
  funext i
  simp

end LowDimensionalTopology.Tower
