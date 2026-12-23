import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.TrivialMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CirclesPushedOff

/-!
# Discs in the region of the basepoint

Let the surface of a diagram have one basepoint.  A diffeomorphism isotopic to the identity off the
basepoint carries a point near it to the centre of a disc, and then stretches a small disc about the
centre.  So finitely many families of circles are pushed off the disc, and the disc falls into the
region of the basepoint.

## Main results

* `RefinedNotions.exists_motion_stretch`: a closed set is pushed off a disc whose centre it misses.
* `RefinedNotions.exists_motion_closedDisc`: circles are pushed off a disc that falls into the region
  of the basepoint.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions

variable {E : PointedDiagram}

/-- **A closed set is pushed off a closed disc** whose centre it misses, with the centre at rest. -/
theorem exists_motion_stretch (L : NeckPlace E) {C : Set E.Surface} (hC : IsClosed C)
    (h : L.coord.point 0 ∉ C) :
    ∃ X : SurfaceMotion E, X.IsTrivial ∧ X.map (L.coord.point 0) = L.coord.point 0 ∧
      ∀ x ∈ C, X.map x ∉ L.closedDisc := by
  have := E.isOfType.compactSpace
  set e := L.coord.coord 0
  set p := L.coord.point 0
  have hp : p ∈ e.source := L.coord.point_mem 0
  have hp0 : e p = 0 := L.coord.coord_point 0
  obtain ⟨φ, r, hadd, hφ, hφid, -, hφs, hφe, -⟩ :=
    exists_stretchFlow L.coord L.target (a := 5 / 2) (b := 3) (by norm_num) (by norm_num)
      (by norm_num)
  have hφ0 : ∀ x, φ 0 x = x := fun x => (φ 0).injective
    ((hadd 0 0 x).symm.trans (congrArg (φ · x) (add_zero 0)))
  -- a disc about the centre off the set
  obtain ⟨ε, hε, hεC⟩ : ∃ ε > 0, ∀ y ∈ C, y ∈ e.source → ε ≤ ‖e y‖ := by
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 ((e.continuousAt_symm
      (hp0 ▸ e.map_source hp)).eventually (hC.isOpen_compl.mem_nhds (show e.symm 0 ∈ Cᶜ by
        rwa [← hp0, e.left_inv hp])))
    exact ⟨ε, hε, fun y hy hye => not_lt.1 fun hlt => h1 (by simpa using hlt)
      (by rwa [e.left_inv hye])⟩
  set t := |Real.log (ε / 3)|
  have ht : 3 * Real.exp (-t) ≤ ε := by
    have : Real.exp (-t) ≤ ε / 3 := (Real.exp_le_exp.2 (neg_abs_le _)).trans_eq
      (Real.exp_log (by positivity))
    linarith
  obtain ⟨X, hX, hX'⟩ := exists_motion (E := E) (K := univ) (Φ := fun s => φ (-(s * t)))
    ⟨hφ.comp (((by fun_prop : ContDiff ℝ ∞ fun s : ℝ => -(s * t)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd), fun x => by rw [zero_mul, neg_zero, hφ0],
      fun _ _ h => (h (mem_univ _)).elim,
      fun s x hx => hφid _ x (.inl fun h => disjoint_left.1 L.disjoint h (.inr hx))⟩
  have hX1 : X.map = φ (-t) := by rw [hX, one_mul]
  refine ⟨X, hX', ?_, fun x hx hxL => ?_⟩
  · rw [hX1]
    exact e.injOn (hφs _ p hp).1 hp (by rw [(hφs _ p hp).2, hp0, mul_zero])
  · obtain ⟨v, hv, hvx⟩ := hxL
    rw [hX1] at hvx
    have hvt : v ∈ e.target := L.target ▸ closedBall_subset_ball (by norm_num) hv
    have hs : φ (-t) x ∈ e.source := hvx ▸ e.map_target hvt
    have hn : ‖e (φ (-t) x)‖ ≤ 2 := by
      rw [← hvx, e.right_inv hvt]
      exact mem_closedBall_zero_iff.1 hv
    have hx' : φ t (φ (-t) x) = x := by rw [← hadd, add_neg_cancel, hφ0]
    have h3 := hεC x hx (hx' ▸ (hφs t _ hs).1)
    rw [← hx', hφe t (abs_nonneg _) _ hs (by linarith), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at h3
    nlinarith [Real.exp_pos (-t)]

/-- **Circles are pushed off a closed disc that falls into the region of the basepoint.** -/
theorem exists_motion_closedDisc (hk : E.k = 1) (L : NeckPlace E) {n : ℕ}
    {a : Fin n → CircleFamily E} (h : ∀ i, IsDiagramFamily E (a i)) :
    ∃ X : SurfaceMotion E, X.IsTrivial ∧ (∀ i j t, X.family (a i) j t ∉ L.closedDisc) ∧
      ∀ m, E.w m ∈ connectedComponentIn (⋃ i, Manifold3.circleSet (X.family (a i)))ᶜ
        (L.coord.point 0) := by
  have := E.isOfType.compactSpace
  have := E.isOfType.connectedSpace
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  let m : Fin E.k := ⟨0, hk ▸ one_pos⟩
  have hm : ∀ k, k = m := fun k => Fin.ext (by omega)
  set C := ⋃ i, Manifold3.circleSet (a i)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((h i).isSmoothEmbedding k).isEmbedding.continuous).isClosed
  have hwC : E.w m ∈ Cᶜ := fun hm => (h _).w_notMem m (mem_iUnion.1 hm).choose_spec
  -- a point near the basepoint goes to the centre
  have := INV.neBot_punctured' (E.w m)
  obtain ⟨q, hqm, hqC⟩ := ((eventually_mem_nhdsWithin (a := E.w m) (s := {E.w m}ᶜ)).and
    (nhdsWithin_le_nhds (hC.isOpen_compl.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hwC)))).exists
  have hpre : IsPreconnected ({E.w m}ᶜ : Set E.Surface) := by
    have := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) isOpen_univ
      isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
        (finite_singleton (E.w m))
    rwa [← compl_eq_univ_sdiff] at this
  obtain ⟨ψ, hψ, hoff, hψq⟩ := Lasagna.exists_isFixingIsotopy_apply_eq' (I := 𝓘(ℝ, ℂ))
    isOpen_compl_singleton hpre (fun _ _ => BoundarylessManifold.isInteriorPoint) hqm
    (show L.coord.point 0 ∈ ({E.w m}ᶜ : Set E.Surface) from fun hp =>
      disjoint_left.1 L.disjoint (L.coord.point_mem 0) (.inr ⟨m, (mem_singleton_iff.1 hp).symm⟩))
  obtain ⟨Y, hY, hY'⟩ := exists_motion (E := E) (K := univ) (Φ := ψ) ⟨hψ.contMDiff, hψ.apply_zero,
    fun _ _ h => (h (mem_univ _)).elim, fun t x ⟨k, hx⟩ => hoff t x fun h => h (hm k ▸ hx.symm)⟩
  -- a disc about the centre is stretched
  obtain ⟨Z, hZ, hZp, hZC⟩ := exists_motion_stretch L (C := Y.map '' C)
    (Y.map.toHomeomorph.isClosedMap C hC) fun ⟨x, hx, hxp⟩ => connectedComponentIn_subset _ _ hqC
      (Y.map.injective (hxp.trans (hY ▸ hψq.symm)) ▸ hx)
  have hmem : ∀ i j t, a i j t ∈ C := fun i j t => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, t, rfl⟩⟩
  refine ⟨Y.trans Z, hY'.trans hZ, fun i j t => hZC _ (mem_image_of_mem _ (hmem i j t)),
    fun m' => ?_⟩
  obtain rfl := hm m'
  have hp : (Y.trans Z).map q = L.coord.point 0 := (congrArg Z.map (hY ▸ hψq)).trans hZp
  refine (isPreconnected_connectedComponentIn.image _
    (Y.trans Z).map.continuous.continuousOn).subset_connectedComponentIn
      (hp ▸ mem_image_of_mem _ hqC) ?_ ⟨E.w m, mem_connectedComponentIn hwC,
        congrFun (Y.trans Z).comp_w m⟩
  rintro _ ⟨x, hx, rfl⟩ h
  obtain ⟨i, h⟩ := mem_iUnion.1 h
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
  exact connectedComponentIn_subset _ _ hx ((Y.trans Z).map.injective ht ▸ hmem i j t)

end RefinedNotions
