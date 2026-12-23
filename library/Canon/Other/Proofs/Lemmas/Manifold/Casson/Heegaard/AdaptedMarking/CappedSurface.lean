import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CollarComplementGroup
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.Cap
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Puncture
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerPieces

/-!
# The capped outside is a closed surface

Beyond the outer torus of a punctured torus in a closed connected oriented surface, with the
point at infinity added, lies a closed connected orientable surface. Its Euler characteristic is
that of the surface less that of the torus off a disc, plus one.

## Main results

* `Canon.CassonHeegaard.isOrientableManifold_capped`
* `Canon.CassonHeegaard.exists_hasEulerChar_capped`
-/

noncomputable section

open Set Function Metric Topology Filter OnePoint

namespace Canon.CassonHeegaard

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] {e : Circle × Circle → S}
  (he : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => e z)

include he

/-- The capped outside is Hausdorff. -/
theorem t2Space_capped : T2Space (OnePoint ↥(beyond e)) := by
  have := (isOpen_beyond he).locallyCompactSpace
  infer_instance

omit [T2Space S] [CompactSpace S] in
/-- Something is beyond. -/
theorem nonempty_beyond : Nonempty ↥(beyond e) :=
  ⟨⟨_, ring_mem_beyond he (w := ((19 / 16 : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num)⟩⟩

omit [CompactSpace S] in
/-- The outside, read in the surface. -/
theorem exists_beyondPartial : ∃ Φ : OpenPartialHomeomorph (OnePoint ↥(beyond e)) S,
    Φ.source = range ((↑) : ↥(beyond e) → OnePoint ↥(beyond e)) ∧
    ∀ x : ↥(beyond e), Φ x = x := by
  have := nonempty_beyond he
  refine ⟨(isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ↥(beyond e) → OnePoint _)).symm.trans
    ((isOpen_beyond he).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val), ?_,
    fun x => ?_⟩
  · simp
  · exact congrArg Subtype.val
      (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ isOpenEmbedding_coe (x := x))

/-- Every point of the capped outside is interior. -/
theorem manifoldInterior_capped (hint : manifoldInterior 2 S = univ) :
    manifoldInterior 2 (OnePoint ↥(beyond e)) = univ := by
  obtain ⟨Φ, hΦ, -⟩ := exists_beyondPartial he
  refine eq_univ_of_forall fun y => ?_
  induction y using OnePoint.rec with
  | infty =>
    exact ⟨((isOpenEmbedding_capMap he).toOpenPartialHomeomorph (capMap e)).symm.trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      ⟨by simpa using ⟨0, capMap_zero⟩, trivial⟩⟩
  | coe x =>
    exact (OpenPartialHomeomorph.mem_manifoldInterior_iff Φ (hΦ ▸ mem_range_self x)).2
      (hint ▸ mem_univ _)

/-- The capped outside is a closed manifold. -/
theorem isClosedTopologicalManifold_capped (hint : manifoldInterior 2 S = univ) :
    IsClosedTopologicalManifold 2 (OnePoint ↥(beyond e)) := by
  have := t2Space_capped he
  have hi := manifoldInterior_capped he hint
  choose c hc using fun x => (hi.symm ▸ mem_univ x : x ∈ manifoldInterior 2 _)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (OnePoint ↥(beyond e)) :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun x => mem_range_self x }
  exact ⟨inferInstance, this,
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _, hi⟩

/-- The capped outside of a torus in an orientable surface is orientable. -/
theorem isOrientableManifold_capped (hS : IsOrientableManifold 2 S)
    (hint : manifoldInterior 2 S = univ) :
    IsOrientableManifold 2 (OnePoint ↥(beyond e)) := by
  have hM := isClosedTopologicalManifold_capped he hint
  have := hM.t2Space
  have := hM.secondCountable
  obtain ⟨Φ, hΦ, hΦv⟩ := exists_beyondPartial he
  obtain ⟨-, 𝒜, hcov, h𝒜⟩ := hS
  refine isOrientableManifold_of_puncture one_lt_two
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM.interior_eq_univ)
    (hM.interior_eq_univ.symm ▸ mem_univ ∞) ((Φ.trans ·) '' 𝒜) (fun x _ hx => ?_) ?_ ?_
  · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
    obtain ⟨c, hc, hxc⟩ := hcov (x : S) (hint ▸ mem_univ _)
    exact ⟨_, mem_image_of_mem _ hc, (hΦ.symm ▸ mem_range_self x : (x : OnePoint _) ∈ Φ.source),
      show Φ x ∈ c.source by rwa [hΦv]⟩
  · rintro _ ⟨c, -, rfl⟩ hc
    have hc' : ∞ ∈ Φ.source := hc.1
    rw [hΦ] at hc'
    exact infty_notMem_range_coe hc'
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ x ⟨hx, hx'⟩
    refine HasLocalClass.congr (h𝒜 c hc c' hc' (Φ x) ⟨hx.2, hx'.2⟩) ?_
    filter_upwards [(c.symm.continuousAt (c.map_source hx.2)).preimage_mem_nhds
      (Φ.open_target.mem_nhds (by rw [c.left_inv hx.2]; exact Φ.map_source hx.1))] with z hz
    simp [Φ.right_inv hz]

omit [CompactSpace S] in
/-- The capped outside of a torus in a connected surface is connected. -/
theorem connectedSpace_capped [ConnectedSpace S] : ConnectedSpace (OnePoint ↥(beyond e)) := by
  have : PreconnectedSpace (OnePoint ↥(beyond e)) := by
    refine preconnectedSpace_iff_clopen.2 fun C hC => ?_
    wlog h : ∞ ∈ C generalizing C
    · exact (this Cᶜ hC.compl h).symm.imp compl_univ_iff.1 compl_empty_iff.1
    refine Or.inr (eq_univ_of_forall fun y => ?_)
    by_contra hy
    induction y using OnePoint.rec with
    | infty => exact hy h
    | coe x =>
      -- what is left out is a compact open part of the surface
      set D : Set S := Subtype.val '' (((↑) : ↥(beyond e) → OnePoint ↥(beyond e)) ⁻¹' C)ᶜ
      have hDc : IsCompact D :=
        (((OnePoint.isOpen_iff_of_mem h).1 hC.isOpen).2).image continuous_subtype_val
      have hDo : IsOpen D := (isOpen_beyond he).isOpenMap_subtype_val _
        (hC.isClosed.preimage OnePoint.continuous_coe).isOpen_compl
      have hD : D = univ :=
        IsClopen.eq_univ ⟨hDc.isClosed, hDo⟩ ⟨x, mem_image_of_mem _ hy⟩
      obtain ⟨v, -, hv⟩ := hD.ge (mem_univ (e torusBase))
      exact v.2 ⟨torusBase, (circle_mem_outerTorus _).1, hv.symm⟩
  exact ⟨⟨∞⟩⟩

omit [CompactSpace S] [T2Space S] in
/-- The torus off a disc of radius `9 / 8` embeds. -/
theorem isEmbedding_outside : IsEmbedding fun p : ((torusAngle '' closedBall 0 (9 / 8))ᶜ :
    Set (Circle × Circle)) => e p :=
  he.isEmbedding.comp (IsEmbedding.inclusion (compl_subset_compl.2 (puncture_eq ▸
    image_mono (closedBall_subset_closedBall (by norm_num)))))

/-- The Euler characteristic of the capped outside. -/
theorem exists_hasEulerChar_capped {χ : ℤ} (hχ : HasEulerChar S χ) :
    ∃ w, HasEulerChar ↥((torusAngle '' closedBall 0 (9 / 8))ᶜ : Set (Circle × Circle)) w ∧
      HasEulerChar (OnePoint ↥(beyond e)) (χ - w + 1) := by
  set W := e '' (torusAngle '' closedBall 0 (9 / 8))ᶜ with hWdef
  have hR := isOpen_beyond he
  have hW : IsOpen W := isOpen_image_compl he (by norm_num)
  have hcap := isOpenEmbedding_capMap he
  let polar : Circle × ℝ → ℂ := Subtype.val ∘ circleProdRealHomeomorph
  have hpol : IsOpenEmbedding polar :=
    (isOpen_compl_singleton (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.comp
      circleProdRealHomeomorph.isOpenEmbedding
  let a (z : Circle × ℝ) : ↥(beyond e) := ⟨e (torusAngle (ringChart (polar z))),
    ring_mem_beyond he (ringChart.map_source (circleProdRealHomeomorph z).2)⟩
  have hca : ((↑) : ↥(beyond e) → OnePoint ↥(beyond e)) ∘ a = capMap e ∘ polar :=
    funext fun z => ((capMap_of_ne he (circleProdRealHomeomorph z).2).2).symm
  have ha : IsOpenEmbedding a := (isOpenEmbedding_coe.of_comp_iff _).1 (hca ▸ hcap.comp hpol)
  have hI : beyond e ∩ W = range (Subtype.val ∘ a) := by
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      have hpo : p ∉ outerTorus := fun h => hx (mem_image_of_mem e h)
      rw [outerTorus_eq, notMem_compl_iff] at hpo
      obtain ⟨w, hw, rfl⟩ := hpo
      have hwt : ‖w‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4) :=
        ⟨not_le.1 fun h => hp ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩, mem_ball_zero_iff.1 hw⟩
      refine ⟨circleProdRealHomeomorph.symm ⟨_, ringChart.map_target hwt⟩, ?_⟩
      show e (torusAngle (ringChart (polar _))) = _
      rw [show polar (circleProdRealHomeomorph.symm ⟨_, ringChart.map_target hwt⟩) =
        ringChart.symm w from congrArg Subtype.val (Homeomorph.apply_symm_apply _ _),
        ringChart.right_inv hwt]
    · rintro ⟨z, rfl⟩
      have hw : ‖ringChart (polar z)‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4) :=
        ringChart.map_source (circleProdRealHomeomorph z).2
      refine ⟨(a z).2, torusAngle (ringChart (polar z)), ?_, rfl⟩
      rw [mem_compl_iff, torusAngle_mem_image_iff (by linarith [hw.2])
        (closedBall_subset_closedBall (by norm_num)), mem_closedBall_zero_iff]
      linarith [hw.1]
  have hIχ : HasEulerChar ↥(beyond e ∩ W) 0 :=
    hI ▸ hasEulerChar_range_annulus (IsEmbedding.subtypeVal.comp ha.isEmbedding)
  have hcov : beyond e ∪ W = univ := eq_univ_of_forall fun x => by
    refine or_iff_not_imp_left.2 fun hx => ?_
    obtain ⟨p, hp, rfl⟩ := not_not.1 hx
    exact mem_image_of_mem e ((outerTorus_eq.le.trans
      (compl_subset_compl.2 (image_mono (closedBall_subset_ball (by norm_num))))) hp)
  obtain ⟨r, hr⟩ := HasEulerChar.exists_of_cover hR hW hcov hχ hIχ
  obtain ⟨w, hw⟩ := HasEulerChar.exists_of_cover hW hR (union_comm _ _ ▸ hcov) hχ
    (inter_comm (beyond e) W ▸ hIχ)
  have hsum := hχ.unique (hr.of_cover hR hW hcov hw hIχ)
  have hrange : range (fun p : ((torusAngle '' closedBall 0 (9 / 8))ᶜ :
      Set (Circle × Circle)) => e p) = W := (image_eq_range _ _).symm
  refine ⟨w, hw.of_homeomorph
    ((isEmbedding_outside he).toHomeomorph.trans (Homeomorph.setCongr hrange)).symm, ?_⟩
  -- the outside, the plane at infinity and their common ring
  have hJ : range ((↑) : ↥(beyond e) → OnePoint ↥(beyond e)) ∩ range (capMap e) =
      range (capMap e ∘ polar) := by
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, z, hz⟩
      have hz0 : z ≠ 0 := fun e0 => infty_ne_coe x (by rw [← hz, e0, capMap_zero])
      exact ⟨circleProdRealHomeomorph.symm ⟨z, hz0⟩, by simp [polar, hz]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨a z, congrFun hca z⟩, _, rfl⟩
  have := (hr.of_homeomorph isOpenEmbedding_coe.isEmbedding.toHomeomorph).of_cover
    isOpen_range_coe hcap.isOpen_range (eq_univ_of_forall fun y => by
      induction y using OnePoint.rec with
      | infty => exact Or.inr ⟨0, capMap_zero⟩
      | coe x => exact Or.inl ⟨x, rfl⟩)
    (hasEulerChar_range_of_contractible hcap.isEmbedding)
    (hJ ▸ hasEulerChar_range_annulus (hcap.comp hpol).isEmbedding)
  convert this using 1
  omega

end Canon.CassonHeegaard

end
