import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarSeparation
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanAnnulus
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The open disc and the open annulus cut off by simple closed curves

A curve bounding a disc, and two curves cobounding an annulus, are the edge of an embedded open
disc or annulus. It is a component of the complement of the curves, it lies on one side of each
of them, and a simple closed curve inside it bounds a disc or cobounds an annulus with the edge.

## Main definitions

* `Canon.IsEmbeddedDomain f U`: `f` embeds the closure of a plane domain which is locally
  connected at its frontier.

## Main results

* `Canon.IsEmbeddedDomain.image_eq_connectedComponentIn`: the image is a component of the
  complement of its edge;
* `Canon.IsEmbeddedDomain.not_both_sides`: it lies on one side of a band about its edge;
* `Canon.SimpleClosedCurve.BoundsDisc.exists_domain`,
  `Canon.SimpleClosedCurve.CoboundAnnulus.exists_domain`: the open disc and the open annulus,
  with the curves inside them.
-/

noncomputable section

open Set Function Filter Topology Metric Bornology
open scoped Manifold ContDiff

namespace Canon

/-- A map embeds the closure of a bounded plane domain, and near each frontier point the domain
has arbitrarily small connected parts. -/
structure IsEmbeddedDomain {M : Type*} [TopologicalSpace M] (f : ℂ → M) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  isPreconnected : IsPreconnected U
  isCompact_closure : IsCompact (closure U)
  continuousOn : ContinuousOn f (closure U)
  injOn : InjOn f (closure U)
  exists_nhds : ∀ z ∈ frontier U, ∀ O ∈ 𝓝 z, ∃ N ∈ 𝓝 z, N ⊆ O ∧ IsPreconnected (N ∩ U)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [T2Space M]

namespace IsEmbeddedDomain

variable {f : ℂ → M} {U : Set ℂ} (h : IsEmbeddedDomain f U)
include h

omit [T2Space M] in
lemma isOpen_image : IsOpen (f '' U) :=
  isOpen_image_of_planeCharts hasPlaneCharts_plane
    (hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace) h.isOpen
    (h.continuousOn.mono subset_closure) (h.injOn.mono subset_closure)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [T2Space M] in
lemma disjoint_edge : Disjoint (f '' U) (f '' frontier U) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  obtain rfl := h.injOn (frontier_subset_closure hw) (subset_closure hz) hwz
  exact (h.isOpen.frontier_eq ▸ hw).2 hz

/-- The image of the domain is a component of the complement of the image of its frontier. -/
theorem image_eq_connectedComponentIn {x : M} (hx : x ∈ f '' U) :
    f '' U = connectedComponentIn (f '' frontier U)ᶜ x := by
  refine Subset.antisymm ((h.isPreconnected.image f (h.continuousOn.mono subset_closure)
    ).subset_connectedComponentIn hx (disjoint_left.1 h.disjoint_edge)) ?_
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union h.isOpen_image
    (h.isCompact_closure.image_of_continuousOn h.continuousOn).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono subset_closure)) (fun y hy => ?_)
    ⟨x, mem_connectedComponentIn fun hx' => disjoint_left.1 h.disjoint_edge hx hx', hx⟩
  refine or_iff_not_imp_right.2 fun hy' => ?_
  obtain ⟨z, hz, rfl⟩ := not_not.1 hy'
  refine mem_image_of_mem f ?_
  by_contra hzU
  exact connectedComponentIn_subset _ _ hy ⟨z, h.isOpen.frontier_eq ▸ ⟨hz, hzU⟩, rfl⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [T2Space M] in
lemma subset_closure_image : f '' closure U ⊆ closure (f '' U) := h.continuousOn.image_closure

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- The edge is the frontier: the closure of the image adds only the edge. -/
lemma closure_image : closure (f '' U) ⊆ f '' U ∪ f '' frontier U := by
  refine (closure_minimal (image_mono subset_closure)
    (h.isCompact_closure.image_of_continuousOn h.continuousOn).isClosed).trans ?_
  rw [← image_union]
  refine image_mono fun z hz => ?_
  rw [h.isOpen.frontier_eq]
  exact (em (z ∈ U)).imp_right fun hzU => ⟨hz, hzU⟩

/-- A band whose core is in the edge has not both of its sides in the image of the domain. -/
theorem not_both_sides {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e)
    (hcore : e '' (univ ×ˢ {0}) ⊆ f '' frontier U) :
    ¬(e '' (univ ×ˢ Ioi 0) ⊆ f '' U ∧ e '' (univ ×ˢ Iio 0) ⊆ f '' U) := by
  rintro ⟨hp, hn⟩
  obtain ⟨z, hz, hz0⟩ := hcore ⟨(0, 0), ⟨trivial, rfl⟩, rfl⟩
  have hzc : z ∈ closure U := frontier_subset_closure hz
  have heo : IsOpen (range e) := he.isLocalDiffeomorph.isOpen_range
  have hO : {y | y ∈ closure U → f y ∈ range e} ∈ 𝓝 z :=
    eventually_nhdsWithin_iff.1
      ((h.continuousOn z hzc).eventually_mem (heo.mem_nhds (hz0 ▸ mem_range_self _)))
  obtain ⟨N, hN, hNO, hNU⟩ := h.exists_nhds z hz _ hO
  have hPo : ∀ S : Set ℝ, IsOpen S → IsOpen (e '' (univ ×ˢ S)) := fun S hS =>
    he.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod hS)
  have hPd : Disjoint (e '' (univ ×ˢ Ioi 0)) (e '' (univ ×ˢ Iio 0)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ hq'
    exact lt_asymm (show 0 < q.2 from hq) ((he.apply_mem_image_prod_iff).1 hq')
  have hsub : f '' (N ∩ U) ⊆ e '' (univ ×ˢ Ioi 0) ∪ e '' (univ ×ˢ Iio 0) := by
    rintro _ ⟨y, ⟨hyN, hyU⟩, rfl⟩
    obtain ⟨⟨t, s⟩, hq⟩ := hNO hyN (subset_closure hyU)
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact .inr ⟨(t, s), ⟨trivial, hs⟩, hq⟩
    · exact (disjoint_left.1 h.disjoint_edge ⟨y, hyU, hq.symm⟩
        (hcore ⟨(t, 0), ⟨trivial, rfl⟩, rfl⟩)).elim
    · exact .inl ⟨(t, s), ⟨trivial, hs⟩, hq⟩
  -- the points of either side near the core come from near the frontier point
  have key : ∀ {s : ℝ → ℝ}, Continuous s → s 0 = 0 →
      (∀ ε > 0, e (0, s ε) ∈ f '' U) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), e (0, s ε) ∈ f '' (N ∩ U) :=
    fun {s} hs hs0 hside => by
    have hinv := (continuousOn_invFunOn h.isCompact_closure h.continuousOn h.injOn)
      (f z) (mem_image_of_mem f hzc)
    have ht : Tendsto (fun ε => e (0, s ε)) (𝓝[>] (0 : ℝ)) (𝓝[f '' closure U] f z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε =>
        image_mono subset_closure (hside ε hε)⟩
      have := (he.contMDiff.continuous.comp ((continuous_const (y := (0 : ℝ))).prodMk hs)).tendsto
        (0 : ℝ)
      simp only [comp_apply, hs0, ← hz0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlim := hinv.tendsto.comp ht
    rw [h.injOn.leftInvOn_invFunOn hzc] at hlim
    filter_upwards [hlim.eventually hN, self_mem_nhdsWithin] with ε hεN hε
    obtain ⟨y, hy, hye⟩ := hside ε hε
    refine ⟨y, ⟨?_, hy⟩, hye⟩
    have hyN : invFunOn f (closure U) (e (0, s ε)) ∈ N := hεN
    rwa [← hye, h.injOn.leftInvOn_invFunOn (subset_closure hy)] at hyN
  obtain ⟨ε, hεp, hεn, hε⟩ : ∃ ε, e (0, id ε) ∈ f '' (N ∩ U) ∧ e (0, -ε) ∈ f '' (N ∩ U) ∧ 0 < ε :=
    ((key continuous_id rfl fun ε hε => hp ⟨(0, ε), ⟨trivial, hε⟩, rfl⟩).and
      ((key continuous_neg neg_zero fun ε hε => hn ⟨(0, -ε), ⟨trivial, neg_lt_zero.2 hε⟩, rfl⟩).and
        self_mem_nhdsWithin)).exists
  rcases (hNU.image f (h.continuousOn.mono (inter_subset_right.trans subset_closure))
    ).subset_or_subset (hPo _ isOpen_Ioi) (hPo _ isOpen_Iio) hPd hsub with hs | hs
  · exact lt_asymm hε (neg_pos.1 ((he.apply_mem_image_prod_iff).1 (hs hεn)))
  · exact lt_asymm hε ((he.apply_mem_image_prod_iff).1 (hs hεp))

end IsEmbeddedDomain

/-- A continuous injection of the closed disc onto whose edge a curve is mapped shows that the
curve bounds a disc. -/
theorem SimpleClosedCurve.boundsDisc_of_isDiscMap {γ : SimpleClosedCurve (𝓡 2) M} {F : ℂ → M}
    (hF : IsDiscMap F) (hγ : F '' sphere 0 1 = γ.range) : γ.BoundsDisc := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨fun z => F z, ((hF.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
    ).isClosedEmbedding fun a b h => Subtype.ext (hF.injOn a.2 b.2 h)).isEmbedding, ?_⟩
  rw [← hγ]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- A circle in the image of an embedded domain pulls back to a Jordan curve in the domain. -/
lemma IsEmbeddedDomain.exists_jordanCurve {f : ℂ → M} {U : Set ℂ} (h : IsEmbeddedDomain f U)
    {c : Circle → M} (hc : Continuous c) (hi : Injective c) (hcU : range c ⊆ f '' U) :
    ∃ σ : Circle → ℂ, Continuous σ ∧ Injective σ ∧ range σ ⊆ U ∧ ∀ u, f (σ u) = c u := by
  have hmem : ∀ u, c u ∈ f '' closure U := fun u => image_mono subset_closure (hcU ⟨u, rfl⟩)
  refine ⟨fun u => invFunOn f (closure U) (c u),
    (continuousOn_invFunOn h.isCompact_closure h.continuousOn h.injOn).comp_continuous hc hmem,
    fun u v huv => hi (by rw [← invFunOn_eq (hmem u),
      ← invFunOn_eq (hmem v)]; exact congrArg f huv),
    ?_, fun u => invFunOn_eq (hmem u)⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨z, hz, hzu⟩ := hcU ⟨u, rfl⟩
  simpa [← hzu, h.injOn.leftInvOn_invFunOn (subset_closure hz)] using hz

/-- A curve bounding a disc is the edge of an embedded open disc, in which every curve bounds a
disc. -/
theorem SimpleClosedCurve.BoundsDisc.exists_domain {δ : SimpleClosedCurve (𝓡 2) M}
    (hδ : δ.BoundsDisc) :
    ∃ f U, IsEmbeddedDomain f U ∧ f '' frontier U = δ.range ∧
      ∀ γ : SimpleClosedCurve (𝓡 2) M, γ.range ⊆ f '' U → γ.BoundsDisc := by
  obtain ⟨g, hg, hgs⟩ := hδ
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball _ one_ne_zero
  set f : ℂ → M := extend Subtype.val g fun _ => δ 0
  have hf : ∀ z : closedBall (0 : ℂ) 1, f z = g z := fun z =>
    Subtype.val_injective.extend_apply _ _ z
  have hfc : IsDiscMap f :=
    ⟨continuousOn_iff_continuous_domRestrict.2 (hg.continuous.congr fun z => (hf z).symm),
      fun a ha b hb hab => congrArg Subtype.val (hg.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (by
        rw [← hf, ← hf]; exact hab))⟩
  have h : IsEmbeddedDomain f (ball 0 1) :=
    { isOpen := isOpen_ball
      isPreconnected := (convex_ball _ _).isPreconnected
      isCompact_closure := hcl ▸ isCompact_closedBall _ _
      continuousOn := hcl ▸ hfc.continuousOn
      injOn := hcl ▸ hfc.injOn
      exists_nhds := fun z _ O hO => by
        obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
        exact ⟨ball z ε, ball_mem_nhds z hε, hεO,
          ((convex_ball z ε).inter (convex_ball 0 1)).isPreconnected⟩ }
  refine ⟨f, ball 0 1, h, ?_, fun γ hγ => ?_⟩
  · rw [hfr, ← hgs]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, (hf _).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, hf z⟩
  obtain ⟨c, hc, hci, hcr⟩ := γ.exists_circleMap
  obtain ⟨σ, hσ, hσi, hσU, hfσ⟩ := h.exists_jordanCurve hc hci (hcr ▸ hγ)
  obtain ⟨F, hFc, hFi, hFS, hFo, hFb, -, hFf⟩ := exists_jordan_disc hσ hσi
  obtain ⟨r, hr1, hr⟩ : ∃ r < (1 : ℝ), ∀ u, ‖σ u‖ ≤ r := by
    obtain ⟨u, -, hu⟩ := (isCompact_univ (X := Circle)).exists_isMaxOn univ_nonempty
      (continuous_norm.comp hσ).continuousOn
    exact ⟨‖σ u‖, mem_ball_zero_iff.1 (hσU ⟨u, rfl⟩), fun v => hu (mem_univ v)⟩
  have hsub : closure (F '' ball 0 1) ⊆ closedBall 0 1 :=
    (closure_subset_of_frontier_subset isBounded_closedBall
      (isPreconnected_compl_closedBall 0 r) hFo hFb (by
        rw [hFf]
        rintro _ ⟨u, rfl⟩
        exact mem_closedBall_zero_iff.2 (hr u))).trans (closedBall_subset_closedBall hr1.le)
  have hmap : MapsTo F (closedBall 0 1) (closedBall 0 1) := fun z hz => hsub (by
    refine ((hFc z hz).mono ball_subset_closedBall).mem_closure_image ?_
    rwa [closure_ball _ one_ne_zero])
  refine boundsDisc_of_isDiscMap (hfc.comp ⟨hFc, hFi⟩ hmap) ?_
  rw [image_comp, hFS, ← range_comp, show f ∘ σ = c from funext hfσ, hcr]

/-- The part of radius strictly between `1` and `2` of the exponential image of a set is the
image of its part in a strip. -/
private lemma exp_image_strip (B : Set ℂ) :
    Complex.exp '' B ∩ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 2} =
      Complex.exp '' (B ∩ {ζ | 0 < ζ.re ∧ ζ.re < Real.log 2}) := by
  have key : ∀ ζ : ℂ, (0 < ζ.re ∧ ζ.re < Real.log 2) ↔
      1 < ‖Complex.exp ζ‖ ∧ ‖Complex.exp ζ‖ < 2 := fun ζ => by
    rw [Complex.norm_exp, Real.one_lt_exp_iff, Real.lt_log_iff_exp_lt two_pos]
  ext w
  constructor
  · rintro ⟨⟨ζ, hζ, rfl⟩, hw⟩
    exact ⟨ζ, ⟨hζ, (key ζ).2 hw⟩, rfl⟩
  · rintro ⟨ζ, ⟨hζ, hζ'⟩, rfl⟩
    exact ⟨⟨ζ, hζ, rfl⟩, (key ζ).1 hζ'⟩

/-- Two curves cobounding an annulus are the edge of an embedded open annulus, in which every
curve bounds a disc or cobounds an annulus with the second one. -/
theorem SimpleClosedCurve.CoboundAnnulus.exists_domain {δ δ' : SimpleClosedCurve (𝓡 2) M}
    (hδ : δ.CoboundAnnulus δ') :
    ∃ f U, IsEmbeddedDomain f U ∧ f '' frontier U = δ.range ∪ δ'.range ∧
      ∀ γ : SimpleClosedCurve (𝓡 2) M, γ.range ⊆ f '' U →
        γ.BoundsDisc ∨ δ'.CoboundAnnulus γ := by
  obtain ⟨g, hg, hg0, hg1⟩ := hδ
  set U : Set ℂ := {w | 1 < ‖w‖ ∧ ‖w‖ < 2}
  set A : Set ℂ := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}
  have hAne : ∀ {w : ℂ}, w ∈ A → w ≠ 0 := fun {w} hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAc : IsCompact A := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (isBounded_closedBall.subset fun w hw => mem_closedBall_zero_iff.2 hw.2)
  have hUA : closure U = A := by
    refine Subset.antisymm (closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩) hAc.isClosed)
      fun w hw => ?_
    have hw0 : 0 < ‖w‖ := one_pos.trans_le hw.1
    have hmem : (1 : ℝ) ∈ closure (Ioo (1 / ‖w‖) (2 / ‖w‖)) := by
      rw [closure_Ioo (ne_of_lt (div_lt_div_of_pos_right one_lt_two hw0))]
      exact ⟨(div_le_one hw0).2 hw.1, (one_le_div hw0).2 hw.2⟩
    have := image_closure_subset_closure_image (f := fun t : ℝ => t • w) (by fun_prop)
      ⟨1, hmem, one_smul ℝ w⟩
    refine closure_mono ?_ this
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    rw [mem_Ioo, div_lt_iff₀ hw0, lt_div_iff₀ hw0] at ht
    simpa [U, norm_smul, abs_of_pos ht0] using ht
  have hfr : frontier U = sphere 0 1 ∪ sphere 0 2 := by
    rw [hUo.frontier_eq, hUA]
    ext w
    simp only [A, U, Set.mem_sdiff, mem_ofPred_eq, mem_union, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      rcases h1.eq_or_lt with h1 | h1
      · exact .inl h1.symm
      · exact .inr (h2.antisymm (not_lt.1 fun h' => h ⟨h1, h'⟩))
    · rintro (h | h) <;> simp [h]
  -- the point of the closed annulus at a radius
  set a : ℂ → Circle × unitInterval := fun w =>
    (Circle.exp w.arg, projIcc 0 1 zero_le_one (2 - ‖w‖))
  set f : ℂ → M := g ∘ a
  have hdir : ∀ w : ℂ, w ≠ 0 → ((Circle.exp w.arg : Circle) : ℂ) = w / ‖w‖ := fun w hw => by
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), mul_comm, Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I w
  have hac : ContinuousOn a {w : ℂ | w ≠ 0} := by
    refine ContinuousOn.prodMk ?_
      (continuous_projIcc.comp (by fun_prop : Continuous fun w : ℂ => 2 - ‖w‖)).continuousOn
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (continuousOn_id.div (by fun_prop) fun w hw =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)).congr fun w hw => hdir w hw
  have hnorm : ∀ {w : ℂ}, w ∈ A → ((a w).2 : ℝ) = 2 - ‖w‖ := fun {w} hw => by
    simp [a, projIcc_of_mem zero_le_one
      (show 2 - ‖w‖ ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hw.2], by linarith [hw.1]⟩)]
  have hai : InjOn a A := fun v hv w hw hvw => by
    have h2 : ‖v‖ = ‖w‖ := by
      linarith [hnorm hv, hnorm hw, congrArg (fun p : Circle × unitInterval => (p.2 : ℝ)) hvw]
    have h1 : v / ‖v‖ = w / ‖w‖ := by
      rw [← hdir v (hAne hv), ← hdir w (hAne hw)]
      exact congrArg (fun p : Circle × unitInterval => (p.1 : ℂ)) hvw
    rw [h2] at h1
    exact (div_left_inj' (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hAne hw)))).1 h1
  have hsphere : ∀ (R : ℝ) (t : unitInterval), R ∈ Icc (1 : ℝ) 2 → (t : ℝ) = 2 - R →
      f '' sphere 0 R = g '' {p | p.2 = t} := fun R t hR ht => by
    rw [image_comp]
    refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      exact Subtype.ext (by rw [hnorm (show w ∈ A from ⟨hw ▸ hR.1, hw ▸ hR.2⟩), hw, ht])
    · rintro ⟨u, s⟩ (hs : s = t)
      have hR0 : 0 < R := one_pos.trans_le hR.1
      have hn : ‖(R : ℂ) * u‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, Circle.norm_coe, mul_one]
      refine ⟨R * u, mem_sphere_zero_iff_norm.2 hn, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change ((Circle.exp ((R : ℂ) * u).arg : Circle) : ℂ) = u
        rw [hdir _ (norm_pos_iff.1 (hn.symm ▸ hR0)), hn,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR0.ne')]
      · rw [hnorm (show (R : ℂ) * u ∈ A from ⟨hn.symm ▸ hR.1, hn.symm ▸ hR.2⟩), hn, hs, ht]
  have h : IsEmbeddedDomain f U :=
    { isOpen := hUo
      isPreconnected := by
        have hU0 : U ⊆ {0}ᶜ := fun w hw (h0 : w = 0) => by
          have := hw.1
          rw [h0, norm_zero] at this
          linarith
        have := exp_image_strip univ
        rw [image_univ, Complex.range_exp, univ_inter, inter_eq_right.2 hU0] at this
        rw [show U = _ from this]
        refine (Convex.isPreconnected ?_).image _ Complex.continuous_exp.continuousOn
        exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
      isCompact_closure := hUA ▸ hAc
      continuousOn := hUA ▸ hg.continuous.comp_continuousOn (hac.mono fun w hw => hAne hw)
      injOn := hUA ▸ hg.injective.comp_injOn hai
      exists_nhds := fun z hz O hO => by
        obtain ⟨ζ, rfl⟩ : z ∈ Set.range Complex.exp := by
          rw [Complex.range_exp]
          exact hAne (hUA ▸ frontier_subset_closure hz)
        obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1
          (Complex.continuous_exp.continuousAt.preimage_mem_nhds hO)
        refine ⟨Complex.exp '' ball ζ ε, ?_, image_subset_iff.2 hεO, ?_⟩
        · rw [← (Complex.hasStrictDerivAt_exp ζ).map_nhds_eq (Complex.exp_ne_zero ζ)]
          exact image_mem_map (ball_mem_nhds ζ hε)
        · rw [exp_image_strip]
          refine (Convex.isPreconnected ?_).image _ Complex.continuous_exp.continuousOn
          exact (convex_ball ζ ε).inter
            ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)) }
  refine ⟨f, U, h, ?_, fun γ hγ => ?_⟩
  · rw [hfr, image_union, hsphere 1 1 ⟨le_rfl, one_le_two⟩ (by norm_num),
      hsphere 2 0 ⟨one_le_two, le_rfl⟩ (by norm_num), hg0, hg1, union_comm]
  obtain ⟨c, hc, hci, hcr⟩ := γ.exists_circleMap
  obtain ⟨σ, hσ, hσi, hσU, hfσ⟩ := h.exists_jordanCurve hc hci (hcr ▸ hγ)
  rcases exists_jordan_disc_or_annulus hσ hσi (R := 2) (fun u => hσU ⟨u, rfl⟩) with
    ⟨F, hFc, hFi, hFS, hFU⟩ | ⟨G, hGc, hGi, hG0, hG1, hGA⟩
  · have hmap : MapsTo F (closedBall 0 1) (closure U) := fun z hz => subset_closure (hFU z hz)
    refine .inl (boundsDisc_of_isDiscMap (F := f ∘ F)
      ⟨h.continuousOn.comp hFc hmap, h.injOn.comp hFi hmap⟩ ?_)
    rw [image_comp, hFS, ← range_comp, show f ∘ σ = c from funext hfσ, hcr]
  · have hGm : ∀ x, G x ∈ closure U := fun x => hUA ▸ ⟨(hGA x).1, (hGA x).2.le⟩
    refine .inr ⟨f ∘ G, ((h.continuousOn.comp_continuous hGc hGm).isClosedEmbedding
      fun x y hxy => hGi (h.injOn (hGm x) (hGm y) hxy)).isEmbedding, ?_, ?_⟩
    · rw [← hg1, ← hsphere 1 1 ⟨le_rfl, one_le_two⟩ (by norm_num), image_comp]
      refine congrArg _ (Subset.antisymm ?_ fun w hw => ⟨(⟨w, hw⟩, 0), rfl, hG0 _⟩)
      rintro _ ⟨⟨u, t⟩, (rfl : t = 0), rfl⟩
      rw [hG0]
      exact u.2
    · rw [image_comp, ← hcr, ← show f ∘ σ = c from funext hfσ, range_comp, ← hG1]
      refine congrArg _ (Subset.antisymm ?_ ?_)
      · rintro _ ⟨⟨u, t⟩, (rfl : t = 1), rfl⟩
        exact ⟨u, rfl⟩
      · rintro _ ⟨u, rfl⟩
        exact ⟨(u, 1), rfl, rfl⟩

end Canon

end
