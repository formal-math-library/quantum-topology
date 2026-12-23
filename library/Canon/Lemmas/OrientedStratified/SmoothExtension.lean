/-
Smooth structures on oriented topological manifolds extend from open sets.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.OrientedStratified.SmoothStructure
import Canon.Lemmas.Topology.BoundedSupportOrientation
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# Extension of smooth structures

Let every homeomorphism of a bounded open set of `ℝ^j` onto a smooth manifold become a local
diffeomorphism after a homeomorphism of `ℝ^j` that rests on the other points.  Then every smooth
family of oriented charts of an oriented topological manifold of dimension `j` lies in a smooth
oriented atlas of the manifold: one chart after the other is changed to a smooth one.

## Main results

* `SignedModel.IsDegreeChangeAt.isSmoothChangeAt`
* `MaximalAtlas.exists_smooth_of_subset`
-/

open Set Filter Topology TopologicalSpace SignedModel OrientedStratified
open scoped ContDiff Manifold

noncomputable section

universe u

namespace SignedModel

variable {j : ℕ}

/-- A continuous change of signed coordinates that is a local diffeomorphism is a smooth one. -/
theorem IsDegreeChangeAt.isSmoothChangeAt {σ : ℤˣ}
    {f : SignedModel (fullSpace j) → SignedModel (fullSpace j)} {p : SignedModel (fullSpace j)}
    (h : IsDegreeChangeAt σ f p) {g : (Fin j → ℝ) → Fin j → ℝ} (hg : IsExtendedBy f p g)
    (hgs : ContDiffAt ℝ ∞ g p.2) (hd : (fderiv ℝ g p.2).det ≠ 0) : IsSmoothChangeAt σ f p := by
  refine ⟨h.1, g, hg, hgs, ?_⟩
  obtain ⟨g', hg', A, hA, ho⟩ := h.2 (by simp [fullSpace])
  have hs : Tendsto (fun v : Fin j → ℝ => ((p.1, ⟨v, trivial⟩) : SignedModel (fullSpace j)))
      (𝓝 p.2.1) (𝓝 p) :=
    (continuous_const.prodMk (continuous_id.subtype_mk fun _ => trivial)).tendsto p.2.1
  have heq : g =ᶠ[𝓝 p.2.1] g' := by
    filter_upwards [hs.eventually (hg.and hg')] with v hv
    exact hv.1.2.symm.trans hv.2.2
  have hL : HasFDerivAt (A.symm ∘ g')
      ((A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).comp (fderiv ℝ g p.2)) p.2.1 :=
    ((A.symm.hasFDerivAt.comp _ (hgs.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (heq.symm.fun_comp A.symm))
  have hdet : ((A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).comp (fderiv ℝ g p.2)).det =
      (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det * (fderiv ℝ g p.2).det := LinearMap.det_comp _ _
  have hA0 : (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have h0 : 0 < (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det * (fderiv ℝ g p.2).det := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (mul_ne_zero ?_ hd).symm
    · exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hL (hdet ▸ h) ho
    · exact A.symm.toLinearEquiv.isUnit_det'.ne_zero
  rw [A.det_coe_symm] at h0
  have h1 := mul_pos hA h0
  rwa [mul_assoc, mul_inv_cancel_left₀ hA0] at h1

/-- A partial homeomorphism of the signed points is a smooth change of coordinates if it is one at
every point, the inverse being one by the inverse function theorem. -/
theorem mem_smoothGroupoid_of_forall
    {τ : OpenPartialHomeomorph (SignedModel (fullSpace j)) (SignedModel (fullSpace j))}
    (h : ∀ p ∈ τ.source, IsSmoothChangeAt 1 τ p) : τ ∈ smoothGroupoid (fullSpace j) := by
  refine ⟨h, fun q hq => ?_⟩
  have hp := τ.map_target hq
  obtain ⟨-, g, hg, hgs, hgd⟩ := h _ hp
  set p := τ.symm q
  have hpq : τ p = q := τ.right_inv hq
  have hgq : g p.2 = q.2 := by rw [← hg.apply_eq, hpq]
  have hdet : (fderiv ℝ g p.2).det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hgd
    exact lt_irrefl _ hgd
  let A := (fderiv ℝ g p.2).toContinuousLinearEquivOfDetNeZero hdet
  have hA : HasFDerivAt g (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) p.2 :=
    (hgs.differentiableAt (by simp)).hasFDerivAt
  let K := hgs.toOpenPartialHomeomorph g hA (by simp)
  have hK : p.2.1 ∈ K.source := hgs.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hKq : q.2.1 ∈ K.target := hgq ▸ K.map_source hK
  have hKp : K.symm q.2.1 = p.2.1 := by rw [← hgq]; exact K.left_inv hK
  have hc : Tendsto τ.symm (𝓝 q) (𝓝 p) := τ.symm.continuousAt hq
  refine ⟨by simp [KeepsInterior, fullSpace], K.symm, ?_, K.contDiffAt_symm hKq (hKp ▸ hA)
    (hKp ▸ hgs), ?_⟩
  · filter_upwards [hc.eventually hg, τ.open_target.mem_nhds hq,
      hc.eventually (continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {p.1}).mem_nhds rfl)),
      hc.eventually ((continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (K.open_source.mem_nhds hK))] with r hr hr' hr1 hr2
    refine ⟨hr1, ?_⟩
    rw [← τ.right_inv hr', hr.2, τ.right_inv hr']
    exact (K.left_inv hr2).symm
  · rw [(K.hasFDerivAt_symm hKq (hKp ▸ hA)).fderiv]
    have hA0 : (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det ≠ 0 := hdet
    have h4 : 0 < sign (1 * (p.1 * q.1)) * (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det := hpq ▸ hgd
    rw [mul_comm q.1, A.det_coe_symm]
    refine pos_of_mul_pos_left (b := (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det ^ 2) ?_ (sq_nonneg _)
    rwa [sq, mul_assoc, inv_mul_cancel_left₀ hA0]

end SignedModel

namespace MaximalAtlas

section Family

variable {H X : Type*} [TopologicalSpace H] {G : StructureGroupoid H} [ClosedUnderRestriction G]
  [TopologicalSpace X] {𝒜 : Set (OpenPartialHomeomorph X H)} {Ω : Set X}

/-- A compatible family of charts gives an atlas of every open set that it covers. -/
theorem exists_restrict (h𝒜 : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, e.symm ≫ₕ e' ∈ G) (hΩ : IsOpen Ω)
    (hcov : ∀ x ∈ Ω, ∃ e ∈ 𝒜, x ∈ e.source) :
    ∃ a : MaximalAtlas G Ω, ∀ e ∈ 𝒜, ∀ x : Ω, x.1 ∈ e.source →
      ∃ c ∈ a.charts, x ∈ c.source ∧ EqOn (e ∘ Subtype.val) c c.source := by
  let ℬ : Set (OpenPartialHomeomorph Ω H) :=
    {c | ∃ e ∈ 𝒜, MapsTo Subtype.val c.source e.source ∧ EqOn (e ∘ Subtype.val) c c.source}
  have hℬ : ∀ e ∈ 𝒜, ∀ x : Ω, x.1 ∈ e.source →
      ∃ c ∈ ℬ, x ∈ c.source ∧ EqOn (e ∘ Subtype.val) c c.source := fun e he x hx => by
    have : Nonempty Ω := ⟨x⟩
    let φ := hΩ.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
    exact ⟨φ ≫ₕ e, ⟨e, he, fun y hy => hy.2, fun y _ => rfl⟩, ⟨trivial, hx⟩, fun y _ => rfl⟩
  refine ⟨generate ℬ (fun x => ?_) ?_, fun e he x hx => ?_⟩
  · obtain ⟨e, he, hx⟩ := hcov x x.2
    obtain ⟨c, hc, hxc, -⟩ := hℬ e he x hx
    exact ⟨c, hc, hxc⟩
  · rintro c ⟨e, he, hm, heq⟩ c' ⟨e', he', hm', heq'⟩
    refine G.mem_of_eventuallyEq fun p ⟨hp1, hp2⟩ => ?_
    have key : ∀ q ∈ c.target, e.symm q = (c.symm q : Ω) := fun q hq => by
      have h1 : e (c.symm q : Ω) = q := (heq (c.map_target hq)).trans (c.right_inv hq)
      conv_lhs => rw [← h1]
      exact e.left_inv (hm (c.map_target hq))
    refine ⟨e.symm ≫ₕ e', h𝒜 e he e' he', ⟨?_, ?_⟩, ?_⟩
    · change p ∈ e.target
      rw [← c.right_inv hp1, ← heq (c.map_target hp1)]
      exact e.map_source (hm (c.map_target hp1))
    · change e.symm p ∈ e'.source
      rw [key p hp1]
      exact hm' hp2
    · filter_upwards [c.open_target.mem_nhds hp1,
        (c.symm.continuousAt hp1).preimage_mem_nhds (c'.open_source.mem_nhds hp2)] with q hq hq'
      change c' (c.symm q) = e' (e.symm q)
      rw [key q hq]
      exact (heq' hq').symm
  · obtain ⟨c, hc, hxc, h⟩ := hℬ e he x hx
    exact ⟨c, subset_generate _ _ hc, hxc, h⟩

end Family

section Smooth

variable {j : ℕ} {X : Type u} [TopologicalSpace X]
  (hsm : ∀ (N : Opens (EuclideanSpace ℝ (Fin j))) (S : Type u) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin j)) S] [IsManifold (𝓡 j) ∞ S] (b : N ≃ₜ S),
    Bornology.IsBounded (N : Set (EuclideanSpace ℝ (Fin j))) →
      ∃ (T : EuclideanSpace ℝ (Fin j) ≃ₜ EuclideanSpace ℝ (Fin j)) (hT : ∀ x ∈ N, T x ∈ N),
        (∀ x ∉ N, T x = x) ∧ IsLocalDiffeomorph (𝓡 j) (𝓡 j) ∞ fun x : N => b ⟨T x, hT x x.2⟩)
  (o : MaximalAtlas (degreeGroupoid (fullSpace j)) X)
  {𝒜 : Set (OpenPartialHomeomorph X (SignedModel (fullSpace j)))}

include hsm in
/-- An oriented chart with bounded values is changed to one that is smooth for a smooth family of
oriented charts. -/
theorem exists_compatible_chart (h𝒜o : 𝒜 ⊆ o.charts)
    (h𝒜 : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, e.symm ≫ₕ e' ∈ smoothGroupoid (fullSpace j))
    {d : OpenPartialHomeomorph X (SignedModel (fullSpace j))} (hd : d ∈ o.charts) {σ : ℤˣ}
    (hσ : ∀ x ∈ d.source, (d x).1 = σ) (hb : Bornology.IsBounded (d ≫ₕ sheet j σ).target) :
    ∃ c ∈ o.charts, c.source = d.source ∧
      ∀ e ∈ 𝒜, c.symm ≫ₕ e ∈ smoothGroupoid (fullSpace j) := by
  let B : EuclideanSpace ℝ (Fin j) ≃L[ℝ] Fin j → ℝ := EuclideanSpace.equiv (Fin j) ℝ
  let W := ⋃ e ∈ 𝒜, e.source
  have hW : IsOpen W := isOpen_biUnion fun e _ => e.open_source
  let K := (d ≫ₕ sheet j σ).restrOpen W hW
  let N : Opens (EuclideanSpace ℝ (Fin j)) := ⟨K.target, K.open_target⟩
  obtain ⟨a, ha⟩ := exists_restrict h𝒜 K.open_source fun x hx => by simpa [W] using hx.2
  let _ := a.chartedSpace
  have _ := a.isManifold
  obtain ⟨T, hTN, hTo, hT⟩ := hsm N K.source K.toHomeomorphSourceTarget.symm
    (hb.subset inter_subset_left)
  let T' : (Fin j → ℝ) ≃ₜ (Fin j → ℝ) := B.symm.toHomeomorph.trans (T.trans B.toHomeomorph)
  obtain ⟨r, hr⟩ : ∃ r, ∀ v : Fin j → ℝ, r ≤ ‖v‖ → T' v = v := by
    obtain ⟨r, hr⟩ := (B.lipschitz.isBounded_image (hb.subset inter_subset_left :
      Bornology.IsBounded (N : Set _))).subset_ball 0
    refine ⟨r, fun v hv => ?_⟩
    have h : B.symm v ∉ N := fun h => by
      have := mem_ball_zero_iff.1 (hr (mem_image_of_mem B h))
      rw [B.apply_symm_apply] at this
      exact absurd hv (not_le.2 this)
    show B (T (B.symm v)) = v
    rw [hTo _ h, B.apply_symm_apply]
  let c := d ≫ₕ signedLift 1 T'.symm.toOpenPartialHomeomorph
  have hc : c ∈ o.charts := o.trans_mem hd (signedLift_mem_degreeGroupoid
    (fun v _ => isOrientationPreservingAt_of_eq_off_ball T'.symm
      (fun v hv => T'.symm_apply_eq.2 (hr v hv).symm) v)
    fun v _ => isOrientationPreservingAt_of_eq_off_ball T' hr v)
  refine ⟨c, hc, ?_, fun e he => mem_smoothGroupoid_of_forall fun p hp => ?_⟩
  · exact Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, mem_signedLift_source.2 trivial⟩⟩
  -- the point of `X` at `p`, where the new chart is compared with the member `e` of the family
  let y : (Fin j → ℝ) → X := fun v => d.symm (σ, ⟨T' v, trivial⟩)
  have hy : Continuous fun v : Fin j → ℝ => ((σ, ⟨T' v, trivial⟩) : SignedModel (fullSpace j)) :=
    continuous_const.prodMk (T'.continuous.subtype_mk _)
  have hpσ : p.1 = σ := by
    have h1 : (signedLift 1 T'.symm.toOpenPartialHomeomorph).symm p ∈ d.target := hp.1.2
    have h2 := hσ _ (d.map_target h1)
    rw [d.right_inv h1] at h2
    exact (one_mul p.1).symm.trans h2
  have hcp : ∀ q : SignedModel (fullSpace j), q.1 = σ → c.symm q = y q.2 := fun q hq =>
    congrArg d.symm (Prod.ext ((one_mul q.1).trans hq) rfl)
  have hpt : ((σ, ⟨T' p.2, trivial⟩) : SignedModel (fullSpace j)) ∈ d.target := by
    have h1 : (signedLift 1 T'.symm.toOpenPartialHomeomorph).symm p ∈ d.target := hp.1.2
    rwa [show (signedLift 1 T'.symm.toOpenPartialHomeomorph).symm p = (σ, ⟨T' p.2, trivial⟩) from
      Prod.ext ((one_mul p.1).trans hpσ) rfl] at h1
  have hye : y p.2 ∈ e.source := by
    have h1 : c.symm p ∈ e.source := hp.2
    rwa [hcp p hpσ] at h1
  have hTp : T (B.symm p.2) ∈ K.target := ⟨⟨trivial, hpt⟩, mem_biUnion he hye⟩
  have hpN : B.symm p.2 ∈ N := by
    by_contra h
    exact h (hTo _ h ▸ hTp)
  -- the change of coordinates is a local diffeomorphism
  let x₀ : N := ⟨B.symm p.2, hpN⟩
  let F : N → K.source := fun x => K.toHomeomorphSourceTarget.symm ⟨T x, hTN x x.2⟩
  have hF : ∀ x, (F x).1 = y (B x) := fun x => by
    show d.symm (σ, ⟨T x, trivial⟩) = d.symm (σ, ⟨B (T (B.symm (B x))), trivial⟩)
    rw [B.symm_apply_apply]
    rfl
  have hFc : Continuous F := K.toHomeomorphSourceTarget.symm.continuous.comp
    ((T.continuous.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨c', hc', hyc', heq⟩ := ha e he (F x₀) (by rw [hF]; simpa [x₀] using hye)
  let ε := c' ≫ₕ sheet j (c' (F x₀)).1
  have hε : ε ∈ IsManifold.maximalAtlas (𝓡 j) ∞ K.source :=
    IsManifold.subset_maximalAtlas ⟨c', hc', _, rfl⟩
  let G : (Fin j → ℝ) → Fin j → ℝ := fun v => (e (y v)).2
  have h1 : IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞
      ((fun w => B.symm (G (B w))) ∘ (Subtype.val : N → EuclideanSpace ℝ (Fin j))) x₀ := by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hT x₀).comp (𝓡 j) _
      ((Manifold.partialDiffeomorphOfChartSymm ε hε).symm.isLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞
        ⟨hyc', rfl⟩)) ?_
    filter_upwards [hFc.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hyc')] with x hx
    show WithLp.toLp 2 (c' (F x)).2.1 = B.symm (e (y (B x))).2
    rw [← heq hx, Function.comp_apply, hF]
    rfl
  have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right
    (Manifold.isLocalDiffeomorph_subtype_val N x₀) h1
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, Fin j → ℝ) 𝓘(ℝ, Fin j → ℝ) ∞ G p.2 := by
    have h := (B.symm.toDiffeomorph.isLocalDiffeomorph p.2.1).comp 𝓘(ℝ, Fin j → ℝ) _
      (h2.comp 𝓘(ℝ, Fin j → ℝ) _ (B.toDiffeomorph.isLocalDiffeomorph _))
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h (Eventually.of_forall fun v => by
      simp)
  refine (((o.compatible c hc e (h𝒜o he)).1 p hp)).isSmoothChangeAt (g := G) ?_
    h3.contMDiffAt.contDiffAt h3.det_fderiv_ne_zero
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((isOpen_discrete {p.1}).mem_nhds rfl),
    (continuous_fst.continuousAt.comp ((c.symm ≫ₕ e).continuousAt hp)).preimage_mem_nhds
      ((isOpen_discrete {((c.symm ≫ₕ e) p).1}).mem_nhds rfl)] with q hq hq'
  refine ⟨hq', ?_⟩
  show ((e (c.symm q)).2 : Fin j → ℝ) = (e (y q.2)).2
  rw [hcp q ((show q.1 = p.1 from hq).trans hpσ)]

include hsm in
/-- **Extension of smooth structures.**  A smooth family of oriented charts of an oriented
topological manifold lies in a smooth oriented atlas. -/
theorem exists_smooth_of_subset (h𝒜o : 𝒜 ⊆ o.charts)
    (h𝒜 : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, e.symm ≫ₕ e' ∈ smoothGroupoid (fullSpace j)) :
    ∃ s : MaximalAtlas (smoothGroupoid (fullSpace j)) X, 𝒜 ⊆ s.charts ∧ s.charts ⊆ o.charts := by
  obtain ⟨m, hm, ⟨hmo, hmc⟩, hmax⟩ := zorn_subset_nonempty
    {ℬ : Set (OpenPartialHomeomorph X (SignedModel (fullSpace j))) | ℬ ⊆ o.charts ∧
      ∀ e ∈ ℬ, ∀ e' ∈ ℬ, e.symm ≫ₕ e' ∈ smoothGroupoid (fullSpace j)}
    (fun C hC hchain _ => ⟨⋃₀ C, ⟨sUnion_subset fun ℬ h => (hC h).1,
      fun e ⟨ℬ, h, he⟩ e' ⟨ℬ', h', he'⟩ => (hchain.total h h').elim
        (fun hle => (hC h').2 e (hle he) e' he') fun hle => (hC h).2 e he e' (hle he')⟩,
      fun _ => subset_sUnion_of_mem⟩) 𝒜 ⟨h𝒜o, h𝒜⟩
  have hcov : ∀ x, ∃ e ∈ m, x ∈ e.source := fun x => by
    obtain ⟨d, hd, hx⟩ := o.exists_mem_source x
    -- a small part of a chart at the point
    let K := d ≫ₕ sheet j (d x).1
    have hs : IsOpen (K.source ∩ K ⁻¹' Metric.ball (K x) 1) :=
      K.isOpen_inter_preimage Metric.isOpen_ball
    let d' := d.restr (K.source ∩ K ⁻¹' Metric.ball (K x) 1)
    have hd' : d'.source = d.source ∩ (K.source ∩ K ⁻¹' Metric.ball (K x) 1) :=
      d.restr_source' _ hs
    obtain ⟨c, hc, hcs, hcm⟩ := exists_compatible_chart hsm o hmo hmc (o.restr_mem hd hs)
      (σ := (d x).1) (fun y hy => (hd'.subset hy).2.1.2)
      ((Metric.isBounded_ball (x := K x) (r := 1)).subset fun v hv => by
        have h1 := (d' ≫ₕ sheet j (d x).1).map_target hv
        have h2 : K ((d' ≫ₕ sheet j (d x).1).symm v) = v :=
          (d' ≫ₕ sheet j (d x).1).right_inv hv
        exact h2 ▸ (hd'.subset h1.1).2.2)
    refine ⟨c, hmax (y := insert c m) ⟨insert_subset hc hmo, ?_⟩ (subset_insert c m)
      (mem_insert c m), ?_⟩
    · have hcc : c.symm ≫ₕ c ∈ smoothGroupoid (fullSpace j) :=
        StructureGroupoid.mem_of_eventuallyEq fun p hp => ⟨OpenPartialHomeomorph.refl _,
          StructureGroupoid.id_mem _, trivial, by
            filter_upwards [c.open_target.mem_nhds hp.1] with q hq
            exact c.right_inv hq⟩
      rintro e (rfl | he) e' (rfl | he')
      exacts [hcc, hcm e' he', StructureGroupoid.symm _ (hcm e he), hmc e he e' he']
    · rw [hcs]
      exact hd' ▸ ⟨hx, ⟨hx, rfl⟩, Metric.mem_ball_self one_pos⟩
  refine ⟨generate m hcov hmc, hm.trans (subset_generate hcov hmc), fun e he =>
    o.mem_of_cover hmo hcov fun f hf => smoothGroupoid_le_degreeGroupoid (he f hf)⟩

end Smooth

end MaximalAtlas
