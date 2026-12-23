import Canon.Other.Proofs.FactorizationHomology.DiscEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.DiscTheorem
import Canon.Other.Proofs.Lemmas.Topology.InjectiveTuples

/-!
# Connectedness of spaces of disc embeddings

On a connected surface without boundary any two positively embedded families of discs are joined
by a path of such families. A family is shrunk into positive charts around its centres and made
round there by the disc theorem of the plane; families round in charts follow their centres, whose
space is connected.

## Main results

* `Canon.pathConnectedSpace_discEmbeddings`
-/

open Set Metric Function Filter Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} {r : ℕ}

/-- The centres of a family of discs. -/
def DiscEmbeddings.centres (e : DiscEmbeddings o r) (i : Fin r) : S := e.1 (i, planeDiscCentre)

theorem DiscEmbeddings.injective_centres (e : DiscEmbeddings o r) : Injective e.centres :=
  fun _ _ h => congrArg Prod.fst (e.2.1.injective h)

/-- Disjoint positive charts on the plane about finitely many points. -/
structure DisjointCharts (o : SurfaceOrientation S) (r : ℕ) where
  /-- The charts. -/
  chart : Fin r → OpenPartialHomeomorph ℂ S
  source_eq : ∀ i, (chart i).source = univ
  positive : ∀ i z, o.IsPositiveAt (chart i) z
  disjoint : Pairwise fun i j => Disjoint (chart i).target (chart j).target

namespace DisjointCharts

variable (P : DisjointCharts o r)

theorem mem_source (i : Fin r) (z : ℂ) : z ∈ (P.chart i).source := P.source_eq i ▸ mem_univ z

theorem continuous_chart (i : Fin r) : Continuous (P.chart i) := by
  rw [← continuousOn_univ, ← P.source_eq i]
  exact (P.chart i).continuousOn

/-- Discs given in disjoint positive charts by positive maps of the plane are positively
embedded. -/
theorem isPositiveEmbedding {g : Fin r → ℂ → ℂ} (hc : ∀ i, ContinuousOn (g i) (ball 0 1))
    (hi : ∀ i, InjOn (g i) (ball 0 1))
    (hg : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, IsPlaneOrientationPreservingAt (g i) z)
    (e : C(Fin r × PlaneDisc, S)) (he : ∀ i z, e (i, z) = P.chart i (g i z)) :
    IsPositiveEmbedding o e := by
  refine ⟨.of_continuous_injective_isOpenMap e.continuous ?_ ?_, fun i z hz => ?_⟩
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    rw [he, he] at h
    rcases eq_or_ne i j with rfl | hij
    · exact Prod.ext rfl (Subtype.ext (hi i z.2 w.2
        ((P.chart i).injOn (P.mem_source i _) (P.mem_source i _) h)))
    · exact absurd ((P.chart j).map_source (P.mem_source j (g j w)))
        (disjoint_left.1 (P.disjoint hij) (h ▸ (P.chart i).map_source (P.mem_source i _)))
  · intro V hV
    have h : e '' V = ⋃ i, P.chart i ''
        (g i '' (Subtype.val '' ((fun z : PlaneDisc => (i, z)) ⁻¹' V))) := by
      ext x
      simp only [mem_iUnion, mem_image, mem_preimage, Prod.exists]
      constructor
      · rintro ⟨i, z, hz, rfl⟩
        exact ⟨i, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, (he i z).symm⟩
      · rintro ⟨i, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        exact ⟨i, z, hz, he i z⟩
    rw [h]
    refine isOpen_iUnion fun i => (P.chart i).isOpen_image_of_subset_source ?_
        (by simp [P.source_eq i])
    exact isOpen_image_of_continuousOn_injOn
      (isOpen_ball.isOpenMap_subtype_val _ (hV.preimage (Continuous.prodMk_right i)))
      ((hc i).mono (Subtype.coe_image_subset _ _)) ((hi i).mono (Subtype.coe_image_subset _ _))
  · refine ((P.positive i (g i z)).comp (hg i z hz) ((hc i).continuousAt (isOpen_ball.mem_nhds hz))
      univ_mem (P.continuous_chart i).continuousOn
      ((P.source_eq i) ▸ (P.chart i).injOn)).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [discToPlane, hw, he]

/-- A continuous family of positive maps of the plane, read in the charts, joins its ends. -/
theorem joined {G : I → Fin r → ℂ → ℂ}
    (hG : ∀ i, ContinuousOn (fun q : I × ℂ => G q.1 i q.2) (univ ×ˢ ball 0 1))
    (hi : ∀ t i, InjOn (G t i) (ball 0 1))
    (hg : ∀ t i, ∀ z ∈ ball (0 : ℂ) 1, IsPlaneOrientationPreservingAt (G t i) z)
    {e e' : DiscEmbeddings o r} (he : ∀ i z, e.1 (i, z) = P.chart i (G 0 i z))
    (he' : ∀ i z, e'.1 (i, z) = P.chart i (G 1 i z)) : Joined e e' := by
  have hH : Continuous fun q : Fin r × (I × PlaneDisc) => P.chart q.1 (G q.2.1 q.1 q.2.2) :=
    continuous_prod_of_discrete_left.2 fun i => (P.continuous_chart i).comp
      ((hG i).comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun q => ⟨mem_univ _, q.2.2⟩)
  have hH' : Continuous fun q : I × (Fin r × PlaneDisc) => P.chart q.2.1 (G q.1 q.2.1 q.2.2) :=
    hH.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  let F : C(I × (Fin r × PlaneDisc), S) := ⟨_, hH'⟩
  exact ⟨{
    toFun := fun t => ⟨F.curry t, P.isPositiveEmbedding
      (fun i => (hG i).comp (Continuous.prodMk_right t).continuousOn fun z hz => ⟨mem_univ _, hz⟩)
      (hi t) (hg t) _ fun _ _ => rfl⟩
    continuous_toFun := F.curry.continuous.subtype_mk _
    source' := Subtype.ext (ContinuousMap.ext fun p => (he p.1 p.2).symm)
    target' := Subtype.ext (ContinuousMap.ext fun p => (he' p.1 p.2).symm) }⟩

/-- The translated unit discs in the charts. -/
def round (a : Fin r → ℂ) : DiscEmbeddings o r :=
  ⟨⟨fun p => P.chart p.1 (a p.1 + p.2),
      continuous_prod_of_discrete_left.2 fun i =>
        (P.continuous_chart i).comp ((continuous_const (y := a i)).add continuous_subtype_val)⟩,
    P.isPositiveEmbedding (g := fun i z => a i + z) (fun _ => by fun_prop)
      (fun i => (add_right_injective (a i)).injOn)
      (fun i z _ => (isPlaneOrientationPreservingAt_affine one_ne_zero (a i) z).congr
        (.of_forall fun w => by simp [add_comm]))
      _ fun _ _ => rfl⟩

theorem centres_round (a : Fin r → ℂ) (i : Fin r) : (P.round a).centres i = P.chart i (a i) := by
  simp [DiscEmbeddings.centres, round, planeDiscCentre]

theorem joined_round (a : Fin r → ℂ) : Joined (P.round a) (P.round 0) :=
  P.joined (G := fun t i z => (1 - (t : ℝ)) • a i + z) (fun i => by fun_prop)
    (fun t i => (add_right_injective _).injOn)
    (fun t i z _ => (isPlaneOrientationPreservingAt_affine one_ne_zero
        ((1 - (t : ℝ)) • a i) z).congr
      (.of_forall fun w => by simp [add_comm]))
    (fun i z => by simp [round]) fun i z => by simp [round]

end DisjointCharts

/-- A family of discs is joined to each concentric smaller one. -/
theorem exists_joined_shrink (e : DiscEmbeddings o r) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ e' : DiscEmbeddings o r, Joined e e' ∧
      ∀ i (z : PlaneDisc), e'.1 (i, z) = discToPlane (fun w => e.1 (i, w)) (s * z) := by
  have hpos : ∀ t : I, 0 < 1 - (t : ℝ) + t * s := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [t.2.2, mul_pos h hs]
  let m : DiscMotion r r :=
    { config := fun t =>
        { target := id
          centre := 0
          scale := fun _ => ((1 - (t : ℝ) + t * s : ℝ) : ℂ)
          scale_ne_zero := fun _ => by exact_mod_cast (hpos t).ne'
          inside := fun _ => by
            rw [Complex.norm_real, Real.norm_of_nonneg (hpos t).le]
            simp only [Pi.zero_apply, norm_zero, zero_add]
            nlinarith [t.2.1, mul_nonneg t.2.1 (sub_nonneg.2 hs1)]
          separated := fun i j hij h => absurd h hij }
      target := id
      target_eq := fun _ => rfl
      continuous_centre := continuous_const
      continuous_scale := by fun_prop }
  refine ⟨(m.config 1).precomp e, ⟨m.path e ?_ rfl⟩, fun i z => ?_⟩
  · refine Subtype.ext (ContinuousMap.ext fun p => ?_)
    rw [DiscConfiguration.precomp_apply]
    congr 1
    exact Prod.ext rfl (Subtype.ext (by simp [DiscConfiguration.toFun, m]))
  · have hmem : ((s : ℂ) * z) ∈ ball (0 : ℂ) 1 := by
      simpa [m] using (m.config 1).mem_ball i z
    rw [DiscConfiguration.precomp_apply, discToPlane, dif_pos hmem]
    exact congrArg _ (Prod.ext rfl (Subtype.ext (by simp [DiscConfiguration.toFun, m])))

/-- A family centred at the centres of disjoint charts is joined to the unit discs of the
charts. -/
theorem DisjointCharts.joined_round_zero (P : DisjointCharts o r) (e : DiscEmbeddings o r)
    (hc : ∀ i, e.centres i = P.chart i 0) : Joined e (P.round 0) := by
  set f : Fin r → ℂ → S := fun i => discToPlane fun w => e.1 (i, w) with hf
  have hfc : ∀ i, ContinuousOn (f i) (ball 0 1) := fun i =>
    continuousOn_iff_continuous_domRestrict.2
      ((e.1.continuous.comp (Continuous.prodMk_right i)).congr fun w => (discToPlane_coe _ w).symm)
  have hfi : ∀ i, InjOn (f i) (ball 0 1) := fun i v hv w hw h => by
    simp only [hf, discToPlane, dif_pos hv, dif_pos hw] at h
    exact congrArg (fun p : Fin r × PlaneDisc => (p.2 : ℂ)) (e.2.1.injective h)
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) 1 ∧ ∀ i, f i w ∈ (P.chart i).target := by
    refine Filter.Eventually.and (ball_mem_nhds 0 one_pos) (eventually_all.2 fun i => ?_)
    refine ((hfc i).continuousAt (ball_mem_nhds 0 one_pos)).preimage_mem_nhds
      ((P.chart i).open_target.mem_nhds ?_)
    have : f i 0 = e.centres i := discToPlane_coe (fun w => e.1 (i, w)) planeDiscCentre
    rw [this, hc i]
    exact (P.chart i).map_source (P.mem_source i 0)
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  set s : ℝ := min (δ / 3) (1 / 3)
  have hs : 0 < s := lt_min (by linarith) (by norm_num)
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 2,
      (s : ℂ) * w ∈ ball (0 : ℂ) 1 ∧ ∀ i, f i (s * w) ∈ (P.chart i).target := fun w hw => by
    refine hsub (lt_of_le_of_lt ?_ (show s * 2 < δ by
      linarith [min_le_left (δ / 3) (1 / 3 : ℝ)]))
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hs.le
  set g : Fin r → ℂ → ℂ := fun i w => (P.chart i).symm (f i (s * w)) with hgdef
  have hgc : ∀ i, ContinuousOn (g i) (closedBall 0 2) := fun i =>
    (P.chart i).continuousOn_symm.comp
      ((hfc i).comp (by fun_prop) fun w hw => (hmem w hw).1) fun w hw => (hmem w hw).2 i
  have hgi : ∀ i, InjOn (g i) (closedBall 0 2) := fun i v hv w hw h =>
    mul_left_cancel₀ (by exact_mod_cast hs.ne' : (s : ℂ) ≠ 0) (hfi i (hmem v hv).1 (hmem w hw).1
      ((P.chart i).symm.injOn ((hmem v hv).2 i) ((hmem w hw).2 i) h))
  have hgp : ∀ i, ∀ w ∈ ball (0 : ℂ) 2, IsPlaneOrientationPreservingAt (g i) w := fun i w hw => by
    have hw' := hmem w (ball_subset_closedBall hw)
    refine SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
      (e := (P.chart i).symm) (h := fun v => f i (s * v)) (P.positive i _) ?_ (hw'.2 i)
    exact (e.2.2 i _ hw'.1).comp (f := fun v => (s : ℂ) * v)
      ((isPlaneOrientationPreservingAt_affine (Complex.ofReal_ne_zero.2 hs.ne') 0 w).congr
        (.of_forall fun v => by simp))
      (by fun_prop) (isOpen_ball.mem_nhds hw'.1) (hfc i) (hfi i)
  choose τ hτ hτ1 using fun i => exists_planeMotion_discs (hgc i) (hgi i) (hgp i)
    continuousOn_id (injOn_id _) fun w _ => isPlaneOrientationPreservingAt_id w
  have hτp : ∀ i t z, IsPlaneOrientationPreservingAt (τ i t) z := fun i t z => by
    refine isPlaneOrientationPreservingAt_of_isotopy
      (fun s v => τ i (projIcc 0 1 zero_le_one (s * t)) v) ?_ (fun _ _ => ((hτ i).bijective _).1)
      (funext fun v => by simp [(hτ i).zero]) (by simp [projIcc_of_mem _ t.2]) z
    exact (hτ i).continuous.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
      (continuous_fst.mul continuous_const)).prodMk continuous_snd)
  obtain ⟨e', hee', he'⟩ := exists_joined_shrink e hs
    ((min_le_right _ _).trans (by norm_num))
  have hb : ball (0 : ℂ) 1 ⊆ closedBall 0 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  refine hee'.trans (P.joined (G := fun t i z => τ i t (g i z)) (fun i => ?_) (fun t i => ?_)
    (fun t i z hz => ?_) (fun i z => ?_) fun i z => ?_)
  · exact (hτ i).continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
      ((hgc i).comp continuous_snd.continuousOn fun q hq => hb hq.2))
  · exact fun v hv w hw h => hgi i (hb hv) (hb hw) (((hτ i).bijective t).1 h)
  · have hc' : Continuous (τ i t) := (hτ i).continuous.comp (Continuous.prodMk_right t)
    exact ((SurfaceOrientation.isPositiveAt_plane hc'.continuousAt (hτp i t _)).comp
      (hgp i z (ball_subset_ball (by norm_num) hz))
      ((hgc i).continuousAt (closedBall_mem_nhds_of_mem (ball_subset_ball (by norm_num) hz)))
      univ_mem hc'.continuousOn ((hτ i).bijective t).1.injOn).preserves
  · simp only [(hτ i).zero, hgdef]
    rw [(P.chart i).right_inv ((hmem _ (hb z.2)).2 i), he']
  · simp [DisjointCharts.round, hτ1 i _ (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num)) z.2)]

variable [T2Space S]

/-- Any distinct points are the centres of disjoint positive charts. -/
theorem exists_disjointCharts (hS : manifoldInterior 2 S = univ) {p : Fin r → S}
    (hp : Injective p) : ∃ P : DisjointCharts o r, ∀ i, P.chart i 0 = p i := by
  obtain ⟨U, hU, hd⟩ := (finite_range p).t2_separation
  choose P hs hP h0 ht using fun i =>
    StringNet.exists_chart_at (o := o) hS ((hU (p i)).2.mem_nhds (hU (p i)).1)
  exact ⟨⟨P, hs, hP, fun i j hij => (hd (mem_range_self i) (mem_range_self j)
    (hp.ne hij)).mono (ht i) (ht j)⟩, h0⟩

/-- The space of families of disc embeddings into a connected surface without boundary is path
connected. -/
theorem pathConnectedSpace_discEmbeddings [ConnectedSpace S] (hS : manifoldInterior 2 S = univ)
    (o : SurfaceOrientation S) (r : ℕ) : PathConnectedSpace (DiscEmbeddings o r) := by
  have hch : ∀ x, ∃ c ∈ o.charts, x ∈ c.source := fun x => o.exists_chart x (hS ▸ mem_univ x)
  choose c _ hcs using hch
  let _ : ChartedSpace ℂ S :=
    { atlas := range c, chartAt := c, mem_chart_source := hcs,
      chart_mem_atlas := fun x => mem_range_self x }
  obtain ⟨Q, hQ, -, -, -⟩ := StringNet.exists_chart_at (o := o) hS
    (p := Classical.arbitrary S) univ_mem
  have : Infinite S := Infinite.of_injective Q fun v w h =>
    Q.injOn (hQ ▸ mem_univ v) (hQ ▸ mem_univ w) h
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hconn : IsPreconnected {p : Fin r → S | Injective p} :=
    isPreconnected_injective_tuples fun F hF => by
      simpa [compl_eq_univ_sdiff] using
        isPreconnected_diff_finite hrank isOpen_univ isPreconnected_univ hF
  let K : (Fin r → S) → (Fin r → S) → Prop := fun p q =>
    ∀ e e' : DiscEmbeddings o r, e.centres = p → e'.centres = q → Joined e e'
  have hrefl : ∀ p, Injective p → K p p := fun p hp e e' he he' => by
    obtain ⟨P, hP⟩ := exists_disjointCharts (o := o) hS hp
    exact (P.joined_round_zero e fun i => by rw [he, hP]).trans
      (P.joined_round_zero e' fun i => by rw [he', hP]).symm
  have key : ∀ p q, Injective p → Injective q → K p q := fun p q hp hq => by
    refine hconn.induction₂' K (fun x hx => ?_) (fun x y z _ hy _ h₁ h₂ e e' he he' => ?_) hp hq
    · obtain ⟨P, hP⟩ := exists_disjointCharts (o := o) hS hx
      have hev : ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ (P.chart i).target := eventually_all.2 fun i =>
        (continuous_apply i).continuousAt.preimage_mem_nhds
          ((P.chart i).open_target.mem_nhds (hP i ▸ (P.chart i).map_source (P.mem_source i 0)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with y hy hyi
      have hK : K x y := fun e e' he he' => by
        refine (P.joined_round_zero e fun i => by rw [he, hP]).trans
          ((P.joined_round fun i => (P.chart i).symm (y i)).symm.trans
            (hrefl y hyi _ _ ?_ he'))
        funext i
        rw [DisjointCharts.centres_round, (P.chart i).right_inv (hy i)]
      exact ⟨hK, fun e e' he he' => (hK e' e he' he).symm⟩
    · obtain ⟨P, hP⟩ := exists_disjointCharts (o := o) hS hy
      have hm : (P.round 0).centres = y := funext fun i => by
        rw [DisjointCharts.centres_round, ← hP i]; rfl
      exact (h₁ e _ he hm).trans (h₂ _ e' hm he')
  refine ⟨?_, fun e e' => key _ _ e.injective_centres e'.injective_centres e e' rfl rfl⟩
  obtain ⟨P, -⟩ := exists_disjointCharts (o := o) hS (p := fun i : Fin r =>
    Infinite.natEmbedding S i) ((Infinite.natEmbedding S).injective.comp Fin.val_injective)
  exact ⟨P.round 0⟩

end Canon

end
