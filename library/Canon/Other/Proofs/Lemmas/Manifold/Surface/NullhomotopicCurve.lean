import Canon.Other.Proofs.Lemmas.Manifold.Surface.LiftableMaps
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Null-homotopic simple closed curves in surfaces bound discs

In a surface without boundary, compact or not, a simple closed curve that spans a singular disc
bounds an embedded one. The curve is lifted to the universal covering, where a planar region shows
that it bounds a disc; an innermost lift inside this disc gives a disc that misses all its
translates, so it maps injectively to the surface.

## Main results

* `Canon.exists_isDiscMap_of_injOn_sphere`
-/

noncomputable section

open Set Metric Function
open scoped Topology unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Surfaces are locally path connected. -/
theorem HasPlaneCharts.locallyPathConnectedSpace (hX : HasPlaneCharts X) :
    LocallyPathConnectedSpace X := by
  choose e he using hX
  let _ : ChartedSpace ℂ X :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  exact ChartedSpace.locallyPathConnectedSpace ℂ X

/-- In a surface small loops are null-homotopic. -/
theorem HasPlaneCharts.exists_nhds_loops_nullhomotopic (hX : HasPlaneCharts X) (x : X) :
    ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) := by
  obtain ⟨e, he⟩ := hX x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source he))
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r,
    (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨he, mem_ball_self hr⟩, fun a l hl ↦ ?_⟩
  have hl' : ∀ t, l t ∈ e.source ∧ e (l t) ∈ ball (e x) r := fun t ↦ hl ⟨t, rfl⟩
  have ha : a ∈ e.source ∧ e a ∈ ball (e x) r := by simpa using hl' 0
  have hG : ∀ q : I × I, (1 - (q.1 : ℝ)) • e (l q.2) + (q.1 : ℝ) • e a ∈ ball (e x) r := fun q ↦
    convex_ball (e x) r (hl' q.2).2 ha.2 (by linarith [q.1.2.2]) q.1.2.1 (by ring)
  exact ⟨{
    toFun := fun q ↦ e.symm ((1 - (q.1 : ℝ)) • e (l q.2) + (q.1 : ℝ) • e a)
    continuous_toFun := by
      refine e.continuousOn_symm.comp_continuous ?_ fun q ↦ hsub (hG q)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (e.continuousOn.comp_continuous (l.continuous.comp continuous_snd)
          fun q ↦ (hl' q.2).1)).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    map_zero_left := fun t ↦ by simp [e.left_inv (hl' t).1]
    map_one_left := fun t ↦ by simp [e.left_inv ha.1]
    prop' := fun t s hs ↦ by
      rcases hs with rfl | rfl <;>
        simp [← add_mul, e.left_inv ha.1] }⟩

/-- In a surface with liftable maps a simple closed curve that spans a singular disc bounds an
embedded disc. -/
theorem exists_isDiscMap_of_liftableMaps [T2Space X] (hX : HasPlaneCharts X)
    (hl : HasLiftableMaps X) {F : ℂ → X} (hF : ContinuousOn F (closedBall 0 1))
    (hi : InjOn F (sphere 0 1)) :
    ∃ G : ℂ → X, IsDiscMap G ∧ G '' sphere 0 1 = F '' sphere 0 1 := by
  classical
  have : Nonempty X := ⟨F 0⟩
  obtain ⟨K, ⟨f, ι, _, g, hK⟩, hFK⟩ := exists_isPlanar_nhds hX hl
    ((isCompact_closedBall _ _).image_of_continuousOn hF)
    ((convex_closedBall _ _).isPreconnected.image _ hF)
    ⟨F 0, mem_image_of_mem F (mem_closedBall_self zero_le_one)⟩
  exact hK.exists_isDiscMap_of_injOn_sphere hF
    (fun z hz ↦ interior_subset (hFK (mem_image_of_mem F hz))) hi

section Translates

variable {E : Type*} [TopologicalSpace E] {p : E → X}

/-- Over a simple closed curve, a translate of a lift is open among all the points over the
curve. -/
theorem exists_isOpen_inter_subset_image (hp : IsCoveringMap p) {γ : ℂ → E}
    (hγ : ContinuousOn γ (sphere 0 1)) (hi : InjOn (p ∘ γ) (sphere 0 1)) [T2Space X]
    (g : deckTransformations p) :
    ∃ O : Set E, IsOpen O ∧ g.1 '' (γ '' sphere 0 1) ⊆ O ∧
      O ∩ p ⁻¹' (p '' (γ '' sphere 0 1)) ⊆ g.1 '' (γ '' sphere 0 1) := by
  refine ⟨interior (g.1 '' (γ '' sphere 0 1) ∪ (p ⁻¹' (p '' (γ '' sphere 0 1)))ᶜ),
    isOpen_interior, ?_, fun y hy ↦ (interior_subset hy.1).resolve_right fun h ↦ h hy.2⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [mem_interior_iff_mem_nhds]
  obtain ⟨φ, hgz, hφ⟩ := hp.isLocalHomeomorph (g.1 (γ z))
  set c := fun w ↦ p (γ w) with hc
  set R := invFunOn c (sphere 0 1)
  have hR : ContinuousOn R (c '' sphere 0 1) := continuousOn_invFunOn (isCompact_sphere _ _)
    (hp.continuous.comp_continuousOn hγ) hi
  have hl : ContinuousOn (fun y ↦ g.1 (γ (R (p y)))) (p ⁻¹' (c '' sphere 0 1)) :=
    g.1.continuous.comp_continuousOn
      ((hγ.comp hR fun y hy ↦ invFunOn_mem hy).comp hp.continuous.continuousOn fun y hy ↦ hy)
  have hRz : R (p (g.1 (γ z))) = z := by
    rw [g.2]
    exact hi.leftInvOn_invFunOn hz
  have hat := (hl _ (show g.1 (γ z) ∈ p ⁻¹' (c '' sphere 0 1) from ⟨z, hz, (g.2 _).symm⟩))
    |>.tendsto
  rw [hRz] at hat
  have hev : ∀ᶠ y in 𝓝[p ⁻¹' (c '' sphere 0 1)] g.1 (γ z), g.1 (γ (R (p y))) ∈ φ.source :=
    hat (φ.open_source.mem_nhds hgz)
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev, φ.open_source.mem_nhds hgz] with y hy hys
  refine or_iff_not_imp_right.2 fun hmem ↦ ?_
  rw [mem_compl_iff, not_not, mem_preimage, image_image] at hmem
  have hv : c (R (p y)) = p y := invFunOn_eq hmem
  refine ⟨γ (R (p y)), mem_image_of_mem γ (invFunOn_mem hmem), ?_⟩
  refine φ.injOn (hy hmem) hys ?_
  rw [← hφ]
  exact (g.2 _).trans hv

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [T2Space E]

/-- A disc upstairs bounded by a translate of a lift of a simple closed curve contains one that
meets no translate of the lift inside. -/
theorem exists_innermost_lift (hp : IsCoveringMap p) (hE : HasPlaneCharts E) {γ : ℂ → E}
    (hγ : ContinuousOn γ (sphere 0 1)) (hi : InjOn (p ∘ γ) (sphere 0 1)) [T2Space X]
    {G : ℂ → E} (hG : IsDiscMap G) (hGs : G '' sphere 0 1 = γ '' sphere 0 1) :
    ∃ (g : deckTransformations p) (D : ℂ → E), IsDiscMap D ∧
      D '' sphere 0 1 = g.1 '' (γ '' sphere 0 1) ∧
      Disjoint (D '' ball 0 1) (p ⁻¹' (p '' (γ '' sphere 0 1))) := by
  classical
  set C := γ '' sphere 0 1
  set P := p ⁻¹' (p '' C)
  have hPc : IsClosed P := (((isCompact_sphere _ _).image_of_continuousOn hγ).image
    hp.continuous).isClosed.preimage hp.continuous
  choose O hOo hOC hOP using exists_isOpen_inter_subset_image hp hγ hi
  have hcover : ∀ y ∈ P, ∃ g : deckTransformations p, y ∈ g.1 '' C := fun y hy ↦ by
    obtain ⟨x, hx, e⟩ := hy
    obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp e.symm
    exact ⟨g, x, hx, hg⟩
  have hdisj : ∀ g g' : deckTransformations p, ∀ y, y ∈ g.1 '' C → y ∈ g'.1 '' C → g = g' := by
    rintro g g' _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, e⟩
    have hwz : w = z := hi hw hz (by
      have h := congrArg p e
      rwa [g'.2, g.2] at h)
    subst hwz
    exact Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq g.1.continuous g'.1.continuous
      (funext fun y ↦ (g.2 y).trans (g'.2 y).symm) _ e.symm)))
  have hfin : ∀ D : ℂ → E, IsDiscMap D →
      {g : deckTransformations p | (D '' closedBall 0 1 ∩ g.1 '' C).Nonempty}.Finite := by
    intro D hD
    obtain ⟨t, ht⟩ := (hD.isCompact_image.inter_right hPc).elim_finite_subcover O hOo
      fun y hy ↦ by
        obtain ⟨g, hg⟩ := hcover y hy.2
        exact mem_iUnion.2 ⟨g, hOC g hg⟩
    refine t.finite_toSet.subset ?_
    rintro g ⟨y, hyD, hyg⟩
    have hyP : y ∈ P := by
      obtain ⟨x, hx, rfl⟩ := hyg
      exact ⟨x, hx, (g.2 x).symm⟩
    obtain ⟨g', hg', hyO⟩ := mem_iUnion₂.1 (ht ⟨hyD, hyP⟩)
    rwa [hdisj g g' y hyg (hOP g' ⟨hyO, hyP⟩)]
  suffices h : ∀ n : ℕ, ∀ (g : deckTransformations p) (D : ℂ → E), IsDiscMap D →
      D '' sphere 0 1 = g.1 '' C →
      {g' : deckTransformations p | (D '' closedBall 0 1 ∩ g'.1 '' C).Nonempty}.ncard ≤ n →
      ∃ (g : deckTransformations p) (D : ℂ → E), IsDiscMap D ∧ D '' sphere 0 1 = g.1 '' C ∧
        Disjoint (D '' ball 0 1) P by
    exact h _ 1 G hG (hGs.trans (image_id C).symm) le_rfl
  intro n
  induction n with
  | zero =>
    intro g D hD hDg hn
    exfalso
    have hg : g ∈ {g' : deckTransformations p |
        (D '' closedBall 0 1 ∩ g'.1 '' C).Nonempty} :=
      ⟨D 1, mem_image_of_mem D (by simp), hDg ▸ mem_image_of_mem D (by simp)⟩
    exact Nat.not_succ_le_zero _
      (((Set.ncard_pos (hfin D hD)).2 ⟨g, hg⟩).trans_le hn)
  | succ n ih =>
    intro g D hD hDg hn
    by_cases hmeet : Disjoint (D '' ball 0 1) P
    · exact ⟨g, D, hD, hDg, hmeet⟩
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := not_disjoint_iff.1 hmeet
    obtain ⟨g', hg'⟩ := hcover _ hy
    have hzs : D z ∉ g.1 '' C := fun h ↦ by
      obtain ⟨w, hw, e⟩ := hDg.ge h
      rw [← hD.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz) e] at hz
      exact (mem_ball.1 hz).ne (mem_sphere.1 hw)
    have hgg : g' ≠ g := fun e ↦ hzs (e ▸ hg')
    have hcontg : ContinuousOn (fun w ↦ g'.1 (γ w)) (sphere 0 1) :=
      g'.1.continuous.comp_continuousOn hγ
    have hinside : MapsTo (fun w ↦ g'.1 (γ w)) (sphere 0 1) (D '' ball 0 1) := by
      have hconn : IsPreconnected (g'.1 '' C) := by
        rw [image_image]
        exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image _ hcontg
      have hopen : IsOpen (D '' ball 0 1) := hD.isOpen_image_ball hE
      intro w hw
      refine hconn.subset_left_of_subset_union hopen hD.isCompact_image.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun v hv ↦ ?_)
        ⟨D z, hg', mem_image_of_mem D hz⟩ (mem_image_of_mem _ (mem_image_of_mem γ hw))
      refine (em (v ∈ D '' ball 0 1)).imp id fun hvb hvc ↦ ?_
      obtain ⟨u, hu, rfl⟩ := hvc
      rcases lt_or_eq_of_le (mem_closedBall.1 hu) with hlt | heq
      · exact hvb (mem_image_of_mem D (mem_ball.2 hlt))
      · exact hgg (hdisj g' g _ hv (hDg ▸ mem_image_of_mem D (mem_sphere.2 heq)))
    obtain ⟨D', hD', hD's, hD'sub⟩ := hD.exists_isDiscMap_of_mapsTo_ball hcontg
      (fun a ha b hb e ↦ hi ha hb (congrArg p (g'.1.injective e))) hinside
    refine ih g' D' hD' (hD's.trans (image_image _ _ _).symm) ?_
    have hsub : {h : deckTransformations p | (D' '' closedBall 0 1 ∩ h.1 '' C).Nonempty} ⊆
        {h : deckTransformations p | (D '' closedBall 0 1 ∩ h.1 '' C).Nonempty} :=
      fun h ⟨v, hv, hvh⟩ ↦ ⟨v, image_mono ball_subset_closedBall (hD'sub hv), hvh⟩
    have hgmem : g ∈ {h : deckTransformations p | (D '' closedBall 0 1 ∩ h.1 '' C).Nonempty} :=
      ⟨D 1, mem_image_of_mem D (by simp), hDg ▸ mem_image_of_mem D (by simp)⟩
    have hgnot : g ∉ {h : deckTransformations p | (D' '' closedBall 0 1 ∩ h.1 '' C).Nonempty} := by
      rintro ⟨v, hv, hvg⟩
      obtain ⟨u, hu, rfl⟩ := hD'sub hv
      obtain ⟨w, hw, e⟩ := hDg.ge hvg
      rw [← hD.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hu) e] at hu
      exact (mem_ball.1 hu).ne (mem_sphere.1 hw)
    exact Nat.lt_succ_iff.1 ((Set.ncard_lt_ncard
      ⟨hsub, fun h ↦ hgnot (h hgmem)⟩ (hfin D hD)).trans_le hn)

end Translates

/-- In a path connected surface a simple closed curve that spans a singular disc bounds an
embedded disc. -/
theorem exists_isDiscMap_of_pathConnected [T2Space X] [PathConnectedSpace X]
    (hX : HasPlaneCharts X) {F : ℂ → X} (hF : ContinuousOn F (closedBall 0 1))
    (hi : InjOn F (sphere 0 1)) :
    ∃ G : ℂ → X, IsDiscMap G ∧ G '' sphere 0 1 = F '' sphere 0 1 := by
  classical
  have := hX.locallyPathConnectedSpace
  obtain ⟨E, _, p, hp, hps, _, _⟩ :=
    exists_simplyConnected_covering hX.exists_nhds_loops_nullhomotopic
  have hE : HasPlaneCharts E := fun y ↦ by
    obtain ⟨φ, hy, hφ⟩ := hp.isLocalHomeomorph y
    obtain ⟨e, he⟩ := hX (p y)
    refine ⟨φ.trans e, hy, ?_⟩
    show φ y ∈ e.source
    rwa [← hφ]
  have : T2Space E := ⟨fun y y' h ↦ by
    by_cases e : p y = p y'
    · exact hp.isSeparatedMap y y' e h
    · obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation e
      exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.continuous, hV.preimage hp.continuous, hyU, hyV,
        hUV.preimage p⟩⟩
  obtain ⟨e₀, he₀⟩ := hps (F 0)
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := by
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    infer_instance
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨L, ⟨-, hL⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun z : closedBall (0 : ℂ) 1 ↦ F z, hF.comp_continuous continuous_subtype_val fun z ↦ z.2⟩
    ⟨0, mem_closedBall_self zero_le_one⟩ e₀ he₀
  let γ : ℂ → E := fun z ↦
    if hz : z ∈ closedBall (0 : ℂ) 1 then L ⟨z, hz⟩ else e₀
  have hγ : ContinuousOn γ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun z ↦ by
      show L z = γ z
      simp only [γ, dif_pos z.2]
  have hγp : ∀ z ∈ closedBall (0 : ℂ) 1, p (γ z) = F z := fun z hz ↦ by
    simp only [γ, dif_pos hz]
    exact congrFun hL ⟨z, hz⟩
  have hpγ : p '' (γ '' sphere 0 1) = F '' sphere 0 1 := by
    rw [image_image]
    exact image_congr fun z hz ↦ hγp z (sphere_subset_closedBall hz)
  have hγi : InjOn (p ∘ γ) (sphere 0 1) := fun z hz w hw e ↦ hi hz hw (by
    simpa [hγp z (sphere_subset_closedBall hz), hγp w (sphere_subset_closedBall hw)] using e)
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_liftableMaps hE
    HasLiftableMaps.of_simplyConnected hγ fun z hz w hw e ↦ hγi hz hw (congrArg p e)
  obtain ⟨g, D, hD, hDs, hDP⟩ := exists_innermost_lift hp hE (hγ.mono sphere_subset_closedBall)
    hγi hG hGs
  set C := γ '' sphere 0 1
  set U := D '' ball 0 1
  have hUo : IsOpen U := hD.isOpen_image_ball hE
  have hUp : IsPreconnected U :=
    (convex_ball _ _).isPreconnected.image _ (hD.continuousOn.mono ball_subset_closedBall)
  have hDsplit : ∀ y ∈ D '' closedBall 0 1, y ∈ U ∨ y ∈ g.1 '' C := by
    rintro _ ⟨u, hu, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall.1 hu) with h | h
    · exact Or.inl (mem_image_of_mem D (mem_ball.2 h))
    · exact Or.inr (hDs ▸ mem_image_of_mem D (mem_sphere.2 h))
  have hrim : ∀ y ∈ g.1 '' C, p y ∈ p '' C := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (g.2 x).symm⟩
  have hinU : ∀ {y}, p y ∈ p '' C → y ∉ U := fun h hy ↦ disjoint_left.1 hDP hy h
  refine ⟨p ∘ D, ⟨hp.continuous.comp_continuousOn hD.continuousOn, fun z hz w hw e ↦ ?_⟩, ?_⟩
  · obtain ⟨h, hh⟩ := exists_deckTransformation_apply_eq hp (e : p (D z) = p (D w))
    replace hh : h.1 (D w) = D z := hh
    by_contra hzw
    have h1 : ∀ y, h.1 y ≠ y := fun y hy ↦ hzw (hD.injOn hz hw (hh.symm.trans (congrFun
      (hp.eq_of_comp_eq h.1.continuous continuous_id (funext h.2) y hy) (D w))))
    rcases hDsplit _ (mem_image_of_mem D hw) with hwU | hwC
    · rcases hDsplit _ (mem_image_of_mem D hz) with hzU | hzC
      · -- the domain and its translate would coincide
        have hpre : ∀ y ∈ U, h.1 y ∈ U := by
          intro y hy
          refine (hUp.image _ h.1.continuous.continuousOn).subset_left_of_subset_union hUo
            hD.isCompact_image.isClosed.isOpen_compl
            (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun v hv ↦ ?_)
            (show (h.1 '' U ∩ U).Nonempty from ⟨D z, ⟨D w, hwU, hh⟩, hzU⟩)
            (mem_image_of_mem _ hy)
          refine (em (v ∈ U)).imp id fun hvU hvc ↦ ?_
          obtain ⟨x, hx, rfl⟩ := hv
          exact hinU (y := x) (by
            rw [← h.2 x]
            exact hrim _ ((hDsplit _ hvc).resolve_left hvU)) hx
        have hgC : g.1 '' C ⊆ closure U := by
          rw [← hDs]
          rintro _ ⟨u, hu, rfl⟩
          exact hD.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hu).le
        have hx : D 1 ∈ g.1 '' C := hDs ▸ mem_image_of_mem D (by simp)
        have hclose : h.1 (D 1) ∈ closure U :=
          closure_mono (image_subset_iff.2
            (show U ⊆ h.1 ⁻¹' U from hpre)) (image_closure_subset_closure_image
            h.1.continuous (mem_image_of_mem _ (hgC hx)))
        have hcl : closure U ⊆ D '' closedBall 0 1 :=
          closure_minimal (image_mono ball_subset_closedBall) hD.isCompact_image.isClosed
        rcases hDsplit _ (hcl hclose) with h' | ⟨x', hx', e'⟩
        · exact hinU ((h.2 _).symm ▸ hrim _ hx) h'
        · obtain ⟨x, hxC, ex⟩ := hx
          obtain ⟨a, ha, rfl⟩ := hx'
          obtain ⟨b, hb, rfl⟩ := hxC
          have hab : a = b := hγi ha hb (by
            have := congrArg p e'
            rwa [g.2, h.2, ← ex, g.2] at this)
          subst hab
          exact h1 _ (e'.symm.trans ex)
      · exact hinU ((h.2 _).symm.trans (congrArg p hh) ▸ hrim _ hzC) hwU
    · rcases hDsplit _ (mem_image_of_mem D hz) with hzU | hzC
      · exact hinU (by rw [show p (D z) = p (D w) from e]; exact hrim _ hwC) hzU
      · obtain ⟨a, ⟨a', ha', rfl⟩, ea⟩ := hzC
        obtain ⟨b, ⟨b', hb', rfl⟩, eb⟩ := hwC
        have hab : a' = b' := hγi ha' hb' (by
          rw [comp_apply, comp_apply, ← g.2 (γ a'), ea, ← g.2 (γ b'), eb]
          exact e)
        subst hab
        exact hzw (hD.injOn hz hw (ea.symm.trans eb))
  · rw [image_comp, hDs, image_image, ← hpγ]
    exact image_congr fun y _ ↦ g.2 y

/-- In a surface without boundary a simple closed curve that spans a singular disc bounds an
embedded disc. -/
theorem exists_isDiscMap_of_injOn_sphere [T2Space X] (hX : HasPlaneCharts X) {F : ℂ → X}
    (hF : ContinuousOn F (closedBall 0 1)) (hi : InjOn F (sphere 0 1)) :
    ∃ G : ℂ → X, IsDiscMap G ∧ G '' sphere 0 1 = F '' sphere 0 1 := by
  classical
  have := hX.locallyPathConnectedSpace
  set Y := connectedComponent (F 0)
  have hYo : IsOpen Y := isOpen_connectedComponent
  have hsub : MapsTo F (closedBall 0 1) Y := fun z hz ↦
    ((convex_closedBall _ _).isPreconnected.image _ hF).subset_connectedComponent
      (mem_image_of_mem F (mem_closedBall_self zero_le_one)) (mem_image_of_mem F hz)
  have : LocallyPathConnectedSpace Y := hYo.locallyPathConnectedSpace
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hY : HasPlaneCharts Y := fun y ↦ by
    obtain ⟨e, he⟩ := hX y
    exact ⟨(hYo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph).trans e,
      by simpa using he⟩
  let y₀ : Y := ⟨F 0, mem_connectedComponent⟩
  let F' : ℂ → Y := fun z ↦
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨F z, hsub hz⟩ else y₀
  have hF' : ∀ z ∈ closedBall (0 : ℂ) 1, (F' z : X) = F z := fun z hz ↦ by
    simp only [F', dif_pos hz]
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_pathConnected hY
    (F := F') (Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hF.congr fun z hz ↦ hF' z hz))
    fun z hz w hw e ↦ hi hz hw (by
      rw [← hF' z (sphere_subset_closedBall hz), e, hF' w (sphere_subset_closedBall hw)])
  refine ⟨fun z ↦ G z, ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
    fun z hz w hw e ↦ hG.injOn hz hw (Subtype.ext e)⟩, ?_⟩
  rw [← image_image (fun y : Y ↦ (y : X)) G, hGs, image_image]
  exact image_congr fun z hz ↦ hF' z (sphere_subset_closedBall hz)

end Canon

end
