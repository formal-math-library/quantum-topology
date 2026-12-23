import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeIndependence

/-!
# Surgery on a graph clasper does not depend on the tubes

Near a component of the associated framed link its plane is, in the glued chart of that half of an
edge, the horizontal plane, so that any two families of tubes of the link share their real annuli
near the cores.

## Main results

* `Canon.GraphClasper.exists_canonicalLink`
* `Canon.GraphClasper.isFramedSurgery_iff_family`
* `Canon.GraphClasper.IsSurgeryLink.isFramedSurgery_iff_of_plane`
* `Canon.GraphClasper.IsSurgeryLink.isFramedSurgery_iff`
-/

noncomputable section

open Set Topology Module Filter
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}

/-- The framing plane is compact. -/
theorem Clasper.isCompact_framingPlane : IsCompact framingPlane := by
  let c : V → (Fin 3 → ℝ) := fun p i => p i
  have hc : Continuous c := continuous_pi fun i => (UnknotTube.contDiff_coord i).continuous
  have h : IsCompact (pi univ ![Icc (-3 : ℝ) 6, Icc (-2) 2, Icc (-2) 2]) :=
    isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  refine (h.image (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ)).of_isClosed_subset ?_ ?_
  · have hslab : IsClosed slab :=
      (isClosed_Icc.preimage (UnknotTube.contDiff_coord 0).continuous).inter
        ((isClosed_Icc.preimage (UnknotTube.contDiff_coord 1).continuous).inter
          (isClosed_Icc.preimage (UnknotTube.contDiff_coord 2).continuous))
    exact hslab.inter ((isClosed_eq (UnknotTube.contDiff_coord 2).continuous continuous_const).inter
      (isClosed_le continuous_const (by fun_prop : Continuous fun p : V => p 0 ^ 2 + p 1 ^ 2)))
  · rintro p ⟨⟨h0, h1, h2⟩, -, -⟩
    refine ⟨c p, fun i _ => ?_, by ext i; simp [c]⟩
    fin_cases i
    exacts [h0, h1, h2]

namespace GraphClasper

variable {G : GraphClasper o} {i : Fin G.numEdges × Bool} {W : Set V}

/-- A point of the oval is the only point of the framing plane which either chart of its half of
an edge carries to the same place. -/
theorem eq_of_plane (hsub : hairpin ⊆ W)
    (hbox : ∀ p ∈ W, -3 < p 0 ∧ |p 1| < 2 ∧ |p 2| < 2 ∧ 1 / 4 < p 0 ^ 2 + p 1 ^ 2) {p₀ : V}
    (hp₀ : p₀ ∈ widen '' roundOval) {h : V} (hh : h ∈ framingPlane) :
    (G.nearChart i h = G.halfChart i p₀ → h = p₀) ∧
      (G.edgeChart i.1 (edgeTurn i.2 h) = G.halfChart i p₀ →
        h = joinMap (G.reversal i) p₀) := by
  have hdom := widen_roundOval_subset hsub hp₀
  have hr : widen.symm p₀ ∈ roundOval := by
    obtain ⟨q, hq, rfl⟩ := hp₀; simpa using hq
  obtain ⟨hs, -, hrad⟩ := hh
  have hmem := Constituent.turn_mem (G.kind (G.attach i).1) (G.attach i).2 hs hrad
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rcases le_or_gt (p₀ 0) 6 with h6 | h6
    · rw [G.halfChart_eq_near i hbox hdom h6] at e
      exact nodeTurn_injective _ ((G.constituentChart_isPositiveEmbeddingOn _).injOn hmem.2
        (G.turn_mem_of_mem i hbox hdom h6).2 e)
    · exfalso
      rw [G.halfChart_eq_far i hbox hdom (by linarith)] at e
      obtain ⟨-, hms⟩ := G.mirror_mem i hbox hdom (by linarith)
      have hm : joinMap (G.reversal i) p₀ ∈ hairpin :=
        (joinMap_mem_hairpin_iff_widen _ (by linarith)).2 hr
      set m := joinMap (G.reversal i) p₀ with hmdef
      have hm4 : m 0 < 4 := by simp [hmdef, joinMap]; linarith
      have hm32 := neg_three_half_le_of_mem hm
      have hin : G.nearChart i h ∈ G.constituentChart (G.attach i).1 ''
          (G.kind (G.attach i).1).region ∩ G.edgeChart i.1 '' edgeRegion :=
        ⟨mem_image_of_mem _ hmem.1, by
          rw [e]; exact mem_image_of_mem _ (mem_iUnion.2 ⟨i.2, mem_image_of_mem _ hms⟩)⟩
      obtain ⟨j, hj, _, ⟨r, hr', rfl⟩, e'⟩ := by
        simpa only [mem_iUnion] using G.inter_subset _ _ hin
      obtain ⟨s, hsj⟩ := G.joined ⟨(G.attach i).1, j⟩
      rw [hsj r hr', e] at e'
      obtain ⟨b, hb⟩ : ∃ b, G.endEquiv ⟨(G.attach i).1, j⟩ = (i.1, b) :=
        ⟨(G.endEquiv ⟨(G.attach i).1, j⟩).2, Prod.ext hj rfl⟩
      rw [hb] at e'
      have e'' := congrArg (fun v : V => v 0)
        ((G.edgeChart_isPositiveEmbeddingOn i.1).injOn (mem_univ _) (mem_univ _) e')
      have h1 := hr'.1.1
      have h2 := hr'.1.2
      have hp10 : m 0 = 10 - p₀ 0 := by simp [hmdef, joinMap]
      cases b <;> cases hi : i.2 <;> simp [edgeTurn, hi, joinMap] at e'' <;> linarith
  · rcases le_or_gt 4 (p₀ 0) with h4 | h4
    · rw [G.halfChart_eq_far i hbox hdom h4] at e
      exact edgeTurn_injective _
        ((G.edgeChart_isPositiveEmbeddingOn _).injOn (mem_univ _) (mem_univ _) e)
    · exfalso
      rw [G.halfChart_eq_near i hbox hdom (by linarith)] at e
      have hW : p₀ ∈ W := hdom.1.resolve_left (by linarith)
      obtain ⟨hp, hpd⟩ := G.turn_mem_of_mem i hbox hdom (by linarith)
      have hin : G.nearChart i p₀ ∈ G.constituentChart (G.attach i).1 ''
          (G.kind (G.attach i).1).region ∩ G.edgeChart i.1 '' edgeRegion :=
        ⟨mem_image_of_mem _ hp, by
          rw [← e]; exact mem_image_of_mem _ (mem_iUnion.2 ⟨i.2, mem_image_of_mem _ hs⟩)⟩
      obtain ⟨j, -, _, ⟨r, hr', rfl⟩, e'⟩ := by
        simpa only [mem_iUnion] using G.inter_subset _ _ hin
      have e'' := (G.constituentChart_isPositiveEmbeddingOn _).injOn
        (Constituent.turn_mem _ _ ⟨⟨by linarith [hr'.1.1], hr'.1.2⟩, hr'.2⟩
          (by nlinarith [hr'.1.1, sq_nonneg (r 1)])).2 hpd e'
      obtain ⟨-, rfl⟩ := turn_joint_eq_turn hr' ⟨(hbox p₀ hW).2.1, (hbox p₀ hW).2.2.1⟩ e''
      linarith [hr'.1.1]

/-- A point of the framing plane that the chart of an edge carries to a component of the
associated link lies on the hairpin. -/
theorem mem_hairpin_of_edgeChart {h : V} (hh : h ∈ framingPlane)
    (hx : G.edgeChart i.1 (edgeTurn i.2 h) ∈ G.halfEdgeImage i hairpin) : h ∈ hairpin := by
  obtain ⟨W, K, -, hsub, hbox, hK, -, -, hS⟩ := G.exists_ovalLink
  rw [← (hS.2 i).2.1] at hx
  obtain ⟨z, hz⟩ := hx
  have hp : K (z, 0) ∈ widen '' roundOval := hK.range_core.subset ⟨z, rfl⟩
  have hr : widen.symm (K (z, 0)) ∈ roundOval := by
    obtain ⟨q, hq, e⟩ := hp; rw [← e]; simpa using hq
  have e := (eq_of_plane hsub hbox hp hh).2 hz.symm
  have h6 := hh.1.1.2
  rw [e] at h6 ⊢
  exact (joinMap_mem_hairpin_iff_widen _ (by simp [joinMap] at h6; linarith)).2 hr

variable [T2Space M] {τ τ' : Fin G.numEdges × Bool → Circle × ℂ → M}

/-- Near its component the real annulus of a tube about the oval in a glued chart contains the
framing plane of that half of an edge. -/
theorem exists_isOpen_framingPlane_subset (hsub : hairpin ⊆ W)
    (hbox : ∀ p ∈ W, -3 < p 0 ∧ |p 1| < 2 ∧ |p 2| < 2 ∧ 1 / 4 < p 0 ^ 2 + p 1 ^ 2)
    {K : Circle × ℂ → V} (hK : IsOrientedTube (standardOrientation 3) (widen '' roundOval) K)
    (hKU : range K ⊆ halfDomain W) (hiff : ∀ q, K q 2 = 0 ↔ q.2.im = 0)
    (i : Fin G.numEdges × Bool) :
    ∃ U : Set M, IsOpen U ∧ G.halfChart i '' (widen '' roundOval) ⊆ U ∧
      U ∩ G.halfEdgeImage i framingPlane ⊆ (G.halfChart i ∘ K) '' {q | q.2.im = 0} := by
  have hOpen : IsOpen (range K) := hK.isOpenEmbedding.isOpen_range
  let k := (G.kind (G.attach i).1).turn (G.attach i).2
  have hk : Continuous k := by
    obtain ⟨L, hL, -⟩ := exists_nodeTurn_linear
      (Fin.castLE (G.kind (G.attach i).1).numEnds_le (G.attach i).2)
    show Continuous (nodeTurn _)
    exact hL ▸ L.continuous
  have hj : Continuous (joinMap (G.reversal i)) := continuous_joinMap _
  -- the parts of the plane away from the tube
  have hnear : IsCompact (G.nearChart i '' (framingPlane \ range K)) := by
    refine (isCompact_framingPlane.diff hOpen).image_of_continuousOn ?_
    refine ContinuousOn.comp (t := (G.kind (G.attach i).1).domain) ?_ hk.continuousOn
      fun p hp => (Constituent.turn_mem _ _ hp.1.1 hp.1.2.2).2
    exact (G.constituentChart_isPositiveEmbeddingOn _).2.1.continuousOn
  have hfar : IsCompact ((fun p => G.edgeChart i.1 (edgeTurn i.2 p)) ''
      (framingPlane \ joinMap (G.reversal i) ⁻¹' range K)) := by
    obtain ⟨L, hL, -⟩ := exists_edgeTurn_linear i.2
    refine (isCompact_framingPlane.diff (hOpen.preimage hj)).image_of_continuousOn ?_
    exact (G.edgeChart_isPositiveEmbeddingOn i.1).2.1.continuousOn.comp
      (hL ▸ L.continuous).continuousOn fun p _ => mem_univ _
  refine ⟨_, (hnear.union hfar).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro _ ⟨p₀, hp₀, rfl⟩
    have hp₀K : p₀ ∈ range K := by
      rw [← hK.range_core] at hp₀
      exact let ⟨z, hz⟩ := hp₀; ⟨_, hz⟩
    rintro (⟨p, ⟨hp, hpK⟩, e⟩ | ⟨p, ⟨hp, hpK⟩, e⟩)
    · exact hpK ((eq_of_plane hsub hbox hp₀ hp).1 e ▸ hp₀K)
    · refine hpK ?_
      rw [(eq_of_plane hsub hbox hp₀ hp).2 e, mem_preimage, joinMap_joinMap]
      exact hp₀K
  rintro x ⟨hC, ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩
  · obtain ⟨q, hq⟩ : p ∈ range K := not_not.1 fun hpK => hC (.inl ⟨p, ⟨hp, hpK⟩, rfl⟩)
    refine ⟨q, (hiff q).1 (hq ▸ hp.2.1), ?_⟩
    show G.halfChart i (K q) = _
    rw [hq, G.halfChart_eq_near i hbox (hKU ⟨q, hq⟩) hp.1.1.2]
    rfl
  · obtain ⟨q, hq⟩ : joinMap (G.reversal i) p ∈ range K :=
      not_not.1 fun hpK => hC (.inr ⟨p, ⟨hp, hpK⟩, rfl⟩)
    refine ⟨q, (hiff q).1 ?_, ?_⟩
    · rw [hq]
      cases hs : G.reversal i <;> simp [joinMap, hp.2.1]
    · show G.halfChart i (K q) = _
      rw [hq, G.halfChart_eq_far i hbox (hKU ⟨q, hq⟩) (by simp [joinMap]; linarith [hp.1.1.2])]
      simp only [farChart, joinMap_joinMap]

/-- A graph clasper has tubes whose real annuli contain, near the cores, those of all tubes
about the components of its link that start in the planes. -/
theorem exists_canonicalLink (G : GraphClasper o) :
    ∃ κ, G.IsSurgeryLink κ ∧ ∀ {τ : Fin G.numEdges × Bool → Circle × ℂ → M},
      (∀ i, IsOrientedTube o (coreCircle (τ i)) (τ i)) →
      (∀ i, coreCircle (τ i) = G.halfEdgeImage i hairpin) →
      (∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ i (z, (t : ℂ)) ∈ G.halfEdgeImage i framingPlane) →
      ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ i (z, (t : ℂ)) ∈ κ i '' {q | q.2.im = 0} := by
  obtain ⟨W, K, -, hsub, hbox, hK, hKU, hiff, hS⟩ := G.exists_ovalLink
  refine ⟨_, hS, fun {τ} hτ hcore hplane i z => ?_⟩
  obtain ⟨U, hU, hoU, hUK⟩ := exists_isOpen_framingPlane_subset hsub hbox hK hKU hiff i
  have hx : τ i (z, 0) ∈ U := hoU <| by
    have : τ i (z, 0) ∈ coreCircle (G.halfChart i ∘ K) :=
      (hS.2 i).2.1.symm ▸ hcore i ▸ ⟨z, rfl⟩
    rw [← hK.range_core, ← range_comp]
    exact this
  have ht : Tendsto (fun t : ℝ => τ i (z, (t : ℂ))) (𝓝 0) (𝓝 (τ i (z, 0))) := by
    have := ((hτ i).isOpenEmbedding.continuous.comp
      (continuous_const.prodMk Complex.continuous_ofReal (f := fun _ : ℝ => z))).tendsto 0
    simpa [Function.comp_def] using this
  filter_upwards [ht.eventually (hU.mem_nhds hx), hplane i z] with t hC htI
  exact hUK ⟨hC, htI⟩

/-- Surgery on two families of tubes about the links of claspers with disjoint regions, with real
annuli starting in the planes, is the same. -/
theorem isFramedSurgery_iff_family {ι : Type*} [Finite ι] {P : ι → GraphClasper o}
    (hd : Pairwise fun a b => Disjoint (P a).region (P b).region)
    {τ τ' : ∀ a, Fin (P a).numEdges × Bool → Circle × ℂ → M}
    (hl : IsFramedLinkTubes o fun c : Σ a, Fin (P a).numEdges × Bool => τ c.1 c.2)
    (hl' : IsFramedLinkTubes o fun c : Σ a, Fin (P a).numEdges × Bool => τ' c.1 c.2)
    (hcore : ∀ a i, coreCircle (τ a i) = (P a).halfEdgeImage i hairpin)
    (hcore' : ∀ a i, coreCircle (τ' a i) = (P a).halfEdgeImage i hairpin)
    (hplane : ∀ a i z, ∀ᶠ t : ℝ in 𝓝 0, τ a i (z, (t : ℂ)) ∈ (P a).halfEdgeImage i framingPlane)
    (hplane' : ∀ a i z, ∀ᶠ t : ℝ in 𝓝 0,
      τ' a i (z, (t : ℂ)) ∈ (P a).halfEdgeImage i framingPlane) :
    IsFramedSurgery o o' (fun c : Σ a, Fin (P a).numEdges × Bool => τ c.1 c.2) ↔
      IsFramedSurgery o o' fun c : Σ a, Fin (P a).numEdges × Bool => τ' c.1 c.2 := by
  choose κ hκ hκτ using fun a => (P a).exists_canonicalLink
  have hlκ : IsFramedLinkTubes o fun c : Σ a, Fin (P a).numEdges × Bool => κ c.1 c.2 := by
    refine ⟨fun c => (hκ c.1).1.tube c.2, ?_, inferInstance⟩
    rintro ⟨a, x⟩ ⟨b, y⟩ hne
    by_cases hab : a = b
    · subst hab
      exact (hκ a).1.disjoint fun e => hne (Sigma.ext rfl (heq_of_eq e))
    · exact (hd hab).mono (((hκ a).2 x).1.trans interior_subset)
        (((hκ b).2 y).1.trans interior_subset)
  exact (hlκ.isFramedSurgery_iff hl (fun c => (hcore c.1 c.2).trans ((hκ c.1).2 c.2).2.1.symm)
    fun c => hκτ c.1 (fun i => hl.tube ⟨c.1, i⟩) (hcore c.1) (hplane c.1) c.2).symm.trans
    (hlκ.isFramedSurgery_iff hl' (fun c => (hcore' c.1 c.2).trans ((hκ c.1).2 c.2).2.1.symm)
      fun c => hκτ c.1 (fun i => hl'.tube ⟨c.1, i⟩) (hcore' c.1) (hplane' c.1) c.2)

/-- Surgery on any tubes about the components of the link of a graph clasper whose real annuli
start in the planes is surgery on the clasper. -/
theorem IsSurgeryLink.isFramedSurgery_iff_of_plane (h : G.IsSurgeryLink τ)
    (hl : IsFramedLinkTubes o τ') (hcore : ∀ i, coreCircle (τ' i) = G.halfEdgeImage i hairpin)
    (hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ' i (z, (t : ℂ)) ∈ G.halfEdgeImage i framingPlane) :
    IsFramedSurgery o o' τ ↔ IsFramedSurgery o o' τ' := by
  obtain ⟨κ, hκ, hκτ⟩ := G.exists_canonicalLink
  exact (hκ.1.isFramedSurgery_iff h.1 (fun i => (h.2 i).2.1.trans (hκ.2 i).2.1.symm)
    (hκτ h.1.tube (fun i => (h.2 i).2.1) fun i z => by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      exact (h.2 i).2.2 z t ht)).symm.trans
    (hκ.1.isFramedSurgery_iff hl (fun i => (hcore i).trans (hκ.2 i).2.1.symm)
      (hκτ hl.tube hcore hplane))

/-- Surgery on a graph clasper does not depend on the choice of the tubes of its link. -/
theorem IsSurgeryLink.isFramedSurgery_iff (h : G.IsSurgeryLink τ) (h' : G.IsSurgeryLink τ') :
    IsFramedSurgery o o' τ ↔ IsFramedSurgery o o' τ' :=
  h.isFramedSurgery_iff_of_plane h'.1 (fun i => (h'.2 i).2.1) fun i z => by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    exact (h'.2 i).2.2 z t ht

end GraphClasper

end Canon
