/-
Which generators of a diagram adapted to a decomposing surface are outer.
-/
import Canon.Lemmas.Sutured.Decomposition.Outer.AdaptedTrajectory
import Canon.Lemmas.Sutured.Decomposition.Outer.SurfaceCrossing
import Canon.Lemmas.Sutured.Decomposition.Outer.SurfaceHomotopy
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique

/-!
# Outer generators of an adapted diagram

Let a decomposing surface be in normal position over a region of a balanced diagram.  The class of
a generator is outer for the surface exactly when none of its points is in the region.  Without
such a point the trajectories of the generator miss the surface, so a field of the class equals the
field of the diagram along it, which is nowhere opposite to a normal.  Otherwise, on a component
that they cross, every crossing has index `-1` for the opposite points of a field of the class,
while a field homotopic to one that is nowhere opposite has index zero there.

## Main results

* `Sutured.BalancedDiagram.isOuter_iff_of_isAdaptedTo`: the criterion.
-/

open Module Set Filter Bundle Manifold AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.BalancedDiagram

private abbrev firstCoord : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- A function that vanishes with positive derivative changes sign from minus to plus. -/
private theorem eventually_sign_of_hasDerivAt {g : ℝ → ℝ} {g' : ℝ} (h : HasDerivAt g g' 0)
    (h0 : g 0 = 0) (hpos : 0 < g') :
    ∀ᶠ τ in 𝓝 0, (τ < 0 → g τ < 0) ∧ (0 < τ → 0 < g τ) := by
  have h1 : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), 0 < slope g 0 τ :=
    (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hpos)
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with τ hτ
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · have h2 := hτ hlt.ne
    rw [slope_def_field, h0, sub_zero, sub_zero, div_pos_iff] at h2
    rcases h2 with h3 | h3
    · linarith [h3.2]
    · exact h3.1
  · have h2 := hτ hgt.ne'
    rw [slope_def_field, h0, sub_zero, sub_zero, div_pos_iff] at h2
    rcases h2 with h3 | h3
    · exact h3.1
    · linarith [h3.2]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- The differential of the height, as covectors. -/
private def heightDifferential (D : BalancedDiagram γ) (q : M) :
    TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ :=
  mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q

/-- The crossing at the time `t` of a trajectory with the surface has index `-1`. -/
private theorem exists_nhd_index_crossing (ha : D.IsAdaptedTo C S) {i j : Fin D.size}
    {c : ℝ → M} {p : D.Surface} (hp : p ∈ interior C.region) (hc : IsMIntegralCurve c D.field)
    (hc0 : c 0 = D.inclusion p) (hbot : Tendsto c atBot (𝓝 (D.lowerZero i)))
    (htop : Tendsto c atTop (𝓝 (D.upperZero j))) (hint : ∀ t, c t ∈ (𝓡∂ 3).interior M)
    (hmono : StrictMono (D.height ∘ c)) {B C₀ : Set M} (hB : IsInteriorBall B)
    (hcB : closure (range c) ⊆ interior B) (hC₀ : IsClosed C₀)
    (hCB : C₀ ∩ interior B ⊆ closure (range c))
    (hzero : ∀ q ∈ interior B, D.field q = 0 → q = D.lowerZero i ∨ q = D.upperZero j)
    {x₀ : S.Surface} {NS : Set M} {ρ : M → S.Surface × ℝ}
    {L : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ}
    (hL : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o NS L)
    (hρc : ContinuousOn ρ NS) (hρl : ∀ p, ρ (S.tube p) = p)
    (hρ : ∀ q ∈ NS, S.tube (ρ q) = q ∧ (ρ q).1 ∈ connectedComponent x₀)
    (hLn : ∀ x ∈ connectedComponent x₀,
      S.tube (x, 0) ∈ NS ∧ ∀ v, L (S.tube (x, 0)) v 0 = S.normalPart x v)
    {ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))} (hν : S.IsPositiveNormal ν)
    {t : ℝ} {x : S.Surface} (hx : x ∈ connectedComponent x₀) (ht : c t = S.tube (x, 0))
    {U : Set M} (hU : U ∈ 𝓝 (c t)) :
    ∃ W : Set M, IsOpen W ∧ c t ∈ W ∧ W ⊆ U ∩ interior B ∧
      ∃ G₀ : Set M, IsOpen G₀ ∧ C₀ ⊆ G₀ ∧ ∀ u, Outer.IsFieldModification G₀ D.field u →
        oppositeIndex finrank_euclideanSpace_fin o W (fun q => (ρ q).2) (S.normalReading L ρ ν)
          (Outer.readField L u) (fun _ => firstCoord) = -1 := by
  obtain ⟨hsm, hfs, -, -, hlow, -⟩ := D.isGradientLike
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  let c' : ℝ → M := fun τ => c (τ + t)
  have hc' : IsMIntegralCurve c' D.field := hc.comp_add t
  have hrange : range c' = range c :=
    Function.Surjective.range_comp (fun s => ⟨s - t, sub_add_cancel s t⟩) c
  have ha' : D.lowerZero i ∈ closure (range c) :=
    mem_closure_of_tendsto hbot (Eventually.of_forall mem_range_self)
  have hBi : ∀ q ∈ interior B, (𝓡∂ 3).IsInteriorPoint q := fun q hq => by
    obtain ⟨Φ, m, r, -, hsub, rfl⟩ := hB.exists_flat
    obtain ⟨z, hz, rfl⟩ := interior_subset hq
    exact isInteriorPoint_of_mem_flat_source (Φ.map_target' (hsub hz))
  have h : Outer.IsSaddleTrajectory D.field D.height (heightDifferential D) (interior B) C₀
      (D.lowerZero i) (D.upperZero j) c' := by
    refine ⟨isOpen_interior, hBi, (hlow i).1, hc', ?_, hcB ha', ?_, ?_, ?_, fun s => ?_, ?_⟩
    · exact hbot.comp (tendsto_atBot_add_const_right _ t tendsto_id)
    · rw [hrange]
      exact subset_closure.trans hcB
    · rw [hrange]
      exact hCB.trans (Manifold.closure_range_subset_insert hcont hbot htop)
    · exact fun s₁ s₂ hs => hmono (by linarith)
    · refine (hmono (show s + t < s + t + 1 by linarith)).trans_le ?_
      exact hmono.monotone.ge_of_tendsto ((hfs.continuous.tendsto _).comp htop) _
    · intro q hq hqa hqb
      exact D.height_deriv_pos (hBi q hq) fun h0 => (hzero q hq h0).elim hqa hqb
  obtain ⟨VB, LB, hVB, hLB⟩ := hB.exists_isPositiveCoordinates (o := o)
    (isPreconnected_range hcont).closure (hcB.trans interior_subset)
  have hc'0 : c' 0 = S.tube (x, 0) := by rw [← ht]; exact congrArg c (zero_add t)
  have hxi : x ∈ (𝓡∂ 2).interior S.Surface := (S.tube_mem_interior_iff x).1 (ht ▸ hint t)
  have hpos : 0 < S.normalPart x (D.field (S.tube (x, 0))) := ha.normalPart_field_pos hxi
  have hder : HasDerivAt (fun τ => (ρ (c' τ)).2) (S.normalPart x (D.field (S.tube (x, 0)))) 0 := by
    refine DecomposingSurface.hasDerivAt_level hρl hxi hc'0 ?_
    have h1 := hc' 0
    rw [hc'0] at h1
    exact h1
  have hdf : Continuous fun q : TangentBundle (𝓡∂ 3) M => heightDifferential D q.1 q.2 := by
    have h1 := Manifold.continuousOn_mfderiv_snd (W := univ) isOpen_univ
      (hfs.of_le (by simp)).contMDiffOn
    rw [preimage_univ] at h1
    exact continuousOn_univ.1 h1
  obtain ⟨hNc, hN0⟩ := DecomposingSurface.continuousOn_normalReading hL hρc hρ hLn hν
  obtain ⟨W, hW, hcW, hWU, hex⟩ := Outer.exists_nhd_oppositeIndex_crossing h hC₀
    hfs.continuous hdf hsm.continuous hL (continuous_snd.comp_continuousOn hρc) hNc hN0
    (by rw [hc'0]; exact (hLn x hx).1) (by rw [hc'0, (hLn x hx).2]; exact hpos)
    (eventually_sign_of_hasDerivAt hder (congrArg Prod.snd ((congrArg ρ hc'0).trans (hρl _))) hpos)
    (fun q hqC hqB hqN h0 => by
      have hqS : q ∈ S.carrier := ⟨ρ q, h0, (hρ q hqN).1⟩
      rcases h.inter_subset ⟨hqC, hqB⟩ with rfl | rfl | ⟨τ, rfl⟩
      · exact absurd hqS
          (ha.notMem_carrier_of_field_eq_zero ((D.isGradientLike.2.2.2.1 _).2 (Or.inl ⟨i, rfl⟩)))
      · exact absurd hqS
          (ha.notMem_carrier_of_field_eq_zero ((D.isGradientLike.2.2.2.1 _).2 (Or.inr ⟨j, rfl⟩)))
      · have := (ha.existsUnique_time hc hc0 hint hp).unique (y₁ := τ + t) (y₂ := t) hqS
          ⟨(x, 0), rfl, ht.symm⟩
        show c (τ + t) = c (0 + t)
        rw [this, zero_add])
    hLB (hrange ▸ subset_closure.trans hVB)
    (U := U ∩ interior B) (by
      rw [show c' 0 = c t from congrArg c (zero_add t)]
      exact inter_mem hU (isOpen_interior.mem_nhds (hcB (subset_closure ⟨t, rfl⟩))))
  exact ⟨W, hW, by simpa [c'] using hcW, fun q hq => (hWU hq).1, hex⟩

/-- **Outer generators.**  For a diagram with a surface in normal position the class of a
generator is outer exactly when no point of the generator is in the region. -/
theorem isOuter_iff_of_isAdaptedTo (ha : D.IsAdaptedTo C S) {x : D.Generator} {s : γ.Spinc}
    (hs : D.IsGeneratorSpinc x s) :
    S.IsOuter s ↔ ∀ p ∈ SymmetricProductSpace.points (x : D.SymProduct), p ∉ C.region := by
  classical
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (x : D.SymProduct)
  obtain ⟨σ, τ, hσ, hτ, -⟩ := D.exists_perm_mem_circles hp
  choose c hc hc0 hbot htop hint hne hmono using fun k => D.exists_trajectory (hσ k) (hτ k)
  have hcont : ∀ k, Continuous (c k) := fun k =>
    continuous_iff_continuousAt.2 fun t => (hc k t).continuousAt
  obtain ⟨-, -, -, hzero, hlow, -⟩ := D.isGradientLike
  have hend : ∀ k, closure (range (c k)) ⊆
      insert (D.lowerZero (σ k)) (insert (D.upperZero (τ k)) (range (c k))) := fun k =>
    Manifold.closure_range_subset_insert (hcont k) (hbot k) (htop k)
  -- the closures of the trajectories meet the surface only at crossings
  have hmeet : ∀ k, ∀ q ∈ closure (range (c k)), q ∈ S.carrier →
      q ∈ range (c k) ∧ p k ∈ interior C.region := fun k q hq hqS => by
    rcases hend k hq with rfl | rfl | ⟨t, rfl⟩
    · exact absurd hqS (ha.notMem_carrier_of_field_eq_zero ((hzero _).2 (Or.inl ⟨_, rfl⟩)))
    · exact absurd hqS (ha.notMem_carrier_of_field_eq_zero ((hzero _).2 (Or.inr ⟨_, rfl⟩)))
    · exact ⟨⟨t, rfl⟩, ha.mem_interior_region (hc k) (hc0 k) (hint k) (hmono k) hqS⟩
  have hcar : IsClosed S.carrier := by
    refine IsCompact.isClosed ?_
    have he : S.carrier = range fun y : S.Surface => S.tube (y, 0) := by
      ext q
      exact ⟨fun ⟨⟨y, t⟩, (ht : t = 0), hq⟩ => ⟨y, by rw [← hq, ht]⟩,
        fun ⟨y, hy⟩ => ⟨(y, 0), rfl, hy⟩⟩
    rw [he]
    exact isCompact_range
      (S.isDecomposingTube.2.1.continuous.comp (continuous_id.prodMk continuous_const))
  refine ⟨fun hout => ?_, fun hno => ?_⟩
  swap
  · -- no point in the region: the field of the diagram along the surface
    obtain ⟨B, hBi, hBc, hBd, v, hv, hvB⟩ := D.exists_balls_of_generator hp hc hc0
      (N := fun _ => S.carrierᶜ) (fun _ => hcar.isOpen_compl) fun k q hq hqS =>
        hno _ (hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
          (interior_subset (hmeet k q hq hqS).2)
    refine ⟨v, hv, (D.existsUnique_isGeneratorSpinc x).unique
      ⟨p, B, c, hp, hBi, hBd, fun k => ⟨hc k, hc0 k, (hBc k).2⟩, v, hv, hvB, rfl⟩ hs,
      S.fibreVelocity, S.isPositiveNormal_fibreVelocity, fun y => ?_⟩
    have hy : S.tube (y, 0) ∉ ⋃ k, B k := fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact (hBc k).1 hk ⟨(y, 0), rfl, rfl⟩
    rw [hvB _ hy]
    exact DecomposingSurface.not_isPositiveMultiple_neg (ha.normalPart_field_nonneg y)
      (S.isPositiveNormal_fibreVelocity.normalPart_pos y)
  -- a point in the region
  intro z hz hzC
  obtain ⟨v, hv, hvs, ν, hν, hopp⟩ := hout
  obtain ⟨k₀, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hp ▸ hz)
  obtain ⟨t₀, ⟨⟨x₀, t⟩, (ht : t = 0), hx₀⟩, -⟩ := ha.existsUnique_time (hc k₀) (hc0 k₀) (hint k₀)
    (ha.mem_interior_of_mem_region (hσ k₀) (hτ k₀) hzC)
  subst ht
  obtain ⟨NS, ρ, L, hL, hρc, hρl, hρ, hLn⟩ :=
    S.exists_surfaceCoordinates (ha.nonempty_boundary x₀)
  set K₀ : Set M := (fun y => S.tube (y, 0)) '' connectedComponent x₀
  have hK₀c : K₀ ⊆ S.carrier := by
    rintro _ ⟨y, -, rfl⟩
    exact ⟨(y, 0), rfl, rfl⟩
  -- a point off the surface in the component of the manifold
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  set y₀ : M := D.lowerZero (σ k₀)
  set Z : Set M := connectedComponent y₀ \ {y₀}
  have hZ : IsOpen Z := isOpen_connectedComponent.sdiff isClosed_singleton
  have hsurf : ∀ y ∈ connectedComponent x₀, S.tube (y, 0) ∈ Z := fun y hy => by
    refine ⟨?_, fun h => ha.notMem_carrier_of_field_eq_zero ((hzero y₀).2 (Or.inl ⟨_, rfl⟩))
      (mem_singleton_iff.1 h ▸ hK₀c ⟨y, hy, rfl⟩)⟩
    have h1 : c k₀ t₀ ∈ connectedComponent y₀ :=
      ((isPreconnected_range (hcont k₀)).closure).subset_connectedComponent
        (mem_closure_of_tendsto (hbot k₀) (Eventually.of_forall mem_range_self))
        (subset_closure ⟨t₀, rfl⟩)
    rw [connectedComponent_eq h1]
    have hK₀p : IsPreconnected K₀ := isPreconnected_connectedComponent.image _
      (S.isDecomposingTube.2.1.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
    exact hK₀p.subset_connectedComponent (x := c k₀ t₀) ⟨x₀, mem_connectedComponent, hx₀⟩
      ⟨y, hy, rfl⟩
  -- the trajectories in disjoint balls
  obtain ⟨B₁, hB₁i, hB₁c, hB₁d, -⟩ := D.exists_balls_of_generator hp hc hc0
    (N := fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  set C₀ : Set M := ⋃ k, closure (range (c k))
  have hC₀ : IsClosed C₀ := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hCB : ∀ k, C₀ ∩ interior (B₁ k) ⊆ closure (range (c k)) := fun k q hq => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hq.1
    by_cases hlk : l = k
    · exact hlk ▸ hl
    · exact absurd (interior_subset hq.2)
        (disjoint_left.1 (hB₁d hlk) (interior_subset ((hB₁c l).2 hl)))
  have hzeros : ∀ k, ∀ q ∈ interior (B₁ k), D.field q = 0 →
      q = D.lowerZero (σ k) ∨ q = D.upperZero (τ k) := fun k q hq h0 => by
    have hqC : q ∈ C₀ := by
      rcases (hzero q).1 h0 with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · refine mem_iUnion.2 ⟨σ.symm n, ?_⟩
        conv => arg 2; rw [← σ.apply_symm_apply n]
        exact mem_closure_of_tendsto (hbot _) (Eventually.of_forall mem_range_self)
      · refine mem_iUnion.2 ⟨τ.symm n, ?_⟩
        conv => arg 2; rw [← τ.apply_symm_apply n]
        exact mem_closure_of_tendsto (htop _) (Eventually.of_forall mem_range_self)
    rcases hend k (hCB k ⟨hqC, hq⟩) with h | h | ⟨r, rfl⟩
    exacts [Or.inl h, Or.inr h, absurd h0 (hne k r)]
  -- the crossings with the component
  let J := {k : Fin D.size // ∃ t, c k t ∈ K₀}
  choose tJ htJ using fun k : J => k.2
  choose xJ hxJ hxJe using htJ
  have hJp : ∀ k : J, p k ∈ interior C.region := fun k =>
    (hmeet k _ (subset_closure ⟨tJ k, rfl⟩) (hK₀c ⟨xJ k, hxJ k, hxJe k⟩)).2
  set W₀ : Set M := NS ∩ (𝓡∂ 3).interior M ∩ Z
  have hWJ : ∀ k : J, ∃ W : Set M, IsOpen W ∧ c k (tJ k) ∈ W ∧ W ⊆ W₀ ∩ interior (B₁ k) ∧
      ∃ G₀ : Set M, IsOpen G₀ ∧ C₀ ⊆ G₀ ∧ ∀ u, Outer.IsFieldModification G₀ D.field u →
        oppositeIndex finrank_euclideanSpace_fin o W (fun q => (ρ q).2) (S.normalReading L ρ ν)
          (Outer.readField L u) (fun _ => firstCoord) = -1 := fun k => by
    refine exists_nhd_index_crossing ha (hJp k) (hc k) (hc0 k) (hbot k) (htop k) (hint k)
      (hmono k) (hB₁i k) (hB₁c k).2 hC₀ (hCB k) (hzeros k) hL hρc hρl hρ hLn hν (hxJ k)
      (hxJe k).symm ?_
    exact ((hL.1.inter (ModelWithCorners.isOpen_interior (I := 𝓡∂ 3) (M := M) (n := ∞)
      (by simp))).inter hZ).mem_nhds (hxJe k ▸ ⟨⟨(hLn _ (hxJ k)).1, hxJe k ▸ hint k (tJ k)⟩,
        hsurf _ (hxJ k)⟩)
  choose W hWo hcW hWsub G hGo hCG hGidx using hWJ
  -- away from the crossings nothing changes
  set Q : Set M := K₀ \ ⋃ k, W k
  have hQ : IsClosed Q := by
    have hK₀ : IsCompact K₀ := isClosed_connectedComponent.isCompact.image
      (S.isDecomposingTube.2.1.continuous.comp (continuous_id.prodMk continuous_const))
    exact hK₀.isClosed.sdiff (isOpen_iUnion hWo)
  set G₁ : Set M := (⋂ k, G k) ∩ Qᶜ
  have hCG₁ : C₀ ⊆ G₁ := fun q hq => ⟨mem_iInter.2 fun k => hCG k hq, fun hqQ => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hq
    obtain ⟨⟨r, rfl⟩, hpl⟩ := hmeet l q hl (hK₀c hqQ.1)
    let k : J := ⟨l, r, hqQ.1⟩
    refine hqQ.2 (mem_iUnion.2 ⟨k, ?_⟩)
    rw [(ha.existsUnique_time (hc l) (hc0 l) (hint l) hpl).unique (hK₀c hqQ.1)
      (hK₀c ⟨xJ k, hxJ k, hxJe k⟩ : c l (tJ k) ∈ S.carrier)]
    exact hcW k⟩
  obtain ⟨B, hBi, hBc, hBd, u, hu, huB⟩ := D.exists_balls_of_generator hp hc hc0
    (N := fun k => interior (B₁ k) ∩ G₁)
    (fun k => isOpen_interior.inter ((isOpen_iInter_of_finite hGo).inter hQ.isOpen_compl))
    fun k => subset_inter (hB₁c k).2 fun q hq => hCG₁ (mem_iUnion.2 ⟨k, hq⟩)
  have hmod : Outer.IsFieldModification G₁ D.field u := ⟨hu.1, hu.2.1, fun q hq =>
    huB q fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact hq ((hBc k).1 hk).2⟩
  have hmk : SuturedManifold.Spinc.mk γ v hv = SuturedManifold.Spinc.mk γ u hu :=
    hvs.trans ((D.existsUnique_isGeneratorSpinc x).unique hs
      ⟨p, B, c, hp, hBi, hBd, fun k => ⟨hc k, hc0 k, (hBc k).2⟩, u, hu, huB, rfl⟩)
  obtain ⟨F, hFc, hF, hF01⟩ :=
    (SuturedManifold.Spinc.mk_eq_mk_iff hv hu).1 hmk y₀ (hlow (σ k₀)).1.1
  obtain ⟨hcomp, hzeroIdx⟩ := DecomposingSurface.oppositeIndex_eq_zero_of_homotopy hv.2.2.2 hL
    hρc hρ hLn hν hv.2.2.1 hopp hZ hsurf hFc hF hF01
  have hsum := oppositeIndex_eq_sum finrank_euclideanSpace_fin o (Finset.univ : Finset J) W hcomp
    (fun k _ => ⟨hWo k, fun q hq => (hWsub k hq).1⟩)
    (fun k _ l _ hkl => disjoint_left.2 fun q hk hl => disjoint_left.1
      (hB₁d fun e => hkl (Subtype.ext e)) (interior_subset (hWsub k hk).2)
      (interior_subset (hWsub l hl).2))
    fun q ⟨hqW, h0, r, hr, he⟩ => by
      by_contra hqU
      obtain ⟨hρq, hρ1⟩ := hρ q hqW.1.1
      have hfoot : S.tube ((ρ q).1, 0) = q := by rwa [← (h0 : (ρ q).2 = 0)]
      have hqQ : q ∈ Q := ⟨⟨(ρ q).1, hρ1, hfoot⟩, by simpa using hqU⟩
      have huq : u q = D.field q := hmod.2.2 q fun h => h.2 hqQ
      have h1 := congrFun he 0
      simp only [Outer.readField, Pi.smul_apply, smul_eq_mul] at h1
      rw [huq] at h1
      have h2 : 0 ≤ L q (D.field q) 0 := by
        rw [← hfoot, (hLn _ hρ1).2]
        exact ha.normalPart_field_nonneg _
      have h3 : 0 < S.normalReading L ρ ν q 0 :=
        (DecomposingSurface.continuousOn_normalReading hL hρc hρ hLn hν).2 q hqW.1.1
      linarith [mul_neg_of_neg_of_pos hr h3]
  rw [hzeroIdx, Finset.sum_congr rfl fun k _ =>
    hGidx k u (hmod.mono fun q hq => mem_iInter.1 hq.1 k)] at hsum
  have : Nonempty J := ⟨⟨k₀, t₀, x₀, mem_connectedComponent, hx₀⟩⟩
  have hcard := Fintype.card_pos (α := J)
  simp only [Finset.sum_const, Finset.card_univ, smul_neg, nsmul_eq_mul, mul_one] at hsum
  omega

end Sutured.BalancedDiagram
