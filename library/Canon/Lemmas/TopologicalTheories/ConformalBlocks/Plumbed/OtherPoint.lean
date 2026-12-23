/-
Plumbed curves exist when one of the glued components has another point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ForgetPoints
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.AllParameters
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve

/-!
# When plumbed curves exist

Every component of a pointed curve has a point.  So an adapted curve is plumbed at `p` and `q` only
if the component of `p` or that of `q` has another point, and then it is plumbed with every
parameter below the square of a radius of disjoint discs.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_isPlumbed_iff`: the criterion.
-/

open BordismB BordismB.MarkedSurface Set Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q g S'} {c : PointedCurve S m} {t δ : ℝ} {c' : PointedCurve S' m}

/-- Every component has a point outside the two closed discs and outside a finite set. -/
theorem IsPlumbingRadius.exists_mem_component (h : c.IsPlumbingRadius p q δ)
    {F : Set S.surface.carrier} (hF : F.Finite) (x : S.surface.carrier) :
    ∃ y ∈ connectedComponent x, y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 δ) ∪
      c.coordPreimage (Sum.inl q) (closedBall 0 δ) ∧ y ∉ F := by
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  set K := connectedComponent x
  have hKo : IsOpen K := isOpen_connectedComponent
  have hKc : IsClosed K := isClosed_connectedComponent
  have himage : ∀ i : PointIndex S m, closedBall 0 δ ⊆ (c.insertion.coord i).target →
      IsCompact (c.coordPreimage i (closedBall 0 δ)) ∧
        ¬ K ⊆ c.coordPreimage i (closedBall 0 δ) := fun i hi => by
    refine ⟨?_, fun hK => ?_⟩
    · rw [show c.coordPreimage i (closedBall 0 δ) = (c.insertion.coord i).symm '' closedBall 0 δ
        from ((c.insertion.coord i).symm_image_eq_source_inter_preimage hi).symm]
      exact (isCompact_closedBall (0 : ℂ) δ).image_of_continuousOn
        ((c.insertion.coord i).continuousOn_symm.mono hi)
    · have hKs : K ⊆ (c.insertion.coord i).source := fun y hy => (hK hy).1
      have ho : IsOpen ((c.insertion.coord i) '' K) :=
        (c.insertion.coord i).isOpen_image_of_subset_source hKo hKs
      have hc : IsCompact ((c.insertion.coord i) '' K) :=
        hKc.isCompact.image_of_continuousOn ((c.insertion.coord i).continuousOn.mono hKs)
      have hu := IsClopen.eq_univ ⟨hc.isClosed, ho⟩ ⟨_, mem_image_of_mem _ mem_connectedComponent⟩
      exact noncompact_univ ℂ (hu ▸ hc)
  obtain ⟨hcp, hnp⟩ := himage (Sum.inl p) h.2.1
  obtain ⟨hcq, hnq⟩ := himage (Sum.inl q) h.2.2.1
  set Dp := c.coordPreimage (Sum.inl p) (closedBall 0 δ)
  set Dq := c.coordPreimage (Sum.inl q) (closedBall 0 δ)
  have hO : IsOpen (K \ (Dp ∪ Dq)) := hKo.sdiff (hcp.isClosed.union hcq.isClosed)
  obtain ⟨y, hy⟩ : (K \ (Dp ∪ Dq)).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    exact (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponent Dp Dq
      hcp.isClosed hcq.isClosed hne (by rw [h.2.2.2.1.inter_eq, inter_empty])).elim hnp hnq
  have hinf : (K \ (Dp ∪ Dq)).Infinite := by
    let e := chartAt (EuclideanSpace ℝ (Fin 2)) y
    have hye : y ∈ e.source := mem_chart_source _ y
    have : (𝓝[≠] (e y)).NeBot := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 2)) _
    have hn : e '' (e.source ∩ (K \ (Dp ∪ Dq))) ∈ 𝓝 (e y) :=
      (e.isOpen_image_of_subset_source (e.open_source.inter hO) inter_subset_left).mem_nhds
        ⟨y, ⟨hye, hy⟩, rfl⟩
    exact (infinite_of_mem_nhds (e y) hn).of_image e |>.mono inter_subset_right
  obtain ⟨z, hz, hzF⟩ := (hinf.sdiff hF).nonempty
  exact ⟨z, hz.1, hz.2, hzF⟩

/-- The curve extends by further points on every component which leave the discs free. -/
theorem IsPlumbingRadius.exists_extension (h : c.IsPlumbingRadius p q δ) :
    ∃ (n : ℕ) (c₁ : PointedCurve S (m + n)), c₁.complexStructure = c.complexStructure ∧
      (∀ i : PointIndex S m, c₁.coord (i.map id (Fin.castAddEmb n)) = c.coord i ∧
        c₁.coordDomain (i.map id (Fin.castAddEmb n)) = c.coordDomain i ∧
        c₁.point (i.map id (Fin.castAddEmb n)) = c.point i) ∧
      (∀ r, c₁.IsPlumbingRadius p q r → c.IsPlumbingRadius p q r) ∧ c₁.IsPlumbingRadius p q δ ∧
      ∀ x, ∃ k, c₁.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x := by
  classical
  have := S.surface.finite_connectedComponents
  have := Fintype.ofFinite (ConnectedComponents S.surface.carrier)
  choose y hy hyD hyF using h.exists_mem_component (finite_range c.point)
  let E := Fintype.equivFin (ConnectedComponents S.surface.carrier)
  let b : ConnectedComponents S.surface.carrier → S.surface.carrier := fun K =>
    (ConnectedComponents.surjective_coe K).choose
  have hb : ∀ K, (b K : ConnectedComponents S.surface.carrier) = K := fun K =>
    (ConnectedComponents.surjective_coe K).choose_spec
  have hyb : ∀ K, (y (b K) : ConnectedComponents S.surface.carrier) = K := fun K =>
    (ConnectedComponents.coe_eq_coe'.2 (hy (b K))).trans (hb K)
  let x : Fin (Fintype.card (ConnectedComponents S.surface.carrier)) ↪ S.surface.carrier :=
    ⟨fun k => y (b (E.symm k)), fun k k' e => E.symm.injective
      ((hyb _).symm.trans ((congrArg _ e).trans (hyb _)))⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  choose f hf hfmem hf0 _ using fun k => c.complexStructure.exists_coordinate (x k) (v := v) hv
  obtain ⟨c₁, hC, hext, hold, hnew⟩ :=
    c.exists_extension_coord x (fun k => hyF _) hf hfmem hf0
  have hpre : ∀ (i : PointIndex S m) (U : Set ℂ),
      c₁.coordPreimage (i.map id (Fin.castAddEmb _)) U = c.coordPreimage i U := fun i U => by
    rw [coordPreimage, coordPreimage, (hold i).1, (hold i).2]
  have htarget : ∀ i : PointIndex S m, (c₁.insertion.coord (i.map id (Fin.castAddEmb _))).target =
      (c.insertion.coord i).target := fun i => by
    rw [← OpenPartialHomeomorph.image_source_eq_target,
      ← OpenPartialHomeomorph.image_source_eq_target]
    exact congrArg₂ Set.image (hold i).1 (hold i).2
  have hp := hpre (Sum.inl p)
  have hq := hpre (Sum.inl q)
  refine ⟨_, c₁, hC, fun i => ⟨(hold i).1, (hold i).2, (hext.2 i).1⟩, fun r hr => ⟨hr.1,
      (htarget (Sum.inl p)) ▸ hr.2.1, (htarget (Sum.inl q)) ▸ hr.2.2.1, ?_, fun i hip hiq => ?_⟩,
    ⟨h.1, (htarget (Sum.inl p)).symm ▸ h.2.1, (htarget (Sum.inl q)).symm ▸ h.2.2.1, ?_, ?_⟩,
    fun x' => ⟨Fin.natAdd m (E x'), ?_⟩⟩
  · rw [← hp, ← hq]
    exact hr.2.2.2.1
  · rw [← hp, ← hq, ← (hext.2 i).1]
    refine hr.2.2.2.2 _ (fun e => hip ?_) fun e => hiq ?_ <;> rcases i with x' | k
    exacts [congrArg Sum.inl (Sum.inl_injective e), absurd e Sum.inr_ne_inl,
      congrArg Sum.inl (Sum.inl_injective e), absurd e Sum.inr_ne_inl]
  · have h1 := h.2.2.2.1
    rw [← hp, ← hq] at h1
    exact h1
  · have hold' : ∀ i : PointIndex S m, i ≠ Sum.inl p → i ≠ Sum.inl q →
        c₁.point (i.map id (Fin.castAddEmb _)) ∉ c₁.coordPreimage (Sum.inl p) (closedBall 0 δ) ∪
          c₁.coordPreimage (Sum.inl q) (closedBall 0 δ) := fun i hip hiq => by
      have h1 := h.2.2.2.2 i hip hiq
      rw [← hp, ← hq, ← (hext.2 i).1] at h1
      exact h1
    rintro (x' | k) hip hiq
    · exact hold' (Sum.inl x') (fun e => hip (congrArg Sum.inl (Sum.inl_injective e)))
        fun e => hiq (congrArg Sum.inl (Sum.inl_injective e))
    · induction k using Fin.addCases with
      | left k => exact hold' (Sum.inr k) Sum.inr_ne_inl Sum.inr_ne_inl
      | right k =>
        have h1 := hyD (b (E.symm k))
        rw [← hp, ← hq] at h1
        rw [(hnew k).1]
        exact h1
  · rw [(hnew _).1]
    refine ConnectedComponents.coe_eq_coe'.1 ?_
    show (y (b (E.symm (E x'))) : ConnectedComponents S.surface.carrier) = x'
    rw [E.symm_apply_apply, hyb]

/-- The collapse of a curve over the components of `p` and `q` is clopen, so a plumbed curve has a
point there, over another point of the old curve. -/
theorem exists_point_mem_of_glueing (G : S.Glueing p q g S') (c' : PointedCurve S' m)
    (hpt : ∀ i, G.collapse (c'.point i) = c.point (glueingPointIndex G i)) :
    ∃ i, i ≠ Sum.inl p ∧ i ≠ Sum.inl q ∧ c.point i ∈
      connectedComponent (p : S.surface.carrier) ∪ connectedComponent (q : S.surface.carrier) := by
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  set T := connectedComponent (p : S.surface.carrier) ∪ connectedComponent (q : S.surface.carrier)
  have hpT : (p : S.surface.carrier) ∈ T := Or.inl mem_connectedComponent
  have hqT : (q : S.surface.carrier) ∈ T := Or.inr mem_connectedComponent
  have hT : IsClopen T := ⟨isClosed_connectedComponent.union isClosed_connectedComponent,
    isOpen_connectedComponent.union isOpen_connectedComponent⟩
  have hpre : ∀ V : Set S.surface.carrier, IsOpen V → ((p : S.surface.carrier) ∈ V ↔
      (q : S.surface.carrier) ∈ V) → IsOpen (G.collapse ⁻¹' V) := fun V hV h =>
    (isOpen_preimage_collapse G (T := Prod.snd ⁻¹' V) (hV.preimage continuous_snd)
      fun _ => h).preimage (f := fun y => ((0 : ℝ), y)) (by fun_prop)
  have hC : IsClopen (G.collapse ⁻¹' T) := ⟨⟨hpre _ hT.compl.isOpen
    (iff_of_false (fun h => h hpT) fun h => h hqT)⟩, hpre _ hT.isOpen (iff_of_true hpT hqT)⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  let y := G.seam (rayOfNeZero ℝ v hv)
  have hy : y ∈ G.collapse ⁻¹' T := by
    rw [mem_preimage, (G.mem_range_seam_iff y).1 (mem_range_self _)]
    exact hpT
  obtain ⟨i, hi⟩ := c'.exists_point_mem y
  have h1 : G.collapse (c'.point i) ∈ T := hC.connectedComponent_subset hy hi
  exact ⟨_, (glueingPointIndex_ne G i).1, (glueingPointIndex_ne G i).2, hpt i ▸ h1⟩

/-- **The two glued components become one** in a plumbed curve. -/
theorem IsPlumbed.mem_connectedComponent (hpl : IsPlumbed G c t c') {y z : S'.surface.carrier}
    (hyT : G.collapse y ∈
      connectedComponent (p : S.surface.carrier) ∪ connectedComponent (q : S.surface.carrier))
    (hzT : G.collapse z ∈
      connectedComponent (p : S.surface.carrier) ∪ connectedComponent (q : S.surface.carrier)) :
    z ∈ connectedComponent y := by
  obtain ⟨ht, δ, ρ, hrad, hρ0, hρδ, -, hdata⟩ := hpl.exists_data
  obtain ⟨w, -, ⟨hbij, hw⟩, -, -, -, -⟩ := hdata δ ρ le_rfl le_rfl hρδ hrad
  have hδ0 : 0 < δ := hrad.1
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  set s := G.seam (rayOfNeZero ℝ v hv)
  have hs : G.collapse s = p := (G.mem_range_seam_iff s).1 (mem_range_self _)
  have : Nonempty S'.surface.carrier := ⟨s⟩
  obtain ⟨e, hes, het, -⟩ :=
    exists_bandChart c'.complexStructure (isOpen_band G c hδ0) hbij hw
  have hB : IsPreconnected e.source := by
    rw [← e.symm_image_target_eq_source, het]
    exact (isPreconnected_setOf_norm (div_pos ht hδ0) hδ0).image _ (het ▸ e.continuousOn_symm)
  rw [hes] at hB
  obtain ⟨b, -, hbq, hbz⟩ := hrad.exists_collapse_right G (z := ((δ / 2 : ℝ) : ℂ))
    (by exact_mod_cast (half_pos hδ0).ne')
    (by rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hδ0).le]; linarith)
  have hbD : G.collapse b ∈ c.coordPreimage (Sum.inl q) (ball 0 δ) := ⟨hbq, by
    rw [mem_preimage, hbz, mem_ball_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hδ0).le]
    linarith⟩
  have hsB : s ∈ G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ)) := by
    rw [mem_preimage, hs]
    exact Or.inl (c.marked_mem_coordPreimage p (mem_ball_self hδ0))
  have hbs : b ∈ connectedComponent s := hB.subset_connectedComponent hsB (Or.inr hbD)
  have hbq' : G.collapse b ∈ connectedComponent (q : S.surface.carrier) := by
    have hsub : ball (0 : ℂ) δ ⊆ (c.insertion.coord (Sum.inl q)).target :=
      ball_subset_closedBall.trans hrad.2.2.1
    have h : IsPreconnected (c.coordPreimage (Sum.inl q) (ball 0 δ)) := by
      rw [show c.coordPreimage (Sum.inl q) (ball 0 δ) = (c.insertion.coord _).symm '' ball 0 δ
        from ((c.insertion.coord _).symm_image_eq_source_inter_preimage hsub).symm]
      exact (convex_ball _ _).isPreconnected.image _
        ((c.insertion.coord _).continuousOn_symm.mono hsub)
    exact h.subset_connectedComponent (c.marked_mem_coordPreimage q (mem_ball_self hδ0)) hbD
  have key : ∀ y, G.collapse y ∈ connectedComponent (p : S.surface.carrier) ∪
      connectedComponent (q : S.surface.carrier) → y ∈ connectedComponent s := fun y hy => by
    by_cases hys : y ∈ range G.seam
    · exact (isPreconnected_range_seam G).subset_connectedComponent (mem_range_self _) hys
    rcases hy with hy | hy
    · exact mem_connectedComponent_of_collapse G hys (hs.symm ▸ hy)
    · rw [connectedComponent_eq hbs]
      exact mem_connectedComponent_of_collapse G hys (connectedComponent_eq hbq' ▸ hy)
  rw [← connectedComponent_eq (key y hyT)]
  exact key z hzT

/-- **When plumbed curves exist**: for a parameter below the square of a radius of disjoint discs,
an adapted curve is plumbed if and only if the component of `p` or that of `q` has a point other
than these two. -/
theorem exists_isPlumbed_iff (G : S.Glueing p q g S') (hc : c.IsAdapted g)
    (hδ : c.IsPlumbingRadius p q δ) (ht : 0 < t) (htδ : t < δ ^ 2) :
    (∃ c' : PointedCurve S' m, IsPlumbed G c t c') ↔
      ∃ i, i ≠ Sum.inl p ∧ i ≠ Sum.inl q ∧ c.point i ∈
        connectedComponent (p : S.surface.carrier) ∪
          connectedComponent (q : S.surface.carrier) := by
  refine ⟨fun ⟨c', h⟩ => exists_point_mem_of_glueing G c' fun i => (h.point_spec i).2.1,
    fun ⟨i₀, hip, hiq, hi₀⟩ => ?_⟩
  obtain ⟨n, c₁, hC, hold, hback, hδ₁, hp₁⟩ := hδ.exists_extension
  have hcoord : ∀ x : S.points, c₁.coord (Sum.inl x) = c.coord (Sum.inl x) := fun x =>
    (hold (Sum.inl x)).1
  have hpre : ∀ (x : S.points) (U : Set ℂ),
      c₁.coordPreimage (Sum.inl x) U = c.coordPreimage (Sum.inl x) U := fun x U => by
    rw [coordPreimage, coordPreimage, hcoord]
    exact congrArg (· ∩ _) (hold (Sum.inl x)).2.1
  obtain ⟨c₂, h₂⟩ := exists_isPlumbed G
    (fun v hv v' hv' h => by rw [hcoord, hcoord]; exact hc v hv v' hv' h) hp₁ hδ₁ ht htδ
  -- the points of the larger plumbed curve which remain
  have hpt : ∀ i : PointIndex S' m, c₂.point (i.map id (Fin.castAddEmb n)) ∉ range G.seam ∧
      G.collapse (c₂.point (i.map id (Fin.castAddEmb n))) = c.point (glueingPointIndex G i) :=
    fun i => by
      obtain ⟨h1, h2, -⟩ := h₂.point_spec (i.map id (Fin.castAddEmb n))
      refine ⟨h1, h2.trans ?_⟩
      rw [← (hold _).2.2]
      rcases i with y | k <;> rfl
  have hkeep : ∀ x : S'.surface.carrier, ∃ i : PointIndex S' m,
      c₂.point (i.map id (Fin.castAddEmb n)) ∈ connectedComponent x := fun x => by
    by_cases hx : G.collapse x ∈ connectedComponent (p : S.surface.carrier) ∪
        connectedComponent (q : S.surface.carrier)
    · obtain ⟨j, rfl⟩ := exists_glueingPointIndex_eq G hip hiq
      exact ⟨j, h₂.mem_connectedComponent hx ((hpt j).2 ▸ hi₀)⟩
    · obtain ⟨i, hi⟩ := c.exists_point_mem (G.collapse x)
      have hne : ∀ r : S.points, G.collapse x ∉ connectedComponent (r : S.surface.carrier) →
          i ≠ Sum.inl r := by
        rintro r hr rfl
        rw [c.point_inl] at hi
        exact hr (connectedComponent_eq (α := S.surface.carrier) hi ▸ mem_connectedComponent)
      obtain ⟨j, rfl⟩ := exists_glueingPointIndex_eq G (hne p fun h => hx (Or.inl h))
        (hne q fun h => hx (Or.inr h))
      exact ⟨j, mem_connectedComponent_of_collapse G (hpt j).1 ((hpt j).2 ▸ hi)⟩
  obtain ⟨-, r, ρ, w, hρ, hr, hhol, hband, hcp, hcq, hslit, hseam, hinl, hinr⟩ := h₂
  simp only [hpre, hcoord] at hhol hband hcp hcq hslit hseam hinl
  rw [hC] at hhol
  exact ⟨c₂.keepPoints (Fin.castAddEmb n) hkeep, ht, r, ρ, w, hρ, hback r hr, hhol, hband, hcp, hcq,
    hslit, hseam, hinl, fun k => ⟨(hpt (Sum.inr k)).1, (hpt (Sum.inr k)).2,
      (hinr (Fin.castAdd n k)).2.2.trans (.of_eq (congrArg (· ∘ _) (hold (Sum.inr k)).1))⟩⟩

end FarTopology.ConformalBlocks.PointedCurve

end
