/-
The boundary curves of a decomposing surface and the bad ones among them.
-/
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.EdgeCrossing
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.LineOrCircle

/-!
# The boundary curves

The boundary curves of a decomposing surface are circles in the boundary of `M`, finitely many.
One is bad when it misses `R₊` or `R₋`; it then lies in the interior of `R₊`, in that of `R₋`, or
in an open annulus, where it is a circle like the suture.  The surface is good when none is bad.

## Main definitions

* `Sutured.GoodSurface.curve S x`: the boundary curve through `x`, as a subset of `M`.
* `Sutured.GoodSurface.badCurves S`: the bad curves.

## Main results

* `Sutured.GoodSurface.finite_badCurves`: there are finitely many.
* `Sutured.GoodSurface.isGood_iff_badCurves_eq_empty`: good is without bad curves.
* `Sutured.GoodSurface.badCurve_position`: where the bad curves lie.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Topology

noncomputable section

namespace Sutured.GoodSurface

attribute [local instance] curveCharts isManifold_curveCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- The point of the surface over the point `x` of its boundary. -/
def curvePoint (x : (𝓡∂ 2).boundary S.Surface) : M :=
  S.tube (x.1, 0)

/-- The boundary curve through `x`, as a subset of `M`. -/
def curve (x : (𝓡∂ 2).boundary S.Surface) : Set M :=
  curvePoint S '' connectedComponent x

/-- The boundary curves that miss `R₊` or `R₋`. -/
def badCurves : Set (Set M) :=
  {C | ∃ x, curve S x = C ∧ ¬((C ∩ γ.rPlus).Nonempty ∧ (C ∩ γ.rMinus).Nonempty)}

theorem isEmbedding_curvePoint : IsEmbedding (curvePoint S) :=
  (S.isDecomposingTube.2.1.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).comp
    IsEmbedding.subtypeVal

theorem range_curvePoint : range (curvePoint S) = S.carrier ∩ (𝓡∂ 3).boundary M := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨mem_image_of_mem S.tube (show ((x.1, (0 : ℝ)) : S.Surface × ℝ).2 = 0 from rfl),
      tube_mem_boundary S x 0⟩
  · rintro ⟨⟨⟨p, r⟩, (hr : r = 0), rfl⟩, hq⟩
    subst hr
    exact ⟨⟨p, (S.isDecomposingTube.2.2.2.1 (p, 0)).1 hq⟩, rfl⟩

theorem compactSpace_boundary : CompactSpace ((𝓡∂ 2).boundary S.Surface) :=
  isCompact_iff_compactSpace.1
    (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact)

theorem t2Space_boundary : T2Space ((𝓡∂ 2).boundary S.Surface) :=
  (isEmbedding_curvePoint S).t2Space

theorem secondCountable_boundary : SecondCountableTopology ((𝓡∂ 2).boundary S.Surface) :=
  have := compactSpace_boundary S
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 1)) _

theorem locallyConnectedSpace_boundary : LocallyConnectedSpace ((𝓡∂ 2).boundary S.Surface) :=
  ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _

/-- Every point of a boundary curve lies in an open arc of it. -/
theorem exists_arc (x : (𝓡∂ 2).boundary S.Surface) :
    ∃ g : ℝ → (𝓡∂ 2).boundary S.Surface, IsOpenEmbedding g ∧ x ∈ range g ∧
      range g ⊆ connectedComponent x := by
  set e := chartAt (EuclideanSpace ℝ (Fin 1)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  let β := OpenPartialHomeomorph.univBall (e x) r
  let ψ : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.trans (PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).symm
  have hβ : IsOpenEmbedding β :=
    β.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hsub : ∀ t, β (ψ t) ∈ e.target := fun t => hball (by
    have := β.map_source (x := ψ t) (by simp [β])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this)
  have he : IsOpenEmbedding (fun y : e.target => e.symm y) :=
    e.symm.isOpenEmbedding_restrict
  have hg : IsOpenEmbedding (fun t => e.symm (β (ψ t))) := by
    have h := hβ.comp ψ.isOpenEmbedding
    exact he.comp (IsOpenEmbedding.of_comp (fun t => (⟨β (ψ t), hsub t⟩ : e.target))
      e.open_target.isOpenEmbedding_subtypeVal h)
  have hmem : x ∈ range fun t => e.symm (β (ψ t)) := by
    refine ⟨ψ.symm 0, ?_⟩
    show e.symm (β (ψ (ψ.symm 0))) = x
    rw [ψ.apply_symm_apply, OpenPartialHomeomorph.univBall_apply_zero]
    exact e.left_inv hx
  exact ⟨_, hg, hmem, (isPreconnected_range hg.continuous).subset_connectedComponent hmem⟩

theorem isOpen_connectedComponent_boundary (x : (𝓡∂ 2).boundary S.Surface) :
    IsOpen (connectedComponent x) :=
  have := locallyConnectedSpace_boundary S
  isOpen_connectedComponent

/-- A boundary curve is a circle. -/
theorem nonempty_homeomorph_curve (x : (𝓡∂ 2).boundary S.Surface) :
    Nonempty (curve S x ≃ₜ Circle) := by
  have := compactSpace_boundary S
  have := t2Space_boundary S
  have := secondCountable_boundary S
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hcpt : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have harc : ∀ y : connectedComponent x, ∃ g : ℝ → connectedComponent x,
      IsOpenEmbedding g ∧ y ∈ range g := by
    intro y
    obtain ⟨g, hg, hy, hsub⟩ := exists_arc S y.1
    have hsub' : range g ⊆ connectedComponent x := by
      rwa [connectedComponent_eq y.2]
    refine ⟨fun t => ⟨g t, hsub' (mem_range_self t)⟩, IsOpenEmbedding.of_comp _
      (isOpen_connectedComponent_boundary S x).isOpenEmbedding_subtypeVal hg, ?_⟩
    obtain ⟨t, ht⟩ := hy
    exact ⟨t, Subtype.ext ht⟩
  rcases OpenArc.nonempty_homeomorph_real_or_circle harc with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have : CompactSpace ℝ := e.compactSpace
    exact absurd ‹CompactSpace ℝ› (not_compactSpace_iff.2 inferInstance)
  · exact ⟨((isEmbedding_curvePoint S).homeomorphImage _).symm.trans e⟩

theorem mem_curve_self (x : (𝓡∂ 2).boundary S.Surface) : curvePoint S x ∈ curve S x :=
  mem_image_of_mem _ mem_connectedComponent

theorem curve_subset (x : (𝓡∂ 2).boundary S.Surface) :
    curve S x ⊆ S.carrier ∩ (𝓡∂ 3).boundary M :=
  range_curvePoint S ▸ image_subset_range _ _

theorem isPreconnected_curve (x : (𝓡∂ 2).boundary S.Surface) : IsPreconnected (curve S x) :=
  isPreconnected_connectedComponent.image _ (isEmbedding_curvePoint S).continuous.continuousOn

theorem isCompact_curve (x : (𝓡∂ 2).boundary S.Surface) : IsCompact (curve S x) :=
  have := compactSpace_boundary S
  isClosed_connectedComponent.isCompact.image (isEmbedding_curvePoint S).continuous

theorem curve_eq_of_mem {x y : (𝓡∂ 2).boundary S.Surface} (h : curvePoint S y ∈ curve S x) :
    curve S y = curve S x := by
  rw [curve, (isEmbedding_curvePoint S).injective.mem_set_image] at h
  rw [curve, curve, connectedComponent_eq h]

/-- A preconnected part of the trace of the surface on the boundary lies in one curve. -/
theorem subset_curve {K : Set M} (hK : IsPreconnected K)
    (hsub : K ⊆ S.carrier ∩ (𝓡∂ 3).boundary M) {x : (𝓡∂ 2).boundary S.Surface}
    (hx : curvePoint S x ∈ K) : K ⊆ curve S x := by
  rw [← range_curvePoint S] at hsub
  rw [← image_preimage_eq_of_subset hsub] at hK ⊢
  refine image_mono (IsPreconnected.subset_connectedComponent
    ((isEmbedding_curvePoint S).isInducing.isPreconnected_image.1 hK) hx)

theorem finite_curves : (range (curve S)).Finite := by
  have := compactSpace_boundary S
  have := locallyConnectedSpace_boundary S
  let f : ConnectedComponents ((𝓡∂ 2).boundary S.Surface) → Set M :=
    Quotient.lift (curve S) fun a b (h : connectedComponent a = connectedComponent b) => by
      rw [curve, curve, h]
  exact (finite_range f).subset fun C ⟨x, hx⟩ => ⟨ConnectedComponents.mk x, hx⟩

theorem finite_badCurves : (badCurves S).Finite :=
  (finite_curves S).subset fun _ ⟨x, hx, _⟩ => ⟨x, hx⟩

/-- The surface is good when it has no bad curve and every component has boundary. -/
theorem isGood_iff_badCurves_eq_empty :
    S.IsGood ↔ (∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty) ∧
      badCurves S = ∅ := by
  have key : ∀ (x : (𝓡∂ 2).boundary S.Surface) (R : Set M),
      (curve S x ∩ R).Nonempty ↔
        ∃ y ∈ connectedComponentIn ((𝓡∂ 2).boundary S.Surface) x.1, S.tube (y, 0) ∈ R := by
    intro x R
    rw [connectedComponentIn_eq_image x.2]
    simp [curve, curvePoint, Set.Nonempty]
  constructor
  · refine fun h => ⟨h.nonempty_boundary, eq_empty_iff_forall_notMem.2 ?_⟩
    rintro C ⟨x, rfl, hbad⟩
    exact hbad ⟨(key x _).2 (h.meets_rPlus _ x.2), (key x _).2 (h.meets_rMinus _ x.2)⟩
  · rintro ⟨hne, hbad⟩
    have h := fun x : (𝓡∂ 2).boundary S.Surface =>
      not_not.1 fun hn => eq_empty_iff_forall_notMem.1 hbad _ ⟨x, rfl, hn⟩
    exact ⟨hne, fun x hx => (key ⟨x, hx⟩ _).1 (h ⟨x, hx⟩).1,
      fun x hx => (key ⟨x, hx⟩ _).1 (h ⟨x, hx⟩).2⟩

/-- A circle in a boundary curve is the whole curve. -/
theorem eq_curve_of_homeomorph_circle {K : Set M} (e : K ≃ₜ Circle)
    {x : (𝓡∂ 2).boundary S.Surface} (hK : K ⊆ curve S x) : K = curve S x := by
  obtain ⟨f⟩ := nonempty_homeomorph_curve S x
  refine hK.antisymm fun q hq => ?_
  have hg : Continuous (fun z => f (inclusion hK (e.symm z))) :=
    f.continuous.comp ((continuous_inclusion hK).comp e.symm.continuous)
  have hi : Injective (fun z => f (inclusion hK (e.symm z))) :=
    f.injective.comp ((inclusion_injective hK).comp e.symm.injective)
  obtain ⟨z, hz⟩ := Circle.surjective_of_continuous_of_injective hg hi (f ⟨q, hq⟩)
  have h : ((e.symm z : K) : M) = q := congrArg Subtype.val (f.injective hz)
  exact h ▸ (e.symm z).2

/-- A boundary curve in `R₊` or in `R₋` misses the annuli. -/
theorem disjoint_annuli_of_subset_surfaceR {x : (𝓡∂ 2).boundary S.Surface}
    (h : curve S x ⊆ γ.rPlus ∨ curve S x ⊆ γ.rMinus) : Disjoint (curve S x) γ.annuli := by
  refine disjoint_left.2 ?_
  rintro q ⟨y, hy, rfl⟩ hA
  obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 hA
  have ht' : t = 1 ∨ t = -1 := by
    rcases h with h | h <;> have := h (mem_image_of_mem _ hy) <;> rw [← he] at this
    · exact Or.inl (le_antisymm ht.2 ((γ.mem_rPlus_iff i _).1 this))
    · exact Or.inr (le_antisymm ((γ.mem_rMinus_iff i _).1 this) ht.1)
  obtain ⟨U, f, hU, hyU, -, -, -, himg, hcol⟩ := exists_edge_coordinate S y ht' he
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (himg _ ((isOpen_connectedComponent_boundary S x).mem_nhds hy))
  have hd : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  obtain ⟨y', ⟨hyU', hy'⟩, hy't⟩ := hball (show t - t * min (ε / 2) 1 ∈ Metric.ball t ε by
    rw [Metric.mem_ball, Real.dist_eq]
    rcases ht' with rfl | rfl <;>
      simp [abs_of_pos hd, (min_le_left (ε / 2) 1).trans_lt (by linarith : ε / 2 < ε)])
  obtain ⟨w, hw⟩ := hcol y' hyU'
  have hin : γ.collar i (w, f y') ∈ curve S x := hw ▸ mem_image_of_mem (curvePoint S) hy'
  rw [hy't] at hin
  have h1 := min_le_right (ε / 2) 1
  rcases h with h | h <;> have hR := h hin <;> have hT := h (mem_image_of_mem _ hy) <;>
    rw [← he] at hT
  · rw [γ.mem_rPlus_iff] at hR hT
    rcases ht' with rfl | rfl <;> simp only at hR hT <;> linarith
  · rw [γ.mem_rMinus_iff] at hR hT
    rcases ht' with rfl | rfl <;> simp only at hR hT <;> linarith

/-- Where a bad curve lies. -/
theorem badCurve_position (hT : γ.tori = ∅) {C : Set M} (hC : C ∈ badCurves S) :
    C ⊆ γ.rPlus \ γ.annuli ∨ C ⊆ γ.rMinus \ γ.annuli ∨
      ∃ i, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∧ IsSutureLikeCircle γ S.tube i C := by
  obtain ⟨x, rfl, hbad⟩ := hC
  by_cases hopen : ∃ i, (curve S x ∩ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}).Nonempty
  · obtain ⟨i, q, hqC, hqA⟩ := hopen
    set T := S.tube '' {p | p.2 = 0} ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
    have hqT : q ∈ T :=
      ⟨(curve_subset S x hqC).1, by
        obtain ⟨p, hp, rfl⟩ := hqA
        exact ⟨p, Ioo_subset_Icc_self hp, rfl⟩⟩
    set K := connectedComponentIn T q with hKdef
    have hKT : K ⊆ T := connectedComponentIn_subset _ _
    have hKC : K ⊆ curve S x := by
      obtain ⟨y, -, rfl⟩ := id hqC
      refine (subset_curve S isPreconnected_connectedComponentIn (fun p hp => ⟨(hKT hp).1, ?_⟩)
        (mem_connectedComponentIn hqT)).trans (curve_eq_of_mem S hqC).subset
      obtain ⟨p', -, rfl⟩ := (hKT hp).2
      exact γ.collar_subset i (mem_range_self p')
    rcases S.isDecomposingTube.2.2.2.2.2.2 i q hqT with ⟨⟨h, z, z', h0, h1⟩, -⟩ | hcirc
    · refine absurd ⟨⟨_, hKC (h 1).2, ?_⟩, ⟨_, hKC (h 0).2, ?_⟩⟩ hbad
      · rw [h1, γ.mem_rPlus_iff]
      · rw [h0, γ.mem_rMinus_iff]
    obtain ⟨e⟩ := hcirc.1
    have hKeq : K = curve S x := eq_curve_of_homeomorph_circle S e hKC
    refine Or.inr (Or.inr ⟨i, fun p hp => ?_, hKeq ▸ hcirc⟩)
    obtain ⟨⟨w, t⟩, ht, rfl⟩ := (hKT (hKeq.symm ▸ hp)).2
    refine ⟨(w, t), ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩, rfl⟩
    all_goals
      obtain ⟨τ, hτ⟩ := Circle.exp_surjective (e ⟨_, hKeq.symm ▸ hp⟩)
      refine notMem_surfaceR_of_path S (a := τ - 1) (b := τ + 1) (τ := τ)
        ⟨by linarith, by linarith⟩ (c := fun s => ((e.symm (Circle.exp s) : K) : M))
        (continuous_subtype_val.comp (e.symm.continuous.comp Circle.exp.continuous)).continuousOn
        (fun s hs s' hs' hss => Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])
          (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs') (e.symm.injective (Subtype.ext hss)))
        (fun s _ => ⟨(hKT (e.symm _).2).1, mem_iUnion.2 ⟨i, (hKT (e.symm _).2).2⟩⟩) ?_
      simp only [hτ, e.symm_apply_apply]
      simp only at h ht
    · exact Or.inr ((γ.mem_rMinus_iff i _).2 (by simp [← h]))
    · exact Or.inl ((γ.mem_rPlus_iff i _).2 (by simp [h]))
  · have hsub : curve S x ⊆ γ.rPlus ∪ γ.rMinus := fun q hq => by
      have := (curve_subset S x hq).2
      rw [γ.boundary_eq, hT, union_empty] at this
      refine this.resolve_right fun hA => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hA
      exact hopen ⟨i, q, hq, hi⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_curve S x) _ _
      γ.isClosed_rPlus γ.isClosed_rMinus hsub
      (by rw [γ.disjoint_rPlus_rMinus.inter_eq, inter_empty]) with h | h
    · exact Or.inl (subset_sdiff.2 ⟨h, disjoint_annuli_of_subset_surfaceR S (Or.inl h)⟩)
    · exact Or.inr (Or.inl (subset_sdiff.2 ⟨h, disjoint_annuli_of_subset_surfaceR S (Or.inr h)⟩))

end Sutured.GoodSurface
