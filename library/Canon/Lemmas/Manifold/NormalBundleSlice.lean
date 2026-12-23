import Canon.Geometry.Manifold.QuotientNormalBundle
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The normal bundle of a slice of a product

For smooth manifolds `B` and `N` and a point `c` of `N`, the slice `B × {c}` is a submanifold of
`B × N`, with inclusion `b ↦ (b, c)`. Its tangent subbundle consists of the vectors `(u, 0)`, so
the fibre of its normal bundle over `b` is the tangent space `T_cN` and the total space of the
normal bundle is `B × T_cN`, by `(b, [u, w]) ↦ (b, w)`. This identification is a homeomorphism;
its composite with the quotient map from the pullback of `T(B × N)`, the coordinates `(b, w)`, is
smooth with differential onto at every point, and has the smooth section `(b, w) ↦ (b, (0, w))`.
-/

namespace Manifold.NormalBundleSlice

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (B : Type*) [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] (c : N)

/-- The inclusion `b ↦ (b, c)` of the slice `B × {c}` in `B × N`, as a smooth map. -/
def incl : C^∞⟮I, B; I.prod J, B × N⟯ :=
  ⟨fun b => (b, c), contMDiff_id.prodMk contMDiff_const⟩

/-- The change of coordinates of the tangent bundle of `B × N` between the charts at two points
`(b, c)` and `(b₀, c)` of the slice is the change of coordinates of `TB` on the first entry and
the identity on the second. -/
theorem tangentCoordChange_slice {b b₀ : B} (hb : b ∈ (chartAt H b₀).source) (u : E) (w : F) :
    tangentCoordChange (I.prod J) (b, c) (b₀, c) (b, c) ((u, w) : E × F) =
      ((tangentCoordChange I b b₀ b u, w) : E × F) := by
  have hmem : (b, c) ∈ (extChartAt (I.prod J) (b, c)).source ∩
      (extChartAt (I.prod J) (b₀, c)).source := by
    refine ⟨mem_extChartAt_source _, ?_⟩
    rw [extChartAt_source]
    exact ⟨hb, mem_chart_source G c⟩
  have hT := hasFDerivWithinAt_tangentCoordChange (I := I.prod J) hmem
  have hmem₁ : b ∈ (extChartAt I b).source ∩ (extChartAt I b₀).source := by
    refine ⟨mem_extChartAt_source _, ?_⟩
    rw [extChartAt_source]
    exact hb
  have hT₁ := hasFDerivWithinAt_tangentCoordChange (I := I) hmem₁
  have hp₀ : extChartAt (I.prod J) (b, c) (b, c) = (extChartAt I b b, extChartAt J c c) := by
    rw [extChartAt_prod]
    rfl
  have hrange : range (I.prod J) = range I ×ˢ range J := ModelWithCorners.range_prod
  have huniq : UniqueDiffWithinAt ℝ (range (I.prod J)) (extChartAt (I.prod J) (b, c) (b, c)) :=
    (I.prod J).uniqueDiffOn _ (extChartAt_target_subset_range (b, c)
      (mem_extChartAt_target (b, c)))
  rw [hp₀] at hT huniq
  have hg (p : E × F) :
      (extChartAt (I.prod J) (b₀, c) ∘ (extChartAt (I.prod J) (b, c)).symm) p =
        (extChartAt I b₀ ((extChartAt I b).symm p.1),
          extChartAt J c ((extChartAt J c).symm p.2)) := by
    rw [extChartAt_prod, extChartAt_prod]
    rfl
  -- the first entry
  have h1 : (ContinuousLinearMap.fst ℝ E F).comp
      (tangentCoordChange (I.prod J) (b, c) (b₀, c) (b, c)) =
      (tangentCoordChange I b b₀ b).comp (ContinuousLinearMap.fst ℝ E F) := by
    refine huniq.eq hT.fst ?_
    have hcomp := HasFDerivWithinAt.comp (f := Prod.fst) (extChartAt I b b, extChartAt J c c)
      hT₁ (hasFDerivWithinAt_fst (𝕜 := ℝ) (E := E) (F := F)
        (s := range (I.prod J)) (p := (extChartAt I b b, extChartAt J c c)))
      (fun p hp => by
        rw [hrange] at hp
        exact hp.1)
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p =>
      congrArg Prod.fst (hg p)) (congrArg Prod.fst (hg _))
  -- the second entry
  have h2 : (ContinuousLinearMap.snd ℝ E F).comp
      (tangentCoordChange (I.prod J) (b, c) (b₀, c) (b, c)) =
      ContinuousLinearMap.snd ℝ E F := by
    refine huniq.eq hT.snd ?_
    refine (hasFDerivWithinAt_snd (𝕜 := ℝ) (E := E) (F := F)
      (s := range (I.prod J)) (p := (extChartAt I b b, extChartAt J c c))).congr_of_eventuallyEq
      ?_ ?_
    · have hmem : {p : E × F | p.2 ∈ (extChartAt J c).target} ∈
          𝓝[range (I.prod J)] (extChartAt I b b, extChartAt J c c) := by
        have hsnd : Filter.Tendsto (Prod.snd : E × F → F)
            (𝓝[range (I.prod J)] (extChartAt I b b, extChartAt J c c))
            (𝓝[range J] (extChartAt J c c)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with p hp
          rw [hrange] at hp
          exact hp.2
        exact hsnd (extChartAt_target_mem_nhdsWithin (I := J) c)
      filter_upwards [hmem] with p hp
      exact (congrArg Prod.snd (hg p)).trans ((extChartAt J c).right_inv hp)
    · exact (congrArg Prod.snd (hg _)).trans
        ((extChartAt J c).right_inv (mem_extChartAt_target c))
  refine Prod.ext ?_ ?_
  · exact congrArg (fun A : E × F →L[ℝ] E => A (u, w)) h1
  · exact congrArg (fun A : E × F →L[ℝ] F => A (u, w)) h2

/-- The total space of the pullback of `T(B × N)` to the slice. -/
abbrev PullbackSpace : Type _ :=
  TotalSpace (E × F) (⇑(incl I B J c) *ᵖ (TangentSpace (I.prod J) : B × N → Type _))

/-- The fibre coordinates of a point of the pullback of `T(B × N)` to the slice in the
trivialization at `b₀`: the first entry changes by the change of coordinates of `TB`, the second
is unchanged. -/
theorem trivializationAt_pullback_snd (b₀ : B) (z : PullbackSpace I B J c)
    (hz : z.1 ∈ (chartAt H b₀).source) :
    (trivializationAt (E × F)
      (⇑(incl I B J c) *ᵖ (TangentSpace (I.prod J) : B × N → Type _)) b₀ z).2 =
      ((tangentCoordChange I z.1 b₀ z.1 (z.2 : E × F).1, (z.2 : E × F).2) : E × F) := by
  have h : (trivializationAt (E × F)
      (⇑(incl I B J c) *ᵖ (TangentSpace (I.prod J) : B × N → Type _)) b₀ z).2 =
      (trivializationAt (E × F) (TangentSpace (I.prod J) : B × N → Type _) (b₀, c)
        ⟨(z.1, c), z.2⟩).2 := rfl
  rw [h, TangentBundle.trivializationAt_apply]
  exact tangentCoordChange_slice I B J c hz (z.2 : E × F).1 (z.2 : E × F).2

/-- The second fibre coordinate, the vector of `T_cN`, of a point of the pullback of `T(B × N)`
to the slice. -/
def fibreCoord (z : PullbackSpace I B J c) : F :=
  (z.2 : E × F).2

/-- The second fibre coordinate on the pullback of `T(B × N)` to the slice is smooth. -/
theorem contMDiff_fibreCoord :
    ContMDiff (I.prod 𝓘(ℝ, E × F)) 𝓘(ℝ, F) ∞ (fibreCoord I B J c) := by
  intro z₀
  have h : ContMDiffAt (I.prod 𝓘(ℝ, E × F)) (I.prod 𝓘(ℝ, E × F)) ∞
      (id : PullbackSpace I B J c → _) z₀ := contMDiffAt_id
  rw [contMDiffAt_totalSpace] at h
  have h2 := (ContinuousLinearMap.snd ℝ E F).contMDiff.contMDiffAt.comp z₀ h.2
  refine h2.congr_of_eventuallyEq ?_
  have hopen : {z : PullbackSpace I B J c | z.1 ∈ (chartAt H z₀.1).source} ∈ 𝓝 z₀ :=
    (FiberBundle.continuous_proj (E × F) _).continuousAt.preimage_mem_nhds
      ((chartAt H z₀.1).open_source.mem_nhds (mem_chart_source H z₀.1))
  filter_upwards [hopen] with z hz
  exact (congrArg Prod.snd (trivializationAt_pullback_snd I B J c z₀.1 z hz)).symm

/-- The coordinates `(b, w)` of a point of the pullback of `T(B × N)` to the slice: its point of
`B` and its vector of `T_cN`. -/
def coord (z : PullbackSpace I B J c) : B × F :=
  (z.1, fibreCoord I B J c z)

/-- The coordinates `(b, w)` on the pullback of `T(B × N)` to the slice are smooth. -/
theorem contMDiff_coord :
    ContMDiff (I.prod 𝓘(ℝ, E × F)) (I.prod 𝓘(ℝ, F)) ∞ (coord I B J c) :=
  (contMDiff_proj (⇑(incl I B J c) *ᵖ (TangentSpace (I.prod J) : B × N → Type _))).prodMk
    (contMDiff_fibreCoord I B J c)

/-- The vector `(0, w)` of `T_{(b, c)}(B × N)` over the point `b` of the slice. -/
def sliceMk (p : B × F) : PullbackSpace I B J c :=
  ⟨p.1, ((0 : E), p.2)⟩

/-- The map `(b, w) ↦ (b, (0, w))` to the pullback of `T(B × N)` to the slice is smooth. -/
theorem contMDiff_sliceMk :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E × F)) ∞ (sliceMk I B J c) := by
  intro p₀
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_fst, ?_⟩
  have h : ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, E × F) ∞
      (fun p : B × F => ((0 : E), p.2)) p₀ :=
    (ContinuousLinearMap.inr ℝ E F).contMDiff.contMDiffAt.comp p₀ contMDiffAt_snd
  refine h.congr_of_eventuallyEq ?_
  have hopen : {p : B × F | p.1 ∈ (chartAt H p₀.1).source} ∈ 𝓝 p₀ :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt H p₀.1).open_source.mem_nhds (mem_chart_source H p₀.1))
  filter_upwards [hopen] with p hp
  refine (trivializationAt_pullback_snd I B J c p₀.1 (sliceMk I B J c p) hp).trans ?_
  exact Prod.ext (map_zero _) rfl

/-- The differential of the coordinates `(b, w)` is onto at every point of the pullback of
`T(B × N)` to the slice: through every point there is a local section, with constant first
fibre coordinate in a trivialization. -/
theorem surjective_mfderiv_coord (z : PullbackSpace I B J c) :
    Function.Surjective
      (mfderiv (I.prod 𝓘(ℝ, E × F)) (I.prod 𝓘(ℝ, F)) (coord I B J c) z) := by
  set e := trivializationAt (E × F)
    (⇑(incl I B J c) *ᵖ (TangentSpace (I.prod J) : B × N → Type _)) z.1 with he
  have hz : z ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hb : z.1 ∈ e.baseSet := mem_baseSet_trivializationAt (E × F) _ z.1
  -- the local section through `z` with constant first coordinate in the trivialization
  let s : B × F → PullbackSpace I B J c := fun p =>
    e.toOpenPartialHomeomorph.symm (p.1, ((e z).2.1, p.2))
  have hez : (e z).2 = ((e z).2.1, fibreCoord I B J c z) := by
    have h := congrArg Prod.snd
      (trivializationAt_pullback_snd I B J c z.1 z (mem_chart_source H z.1))
    exact Prod.ext rfl h
  have hsz : s (coord I B J c z) = z := by
    have h1 : (z.1, ((e z).2.1, fibreCoord I B J c z)) = e z := by
      rw [← hez]
      exact Prod.ext (e.coe_fst hz).symm rfl
    change e.toOpenPartialHomeomorph.symm (z.1, ((e z).2.1, fibreCoord I B J c z)) = z
    rw [h1]
    exact e.toOpenPartialHomeomorph.left_inv hz
  have hmem : (z.1, ((e z).2.1, fibreCoord I B J c z)) ∈ e.target := by
    rw [e.target_eq]
    exact ⟨hb, mem_univ _⟩
  have hs : MDifferentiableAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E × F)) s
      (coord I B J c z) := by
    have h1 : ContMDiffAt (I.prod 𝓘(ℝ, E × F)) (I.prod 𝓘(ℝ, E × F)) ∞
        e.toOpenPartialHomeomorph.symm (z.1, ((e z).2.1, fibreCoord I B J c z)) :=
      (e.contMDiffOn_symm (IB := I) (n := ∞)).contMDiffAt (e.open_target.mem_nhds hmem)
    have h2 : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E × F)) ∞
        (fun p : B × F => (p.1, ((e z).2.1, p.2))) (coord I B J c z) :=
      contMDiffAt_fst.prodMk
        ((contMDiffAt_const (c := (e z).2.1)).prodMk_space contMDiffAt_snd)
    exact (h1.comp (coord I B J c z) h2).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt (I.prod 𝓘(ℝ, E × F)) (I.prod 𝓘(ℝ, F)) (coord I B J c)
      (s (coord I B J c z)) :=
    (contMDiff_coord I B J c).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (coord I B J c z) hφ hs
  have hid : (coord I B J c ∘ s) =ᶠ[𝓝 (coord I B J c z)] id := by
    have hopen : {p : B × F | p.1 ∈ e.baseSet} ∈ 𝓝 (coord I B J c z) :=
      continuous_fst.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hb)
    filter_upwards [hopen] with p hp
    have hp' : (p.1, ((e z).2.1, p.2)) ∈ e.target := by
      rw [e.target_eq]
      exact ⟨hp, mem_univ _⟩
    have h1 : (s p).1 = p.1 := e.proj_symm_apply hp'
    have h2 : e (s p) = (p.1, ((e z).2.1, p.2)) := e.toOpenPartialHomeomorph.right_inv hp'
    have hsrc : (s p).1 ∈ (chartAt H z.1).source := by
      have h' : (p.1, c) ∈ (trivializationAt (E × F)
          (TangentSpace (I.prod J) : B × N → Type _) (z.1, c)).baseSet := hp
      rw [TangentBundle.trivializationAt_baseSet] at h'
      rw [h1]
      exact h'.1
    have h3 := congrArg Prod.snd (trivializationAt_pullback_snd I B J c z.1 (s p) hsrc)
    have h4 : (e (s p)).2.2 = fibreCoord I B J c (s p) := h3
    rw [h2] at h4
    exact Prod.ext h1 h4.symm
  rw [hid.mfderiv_eq, mfderiv_id, hsz] at hcomp
  intro v
  exact ⟨mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E × F)) s (coord I B J c z) v,
    (congrArg (fun A : TangentSpace (I.prod 𝓘(ℝ, F)) (coord I B J c z) →L[ℝ] _ => A v)
      hcomp).symm⟩

/-- The tangent subbundle of the slice consists of the vectors `(u, 0)`. -/
theorem mem_tangent_incl (b : B) (v : E × F) :
    v ∈ (quotientNormalBundle I (I.prod J) ⇑(incl I B J c)).1 b ↔ v.2 = 0 := by
  change v ∈ LinearMap.range (mfderiv I (I.prod J) (fun b : B => (b, c)) b).toLinearMap ↔ _
  have hd : mfderiv I (I.prod J) (fun b : B => (b, c)) b =
      (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F) :=
    ((hasMFDerivAt_id b).prodMk (hasMFDerivAt_const c b)).mfderiv
  rw [hd]
  constructor
  · rintro ⟨u', hu'⟩
    exact (congrArg Prod.snd hu').symm
  · intro hw
    exact ⟨v.1, Prod.ext rfl hw.symm⟩

/-- The total space of the normal bundle of the slice. -/
abbrev NormalSpace : Type _ :=
  quotientNormalBundle.Space (I.prod J) ⇑(incl I B J c)
    (quotientNormalBundle I (I.prod J) ⇑(incl I B J c)).1

/-- The vector of `T_cN` of a class of the fibre over `b` of the normal bundle of the slice:
the class of `(u, w)` goes to `w`. -/
def normalCoord (b : B)
    (v : TangentSpace (I.prod J) (incl I B J c b) ⧸
      (quotientNormalBundle I (I.prod J) ⇑(incl I B J c)).1 b) : F :=
  ((quotientNormalBundle I (I.prod J) ⇑(incl I B J c)).1 b).liftQ (LinearMap.snd ℝ E F)
    (fun v hv => LinearMap.mem_ker.2 ((mem_tangent_incl I B J c b v).1 hv)) v

/-- The total space of the normal bundle of the slice `B × {c}` is `B × T_cN`. -/
def spaceHomeomorph : NormalSpace I B J c ≃ₜ B × F where
  toFun p := (p.1, normalCoord I B J c p.1 p.2)
  invFun p := quotientNormalBundle.ofPullback (I.prod J) ⇑(incl I B J c)
    (quotientNormalBundle I (I.prod J) ⇑(incl I B J c)).1 (sliceMk I B J c p)
  left_inv := by
    rintro ⟨b, v⟩
    obtain ⟨⟨u, w⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine (Submodule.Quotient.eq _).2 ?_
    exact (mem_tangent_incl I B J c b _).2 (sub_self w)
  right_inv := fun p => rfl
  continuous_toFun := continuous_coinduced_dom.2 (contMDiff_coord I B J c).continuous
  continuous_invFun :=
    (continuous_coinduced_rng (f := quotientNormalBundle.ofPullback (I.prod J) ⇑(incl I B J c)
      (quotientNormalBundle I (I.prod J) ⇑(incl I B J c)).1)).comp
      (contMDiff_sliceMk I B J c).continuous

/-- The identification of the total space of the normal bundle of the slice with `B × T_cN`
sends the class of `(u, w)` over `b` to `(b, w)`. -/
theorem spaceHomeomorph_mk (b : B) (u : E) (w : F) :
    spaceHomeomorph I B J c (quotientNormalBundle.mk (I.prod J) ⇑(incl I B J c)
      (quotientNormalBundle I (I.prod J) ⇑(incl I B J c)).1 b ((u, w) : E × F)) = (b, w) :=
  rfl

/-- The identification of the total space of the normal bundle of the slice with `B × T_cN`,
after the quotient map from the pullback of `T(B × N)`, is the coordinates `(b, w)`. -/
theorem spaceHomeomorph_comp_ofPullback :
    ⇑(spaceHomeomorph I B J c) ∘ quotientNormalBundle.ofPullback (I.prod J) ⇑(incl I B J c)
      (quotientNormalBundle I (I.prod J) ⇑(incl I B J c)).1 = coord I B J c :=
  rfl

end

end Manifold.NormalBundleSlice
