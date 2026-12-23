/-
Lemmas only: the disjoint union of two maps of surfaces.
-/
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscBoundary
import Canon.Lemmas.SingularHomology.ZeroSetClass
import Canon.Lemmas.SkeinCount.BoundaryTurn
import Canon.Lemmas.SkeinCount.Path.Area
import Canon.Lemmas.SkeinCount.UnionTransverse

/-!
# The union of two curves

Two maps of compact Riemann surfaces without nodes give one of the disjoint union.  Its class is the
sum of the two classes, and its components have the areas of those of the two maps.

* `SkeinsOnBranes.NodalMap.HasClass.union`: its class.
* `SkeinsOnBranes.NodalMap.componentArea_union`: its areas.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology AlgebraicTopology CategoryTheory JHolomorphic
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

section FundamentalClass

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- The class of a surface pushed into another along a map of the boundaries. -/
abbrev pushClass (i : C(S, T)) (h : MapsTo i ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary T))
    (z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2) :
    relativeHomology ℤ (univ : Set T) ((𝓡∂ 2).boundary T) (subset_univ _) 2 :=
  (relativeHomology.map ℤ i (subset_univ _) (subset_univ _) (mapsTo_univ _ _) h 2).hom z

/-- A local class of a summand is local in the union at the points of that summand. -/
theorem IsLocallyDisc.restrict_pushClass (i : C(S, T)) (hi : IsOpenEmbedding i)
    (hbd : MapsTo i ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary T))
    (hint : i ⁻¹' (𝓡∂ 2).interior T ⊆ (𝓡∂ 2).interior S)
    (hchart : ∀ a y, chartAt (EuclideanHalfSpace 2) (i a) (i y) =
      chartAt (EuclideanHalfSpace 2) a y)
    {z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2}
    (hz : IsLocallyDisc z) (φ : ℂ → T)
    (h₀ : MapsTo (ContinuousMap.id T) ((𝓡∂ 2).boundary T) ({φ 0}ᶜ : Set T))
    (hφ : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, φ w ∈ range i)
    (hc : ContinuousOn φ (Metric.closedBall 0 1)) (hinj : InjOn φ (Metric.closedBall 0 1))
    (hm : MapsTo φ (Metric.closedBall 0 1) ((𝓡∂ 2).interior T))
    (hd : ∃ r > 0, DifferentiableOn ℂ
      (EuclideanHalfSpace.toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ)
      (Metric.ball 0 r)) :
    (relativeHomology.map ℤ (ContinuousMap.id T) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) h₀ 2).hom (pushClass i hbd z) = discClass ({φ 0}ᶜ : Set T) φ := by
  classical
  obtain ⟨a, ha⟩ := hφ 0 (Metric.mem_closedBall_self zero_le_one)
  let ψ : ℂ → S := fun w => if h : φ w ∈ range i then h.choose else a
  have hψ : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, i (ψ w) = φ w := fun w hw => by
    simp only [ψ, dif_pos (hφ w hw)]
    exact (hφ w hw).choose_spec
  have hψ0 : i (ψ 0) = φ 0 := hψ 0 (Metric.mem_closedBall_self zero_le_one)
  have hcψ : ContinuousOn ψ (Metric.closedBall 0 1) := by
    rw [hi.isInducing.continuousOn_iff]
    exact hc.congr hψ
  have hmψ : MapsTo ψ (Metric.closedBall 0 1) ((𝓡∂ 2).interior S) := fun w hw =>
    hint (by simpa [hψ w hw] using hm hw)
  have hne : MapsTo i ({ψ 0}ᶜ : Set S) ({φ 0}ᶜ : Set T) := fun y hy he =>
    hy (hi.injective (he.trans hψ0.symm))
  have hb : MapsTo (ContinuousMap.id S) ((𝓡∂ 2).boundary S) ({ψ 0}ᶜ : Set S) :=
    fun y hy he => h₀ (hbd hy) ((congrArg i he).trans hψ0)
  obtain ⟨r, hr, hd⟩ := hd
  have key := hz ψ hb hcψ (fun w hw w' hw' he => hinj hw hw' (by rw [← hψ w hw, ← hψ w' hw', he]))
    hmψ ⟨min r 1, lt_min hr one_pos, (hd.mono (Metric.ball_subset_ball (min_le_left _ _))).congr
      fun w hw => by
        have hw' : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (min_le_right _ _) hw)
        simp only [Function.comp_apply]
        rw [← hψ0, ← hψ w hw', hchart]⟩
  have hsph : MapsTo ψ (Metric.sphere 0 1) ({ψ 0}ᶜ : Set S) := fun w hw he =>
    ne_of_mem_of_not_mem hw (by simp) (hinj (Metric.sphere_subset_closedBall hw)
      (Metric.mem_closedBall_self zero_le_one)
      (by rw [← hψ w (Metric.sphere_subset_closedBall hw), he, hψ0]))
  refine Eq.trans ?_ ((map_discClass' i hne hcψ hsph).trans
    (SkeinCount.discClass_congr (i.continuous.comp_continuousOn hcψ) (hne.comp hsph) hψ))
  rw [← key]
  change (relativeHomology.map ℤ i _ _ _ hbd 2 ≫ relativeHomology.map ℤ _ _ _ _ h₀ 2).hom z =
    (relativeHomology.map ℤ _ _ _ _ hb 2 ≫ relativeHomology.map ℤ i _ _ _ hne 2).hom z
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ?_) z
  rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
  exact relativeHomology.map_congr ℤ (ContinuousMap.ext fun _ => rfl) _ _ _ _ _ _ _

/-- The boundary of a summand is in the boundary of the union. -/
theorem mapsTo_boundary_inl : MapsTo (⟨Sum.inl, continuous_inl⟩ : C(S, S ⊕ T))
    ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary (S ⊕ T)) := fun y hy => by
  rw [ModelWithCorners.boundary_disjointUnion]
  exact Or.inl ⟨y, hy, rfl⟩

/-- The boundary of a summand is in the boundary of the union. -/
theorem mapsTo_boundary_inr : MapsTo (⟨Sum.inr, continuous_inr⟩ : C(T, S ⊕ T))
    ((𝓡∂ 2).boundary T) ((𝓡∂ 2).boundary (S ⊕ T)) := fun y hy => by
  rw [ModelWithCorners.boundary_disjointUnion]
  exact Or.inr ⟨y, hy, rfl⟩

/-- Local classes of two surfaces add up to one of their union. -/
theorem IsLocallyDisc.sum
    {z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2}
    {z' : relativeHomology ℤ (univ : Set T) ((𝓡∂ 2).boundary T) (subset_univ _) 2}
    (hz : IsLocallyDisc z) (hz' : IsLocallyDisc z') :
    IsLocallyDisc (pushClass ⟨Sum.inl, continuous_inl⟩ mapsTo_boundary_inl z +
      pushClass ⟨Sum.inr, continuous_inr⟩ mapsTo_boundary_inr z') := by
  intro φ h₀ hc hinj hm hd
  rw [map_add]
  have h0 : ∀ {R : Type} [TopologicalSpace R] {L : Set R} (i : C(R, S ⊕ T))
      (hb : MapsTo i L ((𝓡∂ 2).boundary (S ⊕ T)))
      (z : relativeHomology ℤ (univ : Set R) L (subset_univ _) 2), (∀ y, i y ≠ φ 0) →
      (relativeHomology.map ℤ (ContinuousMap.id _) (subset_univ _) (subset_univ _)
        (mapsTo_univ _ _) h₀ 2).hom ((relativeHomology.map ℤ i (subset_univ _) (subset_univ _)
          (mapsTo_univ _ _) hb 2).hom z) = 0 := fun {R} _ {L} i hb z hne => by
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (relativeHomology.map_comp ℤ i
      (ContinuousMap.id _) (subset_univ _) (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hb
      (mapsTo_univ _ _) h₀ 2)) z).symm.trans ?_
    rw [relativeHomology.map_eq_zero_of_mapsTo ℤ _ _ _ _ _ fun y _ => hne y]
    rfl
  have hball : IsPreconnected (φ '' Metric.closedBall 0 1) :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.image φ hc
  have hdis : Disjoint (range (Sum.inl : S → S ⊕ T)) (range Sum.inr) :=
    isCompl_range_inl_range_inr.disjoint
  have hφ0 : φ 0 ∈ φ '' Metric.closedBall 0 1 := ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  rcases hball.subset_or_subset isOpen_range_inl isOpen_range_inr hdis
    (by rw [range_inl_union_range_inr]; exact subset_univ _) with h | h
  · rw [hz.restrict_pushClass _ IsOpenEmbedding.inl mapsTo_boundary_inl
      (fun y hy => by
        rw [mem_preimage, ModelWithCorners.interior_disjointUnion] at hy
        simpa using hy)
      (fun a y => by simp [ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply]) φ h₀
      (fun w hw => h ⟨w, hw, rfl⟩) hc hinj hm hd,
      h0 _ mapsTo_boundary_inr z' fun y he => hdis.notMem_of_mem_left (h hφ0) ⟨y, he⟩, add_zero]
  · rw [hz'.restrict_pushClass _ IsOpenEmbedding.inr mapsTo_boundary_inr
      (fun y hy => by
        rw [mem_preimage, ModelWithCorners.interior_disjointUnion] at hy
        simpa using hy)
      (fun a y => by simp [ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply]) φ h₀
      (fun w hw => h ⟨w, hw, rfl⟩) hc hinj hm hd,
      h0 _ mapsTo_boundary_inl z fun y he => hdis.notMem_of_mem_left ⟨y, he⟩ (h hφ0), zero_add]

end FundamentalClass

/-- The component of a point in a clopen copy of a space is that in the space. -/
theorem connectedComponent_image {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {i : S → T}
    (hi : IsClosedEmbedding i) (ho : IsOpen (range i)) (p : S) :
    connectedComponent (i p) = i '' connectedComponent p := by
  have hsub : connectedComponent (i p) ⊆ range i :=
    IsClopen.connectedComponent_subset ⟨hi.isClosed_range, ho⟩ ⟨p, rfl⟩
  refine subset_antisymm (fun y hy => ?_) (hi.continuous.image_connectedComponent_subset p)
  obtain ⟨q, rfl⟩ := hsub hy
  refine ⟨q, ?_, rfl⟩
  refine IsPreconnected.subset_connectedComponent (s := i ⁻¹' connectedComponent (i p)) ?_
    mem_connectedComponent hy
  rw [← hi.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
  exact isPreconnected_connectedComponent

namespace NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}

open Classical in
/-- The area of a union over a clopen set is the sum of those of the two maps. -/
theorem integral_union {u v : NodalMap E X} {D : Set (u.carrier ⊕ v.carrier)} (hD : IsClopen D) :
    Manifold.integral (𝓡∂ 2) (u.orientation.sum v.orientation) (fun q => if q ∈ D then
        Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) (Sum.elim u.toFun v.toFun) σ.toFun q else 0) =
      Manifold.integral (𝓡∂ 2) u.orientation (fun q => if Sum.inl q ∈ D then
        Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun q else 0) +
      Manifold.integral (𝓡∂ 2) v.orientation fun q => if Sum.inr q ∈ D then
        Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) v.toFun σ.toFun q else 0 := by
  refine (Manifold.integral_sum_pullback u.orientation v.orientation
    (continuousInCharts_ite (u := u.union v) (σ := σ) hD)).trans ?_
  congr 2 <;> funext q <;> ext w <;> rw [Manifold.pullback_apply]
  · split_ifs
    · refine congrArg (σ.toFun (u.toFun q)) (funext fun i => ?_)
      show mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Sum.elim u.toFun v.toFun) (Sum.inl q) _ = _
      rw [hasMFDerivAt_inl.mfderiv, ← Manifold.mfderiv_comp_inl]
      rfl
    · rfl
  · split_ifs
    · refine congrArg (σ.toFun (v.toFun q)) (funext fun i => ?_)
      show mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Sum.elim u.toFun v.toFun) (Sum.inr q) _ = _
      rw [hasMFDerivAt_inr.mfderiv, ← Manifold.mfderiv_comp_inr]
      rfl
    · rfl

/-- The components of a union have the areas of those of the two maps. -/
theorem componentArea_union {u v : NodalMap E X} (p : u.carrier ⊕ v.carrier) :
    (u.union v).componentArea σ p = Sum.elim (u.componentArea σ) (v.componentArea σ) p := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) (u.union v).carrier
  refine (integral_union isClopen_connectedComponent).trans ?_
  have h0 (w : NodalMap E X) : Manifold.integral (𝓡∂ 2) w.orientation (k := 2) (F := ℝ) 0 = 0 := by
    rw [Manifold.integral, dif_pos finrank_euclideanSpace_fin.symm]
    exact finsum_eq_zero_of_forall_eq_zero fun c => MeasureTheory.integral_eq_zero_of_ae
      (Filter.Eventually.of_forall fun y => smul_zero _)
  cases p with
  | inl p =>
    simp only [connectedComponent_image IsClosedEmbedding.inl isOpen_range_inl, Sum.elim_inl,
      Sum.inl_injective.mem_set_image, mem_image, reduceCtorEq, and_false, exists_false, if_false]
    exact (congrArg _ (h0 v)).trans (add_zero _)
  | inr p =>
    simp only [connectedComponent_image IsClosedEmbedding.inr isOpen_range_inr, Sum.elim_inr,
      Sum.inr_injective.mem_set_image, mem_image, reduceCtorEq, and_false, exists_false, if_false]
    exact (congrArg (· + _) (h0 u)).trans (zero_add _)

variable [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {τ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily τ IM M} {s : ℝ}

/-- **The class of a union** is the sum of the two classes. -/
theorem HasClass.union {u v : NodalMap E X} {A A' : B.RelativeClass} (hu : u.HasClass B s A)
    (hv : v.HasClass B s A') : (u.union v).HasClass B s (A + A') := by
  obtain ⟨z, hz, hd, rfl⟩ := hu
  obtain ⟨z', hz', hd', rfl⟩ := hv
  refine ⟨_, fun p => mapsTo_boundary_union (L := {x | (x, s) ∈ track B.map}) hz hz' (x := p),
    IsLocallyDisc.sum hd hd', ?_⟩
  rw [map_add]
  exact congrArg₂ (· + ·)
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (relativeHomology.map_comp ℤ _ _ _ _ _ (mapsTo_univ _ _) _ (mapsTo_univ _ _) _ 2)) z).symm
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (relativeHomology.map_comp ℤ _ _ _ _ _ (mapsTo_univ _ _) _ (mapsTo_univ _ _) _ 2)) z').symm

/-- **A map with copies of another** is a curve, if no component of either has area zero. -/
theorem exists_curve_add_nsmul {u v : NodalMap E X} {L : Set X}
    (hu : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) L)
    (hv : MapsTo v.toFun ((𝓡∂ 2).boundary v.carrier) L) (hu₀ : ∀ p, u.componentArea σ p ≠ 0)
    (hv₀ : ∀ p, v.componentArea σ p ≠ 0) {A A' : B.RelativeClass} (hA : u.HasClass B s A)
    (hA' : v.HasClass B s A') (m : ℕ) :
    ∃ w : Curve σ L, (∀ p, w.componentArea σ p ≠ 0) ∧ w.HasClass B s (A + m • A') := by
  induction m with
  | zero =>
    exact ⟨{ u.normalisation with
      mapsTo_boundary := hu
      mapsTo_elliptic := fun p hp => absurd hp (Finset.notMem_empty _)
      isStable := fun p hp => absurd hp (hu₀ p) }, hu₀, by rwa [zero_smul, add_zero]⟩
  | succ m ih =>
    obtain ⟨w, hw, hA⟩ := ih
    have h (p) : (w.union v).componentArea σ p ≠ 0 := by
      rw [componentArea_union]
      cases p
      exacts [hw _, hv₀ _]
    exact ⟨{ w.union v with
      mapsTo_boundary := mapsTo_boundary_union w.mapsTo_boundary hv
      mapsTo_elliptic := fun p hp => absurd hp (Finset.notMem_empty _)
      isStable := fun p hp => absurd hp (h p) }, h, by
        rw [succ_nsmul, ← add_assoc]
        exact hA.union hA'⟩

end NodalMap

end SkeinsOnBranes
