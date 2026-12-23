/-
Maps of manifolds without boundary into the boundary of a manifold, and their orientation.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Manifold.OrientedBoundary

/-!
# Maps into the boundary

A map into the boundary of a manifold modelled on a half-space, with restricted charts, is smooth
as soon as it is smooth as a map into the manifold.  A map of boundaries which is covered, near a
point, by a map that preserves orientation at that point preserves the boundary orientations
there.

## Main results

* `Manifold.contMDiffWithinAt_boundary_iff`
* `Manifold.Orientation.IsBoundary.preservesAt_of_comp_eventuallyEq`
-/

open scoped Manifold Topology ContDiff
open Module Set Filter Function Manifold.BoundaryStatement Manifold.BoundaryChartChange

noncomputable section

namespace Manifold

/-- A map into the boundary, with restricted charts, is smooth exactly when it is smooth as a map
into the manifold. -/
theorem contMDiffWithinAt_boundary_iff {m : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    [cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W)]
    (hcs : ChartsRestrict (n := m + 1) cs) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
    [ChartedSpace G N] {f : N → (𝓡∂ (m + 1)).boundary W} {s : Set N} {x : N} :
    ContMDiffWithinAt I (𝓡 m) ∞ f s x ↔
      ContMDiffWithinAt I (𝓡∂ (m + 1)) ∞ (fun y => (f y : W)) s x := by
  have hval : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞
      (Subtype.val : (𝓡∂ (m + 1)).boundary W → W) :=
    BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs
  refine ⟨fun h => (hval (f x)).comp_contMDiffWithinAt x h, fun h => ?_⟩
  rw [contMDiffWithinAt_iff_target] at h ⊢
  have hcont : ContinuousWithinAt f s x :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousWithinAt_iff.2 h.1
  refine ⟨hcont, ?_⟩
  have hsrc : ∀ᶠ y in 𝓝[s] x, f y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) (f x)).source :=
    hcont.eventually ((chartAt _ (f x)).open_source.mem_nhds (mem_chart_source _ (f x)))
  let D : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) := dropZero (m + 1)
  have hd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      D := by
    exact (dropZeroL (m + 1)).contDiff.contMDiff
  refine ((hd _).comp_contMDiffWithinAt x h.2).congr_of_eventuallyEq ?_
    ((hcs.1 (f x)).2 (f x) (cs.mem_chart_source (f x)))
  filter_upwards [hsrc] with y hy
  exact (hcs.1 (f x)).2 (f y) hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H₂ N'] [IsManifold I₂ 1 N']

/-- **Boundary orientations at a point.**  If a map `φ` of boundaries is covered near `x` by a
map `π` which preserves orientation at the image of `x`, then `φ` preserves the boundary
orientations at `x`. -/
theorem Orientation.IsBoundary.preservesAt_of_comp_eventuallyEq [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ E']
    {oV : Orientation I M} {oW : Orientation J W} {oN : Orientation I₁ N}
    {oN' : Orientation I₂ N'} {i : N → M} {j : N' → W} (h : oN.IsBoundary i oV)
    (h' : oN'.IsBoundary j oW) {π : M → W} {φ : N → N'} {x : N}
    (hπ : MDifferentiableAt I J π (i x)) (ho : oV.PreservesAt oW π (i x))
    (hφ : MDifferentiableAt I₁ I₂ φ x) (he : π ∘ i =ᶠ[𝓝 x] j ∘ φ) :
    oN.PreservesAt oN' φ x := by
  obtain ⟨hic, -, hrange, hinj, hd, hor⟩ := h
  obtain ⟨hjc, -, hrange', -, hd', hor'⟩ := h'
  set p := i x
  have hi : MDifferentiableAt I₁ I i x := (hic x).mdifferentiableAt one_ne_zero
  have hj : MDifferentiableAt I₂ J j (φ x) := (hjc _).mdifferentiableAt one_ne_zero
  have hchain : ∀ v, @Eq E' (mfderiv I J π p (mfderiv I₁ I i x v))
      (mfderiv I₂ J j (φ x) (mfderiv I₁ I₂ φ x v)) := fun v => by
    have e : @Eq (E₁ →L[ℝ] E') (mfderiv I₁ J (π ∘ i) x) (mfderiv I₁ J (j ∘ φ) x) :=
      Filter.EventuallyEq.mfderiv_eq he
    rw [mfderiv_comp x hπ hi, mfderiv_comp x hj hφ] at e
    exact congrArg (fun L : E₁ →L[ℝ] E' => L v) e
  obtain ⟨B, hB, hBo⟩ := ho
  have hdim : finrank ℝ E₁ = finrank ℝ E₂ := by
    have : finrank ℝ E = finrank ℝ E' := B.finrank_eq
    omega
  have hφinj : Injective (mfderiv I₁ I₂ φ x) := fun v w hvw => hinj x (B.injective (by
    rw [hB, hB]
    exact (hchain v).trans ((congrArg (mfderiv I₂ J j (φ x)) hvw).trans (hchain w).symm)))
  have : FiniteDimensional ℝ (TangentSpace I₁ x) := inferInstanceAs (FiniteDimensional ℝ E₁)
  have : FiniteDimensional ℝ (TangentSpace I₂ (φ x)) := inferInstanceAs (FiniteDimensional ℝ E₂)
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  let A : TangentSpace I₁ x ≃ₗ[ℝ] TangentSpace I₂ (φ x) :=
    (mfderiv I₁ I₂ φ x).toLinearMap.linearEquivOfInjective hφinj hdim
  refine ⟨A, fun v => rfl, ?_⟩
  let b : Basis (Fin (finrank ℝ E₁)) ℝ (TangentSpace I₁ x) := finBasis ℝ E₁
  let b' := (b.map A).reindex (finCongr A.finrank_eq)
  have hpb : I.IsBoundaryPoint p := by
    show p ∈ I.boundary M
    exact hrange ▸ mem_range_self _
  have he0 : π p = j (φ x) := he.self_of_nhds
  have hqb : J.IsBoundaryPoint (π p) := by
    show π p ∈ J.boundary W
    exact hrange' ▸ ⟨φ x, he0.symm⟩
  obtain ⟨ν, hν⟩ := exists_isOutwardPointing hpb
  have hli : LinearIndependent ℝ
      (Fin.cons ν fun k => mfderiv I₁ I i x (b k) : Fin (finrank ℝ E₁ + 1) →
        TangentSpace I p) := by
    refine linearIndependent_finCons.2 ⟨b.linearIndependent.map'
      (mfderiv I₁ I i x).toLinearMap (LinearMap.ker_eq_bot.2 (hinj x)), fun hmem => ?_⟩
    refine hν.notMem_range_mfderiv BoundarylessManifold.isInteriorPoint hi ?_
    have hle : Submodule.span ℝ (range fun k => mfderiv I₁ I i x (b k)) ≤
        LinearMap.range (mfderiv I₁ I i x).toLinearMap :=
      Submodule.span_le.2 (range_subset_iff.2 fun k => ⟨b k, rfl⟩)
    exact hle hmem
  let c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p) :=
    (basisOfLinearIndependentOfCardEqFinrank hli
      ((Fintype.card_fin _).trans hd)).reindex (finCongr hd)
  have hc : ∀ k, c (Fin.cast hd k) =
      (Fin.cons ν fun k => mfderiv I₁ I i x (b k) : Fin (finrank ℝ E₁ + 1) →
        TangentSpace I p) k := fun k => by
    simp only [c, Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  let d := (c.map B).reindex (finCongr B.finrank_eq)
  have hd0 : d (Fin.cast hd' 0) = mfderiv I J π p ν := by
    rw [← hB]
    simp only [d, Basis.reindex_apply, Basis.map_apply]
    refine congrArg B ((congrArg c ?_).trans ((hc 0).trans (Fin.cons_zero _ _)))
    exact Fin.ext rfl
  have hdi : ∀ k : Fin (finrank ℝ E₂),
      @Eq E' (d (Fin.cast hd' k.succ)) (mfderiv I₂ J j (φ x) (b' k)) := fun k => by
    have hb'k : b' k = mfderiv I₁ I₂ φ x (b (Fin.cast hdim.symm k)) :=
      ((b.map A).reindex_apply (finCongr A.finrank_eq) k).trans
        ((b.map_apply A _).trans (congrArg A (congrArg b (Fin.ext rfl))))
    refine Eq.trans ?_ ((hchain _).trans (congrArg (mfderiv I₂ J j (φ x)) hb'k).symm)
    refine Eq.trans ?_ (hB (mfderiv I₁ I i x (b (Fin.cast hdim.symm k))))
    simp only [d, Basis.reindex_apply, Basis.map_apply]
    refine congrArg B ((congrArg c ?_).trans ((hc (Fin.cast hdim.symm k).succ).trans ?_))
    · exact Fin.ext rfl
    · rw [Fin.cons_succ]
  have hbij : Bijective (mfderiv I J π p) :=
    (funext hB : ⇑B = ⇑(mfderiv I J π p)) ▸ B.bijective
  have hout : IsOutwardPointing J (π p) (d (Fin.cast hd' 0)) :=
    hd0 ▸ hν.map_mfderiv hπ hbij hqb
  have key : ∀ (q : W) (d' : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J q)), q = j (φ x) →
      IsOutwardPointing J q (d' (Fin.cast hd' 0)) →
      (∀ k : Fin (finrank ℝ E₂),
        @Eq E' (d' (Fin.cast hd' k.succ)) (mfderiv I₂ J j (φ x) (b' k))) →
      (b'.orientation = oN'.toFun (φ x) ↔ d'.orientation = oW.toFun q) := by
    intro q d' hq
    subst hq
    intro h0 hk
    exact hor' (φ x) b' d' h0 hk
  have h1 := hor x b c (by rw [hc, Fin.cons_zero]; exact hν) fun k => by
    rw [hc, Fin.cons_succ]
  have h2 := key (π p) d he0 hout hdi
  have h3 : d.orientation = oW.toFun (π p) ↔ c.orientation = oV.toFun p := by
    rw [Basis.orientation_reindex, Basis.orientation_map, ← hBo]
    exact (_root_.Orientation.reindex ℝ _ _).injective.eq_iff.trans
      (_root_.Orientation.map _ B).injective.eq_iff
  have hb' : b'.orientation = _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E₁)) A b.orientation) :=
    (Basis.orientation_reindex _ _).trans (congrArg _ (Basis.orientation_map _ _))
  have hiff : b.orientation = oN.toFun x ↔ b'.orientation = oN'.toFun (φ x) :=
    h1.trans (h3.symm.trans h2.symm)
  rcases eq_or_ne b.orientation (oN.toFun x) with hb | hb
  · rw [← hb, ← hb']
    exact hiff.1 hb
  · rw [(b.orientation_ne_iff_eq_neg _).1 hb.symm, _root_.Orientation.map_neg]
    erw [_root_.Orientation.reindex_neg, ← hb']
    exact ((b'.orientation_ne_iff_eq_neg _).1 fun h => hb (hiff.2 h.symm)).symm

end Manifold
