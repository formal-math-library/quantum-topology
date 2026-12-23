/-
Meridians of a ribbon graph that lie in an embedded piece of another manifold.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.RibbonGraph.TransverseDisc
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.RibbonGraph.Meridian

/-!
# Meridians in an embedded piece

Let `j` embed an open set `O` of the manifold `M₁` in the manifold `M`, and let the ribbon graph `T`
of `M` be the image of the ribbon graph `T₁` of `M₁` there.  Then an edge of `T` with an inner point
in the image of `O` has a meridian which is the image of a meridian of `T₁`.

* `Published5.exists_isMeridian_of_embedding`
* `Published5.exists_notMem_of_finite`: an edge has an inner point outside any finite set.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.InManifold
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [IsManifold I₁ ∞ M₁] [IsManifold I ∞ M] in
/-- The image of an open set under a map that is a local diffeomorphism at its points is open. -/
theorem isOpen_image_of_isLocalDiffeomorphOn {j : M₁ → M} {O : Set M₁} (hO : IsOpen O)
    (hj : IsLocalDiffeomorphOn I₁ I ∞ j O) : IsOpen (j '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := hj ⟨z, hz⟩
  have ho : IsOpen (Φ '' (Φ.source ∩ O)) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hO)
      inter_subset_left
  refine Filter.mem_of_superset (ho.mem_nhds ⟨z, ⟨hzΦ, hz⟩, (hΦ hzΦ).symm⟩) ?_
  rintro _ ⟨z', ⟨hz'Φ, hz'⟩, rfl⟩
  exact ⟨z', hz', hΦ hz'Φ⟩

/-- An edge of a ribbon graph `T` with an inner point in the image of the open set `O` of `M₁`,
where `T` is the image of the ribbon graph `T₁`, has a meridian that is the image of a meridian of
`T₁` inside `O`. -/
theorem exists_isMeridian_of_embedding {T₁ : InManifold C o₁} (P : Drawing C o) {j : M₁ → M}
    {O : Set M₁} (hO : IsOpen O) (hj : IsLocalDiffeomorphOn I₁ I ∞ j O) (hinj : InjOn j O)
    (hpres : ∀ x ∈ O, o₁.PreservesAt o j x)
    (hsupp : ∀ x ∈ O, x ∈ T₁.support → j x ∈ P.graph.support)
    (hstr : ∀ z ∈ P.graph.strands, z.1 ∈ j '' O → ∃ z₁ ∈ T₁.strands, z₁.1 ∈ O ∧
      z = ⟨j z₁.1, mfderiv I₁ I j z₁.1 z₁.2.1, mfderiv I₁ I j z₁.1 z₁.2.2.1, z₁.2.2.2⟩)
    (ρ : Fin P.diagram.graph.ribbons) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hsO : P.chart (P.diagram.strand ρ s) ∈ j '' O) :
    ∃ (μ : C(Circle, ↥(P.graph.support)ᶜ)) (e₁ : Set M₁) (μ₁ : C(Circle, ↥(T₁.support)ᶜ)),
      P.graph.IsMeridian (P.edge ρ) μ ∧ T₁.IsEdge e₁ (P.diagram.colouring.ribbon ρ) ∧
        T₁.IsMeridian e₁ μ₁ ∧ ∀ t, (μ₁ t : M₁) ∈ O ∧ j (μ₁ t) = μ t := by
  have hne : Nonempty M₁ := ⟨hsO.choose⟩
  have hjO := isOpen_image_of_isLocalDiffeomorphOn hO hj
  obtain ⟨u, v, hdisc, hdet, hU⟩ := P.diagram.exists_transverse_disc_at ρ hs
    (P.continuousOn_chart.isOpen_inter_preimage P.isOpen_nhd hjO)
    ⟨P.strand_mem_nhd ρ (Ioo_subset_Icc_self hs), hsO⟩
  have hnhd := fun x y h => (hU x y h).1
  obtain ⟨μ, hμ, hμc⟩ := P.exists_isMeridian_of_isMeridianDisc ⟨s, hs, rfl, hdisc, hdet⟩ hnhd
  obtain ⟨N, β, hN, hsub, hsm, hβinj, hβpres, hmeet, hβ, hβstr⟩ :=
    P.exists_embedding_of_flatDisc ρ hs hdisc hnhd hdet
  obtain ⟨ν, hν⟩ := hβstr 1 (one_smul ℝ _)
  -- the inverse of `j`
  set g : M → M₁ := invFunOn j O
  have hgj : ∀ x ∈ O, g (j x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hg : ∀ y ∈ j '' O, g y ∈ O ∧ j (g y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hgj x hx]
    exact ⟨hx, rfl⟩
  have hgd : ∀ y ∈ j '' O, IsLocalDiffeomorphAt I I₁ ∞ g y := by
    rintro _ ⟨x, hx, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_invFunOn hO hinj hx (hj ⟨x, hx⟩)
  have hgp : ∀ y ∈ j '' O, o.PreservesAt o₁ g y := by
    rintro _ ⟨x, hx, rfl⟩
    refine Manifold.Orientation.PreservesAt.of_comp_right (hpres x hx) ?_
      ((hgd _ ⟨x, hx, rfl⟩).mdifferentiableAt (by simp))
      ((hj ⟨x, hx⟩).mdifferentiableAt (by simp))
    exact (Manifold.Orientation.preservesAt_id o₁ x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hx) fun y hy => (hgj y hy).symm)
  have hgd' : ∀ x ∈ O, ∀ τ : E₁, (mfderiv I I₁ g (j x) (mfderiv I₁ I j x τ : E) : E₁) = τ := by
    intro x hx τ
    have h1 := mfderiv_comp x ((hgd _ ⟨x, hx, rfl⟩).mdifferentiableAt (by simp))
      ((hj ⟨x, hx⟩).mdifferentiableAt (by simp))
    have h2 : mfderiv I₁ I₁ (g ∘ j) x = mfderiv I₁ I₁ id x :=
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hx) hgj).mfderiv_eq
    rw [h2, mfderiv_id] at h1
    exact (congrArg (fun A => (A τ : E₁)) h1).symm
  have hβO : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ j '' O := fun w hw => by
    rw [hβ]
    exact (hU _ _ ((mem_closedBall_iff_sq_add_sq_le_one w).1 hw)).2
  have hβ0 : β 0 ∈ j '' O := hβO 0 (Metric.mem_closedBall_self zero_le_one)
  have h0N : (0 : ℝ × ℝ × ℝ) ∈ N := hsub 0 (Metric.mem_closedBall_self zero_le_one)
  have hβd : ∀ p ∈ N, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I β p := fun p hp =>
    (hsm.contMDiffAt (hN.mem_nhds hp)).mdifferentiableAt (by simp)
  have hμO : ∀ t, (μ t : M) ∈ j '' O := fun t => by
    rw [hμc]
    exact (hU _ _ ((mem_closedBall_iff_sq_add_sq_le_one _).1
      (mem_closedBall_zero_iff.2 (Circle.norm_coe t).le))).2
  -- the direction of the edge at the centre of the disc
  obtain ⟨⟨x₁, τ, n, X⟩, hz₁, hx₁, hz⟩ := hstr _ hν hβ0
  have hx : β 0 = j x₁ := congrArg Sigma.fst hz
  have hτ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 (0, 0, 1) : E) = mfderiv I₁ I j x₁ τ :=
    congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C => (z.2.1 : E)) hz
  have hX : P.diagram.colouring.ribbon ρ = X :=
    congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C => z.2.2.2) hz
  obtain ⟨e₁, he₁, hedge⟩ := T₁.exists_isEdge_of_mem_strands hz₁
  have hg0 : (g ∘ β) 0 = x₁ := by rw [comp_apply, hx, hgj x₁ hx₁]
  have hτ' : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I₁ (g ∘ β) 0 (0, 0, 1) : E₁) = τ := by
    rw [mfderiv_comp (0 : ℝ × ℝ × ℝ) ((hgd _ hβ0).mdifferentiableAt (by simp)) (hβd 0 h0N)]
    refine Eq.trans ?_ (hgd' x₁ hx₁ τ)
    show (mfderiv I I₁ g (β 0) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 (0, 0, 1) : E) : E₁) = _
    rw [hτ, hx]
  refine ⟨μ, e₁, ⟨fun t => ⟨g (μ t), fun h => (μ t).2 ?_⟩, ?_⟩, hμ, hX ▸ hedge,
    ⟨N ∩ β ⁻¹' (j '' O), g ∘ β, hsm.continuousOn.isOpen_inter_preimage hN hjO,
      fun w hw => ⟨hsub w hw, hβO w hw⟩, ?_, ?_, ?_, ?_,
      ⟨X, (0, 0, 1), n, hedge, hg0 ▸ he₁, one_pos, ?_⟩, ?_⟩, fun t => hg _ (hμO t)⟩
  · rw [← (hg _ (hμO t)).2]
    exact hsupp _ (hg _ (hμO t)).1 h
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun t => ?_) _
    exact ContinuousAt.comp (f := fun t => (μ t : M)) (hgd _ (hμO t)).contMDiffAt.continuousAt
      (continuous_subtype_val.comp μ.continuous).continuousAt
  · exact fun p hp => ((hgd _ hp.2).contMDiffAt.comp p
      (hsm.contMDiffAt (hN.mem_nhds hp.1))).contMDiffWithinAt
  · intro p hp q hq h
    have h' : g (β p) = g (β q) := h
    refine hβinj hp.1 hq.1 ?_
    rw [← (hg _ hp.2).2, h', (hg _ hq.2).2]
  · exact fun p hp => (hgp _ hp.2).comp (hβpres p hp.1) ((hgd _ hp.2).mdifferentiableAt (by simp))
      (hβd p hp.1)
  · intro w hw h
    refine hmeet w hw ?_
    rw [← (hg _ (hβO w hw)).2]
    exact hsupp _ (hg _ (hβO w hw)).1 h
  · have h3 : (⟨(g ∘ β) 0, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I₁ (g ∘ β) 0 (0, 0, 1), n, X⟩ :
        Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) = ⟨x₁, τ, n, X⟩ :=
      sigma_tangent_ext hg0 (Prod.ext hτ' rfl)
    rw [h3]
    exact hz₁
  · intro t
    show g (μ t) = g (β _)
    rw [hμc, hβ]

/-- An edge has an inner point outside any finite set. -/
theorem exists_notMem_of_finite (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons) {F : Set M}
    (hF : F.Finite) : ∃ s ∈ Ioo (0 : ℝ) 1, P.chart (P.diagram.strand ρ s) ∉ F := by
  by_contra! hno
  refine ((Ioo_infinite (zero_lt_one' ℝ)).image (f := fun s => P.chart (P.diagram.strand ρ s))
    fun s hs s' hs' h => ?_) (hF.subset (image_subset_iff.2 hno))
  have hs1 := Ioo_subset_Icc_self hs
  have hs1' := Ioo_subset_Icc_self hs'
  refine ((P.diagram.strand_injective ρ ρ s s' hs1 hs1' (P.injOn_chart (P.strand_mem_nhd ρ hs1)
    (P.strand_mem_nhd ρ hs1') h)).2).resolve_right fun h' => ?_
  exact absurd h'.2 (abs_lt.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩).ne

end Published5
