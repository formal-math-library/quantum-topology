/-
Lemmas only: nearby vectors tangent to a Lagrangian of a family, read in the universal cover.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.SkeinCount.Bands.SolidTorus
import Canon.Lemmas.SkeinCount.Stability.BoundaryHit
import Canon.Lemmas.SkeinCount.Stability.C1Filter

/-!
# Velocities in the universal cover

* `SkeinsOnBranes.tendsto_tangentMap_velocity`: the images of the velocities of a path under maps
  close in the first derivatives converge.
* `SkeinsOnBranes.BraneFamily.eventually_forall_cover`: a tangent vector of `L_s` near one of
  `L_{s₀}` has, in the cover of the solid torus, near point and near coordinates.
-/

open Set Filter Topology Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The solution of a linear equation with injective map is continuous in the equation. -/
theorem eventually_forall_apply_eq {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L₀ : A →L[ℝ] E} (hL : Function.Injective L₀) (d₀ : A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : (A →L[ℝ] E) × E in 𝓝 (L₀, L₀ d₀), ∀ d, q.1 d = q.2 → ‖d - d₀‖ < ε := by
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective (L₀ : A →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 hL)
  set P : E →L[ℝ] A := LinearMap.toContinuousLinearMap ρ with hP
  have hPL : P.comp L₀ = 1 := ContinuousLinearMap.ext fun x => LinearMap.congr_fun hρ x
  have hc : ContinuousAt (fun q : (A →L[ℝ] E) × E => P.comp q.1) (L₀, L₀ d₀) :=
    (continuous_const.clm_comp continuous_fst).continuousAt
  have hu : ∀ᶠ q : (A →L[ℝ] E) × E in 𝓝 (L₀, L₀ d₀), IsUnit (P.comp q.1) :=
    hc.preimage_mem_nhds (Units.isOpen.mem_nhds (by simp [hPL]))
  have hsol : ContinuousAt (fun q : (A →L[ℝ] E) × E => Ring.inverse (P.comp q.1) (P q.2))
      (L₀, L₀ d₀) := by
    refine ContinuousAt.clm_apply ?_ (P.continuous.comp continuous_snd).continuousAt
    refine ContinuousAt.comp (g := Ring.inverse) ?_ hc
    simpa [hPL] using NormedRing.inverse_continuousAt (1 : (A →L[ℝ] A)ˣ)
  have h0 : Ring.inverse (P.comp L₀) (P (L₀ d₀)) = d₀ := by
    rw [hPL, Ring.inverse_one]
    exact LinearMap.congr_fun hρ d₀
  have hnear := hsol.preimage_mem_nhds (ball_mem_nhds _ hε)
  filter_upwards [hu, hnear] with q hq hqn d hd
  rw [mem_preimage, h0, mem_ball, dist_eq_norm] at hqn
  have e : Ring.inverse (P.comp q.1) (P (q.1 d)) = d :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hq) d
  rwa [← hd, e] at hqn

section Velocity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I 1 Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
  [IsManifold J 1 Z]

/-- Along a path over the region, maps close in the first derivatives carry the velocities to
vectors near those of the limit. -/
theorem tendsto_tangentMap_velocity {u : Y → Z} (hu : ContMDiff I J 1 u) {R : Set Y}
    {γ : ℝ → Y} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hR : ∀ θ, γ θ ∈ R) (θ₀ : ℝ) :
    Tendsto (fun q : (Y → Z) × ℝ => tangentMap I J q.1 (tangentMap 𝓘(ℝ, ℝ) I γ ⟨q.2, (1 : ℝ)⟩))
      (c1Filter I J u R ×ˢ 𝓝 θ₀)
      (𝓝 (tangentMap I J u (tangentMap 𝓘(ℝ, ℝ) I γ ⟨θ₀, (1 : ℝ)⟩))) := by
  have hv : Continuous fun θ : ℝ => tangentMap 𝓘(ℝ, ℝ) I γ ⟨θ, (1 : ℝ)⟩ :=
    (hγ.continuous_tangentMap le_rfl).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
  intro O hO
  obtain ⟨O', hO', hO'o, hvO⟩ := mem_nhds_iff.1 hO
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1
    ((((hu.continuous_tangentMap le_rfl).comp hv).continuousAt (x := θ₀)).preimage_mem_nhds
      (hO'o.mem_nhds hvO))
  have hev := eventually_c1Filter_tangentMap_mem (I := I) (J := J) (u := u) (R := R)
    ((isCompact_closedBall θ₀ r).image hv) (by rintro _ ⟨θ, -, rfl⟩; exact hR θ)
    (N := univ ×ˢ O') (isOpen_univ.prod hO'o) (by rintro _ ⟨θ, hθ, rfl⟩; exact ⟨trivial, hrO hθ⟩)
  refine mem_map.2 ?_
  filter_upwards [hev.prod_mk (closedBall_mem_nhds θ₀ hr)] with q hq
  exact hO' (hq.1 _ ⟨q.2, hq.2, rfl⟩).2

end Velocity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The cover of the solid torus is open. -/
theorem isOpenMap_cover : IsOpenMap SolidTorus.cover :=
  Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id

/-- **Tangent vectors upstairs.**  The lifts of a tangent vector of `L_s` near one of `L_{s₀}`
are, up to a deck translation, near the given lift of that one. -/
theorem BraneFamily.eventually_forall_cover (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
    (s₀ : ℝ) (x₀ d₀ : ℝ × ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℝ × TangentBundle 𝓘(ℝ, E) X in 𝓝 (s₀, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E)
        (B.map s₀) (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x₀, d₀⟩)),
      ∀ x d : ℝ × ℂ, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map q.1)
          (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, d⟩) = q.2 →
        ∃ z ∈ SolidTorus.deck, ‖q.1 - s₀‖ < δ ∧ ‖x + z - x₀‖ < δ ∧ ‖d - d₀‖ < δ := by
  set y₀ := B.map s₀ (SolidTorus.cover x₀) with hy₀
  set φ := extChartAt 𝓘(ℝ, E) y₀ with hφ
  let A : ℝ × (ℝ × ℂ) → X := fun q => B.map q.1 (SolidTorus.cover q.2)
  have hA : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, E) ∞ A :=
    B.contMDiff_map.comp
      (contDiff_fst.contMDiff.prodMk (SolidTorus.contMDiff_cover.comp contDiff_snd.contMDiff))
  set O := A ⁻¹' (chartAt E y₀).source with hOdef
  have hO : IsOpen O := (chartAt E y₀).open_source.preimage hA.continuous
  have h₀O : (s₀, x₀) ∈ O := mem_chart_source E y₀
  set g : ℝ × (ℝ × ℂ) → E := fun q => φ (A q) with hgdef
  have hg : ContDiffOn ℝ ∞ g O :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp hA.contMDiffOn fun _ hq => hq)
  set L : ℝ × (ℝ × ℂ) → (ℝ × ℂ) →L[ℝ] E := fun q =>
    (fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) with hL
  have hLc : ContinuousAt L (s₀, x₀) :=
    (((hg.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds h₀O))).clm_comp
      continuousAt_const
  -- the coordinates of a tangent vector
  have hφd : ∀ y ∈ (chartAt E y₀).source, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ y := fun y hy =>
    mdifferentiableAt_extChartAt hy
  have hLd : ∀ s x d, (s, x) ∈ O → L (s, x) d = (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) φ
      (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s)
        (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, d⟩))).2 :=
    fun s x d hq => by
    have h1 := (hφd _ hq).hasMFDerivAt.comp x
      (((B.isLagrangian s).1.contMDiff.mdifferentiableAt (by simp)
        (x := SolidTorus.cover x)).hasMFDerivAt.comp x
        (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt)
    have h2 : HasFDerivAt (fun y => g (s, y)) (L (s, x)) x :=
      (((hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hq)).hasFDerivAt).comp x
        ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    exact (DFunLike.congr_fun (hasMFDerivAt_unique h1 h2.hasMFDerivAt) d).symm
  have hinj : Function.Injective (L (s₀, x₀)) := fun d e hde => by
    rw [hLd _ _ _ h₀O, hLd _ _ _ h₀O] at hde
    have h1 := (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := y₀)
      (mem_extChartAt_source y₀)).injective
    exact (SolidTorus.bijective_mfderiv_cover x₀).1
      (((B.isLagrangian s₀).1.injective_mfderiv (SolidTorus.cover x₀)) (h1 hde))
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1
    (eventually_forall_apply_eq hinj d₀ hδ)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (hO.mem_nhds h₀O) (hLc.preimage_mem_nhds hW₁))
      (ball_mem_nhds (s₀, x₀) hδ))
  obtain ⟨V, hV, hVm⟩ := B.exists_nhds_forall_map_eq s₀ (SolidTorus.cover x₀)
    ((isOpenMap_cover _ isOpen_ball).mem_nhds ⟨x₀, mem_ball_self hr, rfl⟩)
  set v₀ : TangentBundle 𝓘(ℝ, E) X := tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E)
    (B.map s₀) (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x₀, d₀⟩) with hv₀
  set P : Set (TangentBundle 𝓘(ℝ, E) X) :=
    Bundle.TotalSpace.proj ⁻¹' (chartAt E y₀).source with hP
  have hPo : IsOpen P := (chartAt E y₀).open_source.preimage (FiberBundle.continuous_proj E _)
  have hcoord : ContinuousOn (fun v => (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) φ v).2) P := by
    have h := contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := y₀) (n := 1)
      |>.continuousOn_tangentMapWithin le_rfl (chartAt E y₀).open_source.uniqueMDiffOn
    refine ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := 0)).continuous.comp_continuousOn
      h).congr fun v hv => ?_
    exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) E => (p.2 : E))
      (tangentMapWithin_eq_tangentMap ((chartAt E y₀).open_source.uniqueMDiffOn v.proj hv)
        (hφd _ hv))).symm
  have hv₀P : v₀ ∈ P := mem_chart_source E y₀
  have hw : ∀ᶠ q : ℝ × TangentBundle 𝓘(ℝ, E) X in 𝓝 (s₀, v₀),
      (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) φ q.2).2 ∈ W₂ := by
    have h := ContinuousAt.comp (f := Prod.snd) (x := (s₀, v₀))
      (hcoord.continuousAt (hPo.mem_nhds hv₀P)) continuousAt_snd
    refine h.preimage_mem_nhds ?_
    exact (congrArg (W₂ ∈ 𝓝 ·) (hLd s₀ x₀ d₀ h₀O)).mp hW₂
  have hval : ∀ᶠ q : ℝ × TangentBundle 𝓘(ℝ, E) X in 𝓝 (s₀, v₀), (q.1, q.2.proj) ∈ V :=
    (continuous_fst.prodMk ((FiberBundle.continuous_proj E _).comp continuous_snd)).continuousAt
      |>.preimage_mem_nhds hV
  filter_upwards [hw, hval, continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds s₀ hr)]
    with q hqw hqV hqs x d hxd
  obtain ⟨x', hx', hxx⟩ := hVm q.1 (SolidTorus.cover x) (by rw [← hxd] at hqV; exact hqV)
  have hmem : (q.1, x') ∈ ball (s₀, x₀) r := by
    rw [← ball_prod_same]
    exact ⟨hqs, hx'⟩
  obtain ⟨⟨hqO, hqL⟩, hqδ⟩ := hrsub hmem
  have hz := (SolidTorus.isLatticeCover_cover.2.2.2 x' x).1 hxx
  have hvec : tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x', d⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, d⟩ :=
    Bundle.TotalSpace.ext hxx (heq_of_eq (congrArg
      (fun D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ => D d)
      (SolidTorus.mfderiv_cover_eq_of_sub_mem hz)))
  have hd : ‖d - d₀‖ < δ := hW (mk_mem_prod hqL hqw) d (by rw [hLd _ _ _ hqO, hvec, hxd])
  rw [← ball_prod_same, mem_prod, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm] at hqδ
  refine ⟨x' - x, hz, hqδ.1, ?_, hd⟩
  rw [add_sub_cancel]
  exact hqδ.2

end SkeinsOnBranes

end
