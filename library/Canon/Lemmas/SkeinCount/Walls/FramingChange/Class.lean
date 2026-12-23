/-
Lemmas only: the classes of the framed boundaries near a framing change.
-/
import Canon.Lemmas.SkeinCount.Bands.Near
import Canon.Lemmas.SkeinCount.Bands.Reparam
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Cores

/-!
# The classes near a framing change

The framed boundaries of the transverse curves near a framing change have one class times `a` to
the power `0` or `e`, by the side of the wall
(`SkeinsOnBranes.FramingChangeData.exists_eventually_ofClass`).
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- A loop in the boundary of a curve on a Lagrangian has a smooth lift to the cover. -/
theorem NodalMap.exists_core_lift [T2Space X] (u : NodalMap E X) {s : ℝ} {δ : ℝ → u.carrier}
    (hδ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ) (hper : ∀ θ, δ (θ + 1) = δ θ)
    (hmaps : ∀ θ, u.toFun (δ θ) ∈ range (B.map s)) :
    ∃ a : ℝ → ℝ × ℂ, ContDiff ℝ ∞ a ∧
      (∀ θ, B.map s (SolidTorus.cover (a θ)) = u.toFun (δ θ)) ∧
      ∀ θ, a (θ + 1) - a θ ∈ SolidTorus.deck := by
  choose f hf using hmaps
  have hfs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ f := by
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (u.toFun ∘ δ) := u.contMDiff_toFun.comp hδ
    have he : B.map s ∘ f = u.toFun ∘ δ := funext hf
    refine Manifold.contMDiff_of_comp_immersion (B.isLagrangian s).1.contMDiff
      (B.isLagrangian s).1.injective_mfderiv ?_ (he ▸ hs)
    exact (B.isLagrangian s).1.isEmbedding.continuous_iff.2 (he ▸ hs.continuous)
  obtain ⟨g, hg, hgf⟩ := SolidTorus.exists_lift (hfs.comp contDiff_fst.contMDiff)
  refine ⟨fun θ => g (θ, 0), hg.comp (contDiff_id.prodMk contDiff_const),
    fun θ => (congrArg (B.map s) (hgf (θ, 0))).trans (hf θ),
    fun θ => (SolidTorus.isLatticeCover_cover.2.2.2 _ _).1 (B.injective_map s ?_)⟩
  rw [hgf, hgf]
  show B.map s (f (θ + 1)) = B.map s (f θ)
  rw [hf, hf, hper]

namespace FramingChangeData

variable (d : FramingChangeData S γ t₀ c)

/-- A point upstairs over a boundary point of a nearby curve in the chart has the coordinates of
a point of the arc of the model. -/
theorem exists_eq_tangencyArc {t : ℝ} (ht : t ∈ d.times)
    {q : (S.curve (d.curveAt t)).carrier} (hq : q ∈ (𝓡∂ 2).boundary (S.curve (d.curveAt t)).carrier)
    {p : ℝ × ℂ}
    (hp : B.map (S.time (γ t)) (SolidTorus.cover p) = (S.curve (d.curveAt t)).toFun q)
    (hdom : B.map (S.time (γ t)) (SolidTorus.cover p) ∈ d.dom t) :
    ∃ a, coverCoord B (S.time (γ t)) (d.coord t) p = tangencyArc d.sgn (d.param t) a := by
  obtain ⟨a, -, -, ha, -⟩ := d.exists_pos_smul_partialDeriv ht hq (hp ▸ hdom)
  refine ⟨a, ?_⟩
  show realCoord (d.coord t (B.map (S.time (γ t)) (SolidTorus.cover p))) = _
  rw [hp, ha, tangencyCurve_ofReal]
  funext i
  simp [realCoord]

/-- **The classes near a framing change.**  The framed boundary of a transverse curve near the
framing change has the class of one link times `a` to the power `0` for `g > 0` and `e` for
`g < 0`. -/
theorem exists_eventually_ofClass [T2Space X] (hγ : Continuous γ) :
    ∃ L₀, ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀,
      (S.curve (d.curveAt t)).IsEmbedded →
      (S.curve (d.curveAt t)).IsTransverse B (S.time (γ t)) →
      ∀ L, (S.curve (d.curveAt t)).HasLink B (S.time (γ t)) L →
        Homfly.FramedSkein.ofClass B.orientation (framingVar (Circle × ℂ)) (genusVar (Circle × ℂ))
            (unknotValue (Circle × ℂ)) L =
          ((framingUnit (Circle × ℂ) ^ (if d.param t < 0 then d.idx else 0) : (Scalars _)ˣ) :
              Scalars (Circle × ℂ)) •
            Homfly.FramedSkein.ofClass B.orientation (framingVar (Circle × ℂ))
              (genusVar (Circle × ℂ)) (unknotValue (Circle × ℂ)) L₀ := by
  classical
  set u := S.curve c
  set s₀ := S.time (γ t₀)
  obtain ⟨n, δ, hδ⟩ := exists_isBoundaryLoops u.orientation u.orientation_eq
  choose a₀ ha₀ hcore₀ ha₀p using fun k => u.exists_core_lift (B := B) (s := s₀) (hδ.1 k).1
    (fun θ => ((hδ.1 k).2 θ).1) fun θ => d.isTransverseOff.1 ((hδ.1 k).2 θ).2.1
  obtain ⟨⟨k₀, m⟩, ⟨-, hm⟩, -⟩ := hδ.2 d.point d.point_mem_boundary
  simp only at hm
  obtain ⟨V, hV, hVper, hVξ⟩ := B.exists_vectorField_lift
  have hVξ' : ∀ s x, (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover x) (V (s, x)) =
        B.vectorField s (SolidTorus.cover x) := fun s x =>
    congrArg (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
      (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) (hVξ s x)
  have hch := d.isAdaptedChart t₀ d.mem_times
  have hmem : B.map s₀ (SolidTorus.cover (a₀ k₀ m)) ∈ d.dom t₀ := by
    rw [hcore₀]
    exact hm ▸ d.point_mem
  have hzero : coverCoord B s₀ (d.coord t₀) (a₀ k₀ m) = 0 := by
    show realCoord (d.coord t₀ (B.map s₀ (SolidTorus.cover (a₀ k₀ m)))) = 0
    rw [hcore₀, show δ k₀ m = d.point from hm, d.exists_pos_smul_point.1, map_zero]
  -- the velocity of the boundary at the tangency
  have hspeed : 0 < d.sgn *
      fderiv ℝ (coverCoord B s₀ (d.coord t₀)) (a₀ k₀ m) (deriv (a₀ k₀) m) 2 := by
    obtain ⟨-, l, hl, hdir⟩ := d.exists_pos_smul_point
    let DΦ : E →L[ℝ] (Fin 3 → ℂ) :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t₀) (u.toFun (δ k₀ m))
    let Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (δ k₀ m)
    let Dδ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (δ k₀) m
    set sp := BorderedRiemannSurface.boundarySpeed (δ k₀) univ m
    have hDd : Dδ 1 = sp • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      mfderiv_boundary_curve (hδ.1 k₀).1 (fun x => ((hδ.1 k₀).2 x).2.1) m
    have h1 : HasDerivAt (fun x => d.coord t₀ (u.toFun (δ k₀ x))) (DΦ (Du (Dδ 1))) m := by
      have hdom : u.toFun (δ k₀ m) ∈ d.dom t₀ := hm ▸ d.point_mem
      have hm' := ((hch.2.2.1.contMDiffAt (hch.1.mem_nhds hdom)
        ).mdifferentiableAt (by simp)).hasMFDerivAt.comp m
        ((u.contMDiff_toFun.mdifferentiableAt (by simp) (x := δ k₀ m)).hasMFDerivAt.comp m
          ((hδ.1 k₀).1.mdifferentiableAt (by simp) (x := m)).hasMFDerivAt)
      have hm'' : HasFDerivAt (fun x => d.coord t₀ (u.toFun (δ k₀ x)))
          (DΦ.comp (Du.comp Dδ)) m := hasMFDerivAt_iff_hasFDerivAt.1 hm'
      exact hm''.hasDerivAt
    have hcd := ((contDiffAt_coverCoord hch hmem).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt m ((ha₀ k₀).differentiable (by simp) m).hasDerivAt
    have he : (fun x => coverCoord B s₀ (d.coord t₀) (a₀ k₀ x)) =
        realCoord ∘ fun x => d.coord t₀ (u.toFun (δ k₀ x)) := funext fun x => by
      show realCoord (d.coord t₀ (B.map s₀ (SolidTorus.cover (a₀ k₀ x)))) = _
      rw [hcore₀]
      rfl
    have h2 : HasDerivAt (fun x => coverCoord B s₀ (d.coord t₀) (a₀ k₀ x))
        (fderiv ℝ (coverCoord B s₀ (d.coord t₀)) (a₀ k₀ m) (deriv (a₀ k₀) m)) m := hcd
    rw [he] at h2
    rw [h2.unique (realCoord.hasFDerivAt.comp_hasDerivAt m h1), hDd]
    have hdir' : DΦ (Du (EuclideanSpace.single 1 1)) = l • ![0, 0, (d.sgn : ℂ)] := by
      have key : ∀ q, q = δ k₀ m →
          (show E →L[ℝ] (Fin 3 → ℂ) from
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t₀) (u.toFun q)) (u.partialDeriv q 1) =
          DΦ (Du (EuclideanSpace.single 1 1)) := by
        rintro q rfl
        rfl
      exact (key _ hm.symm).symm.trans hdir
    rw [map_smul, map_smul, hdir']
    have hsp : 0 < sp := ((hδ.1 k₀).2 m).2.2
    have he2 := mul_pos (mul_pos hsp hl) (mul_self_pos.2 d.sgn_ne_zero)
    simp [realCoord]
    linarith
  have hinj₀ : ∀ i j θ θ', SolidTorus.cover (a₀ i θ) = SolidTorus.cover (a₀ j θ') →
      i = j ∧ ∃ z : ℤ, θ' = θ + z := fun i j θ θ' h => by
    obtain ⟨hij, z, hz⟩ := hδ.eq_iff (d.isEmbedded.2.1 (by rw [← hcore₀, ← hcore₀, h]) :
      δ i θ = δ j θ')
    exact ⟨hij, -z, by push_cast; linarith⟩
  have harc₀ : ∀ θ, B.map s₀ (SolidTorus.cover (a₀ k₀ θ)) ∈ d.dom t₀ →
      ∃ a, coverCoord B s₀ (d.coord t₀) (a₀ k₀ θ) = tangencyArc d.sgn 0 a := fun θ hdom => by
    have hq : ∃ y ∈ (𝓡∂ 2).boundary (S.curve (d.curveAt t₀)).carrier,
        B.map s₀ (SolidTorus.cover (a₀ k₀ θ)) = (S.curve (d.curveAt t₀)).toFun y := by
      rw [d.curveAt_zero]
      exact ⟨δ k₀ θ, ((hδ.1 k₀).2 θ).2.1, hcore₀ k₀ θ⟩
    obtain ⟨y, hy, hyv⟩ := hq
    have h := d.exists_eq_tangencyArc d.mem_times hy hyv hdom
    rwa [d.param_zero] at h
  have hind₀ : ∀ k θ, (k ≠ k₀ ∨ ∀ j : ℤ, θ ≠ m + j) →
      LinearIndependent ℝ ![deriv (a₀ k) θ, V (s₀, a₀ k θ)] := fun k θ hk => by
    have hne : δ k θ ≠ d.point := fun h => by
      obtain ⟨rfl, z, hz⟩ := hδ.eq_iff (h.trans hm.symm)
      exact hk.elim (fun h => h rfl) fun h => h z hz
    have hb := ((hδ.1 k).2 θ).2.1
    have hli := (d.isTransverseOff.2.1 _ ⟨hb, hne⟩).2 _ (hcore₀ k θ)
    let Dc : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (a₀ k θ)
    let DB : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s₀) (SolidTorus.cover (a₀ k θ))
    let Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (δ k θ)
    have h1 : DB (Dc (deriv (a₀ k) θ)) =
        BorderedRiemannSurface.boundarySpeed (δ k) univ θ • u.partialDeriv (δ k θ) 1 := by
      have h := congrArg (fun y : TangentBundle 𝓘(ℝ, E) X => (y.2 : E))
        (B.tangentMap_cover_deriv ((ha₀ k).differentiable (by simp) θ)
          ((hδ.1 k).1.mdifferentiableAt (by simp)) (u.contMDiff_toFun.mdifferentiableAt (by simp))
          (hcore₀ k))
      refine h.trans ?_
      exact (congrArg Du (mfderiv_boundary_curve (hδ.1 k).1 (fun x => ((hδ.1 k).2 x).2.1) θ)).trans
        (map_smul Du _ _)
    refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
    have h2 := congrArg (fun x => DB (Dc x)) hpq
    simp only [map_add, map_smul, map_zero] at h2
    rw [h1, show Dc (V (s₀, a₀ k θ)) = (show EuclideanSpace ℝ (Fin 1) × ℂ from
      B.vectorField s₀ (SolidTorus.cover (a₀ k θ))) from hVξ' s₀ (a₀ k θ), smul_smul] at h2
    obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 hli _ _ h2
    exact ⟨(mul_eq_zero.1 e1).resolve_right ((hδ.1 k).2 θ).2.2.ne', e2⟩
  obtain ⟨L₀, ε, hε, hev⟩ := d.exists_pos_eventually_ofClass hγ hV hVper hVξ' ha₀ ha₀p hinj₀
    hmem hzero hspeed harc₀ hind₀
  refine ⟨L₀, ?_⟩
  -- the lifts along the nearby curves
  set R := u.toFun ⁻¹' (∅ : Set X)ᶜ
  obtain ⟨ps, hps, pf, hpf, hlift⟩ := eventually_prod_iff.1 (eventually_all.2 fun k =>
    u.eventually_exists_lift (B := B) (R := R) (hδ.1 k).1 (fun θ => ((hδ.1 k).2 θ).1)
      (fun _ => notMem_empty _) (ha₀ k) (hcore₀ k) hV.continuous hVper hε)
  have hrep := S.hasCurveTopology.eventually_exists_reparam c isOpen_empty
    (fun p q hpq => absurd hpq (by rw [d.isEmbedded.1]; exact Finset.notMem_empty _)) hpf
  have hle := nhdsWithin_mono t₀ (sdiff_subset : d.times \ {t₀} ⊆ d.times)
  filter_upwards [hev, self_mem_nhdsWithin, (d.tendsto_curveAt.eventually hrep).filter_mono hle,
    (((S.continuous_time.comp hγ).tendsto t₀).eventually hps).filter_mono nhdsWithin_le_nhds]
    with t hgood ⟨htT, _⟩ hrept hpst hemb htr L hL
  set v := S.curve (d.curveAt t)
  obtain ⟨-, W, ψ, hW, hsub, hψ, hψi, hp, hpx, hrest⟩ := hrept
  have hWu : ∀ q, q ∈ W := fun q => hsub (notMem_empty _)
  have hbW : (𝓡∂ 2).boundary u.carrier ⊆ W := fun q _ => hWu q
  have honto : ∀ y ∈ (𝓡∂ 2).boundary v.carrier, ∃ q ∈ W, ψ q = y := fun y _ => by
    by_contra hy
    exact hrest ⟨y, fun ⟨q, hq, hqy⟩ => hy ⟨q, hq, hqy⟩, rfl⟩
  have hbd : ∀ k θ, ψ (δ k θ) ∈ (𝓡∂ 2).boundary v.carrier := fun k θ =>
    (hp _ (hWu _)).2.1 ((hδ.1 k).2 θ).2.1
  choose A' hA' hA'c hA'p hA'close using fun k => hlift hpst hpx k
    (fun θ => v.contMDiff_toFun.contMDiffAt.comp _
      ((hψ _ (hWu _)).contMDiffAt (hW.mem_nhds (hWu _))))
    fun θ => htr.1 (hbd k θ)
  obtain ⟨hgerm, hclass⟩ := hgood A' hA' hA'p
    (fun k θ hθ => ⟨(hA'close k θ hθ).1, (hA'close k θ hθ).2.1⟩)
    fun θ hdom => d.exists_eq_tangencyArc htT (hbd k₀ θ) (hA'c k₀ θ) hdom
  -- the bands frame the boundary
  obtain ⟨w, hw, hfam⟩ := hgerm.exists_pos_isBandFamily_thinBand
  set b := thinBand w fun k p =>
    SolidTorus.cover (SolidTorus.fieldLift (A' k) (fun θ => V (S.time (γ t), A' k θ)) p)
  have hb := hfam w hw le_rfl
  have hband : v.IsBoundaryBand B (S.time (γ t)) b := by
    obtain ⟨hl1, hl2⟩ := hδ.comp hW hbW hψ hψi hp honto
    refine ⟨hb, fun k => ψ ∘ δ k, hl1, hl2, fun k θ => ?_⟩
    have e : b k (θ, 0) = SolidTorus.cover (A' k θ) := by
      simp only [b, thinBand_apply, mul_zero, SolidTorus.fieldLift_core]
    refine ⟨by rw [e]; exact hA'c k θ, w, 0, hw, ?_⟩
    refine ((mfderiv_thinBand_fieldLift_snd (v := fun k θ => V (S.time (γ t), A' k θ)) (hA' k)
      (hV.comp (contDiff_const.prodMk (hA' k))) w θ).trans
      (congrArg (w • ·) (hVξ' (S.time (γ t)) (A' k θ)))).trans ?_
    refine (congrArg (fun m => w • (show EuclideanSpace ℝ (Fin 1) × ℂ from
      B.vectorField (S.time (γ t)) m)) e.symm).trans ?_
    exact ((congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)).symm
  have hLe : L = hgerm.linkClass :=
    (hL.unique ⟨_, b, hb, hband, rfl⟩).trans (hgerm.linkClass_eq_mk_thinBand hw hb).symm
  rw [hLe]
  exact hclass

end FramingChangeData

end SkeinsOnBranes

end
