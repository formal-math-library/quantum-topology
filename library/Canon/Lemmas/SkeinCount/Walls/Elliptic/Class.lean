/-
Lemmas only: the boundary classes of the curves near an elliptic crossing.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.SkeinCount.Bands.Near
import Canon.Lemmas.SkeinCount.Bands.Reparam
import Canon.Lemmas.SkeinCount.Stability.Crossing
import Canon.Lemmas.SkeinCount.Walls.Elliptic.Data
import Canon.Lemmas.SkeinCount.Walls.Elliptic.Split

/-!
# The boundary classes at an elliptic crossing

The curves near the crossing curve have the class of its framed boundary.  The smoothed curves
have, off the chart, bands of this class, and in the chart one small circle: their class is the
value of the unknot times it modulo the relations
(`SkeinsOnBranes.EllipticData.exists_eventually_class`).
-/

open Set Filter Topology Skein Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

omit [FiniteDimensional ℝ E] in
/-- Between two curves holomorphic along the boundary for one structure, a diffeomorphism of the
domains which commutes with the maps runs an immersed boundary forwards. -/
theorem NodalMap.boundarySpeed_diffeomorph_pos {u v : NodalMap E X}
    (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier) (huv : ∀ p, v.toFun (e p) = u.toFun p)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _))
    (hv : v.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) {γ : ℝ → u.carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hγb : ∀ t, γ t ∈ (𝓡∂ 2).boundary u.carrier) {t : ℝ}
    (hpos : 0 < BorderedRiemannSurface.boundarySpeed γ univ t)
    (himm : u.partialDeriv (γ t) 1 ≠ 0) :
    0 < BorderedRiemannSurface.boundarySpeed (e ∘ γ) univ t := by
  set p := γ t
  have hp : p ∈ (𝓡∂ 2).boundary u.carrier := hγb t
  have hep : e p ∈ (𝓡∂ 2).boundary v.carrier :=
    (BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) e p
  let Dv : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (e p)
  let Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p
  let Jx : E →L[ℝ] E := J (v.toFun (e p))
  have hchain : ∀ x, Du x = Dv (D x) := fun x => by
    have hcomp : u.toFun = v.toFun ∘ e := funext fun q => (huv q).symm
    have h := mfderiv_comp p (v.contMDiff_toFun.mdifferentiableAt (by simp))
      (e.mdifferentiable (by simp) p) (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (I'' := 𝓘(ℝ, E))
    rw [← hcomp] at h
    exact DFunLike.congr_fun h x
  obtain ⟨a, ha, hDa⟩ := NodalMap.mfderiv_single_one e hp
  have hDa' : D (EuclideanSpace.single 1 1) = a • EuclideanSpace.single 1 1 := hDa
  set α := D (EuclideanSpace.single 0 1) 0
  set β := D (EuclideanSpace.single 0 1) 1
  have hD0 : D (EuclideanSpace.single 0 1) =
      α • EuclideanSpace.single 0 1 + β • EuclideanSpace.single 1 1 :=
    PiLp.ext <| Fin.forall_fin_two.2 ⟨by simp [α], by simp [β]⟩
  have hα : 0 ≤ α := by
    let : ChartedSpace (EuclideanHalfSpace (1 + 1)) v.carrier :=
      inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) v.carrier)
    refine Manifold.mfderiv_apply_zero_nonneg (m := 1) (W := v.carrier)
      (e.mdifferentiable (by simp) p) hep ?_
    have hr := extChartAt_target_subset_range p (mem_extChartAt_target (I := 𝓡∂ 2) p)
    rw [range_modelWithCornersEuclideanHalfSpace] at hr ⊢
    show (0 : ℝ) ≤ _
    simp only [PiLp.add_apply, PiLp.single_apply, if_true]
    exact add_nonneg hr zero_le_one
  have hu1 : Du (EuclideanSpace.single 1 1) = a • Dv (EuclideanSpace.single 1 1) := by
    rw [hchain, hDa', map_smul]
  have hv1 : Dv (EuclideanSpace.single 1 1) ≠ 0 := fun h0 =>
    himm (hu1.trans (by rw [h0, smul_zero]))
  have hu0 : Du (EuclideanSpace.single 0 1) = Jx (Du (EuclideanSpace.single 1 1)) :=
    (hu p hp).trans (congrArg (fun x => (show E →L[ℝ] E from J x) (Du (EuclideanSpace.single 1 1)))
      (huv p).symm)
  have hv0 : Dv (EuclideanSpace.single 0 1) = Jx (Dv (EuclideanSpace.single 1 1)) := hv (e p) hep
  have heq : (a - α) • Jx (Dv (EuclideanSpace.single 1 1)) =
      β • Dv (EuclideanSpace.single 1 1) := by
    rw [hchain (EuclideanSpace.single 0 1), hu1, hD0, map_add, map_smul, map_smul, hv0,
      map_smul] at hu0
    linear_combination (norm := module) -hu0
  have haα : a = α := by
    by_contra hne
    have h2 : Jx (Jx (Dv (EuclideanSpace.single 1 1))) = -Dv (EuclideanSpace.single 1 1) :=
      DFunLike.congr_fun (hJ.comp_self (v.toFun (e p))) _
    have h3 : Jx (Dv (EuclideanSpace.single 1 1)) =
        (β / (a - α)) • Dv (EuclideanSpace.single 1 1) := by
      rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne),
        one_smul]
    have h4 : ((β / (a - α)) ^ 2 + 1) • Dv (EuclideanSpace.single 1 1) = 0 := by
      have h5 := congrArg Jx h3
      rw [h2, map_smul, h3, smul_smul] at h5
      linear_combination (norm := module) -h5
    rcases smul_eq_zero.1 h4 with h | h
    · nlinarith [sq_nonneg (β / (a - α))]
    · exact hv1 h
  have hapos : 0 < a := lt_of_le_of_ne (haα ▸ hα) (Ne.symm ha)
  -- the velocity of the image of the loop
  have h1 := mfderiv_boundary_curve (e.contMDiff.comp hγ)
    (fun x => (BorderedRiemannSurface.apply_mem_boundary_iff e _).2 (hγb x)) t
  rw [mfderiv_comp t (e.mdifferentiable (by simp) p) (hγ.mdifferentiableAt (by simp))] at h1
  have h2 : D (BorderedRiemannSurface.boundarySpeed γ univ t • EuclideanSpace.single 1 1) =
      BorderedRiemannSurface.boundarySpeed (e ∘ γ) univ t • EuclideanSpace.single (1 : Fin 2)
      (1 : ℝ) :=
    (congrArg D (mfderiv_boundary_curve hγ hγb t)).symm.trans h1
  rw [map_smul, hDa', smul_smul] at h2
  have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h2
  simp at h3
  rw [← h3]
  exact mul_pos hpos hapos

variable [T2Space X] {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- **The boundary classes at an elliptic crossing.** -/
theorem EllipticData.exists_eventually_class (d : EllipticData S γ t₀ c) (hγ : Continuous γ) :
    ∃ L₀, ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀,
      ((S.curve (d.curveAt t)).IsEmbedded →
        (S.curve (d.curveAt t)).IsTransverse B (S.time (γ t)) →
        ∀ L, (S.curve (d.curveAt t)).HasLink B (S.time (γ t)) L → L = L₀) ∧
      (0 < d.smoothParam t → (S.curve (d.smoothAt t)).IsEmbedded →
        (S.curve (d.smoothAt t)).IsTransverse B (S.time (γ t)) →
        ∀ L, (S.curve (d.smoothAt t)).HasLink B (S.time (γ t)) L →
          Finsupp.single L (1 : Scalars (Circle × ℂ)) - unknotValue (Circle × ℂ) • Finsupp.single L₀
            1 ∈ Submodule.span (Scalars (Circle × ℂ))
              (Homfly.framedRelators B.orientation (framingVar (Circle × ℂ)) (genusVar (Circle × ℂ))
              (unknotValue (Circle × ℂ)))) := by
  set τ : ℝ → ℝ := fun t => S.time (γ t)
  have hτ : Continuous τ := S.continuous_time.comp hγ
  have hdisj : Disjoint ((𝓡∂ 2).boundary (S.curve c).carrier) {d.point} :=
    Set.disjoint_singleton_right.2 fun h =>
      Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary d.point_mem_interior h
  obtain ⟨L₀, hL₀⟩ :=
    (S.curve c).exists_hasLink_of_transverseOff d.isEmbedded d.isTransverseOff hdisj
  refine ⟨L₀, ?_⟩
  have hle : 𝓝[d.times \ {t₀}] t₀ ≤ 𝓝[d.times] t₀ := nhdsWithin_mono _ sdiff_subset
  have hpair : Tendsto (fun t => (τ t, d.curveAt t)) (𝓝[d.times] t₀) (𝓝 (τ t₀, c)) :=
    ((hτ.tendsto t₀).mono_left nhdsWithin_le_nhds).prodMk_nhds d.tendsto_curveAt
  have hsideA := hpair.eventually
    (S.hasCurveTopology.eventually_hasLink d.isEmbedded.1 hL₀)
  -- the boundary loops of the nodal curve
  obtain ⟨n, b₀, hb₀, ⟨-, γ₀, hγ₀, hγ₀u, hcore₀⟩, rfl⟩ := hL₀
  set v := S.curve d.nodal with hv
  obtain ⟨e, -, hev, hnodes⟩ : v.IsomorphicWithNodes (S.curve c) {s(d.point, d.point)} :=
    d.isomorphic
  have hev' : ∀ q, v.toFun (e.symm q) = (S.curve c).toFun q := fun q => by
    rw [← hev (e.symm q)]
    exact congrArg (S.curve c).toFun (e.apply_symm_apply q)
  let γv : Fin n → ℝ → v.carrier := fun k => e.symm ∘ γ₀ k
  have hγv : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γv k) ∧ ∀ θ, γv k (θ + 1) = γv k θ ∧
      γv k θ ∈ (𝓡∂ 2).boundary v.carrier ∧
      0 < BorderedRiemannSurface.boundarySpeed (γv k) univ θ := fun k => by
    refine ⟨e.symm.contMDiff.comp (hγ₀ k).1, fun θ => ⟨congrArg e.symm ((hγ₀ k).2 θ).1,
      (BorderedRiemannSurface.apply_mem_boundary_iff e.symm _).2 ((hγ₀ k).2 θ).2.1, ?_⟩⟩
    refine NodalMap.boundarySpeed_diffeomorph_pos (u := S.curve c) (v := v) e.symm hev'
      (S.isAlmostComplex (γ t₀))
      (S.isHolomorphicAlongBoundary _ c d.mem_moduli)
      (S.isHolomorphicAlongBoundary _ _ d.nodal_mem) (hγ₀ k).1 (fun x => ((hγ₀ k).2 x).2.1)
      ((hγ₀ k).2 θ).2.2 fun h0 => ?_
    obtain ⟨m, hm⟩ := d.isTransverseOff.1 ((hγ₀ k).2 θ).2.1
    exact ((d.isTransverseOff.2.1 _
      ⟨((hγ₀ k).2 θ).2.1, Set.disjoint_left.1 hdisj ((hγ₀ k).2 θ).2.1⟩).2 m hm).ne_zero 0 h0
  have hγvu : ∀ q ∈ (𝓡∂ 2).boundary v.carrier,
      ∃! kθ : Fin n × ℝ, kθ.2 ∈ Ico 0 1 ∧ γv kθ.1 kθ.2 = q := fun q hq => by
    obtain ⟨kθ, ⟨hI, hkθ⟩, huniq⟩ :=
      hγ₀u _ ((BorderedRiemannSurface.apply_mem_boundary_iff e q).2 hq)
    refine ⟨kθ, ⟨hI, (congrArg e.symm hkθ).trans (e.symm_apply_apply q)⟩,
      fun kθ' ⟨hI', hq'⟩ => huniq kθ' ⟨hI', ?_⟩⟩
    exact (e.apply_symm_apply _).symm.trans (congrArg e hq')
  have hcorev : ∀ k θ, B.map (τ t₀) (b₀ k (θ, 0)) = v.toFun (γv k θ) ∧ ∃ r q : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b₀ k) (θ, 0) (0, 1)) =
        r • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField (τ t₀) (b₀ k (θ, 0))) +
          q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b₀ k) (θ, 0) (1, 0)) := fun k θ =>
    ⟨(hcore₀ k θ).1.trans (hev' _).symm, (hcore₀ k θ).2⟩
  -- an open set around the crossing point away from the boundary
  set x₀ := (S.curve c).toFun d.point
  obtain ⟨R, hR, hRev⟩ := ChartFamily.eventually_mem d.isOpen_region d.mem_dom_iff d.mem_times
    d.point_mem
  set K := v.toFun '' (𝓡∂ 2).boundary v.carrier
  have hbdc : IsCompact ((𝓡∂ 2).boundary v.carrier) :=
    ((𝓡∂ 2).isClosed_boundary (M := v.carrier) (n := ∞) (by simp)).isCompact
  have hxK : x₀ ∉ K := by
    rintro ⟨q, hq, hqx⟩
    refine d.boundary_notMem_dom ((BorderedRiemannSurface.apply_mem_boundary_iff e q).2 hq) ?_
    have := hev q
    exact (this.trans hqx) ▸ d.point_mem
  have : RegularSpace X := by
    have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
    infer_instance
  obtain ⟨N, hN, hNc, hNsub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hR
    ((hbdc.image v.contMDiff_toFun.continuous).isClosed.isOpen_compl.mem_nhds hxK))
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
  have hclO : closure O ⊆ N := closure_minimal hON hNc
  have hKO : MapsTo v.toFun ((𝓡∂ 2).boundary v.carrier) (closure O)ᶜ :=
    fun q hq hc => (hNsub (hclO hc)).2 ⟨q, hq, rfl⟩
  have hnode : ∀ q q', s(q, q') ∈ v.nodes → v.toFun q ∈ O := fun q q' hq => by
    have hmem : Sym2.map e s(q, q') ∈
        (({s(d.point, d.point)} : Finset (Sym2 (S.curve c).carrier)) : Set (Sym2 _)) :=
      hnodes ▸ mem_image_of_mem _ (Finset.mem_coe.2 hq)
    rw [Finset.coe_singleton, mem_singleton_iff, Sym2.map_mk, Sym2.eq_iff] at hmem
    have : e q = d.point := by rcases hmem with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
    rw [← hev q]
    show (S.curve c).toFun (e q) ∈ O
    rw [this]
    exact hxO
  -- bands along the far boundary of the curves near the nodal one
  obtain ⟨ps, hps, pf, hpf, hP⟩ := eventually_prod_iff.1
    (v.eventually_exists_band (B := B) hb₀ hγv hγvu hcorev (R := v.toFun ⁻¹' Oᶜ)
      fun q hq hc => hKO hq (subset_closure hc))
  have hrep := S.hasCurveTopology.eventually_exists_reparam_mapsTo d.nodal hO hnode hbdc
    isClosed_closure.isOpen_compl hKO hpf
  have hsmooth : Tendsto (fun t => (τ t, d.smoothAt t)) (𝓝[{t ∈ d.times | 0 < d.smoothParam t}] t₀)
      (𝓝 (τ t₀) ×ˢ 𝓝 d.nodal) :=
    ((hτ.tendsto t₀).mono_left nhdsWithin_le_nhds).prodMk d.tendsto_smoothAt
  have hB := eventually_nhdsWithin_iff.1 (hsmooth.eventually (hps.prod_mk hrep))
  -- small values of the charts are taken in `O`
  obtain ⟨pt, hpt, pz, hpz, hnear⟩ := eventually_prod_iff.1
    (ChartFamily.eventually_exists_eq d.isOpen_region d.mem_dom_iff d.continuousOn_coord
      d.isAdaptedChart d.mem_times d.point_mem (hO.mem_nhds hxO))
  obtain ⟨ε, hε, hεz⟩ := Metric.mem_nhds_iff.1 hpz
  rw [d.coord_point] at hεz
  have hgsmall := eventually_nhdsWithin_iff.1
    (d.tendsto_radius.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity)))
  filter_upwards [hle hsideA, self_mem_nhdsWithin, hB.filter_mono nhdsWithin_le_nhds, hle hRev,
    hle hpt, hgsmall.filter_mono nhdsWithin_le_nhds] with t hA ⟨htT, _⟩ hBt hdom hzt hgs
  refine ⟨fun _ _ L hL => hA L hL, fun hg hemb htr L hL => ?_⟩
  replace hgs : d.radius t < ε / 4 := hgs ⟨htT, hg⟩
  obtain ⟨hst, -, V, ψ, hV, hsub, hψ, hinj, hp, hpfx, hmapK, hrest⟩ := hBt ⟨htT, hg⟩
  have hbV : (𝓡∂ 2).boundary v.carrier ⊆ V := fun q hq =>
    hsub fun hc => hKO hq (subset_closure hc)
  have hmaps :
    MapsTo ((S.curve (d.smoothAt t)).toFun ∘ ψ) ((𝓡∂ 2).boundary v.carrier) (range (B.map (τ t))) :=
    fun q hq => htr.1 ((hp q (hbV hq)).2.1 hq)
  obtain ⟨b, hb, hEq, hbcore⟩ := hP hst hpfx
    (fun q hq => ((S.curve (d.smoothAt t)).contMDiff_toFun _).comp q
    ((hψ q (hbV hq)).contMDiffAt (hV.mem_nhds (hbV hq)))) hmaps
  obtain ⟨m, β, hβf, hβ, rfl⟩ := hL
  rw [← hEq]
  have hch := d.isAdaptedChart t htT
  obtain ⟨χ, hχ⟩ := NodalMap.isModelPiece_iff.1 (d.isModelPiece_smooth t htT hg)
  set r := d.radius t
  have hr : 0 < r := d.radius_pos t
  -- a boundary point in the chart is sent into `O`
  have hin :
    ∀ y ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier, (S.curve (d.smoothAt t)).toFun y ∈
    d.dom t → (S.curve (d.smoothAt t)).toFun y ∈ O := by
    intro y hy hyU
    obtain ⟨⟨⟩, z, hz, rfl⟩ := mem_iUnion.1 (hχ.iUnion_image.symm ▸
      (show y ∈ (S.curve (d.smoothAt t)).toFun ⁻¹' d.dom t from hyU))
    have hzn := (hχ.mem_boundary_iff (fun _ => isModelDomain_ellipticSmoothing hr) hch.1
      hch.2.2.1.continuousOn hz).1 hy
    rw [interior_ellipticDomain hr.ne'] at hzn
    have hzr : ‖z‖ = r := le_antisymm (not_lt.1 hzn) hz
    obtain ⟨x, hxO', hxU, hx⟩ := hnear hzt
      (show pz ![((2 * z.re : ℝ) : ℂ), ((2 * z.im : ℝ) : ℂ), 0] from hεz (by
        rw [Metric.mem_ball, dist_zero_right]
        refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 ≤ 2 * r by positivity)).2
          fun k => ?_) (by linarith : 2 * r < ε)
        fin_cases k
        · simpa [abs_mul, hzr] using Complex.abs_re_le_norm z
        · simpa [abs_mul, hzr] using Complex.abs_im_le_norm z
        · simpa using hr.le))
    rw [← hch.2.1.injOn hxU hyU (by
      rw [hx, hχ.eq_model () z hz, ellipticSmoothing_of_norm_eq hr hzr])]
    exact hxO'
  refine hχ.single_sub_mem_span_circle hr hch hemb hβ hb (γ := fun k => ψ ∘ γv k)
    (fun k => ⟨hψ.comp_contMDiff (hγv k).1 fun θ => hbV ((hγv k).2 θ).2.1, fun θ => ?_⟩)
    (fun y hy hyU => ?_) hbcore
  · refine ⟨(hp _ (hbV ((hγv k).2 θ).2.1)).2.1 ((hγv k).2 θ).2.1,
      boundarySpeed_comp_pos (hγv k).1 (fun x => ((hγv k).2 x).2.1) hV
        (fun x => hbV ((hγv k).2 x).2.1) hψ
        (fun x => (hp _ (hbV ((hγv k).2 x).2.1)).2.1 ((hγv k).2 x).2.1) ((hγv k).2 θ).2.2
        (hp _ (hbV ((hγv k).2 θ).2.1)).1, fun hU => ?_⟩
    exact hmapK ⟨((hγv k).2 θ).2.1, hbV ((hγv k).2 θ).2.1⟩
      (subset_closure (hin _ ((hp _ (hbV ((hγv k).2 θ).2.1)).2.1 ((hγv k).2 θ).2.1) hU))
  · obtain ⟨q, hqV, rfl⟩ : y ∈ ψ '' V := by
      by_contra hc
      exact hyU (hdom.2 _ (hNsub (hON (hrest ⟨y, hc, rfl⟩))).1)
    obtain ⟨⟨k, θ⟩, ⟨-, hkθ⟩, -⟩ := hγvu q ((hp q hqV).2.2 hy)
    exact ⟨k, θ, congrArg ψ hkθ⟩

end SkeinsOnBranes

end
