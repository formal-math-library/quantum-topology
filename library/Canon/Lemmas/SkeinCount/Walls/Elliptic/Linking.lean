/-
Lemmas only: the linking numbers of the curves near an elliptic crossing.
-/
import Canon.Lemmas.SkeinCount.Adapted.Family
import Canon.Lemmas.SkeinCount.Adapted.ModelHits
import Canon.Lemmas.SkeinCount.Stability.Crossing
import Canon.Lemmas.SkeinCount.Walls.Elliptic.Data
import Canon.Lemmas.SkeinCount.Walls.ModelPiece

/-!
# The linking numbers at an elliptic crossing

Away from the crossing point the curves near the crossing curve and near the nodal one have one
count of hits with the four-chain.  Near it the branch has one hit, of sign `-sgn g`, and the
smoothing none (`SkeinsOnBranes.EllipticData.exists_eventually_chainNumber`).
-/

open Set Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}

open Classical in
/-- The hits in an open part `O` of a set `U` are those in `U` when all hits in `U` are in `O`. -/
theorem NodalMap.finsum_hits_eq_of_forall_mem (v : NodalMap E X) (s : ℝ) {O U : Set X} (hOU : O ⊆ U)
    (hin : ∀ p ∈ (𝓡∂ 2).interior v.carrier, v.toFun p ∈ U →
      ∀ w, v.toFun p = B.chainMap s w → v.toFun p ∈ O) :
    (∑ᶠ x ∈ {x : v.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior v.carrier ∧ v.toFun x.1 ∈ O},
      B.chainWeight x.2 * intersectionSign v.orientation B.chainOrientation B.ambientOrientation
        v.toFun (B.chainMap s) x.1 x.2) =
      ∑ᶠ x ∈ {x : v.carrier × B.Chain | v.toFun x.1 ∈ U},
        if x.1 ∈ (𝓡∂ 2).interior v.carrier then
          B.chainWeight x.2 * intersectionSign v.orientation B.chainOrientation
            B.ambientOrientation v.toFun (B.chainMap s) x.1 x.2
        else 0 := by
  classical
  set f : v.carrier × B.Chain → ℤ := fun x => B.chainWeight x.2 *
    intersectionSign v.orientation B.chainOrientation B.ambientOrientation v.toFun (B.chainMap s)
      x.1 x.2
  rw [finsum_mem_congr rfl (g := fun x =>
    if x.1 ∈ (𝓡∂ 2).interior v.carrier then f x else 0) fun x hx => (if_pos hx.1).symm]
  refine finsum_mem_inter_support_eq' _ _ _ fun x hx => ?_
  rw [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
  exact ⟨fun h => hOU h.2, fun h => ⟨hx.1, hin _ hx.1 h _
    (intersectionSign_ne_zero_iff.1 (right_ne_zero_of_mul hx.2)).1⟩⟩

/-- An interior hit of the chain in the chart of an elliptic branch is the point `(0, 0, i g)`. -/
theorem NodalMap.IsModelParam.coord_hit_ellipticBranch {u : NodalMap E X} {s : ℝ} {U : Set X}
    {Φ : X → Fin 3 → ℂ} {g : ℝ} {ψ : Unit → ℂ → u.carrier}
    (h : u.IsModelParam U Φ univ (fun _ => ellipticBranch g) ψ) (hch : B.IsAdaptedChart s U Φ)
    {p : u.carrier} (hpU : u.toFun p ∈ U) {w : B.Chain} (hw : u.toFun p = B.chainMap s w) :
    Φ (u.toFun p) = ![0, 0, Complex.I * (g : ℂ)] := by
  obtain ⟨⟨⟩, z, -, rfl⟩ := mem_iUnion.1 (h.iUnion_image.symm ▸
    (show p ∈ u.toFun ⁻¹' U from hpU))
  obtain ⟨h0, h1, -, -⟩ := hch.2.2.2.2.2.2.1 w (hw ▸ hpU)
  rw [← hw, h.eq_model () z (mem_univ z)] at h0 h1
  obtain rfl := (ellipticBranch_chainPlane_iff g z).1 ⟨h0, h1⟩
  rw [h.eq_model () 0 (mem_univ 0)]
  funext i
  fin_cases i <;> simp [ellipticBranch]

/-- The smoothing of an elliptic crossing has no interior hit of the chain in its chart. -/
theorem NodalMap.IsModelParam.not_hit_ellipticSmoothing {u : NodalMap E X} {s : ℝ} {U : Set X}
    {Φ : X → Fin 3 → ℂ} {r : ℝ} {ψ : Unit → ℂ → u.carrier}
    (h : u.IsModelParam U Φ (ellipticDomain r) (fun _ => ellipticSmoothing r) ψ)
    (hch : B.IsAdaptedChart s U Φ) (hr : 0 < r) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).interior u.carrier) (hpU : u.toFun p ∈ U) (w : B.Chain) :
    u.toFun p ≠ B.chainMap s w := fun hw => by
  obtain ⟨⟨⟩, z, hz, rfl⟩ := mem_iUnion.1 (h.iUnion_image.symm ▸
    (show p ∈ u.toFun ⁻¹' U from hpU))
  obtain ⟨h0, h1, -, -⟩ := hch.2.2.2.2.2.2.1 w (hw ▸ hpU)
  rw [← hw, h.eq_model () z hz] at h0 h1
  have hb := (h.mem_boundary_iff (fun _ => isModelDomain_ellipticSmoothing hr) hch.1
    hch.2.2.1.continuousOn (i := ()) hz).2 fun hint => by
      rw [interior_ellipticDomain hr.ne'] at hint
      exact (ne_of_gt hint) (norm_eq_of_ellipticSmoothing_chainPlane hr hz h0 h1)
  exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hp hb

variable {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ}
  {c : S.Point}

namespace EllipticData

variable (d : EllipticData S γ t₀ c) [T2Space X]

/-- **The linking numbers at an elliptic crossing.**  At nearby times the linking number of the
smoothed curve is one constant, and that of the other curve this plus one when `g < 0` and less
one when `0 < g`. -/
theorem exists_eventually_chainNumber (hdim : finrank ℝ E = 6) (hγ : Continuous γ) :
    ∃ k : ℤ, ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀,
      ((S.curve (d.curveAt t)).IsTransverse B (S.time (γ t)) →
        (S.curve (d.curveAt t)).chainNumber B (S.time (γ t)) =
          k + if d.param t < 0 then 1 else -1) ∧
      (0 < d.smoothParam t → (S.curve (d.smoothAt t)).IsTransverse B (S.time (γ t)) →
        (S.curve (d.smoothAt t)).chainNumber B (S.time (γ t)) = k) := by
  classical
  set τ : ℝ → ℝ := fun t => S.time (γ t) with hτ
  have hτc : Continuous τ := S.continuous_time.comp hγ
  set x₀ := (S.curve c).toFun d.point with hx₀
  obtain ⟨R, hR, hRev⟩ := ChartFamily.eventually_mem (U := d.dom) d.isOpen_region d.mem_dom_iff
    d.mem_times d.point_mem
  obtain ⟨O, K₀, hO, hxO, hOR, hstab, hstab'⟩ := S.exists_open_eventually_chainHits hdim
    d.mem_moduli d.nodal_mem d.isEmbedded.1 d.isomorphic (x₀ := x₀)
    (fun p q hpq => by
      rw [Finset.mem_singleton, Sym2.eq_iff] at hpq
      rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)
    d.isTransverseOff (fun p hp => by rw [mem_singleton_iff.1 hp]) hR
  have hu : ∀ᶠ t in 𝓝[d.times] t₀,
      MapsTo (S.curve (d.curveAt t)).toFun ((𝓡∂ 2).boundary (S.curve (d.curveAt t)).carrier)
        (range (B.map (τ t))) →
      (S.curve (d.curveAt t)).chainHits B (S.curve (d.curveAt t)).toFun (τ t) univ O = K₀ :=
    (hτc.continuousWithinAt.tendsto.prodMk_nhds d.tendsto_curveAt).eventually hstab
  have hv : ∀ᶠ t in 𝓝[d.times] t₀, 0 < d.smoothParam t →
      MapsTo (S.curve (d.smoothAt t)).toFun ((𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier)
        (range (B.map (τ t))) →
      (S.curve (d.smoothAt t)).chainHits B (S.curve (d.smoothAt t)).toFun (τ t) univ O = K₀ := by
    have h := (hτc.continuousWithinAt.tendsto.prodMk_nhds d.tendsto_smoothAt).eventually hstab'
    rw [eventually_nhdsWithin_iff] at h ⊢
    filter_upwards [h] with t ht htT hpos using ht ⟨htT, hpos⟩
  have hnear : ∀ᶠ t in 𝓝[d.times] t₀, ∃ x ∈ O, x ∈ d.dom t ∧
      d.coord t x = ![0, 0, Complex.I * (d.param t : ℂ)] := by
    have h : Tendsto (fun t => (t, ![0, 0, Complex.I * (d.param t : ℂ)]))
        (𝓝[d.times] t₀) (𝓝[d.times] t₀ ×ˢ 𝓝 (d.coord t₀ x₀)) := by
      rw [hx₀, d.coord_point]
      refine tendsto_id.prodMk (tendsto_pi_nhds.2 fun i => ?_)
      fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact ((continuous_const.mul Complex.continuous_ofReal).tendsto 0).comp d.tendsto_param
          |>.trans (by simp)
    filter_upwards [h.eventually (ChartFamily.eventually_exists_eq d.isOpen_region d.mem_dom_iff
      d.continuousOn_coord d.isAdaptedChart d.mem_times d.point_mem (hO.mem_nhds hxO))]
      with t ht using ht
  refine ⟨K₀, ?_⟩
  have hmono := nhdsWithin_mono t₀ (sdiff_subset : d.times \ {t₀} ⊆ d.times)
  filter_upwards [self_mem_nhdsWithin, hu.filter_mono hmono, hv.filter_mono hmono,
    hnear.filter_mono hmono, hRev.filter_mono hmono] with t ⟨htT, htne⟩ hut hvt hin hdom
  have hch := d.isAdaptedChart t htT
  have hOU : O ⊆ d.dom t := fun x hx => hdom.2 x (hOR (subset_closure hx))
  constructor
  · intro htr
    set v := S.curve (d.curveAt t)
    have hpiece := d.isModelPiece t htT
    obtain ⟨ψ, hψ⟩ := NodalMap.isModelPiece_iff.1 hpiece
    have hmem := (d.curveAt_mem htT).2
    rw [v.chainNumber_eq_chainHits_add_mem B O (htr.finite_hits v B hdim
        (S.isHolomorphicAlongBoundary _ _ hmem) (S.isTamed _) (S.isCompatible _)), hut htr.1,
      v.finsum_hits_eq_of_forall_mem (S.time (γ t)) hOU fun p _ hpU w hw => by
        obtain ⟨y, hyO, hyU, hy⟩ := hin
        rwa [hch.2.1.injOn hpU hyU ((hψ.coord_hit_ellipticBranch hch hpU hw).trans hy.symm)],
      NodalMap.finsum_chain_hits_ellipticBranch hch htr hpiece]
    rcases lt_or_gt_of_ne (d.param_ne htT htne) with hg | hg
    · rw [if_pos hg, sign_neg hg, SignType.coe_neg_one]
      ring
    · rw [if_neg hg.not_gt, sign_pos hg, SignType.coe_one]
  · intro hpos htr
    set v := S.curve (d.smoothAt t)
    have hpiece := d.isModelPiece_smooth t htT hpos
    obtain ⟨ψ, hψ⟩ := NodalMap.isModelPiece_iff.1 hpiece
    have hmem := (d.smoothAt_mem htT hpos).2
    rw [v.chainNumber_eq_chainHits_add_mem B O (htr.finite_hits v B hdim
        (S.isHolomorphicAlongBoundary _ _ hmem) (S.isTamed _) (S.isCompatible _)),
      hvt hpos htr.1,
      v.finsum_hits_eq_of_forall_mem (S.time (γ t)) hOU fun p hp hpU w hw =>
        absurd hw (hψ.not_hit_ellipticSmoothing hch (d.radius_pos _) hp hpU w),
      NodalMap.finsum_chain_hits_ellipticSmoothing hch htr hpiece, add_zero]

end EllipticData

end SkeinsOnBranes

end
