/-
The common number of chain hits off a crossing point.
-/
import Canon.Lemmas.SkeinCount.Stability.IsomorphismHits
import Canon.Lemmas.SkeinCount.Stability.Split

/-!
# Chain hits away from a crossing

At a crossing all the points where the curve fails to be transverse, and the node of the nodal
curve over it, have one image `x₀`.  In any neighbourhood of `x₀` lies an open set `O` without
hit on its frontier, and off it the curves near the smooth and near the nodal curve have one
common count of chain hits.

## Main results

* `SkeinsOnBranes.NodalMap.exists_open_frontier_avoid`: the open set.
* `SkeinsOnBranes.NodalMap.Isomorphic.isTransverseOff`: transversality along an isomorphism.
* `SkeinsOnBranes.WeightedScheme.exists_open_eventually_chainHits`: the common count.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function Metric Manifold Module AlgebraicTopology

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

namespace NodalMap

/-- In every neighbourhood of the common image of the exceptional points of a transverse curve
lies an open set around it without hit of the chain on its frontier. -/
theorem exists_open_frontier_avoid [T2Space X] (u : NodalMap E X) {s : ℝ} {Z : Set u.carrier}
    (hdim : finrank ℝ E = 6) (htr : u.IsTransverseOff B s Z)
    (hhol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) (hJt : (σ s).IsTamed J)
    (hJc : B.IsCompatible s J)
    {x₀ : X} (hZ : ∀ p ∈ Z, u.toFun p = x₀) {W : Set X} (hW : W ∈ 𝓝 x₀) :
    ∃ O : Set X, IsOpen O ∧ x₀ ∈ O ∧ closure O ⊆ W ∧
      ∀ p ∈ (𝓡∂ 2).interior u.carrier, ∀ w, u.toFun p = B.chainMap s w →
        u.toFun p ∉ frontier O := by
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  have hφtgt : φ.target ∈ 𝓝 (φ x₀) := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x₀
  have hW' : φ.symm ⁻¹' W ∈ 𝓝 (φ x₀) :=
    (continuousAt_extChartAt_symm x₀).preimage_mem_nhds
      (by rw [φ.left_inv (mem_extChartAt_source x₀)]; exact hW)
  obtain ⟨r₁, hr₁, hball⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hφtgt hW')
  let ballIn : ℝ → Set X := fun r => φ.source ∩ φ ⁻¹' ball (φ x₀) r
  have hopen : ∀ r, IsOpen (ballIn r) := fun r =>
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball
  have hmem : ∀ r, 0 < r → x₀ ∈ ballIn r := fun r hr =>
    ⟨mem_extChartAt_source x₀, mem_ball_self hr⟩
  obtain ⟨-, hfin⟩ := finite_interior_hits u B hdim htr hhol hJt hJc
    (R := univ) (O := ballIn (r₁ / 2))
    (fun p hp => (hZ p hp).symm ▸ hmem _ (half_pos hr₁)) isCompact_univ (hopen _)
  obtain ⟨r, hr, hrne⟩ := ((Ioo_infinite (half_lt_self hr₁)).sdiff
    (hfin.image fun x => dist (φ (u.toFun x.1)) (φ x₀))).nonempty
  have hr0 : 0 < r := (half_pos hr₁).trans hr.1
  set K := φ.symm '' closedBall (φ x₀) r with hK
  have hsub : closedBall (φ x₀) r ⊆ φ.target ∩ φ.symm ⁻¹' W :=
    (closedBall_subset_closedBall hr.2.le).trans hball
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono (hsub.trans inter_subset_left))).isClosed
  have hclos : closure (ballIn r) ⊆ K := by
    refine closure_minimal (fun y hy => ?_) hKc
    exact ⟨φ y, ball_subset_closedBall hy.2, φ.left_inv hy.1⟩
  refine ⟨ballIn r, hopen r, hmem r hr0, fun y hy => ?_, fun p hp w hw hfr => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hclos hy
    exact (hsub hz).2
  · rw [(hopen r).frontier_eq] at hfr
    obtain ⟨z, hz, hzy⟩ := hclos hfr.1
    have hzt := (hsub hz).1
    have hsrc : u.toFun p ∈ φ.source := hzy ▸ φ.map_target hzt
    have hφz : φ (u.toFun p) = z := by rw [← hzy, φ.right_inv hzt]
    have hge : r ≤ dist (φ (u.toFun p)) (φ x₀) := not_lt.1 fun hlt => hfr.2 ⟨hsrc, hlt⟩
    have hle : dist (φ (u.toFun p)) (φ x₀) ≤ r := by rw [hφz]; exact mem_closedBall.1 hz
    refine hrne ⟨(p, w), ⟨hp, trivial, hw, fun hc => ?_⟩, le_antisymm hle hge⟩
    exact absurd (mem_ball.1 hc.2) (not_lt.2 (hr.1.le.trans hge))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A diffeomorphism of surfaces with boundary takes the tangent of the boundary to a multiple
of itself. -/
theorem mfderiv_single_one {u v : NodalMap E X} (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier)
    {p : u.carrier} (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
    ∃ a : ℝ, a ≠ 0 ∧
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡∂ 2) (𝓡∂ 2) e p) (EuclideanSpace.single 1 1) =
        a • EuclideanSpace.single 1 1 := by
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) e p with hD
  set α := extChartAt (𝓡∂ 2) p with hα
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
  set F := writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p e with hF
  have hFd : HasFDerivWithinAt F D (range (𝓡∂ 2)) (α p) :=
    (e.mdifferentiable (by simp) p).hasMFDerivAt.2
  let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => α p + t • e₁
  have hα0 : α p 0 = 0 := (mem_boundary_iff_extChartAt_zero (mem_chart_source _ p)).1 hp
  have hline : ∀ t, line t ∈ range (𝓡∂ 2) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [line, hα0, he₁]
  have hld : HasDerivAt line e₁ 0 := by
    simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add (α p))
  have hl0 : line 0 = α p := by simp [line]
  have hcomp : HasDerivAt (F ∘ line) (D e₁) 0 :=
    (hl0.symm ▸ hFd).comp_hasDerivAt 0 hld (Eventually.of_forall hline)
  have hzero : ∀ᶠ t in 𝓝 (0 : ℝ), (F (line t)) 0 = 0 := by
    have hlc : Tendsto line (𝓝 0) (𝓝[range (𝓡∂ 2)] (α p)) :=
      tendsto_nhdsWithin_iff.2 ⟨hl0 ▸ hld.continuousAt.tendsto, Eventually.of_forall hline⟩
    have hsym : Tendsto (fun t => α.symm (line t)) (𝓝 0) (𝓝 p) := by
      have := ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).tendsto.mono_left
        nhdsWithin_le_nhds).comp hlc
      rwa [α.left_inv (mem_extChartAt_source p)] at this
    filter_upwards [hlc.eventually (extChartAt_target_mem_nhdsWithin p),
      ((e.continuous.tendsto p).comp hsym).eventually
        ((chartAt (EuclideanHalfSpace 2) (e p)).open_source.mem_nhds (mem_chart_source _ (e p)))]
      with t ht hs
    refine (mem_boundary_iff_extChartAt_zero hs).1
      ((BorderedRiemannSurface.apply_mem_boundary_iff e _).2 ?_)
    rw [mem_boundary_iff_extChartAt_zero (p := p)
      (by rw [← extChartAt_source (𝓡∂ 2)]; exact α.map_target ht), α.right_inv ht]
    simp [line, hα0, he₁]
  have hc0 : HasDerivAt (fun t => (F (line t)) 0) ((D e₁) 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have h0 : D e₁ 0 = 0 :=
    hc0.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hDe : D e₁ = (D e₁ 1) • e₁ :=
    PiLp.ext <| Fin.forall_fin_two.2 ⟨h0.trans (by simp [he₁]), by simp [he₁]⟩
  refine ⟨D e₁ 1, fun ha => ?_, hDe⟩
  rw [ha, zero_smul] at hDe
  have hbij : Bijective D := (e.mfderivToContinuousLinearEquiv (by simp) p).bijective
  have h1 := hbij.1 (hDe.trans (map_zero D).symm)
  simpa [he₁] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h1

/-- Transversality passes to an isomorphic curve holomorphic along its boundary. -/
theorem Isomorphic.isTransverseOff {u v : NodalMap E X} (h : u.Isomorphic v) {s : ℝ}
    {Z : Set u.carrier} (htr : u.IsTransverseOff B s Z)
    (hhol : v.IsHolomorphicOn J ((𝓡∂ 2).boundary _))
    (hJt : (σ s).IsTamed J) {x₀ : X} (hZ : ∀ p ∈ Z, u.toFun p = x₀) :
    ∃ Z' : Set v.carrier, (∀ y ∈ Z', v.toFun y = x₀) ∧ v.IsTransverseOff B s Z' := by
  obtain ⟨e, -, huv, -⟩ := h
  have hchain : ∀ p w, (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p w) =
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (e p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p w)) :=
    fun p w => by
      have hcomp : u.toFun = v.toFun ∘ e := funext fun q => (huv q).symm
      rw [hcomp, mfderiv_comp p ((v.contMDiff_toFun _).mdifferentiableAt (by simp))
        (e.mdifferentiable (by simp) p)]
      rfl
  refine ⟨e '' Z, by rintro _ ⟨p, hp, rfl⟩; rw [huv]; exact hZ p hp, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, rfl⟩ : ∃ p, e p = y := e.surjective y
    rw [huv]
    exact htr.1 ((BorderedRiemannSurface.apply_mem_boundary_iff e p).1 hy)
  · rintro y ⟨hy, hyZ⟩
    obtain ⟨p, rfl⟩ : ∃ p, e p = y := e.surjective y
    have hpb := (BorderedRiemannSurface.apply_mem_boundary_iff e p).1 hy
    obtain ⟨⟨-, hoff⟩, hli⟩ := htr.2.1 p ⟨hpb, fun hc => hyZ ⟨p, hc, rfl⟩⟩
    obtain ⟨a, ha, hDa⟩ := mfderiv_single_one e hpb
    have hrel : u.partialDeriv p 1 = a • v.partialDeriv (e p) 1 := by
      refine (hchain p _).trans ?_
      refine (congrArg (fun z => (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (e p)) z) hDa).trans ?_
      exact map_smul (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (e p)) a _
    obtain ⟨m₀, hm₀⟩ := htr.1 hpb
    refine ⟨⟨?_, (huv p).symm ▸ hoff⟩, fun m hm => ?_⟩
    · have hne : v.partialDeriv (e p) 1 ≠ 0 := fun h0 =>
        (hli m₀ hm₀).ne_zero 0 (hrel.trans (by rw [h0, smul_zero]))
      rw [hhol _ hy]
      exact hJt _ _ hne
    · have hlm := hli m (hm.trans (huv p))
      rw [hrel, LinearIndependent.pair_iff] at hlm
      rw [LinearIndependent.pair_iff]
      intro x y hxy
      obtain ⟨h1, h2⟩ := hlm (x / a) y (by rwa [smul_smul, div_mul_cancel₀ x ha])
      exact ⟨(div_eq_zero_iff.1 h1).resolve_right ha, h2⟩
  · rintro y ⟨hy, hyZ⟩
    obtain ⟨p, rfl⟩ : ∃ p, e p = y := e.surjective y
    obtain ⟨hnL, hsurj⟩ := htr.2.2 p
      ⟨(BorderedRiemannSurface.apply_mem_interior_iff e p).1 hy, fun hc => hyZ ⟨p, hc, rfl⟩⟩
    refine ⟨by rw [huv]; exact hnL, fun w hw z => ?_⟩
    obtain ⟨⟨x, t⟩, rfl⟩ := hsurj w ((huv p).symm.trans hw) z
    refine ⟨((show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) (𝓡∂ 2) e p) x, t), ?_⟩
    exact congrArg (fun z : E => z + (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w t))
      (hchain p x).symm

end NodalMap

namespace WeightedScheme

variable (S : WeightedScheme B)

/-- **The common count off a crossing.**  Let the smooth curve `c` be transverse outside points
with image `x₀` and let `cv` be `c` with nodes over `x₀`.  In every neighbourhood of `x₀` lies an
open `O ∋ x₀` such that the curves near `c` and those near `cv` have one count off `O`. -/
theorem exists_open_eventually_chainHits [T2Space X] (hdim : finrank ℝ E = 6) {l₀ : S.Param}
    {c cv : S.Point} (hc : c ∈ S.moduli l₀) (hcv : cv ∈ S.moduli l₀)
    (hn : (S.curve c).nodes = ∅) {N : Finset (Sym2 (S.curve c).carrier)}
    (hiso : (S.curve cv).IsomorphicWithNodes (S.curve c) N) {x₀ : X}
    (hN : ∀ p q, s(p, q) ∈ N → (S.curve c).toFun p = x₀) {Z : Set (S.curve c).carrier}
    (htr : (S.curve c).IsTransverseOff B (S.time l₀) Z)
    (hZ : ∀ p ∈ Z, (S.curve c).toFun p = x₀) {W : Set X} (hW : W ∈ 𝓝 x₀) :
    ∃ (O : Set X) (k : ℤ), IsOpen O ∧ x₀ ∈ O ∧ closure O ⊆ W ∧
      (∀ᶠ x : ℝ × S.Point in 𝓝 (S.time l₀, c),
        MapsTo (S.curve x.2).toFun ((𝓡∂ 2).boundary (S.curve x.2).carrier)
          (range (B.map x.1)) →
          (S.curve x.2).chainHits B (S.curve x.2).toFun x.1 univ O = k) ∧
      ∀ᶠ x : ℝ × S.Point in 𝓝 (S.time l₀, cv),
        MapsTo (S.curve x.2).toFun ((𝓡∂ 2).boundary (S.curve x.2).carrier)
          (range (B.map x.1)) →
          (S.curve x.2).chainHits B (S.curve x.2).toFun x.1 univ O = k := by
  have hhol := S.isHolomorphicAlongBoundary l₀
  obtain ⟨O, hO, hxO, hOW, hfr⟩ := (S.curve c).exists_open_frontier_avoid hdim htr (hhol c hc)
    (S.isTamed l₀) (S.isCompatible l₀) hZ hW
  have : RegularSpace X := by
    have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
    infer_instance
  obtain ⟨U, hU, hUc, hUO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hxO)
  obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.1 hU
  have hclU : closure U' ⊆ O := (closure_minimal hU'U hUc).trans hUO
  obtain ⟨Z', hZ', htr'⟩ := NodalMap.Isomorphic.isTransverseOff (B := B)
    (u := { S.curve c with nodes := N, isNodeSet := hiso.isNodeSet }) hiso.isomorphic.symm htr
    (hhol cv hcv) (S.isTamed l₀) hZ
  obtain ⟨e, -, hev, hnodes⟩ := id hiso.isomorphic.symm
  have hN' : ∀ y y', s(y, y') ∈ (S.curve cv).nodes → (S.curve cv).toFun y = x₀ := by
    intro y y' hy
    rw [← Finset.mem_coe, ← hnodes] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    induction z using Sym2.ind with
    | h p q =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hzy
      rcases hzy with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · rw [hev]; exact hN p q hz
      · rw [hev]; exact hN q p (Sym2.eq_swap ▸ hz)
  have hcount : (S.curve cv).chainHits B (S.curve cv).toFun (S.time l₀) univ O =
      (S.curve c).chainHits B (S.curve c).toFun (S.time l₀) univ O :=
    NodalMap.Isomorphic.chainHits_eq B hiso.isomorphic (S.time l₀) O
  refine ⟨O, _, hO, hxO, hOW, S.hasCurveTopology.eventually_chainHits_eq hdim htr (hhol c hc)
    (S.isTamed l₀) (S.isCompatible l₀) hU'o (fun p q hpq => absurd hpq (by simp [hn])) hO hclU
    (fun p hp => (hZ p hp).symm ▸ hxO) hfr, ?_⟩
  rw [← hcount]
  refine S.hasCurveTopology.eventually_chainHits_eq hdim htr' (hhol cv hcv) (S.isTamed l₀)
    (S.isCompatible l₀) hU'o (fun p q hpq => (hN' p q hpq).symm ▸ hxU') hO hclU
    (fun p hp => (hZ' p hp).symm ▸ hxO) fun y hy w hw => ?_
  obtain ⟨p, rfl⟩ : ∃ p, e p = y := e.surjective y
  rw [hev] at hw ⊢
  exact hfr p ((BorderedRiemannSurface.apply_mem_interior_iff e p).1 hy) w hw

end WeightedScheme

end SkeinsOnBranes
