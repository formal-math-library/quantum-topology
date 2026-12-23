/-
The points off the curve where the chain comes back are open in the track.
-/
import Canon.Geometry.SkeinCount.Brane.LinkingForm
import Canon.Lemmas.Manifold.BoundaryOfBoundary
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.SkeinCount.BraneFamily

/-!
# The points off `γ`

The chain of a brane may come back to the Lagrangian in a curve `γ`.  Where the vector field is not
zero the chain is immersed along its boundary, jointly for all times, so it meets the Lagrangians
near its boundary nowhere else.  As it is proper, the points off `γ` are open in the track.

## Main results

* `SkeinsOnBranes.BraneFamily.injective_mfderiv_chainMap`: the chain is immersed at its boundary.
* `SkeinsOnBranes.BraneFamily.eventually_mem_offReturn`: the points off `γ` are open in the track.
-/

open Module Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}

namespace BraneFamily

variable (B : BraneFamily σ IM M)

include B in
/-- The Lagrangians have no boundary. -/
theorem boundarylessManifold : BoundarylessManifold IM M :=
  ⟨fun m => ModelWithCorners.isInteriorPoint_disjointUnion_left (p := .inl m)
    (Manifold.HalfSpace.isInteriorPoint_of_range_eq_boundary B.isBoundary.2.1
      (B.contMDiff_boundaryParam.contMDiffAt.mdifferentiableAt (by simp))
        (B.isBoundary.2.2.2.1 _) B.isBoundary.2.2.1) rfl⟩

variable {B}

/-- The chain is immersed at the points of its boundary where the vector field is not zero. -/
theorem injective_mfderiv_chainMap {s : P} {b : M ⊕ M}
    (hb : B.vectorField s (Sum.elim id id b) ≠ 0) :
    Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam b)) := by
  have hM := B.boundarylessManifold
  have key : ∀ (k : M → M ⊕ M) (m : M), ContMDiff IM IM ∞ k →
      (∀ m, B.chainMap s (B.boundaryParam (k m)) = B.map s m) → B.vectorField s m ≠ 0 →
      (∀ ν : TangentSpace (𝓡∂ 4) (B.boundaryParam (k m)),
        Manifold.IsOutwardPointing (𝓡∂ 4) (B.boundaryParam (k m)) ν → ∃ r : ℝ, r ≠ 0 ∧
          ∀ w : TangentSpace IM m, (σ s).toFun (B.map s m) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w,
            -mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam (k m)) ν] =
              r * (B.metric s).inner m (B.vectorField s m) w) →
      Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam (k m))) := by
    intro k m hk hkm hm hν
    have hC : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (B.chainMap s) :=
      B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id)
    have hj := B.contMDiff_boundaryParam.comp hk
    let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] E :=
      mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam (k m))
    let d : F →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IM (𝓡∂ 4) (B.boundaryParam ∘ k) m
    let L : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) m
    have hL : ∀ a, D (d a) = L a := by
      have h := mfderiv_comp m (hC.mdifferentiable (by simp) (B.boundaryParam (k m)))
        (hj.mdifferentiable (by simp) m)
      have e : B.chainMap s ∘ (B.boundaryParam ∘ k) = B.map s := funext hkm
      rw [e] at h
      exact fun a => (DFunLike.congr_fun h a).symm
    have hLi : Function.Injective L := (B.isLagrangian s).1.injective_mfderiv m
    have hdi : Function.Injective d := fun a a' h => hLi (by rw [← hL, h, hL])
    obtain ⟨ν, hνo⟩ : ∃ ν : EuclideanSpace ℝ (Fin 4),
        Manifold.IsOutwardPointing (𝓡∂ 4) (B.boundaryParam (k m)) ν :=
      Manifold.exists_isOutwardPointing (B.isBoundary.2.2.1.subset ⟨k m, rfl⟩)
    have hνd : ν ∉ LinearMap.range d.toLinearMap :=
      hνo.notMem_range_mfderiv (f := B.boundaryParam ∘ k) BoundarylessManifold.isInteriorPoint
        (hj.mdifferentiable (by simp) m)
    have htop : LinearMap.range d.toLinearMap ⊔ ℝ ∙ ν = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      have h0 : ¬ℝ ∙ ν ≤ LinearMap.range d.toLinearMap := fun h =>
        hνd (h (Submodule.mem_span_singleton_self ν))
      have h := Submodule.finrank_lt_finrank_of_lt (left_lt_sup.2 h0)
      rw [LinearMap.finrank_range_of_inj hdi, B.finrank_eq_three] at h
      rw [finrank_euclideanSpace_fin]
      exact h
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    obtain ⟨_, ⟨a, rfl⟩, _, h2, rfl⟩ := Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := v)))
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h2
    have hv' : L a + t • D ν = 0 := by rw [← hL, ← map_smul, ← map_add]; exact hv
    obtain ⟨r, hr, h⟩ := hν ν hνo
    have ht : t = 0 := by
      by_contra ht
      have e : -D ν = L (t⁻¹ • a) := by
        rw [map_smul, eq_neg_of_add_eq_zero_left hv', smul_neg, smul_smul, inv_mul_cancel₀ ht,
          one_smul]
      have h1 := h (B.vectorField s m)
      have h2 := (B.isLagrangian s).2.2 m (B.vectorField s m) (t⁻¹ • a)
      have h3 : r * (B.metric s).inner m (B.vectorField s m) (B.vectorField s m) = 0 :=
        h1.symm.trans ((congrArg (fun x => (σ s).toFun (B.map s m)
          ![mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m), x]) e).trans h2)
      exact (mul_ne_zero hr ((B.metric s).pos m _ hm).ne') h3
    subst ht
    rw [zero_smul, add_zero] at hv' ⊢
    rw [(injective_iff_map_eq_zero L).1 hLi a hv']
    exact map_zero _
  rcases b with m | m
  · refine key Sum.inl m ContMDiff.inl (fun m => B.chainMap_boundaryParam s _) hb fun ν hν => ?_
    obtain ⟨r, hr, h⟩ := B.startsAlongCovectors s (.inl m) ν hν
    exact ⟨1 * r, by simpa using hr.ne', h⟩
  · refine key Sum.inr m ContMDiff.inr (fun m => B.chainMap_boundaryParam s _) hb fun ν hν => ?_
    obtain ⟨r, hr, h⟩ := B.startsAlongCovectors s (.inr m) ν hν
    exact ⟨-1 * r, by simpa using hr.ne', h⟩

variable [FiniteDimensional ℝ P]

/-- Near a point of its boundary where the vector field is not zero the chain meets the Lagrangian
in its boundary alone, also as the time varies. -/
theorem eventually_mem_range_boundaryParam {s₀ : P} {b : M ⊕ M}
    (hb : B.vectorField s₀ (Sum.elim id id b) ≠ 0) :
    ∀ᶠ q : P × B.Chain in 𝓝 (s₀, B.boundaryParam b), ∀ m, B.chainMap q.1 q.2 = B.map q.1 m →
      q.2 ∈ range B.boundaryParam := by
  let Q : P × B.Chain → P × X := fun q => (q.1, B.chainMap q.1 q.2)
  have hQ : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 4)) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) ∞ Q :=
    contMDiff_fst.prodMk B.contMDiff_chainMap
  have hi : Function.Injective (mfderiv (𝓘(ℝ, P).prod (𝓡∂ 4)) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) Q
      (s₀, B.boundaryParam b)) := by
    have hd := B.contMDiff_chainMap.mdifferentiable (by simp) (s₀, B.boundaryParam b)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [mfderiv_prodMk mdifferentiableAt_fst hd, mfderiv_fst] at hv
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    let A : P →L[ℝ] E := mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) (fun s => B.chainMap s (B.boundaryParam b)) s₀
    let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] E :=
      mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s₀) (B.boundaryParam b)
    have h2 : A v.1 + D v.2 = 0 :=
      (mfderiv_prod_eq_add_apply (v := v) hd).symm.trans (congrArg Prod.snd hv)
    have h3 : A v.1 = 0 := (congrArg A h1).trans (map_zero A)
    rw [h3, zero_add] at h2
    exact Prod.ext h1 ((injective_iff_map_eq_zero D).1 (injective_mfderiv_chainMap hb) _ h2)
  obtain ⟨U, hU, hUi⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
    (hQ.contMDiffAt.of_le (by simp)) hi
  obtain ⟨k, m₀, hk, hke, rfl⟩ : ∃ (k : M → M ⊕ M) (m₀ : M), Continuous k ∧
      (∀ m, Sum.elim id id (k m) = m) ∧ k m₀ = b := by
    rcases b with m | m
    exacts [⟨_, m, continuous_inl, fun _ => rfl, rfl⟩, ⟨_, m, continuous_inr, fun _ => rfl, rfl⟩]
  have h1 : {p : P × M | (p.1, B.boundaryParam (k p.2)) ∈ U} ∈ 𝓝 (s₀, m₀) :=
    (continuous_fst.prodMk (B.contMDiff_boundaryParam.continuous.comp
      (hk.comp continuous_snd))).continuousAt.preimage_mem_nhds hU
  rw [B.isClosedEmbedding_map.isInducing.nhds_eq_comap] at h1
  obtain ⟨N, hN, hNU⟩ := h1
  have hbm : ∀ s m, B.chainMap s (B.boundaryParam (k m)) = B.map s m := fun s m => by
    rw [B.chainMap_boundaryParam, hke]
  have h2 : Q ⁻¹' N ∈ 𝓝 (s₀, B.boundaryParam (k m₀)) :=
    hQ.continuous.continuousAt.preimage_mem_nhds (by simpa only [Q, hbm] using hN)
  filter_upwards [hU, h2] with q hq hqN m hm
  have h3 : (q.1, B.boundaryParam (k m)) ∈ U := hNU (a := (q.1, m)) <| by
    show (q.1, B.map q.1 m) ∈ N
    rw [← hm]
    exact hqN
  have h4 := hUi hq h3 (Prod.ext rfl (hm.trans (hbm _ _).symm))
  exact ⟨k m, (congrArg Prod.snd h4).symm⟩

/-- **The points off `γ` are open in the track**: near a point where the vector field is not zero
and to which the chain does not come back, the other points of the Lagrangians are such points
too, also as the time varies. -/
theorem eventually_mem_offReturn {q₀ : X × P} (h : q₀ ∈ B.offReturn) :
    ∀ᶠ q in 𝓝 q₀, q ∈ track B.map → q ∈ B.offReturn := by
  obtain ⟨x₀, s₀⟩ := q₀
  obtain ⟨m₀, hx, hm, hw⟩ := h
  replace hx : B.map s₀ m₀ = x₀ := hx
  subst hx
  have h1 := B.isProperMap_chainMap.isClosedMap.eventually_nhds_fiber (p := fun q : P × B.Chain =>
    ∀ m, B.chainMap q.1 q.2 = B.map q.1 m → q.2 ∈ range B.boundaryParam) (s₀, B.map s₀ m₀)
      fun q hq => by
    obtain ⟨s, w⟩ := q
    obtain rfl : s = s₀ := congrArg Prod.fst hq
    have hq : B.chainMap s w = B.map s m₀ := congrArg Prod.snd hq
    obtain ⟨b, rfl⟩ := hw w hq
    refine eventually_mem_range_boundaryParam ?_
    rw [B.chainMap_boundaryParam] at hq
    rwa [B.injective_map s hq]
  have h0 : IsOpen {p : P × M | B.vectorField p.1 p.2 ≠ 0} :=
    Manifold.isOpen_setOf_tangent_ne_zero B.contMDiff_vectorField.continuous
  have h2 := h0.mem_nhds (x := (s₀, m₀)) hm
  rw [B.isClosedEmbedding_map.isInducing.nhds_eq_comap] at h2
  obtain ⟨N, hN, hNU⟩ := h2
  filter_upwards [continuous_swap.continuousAt.eventually h1,
    continuous_swap.continuousAt.preimage_mem_nhds hN] with q hq hqN ⟨m, hm⟩
  refine ⟨m, hm, hNU (a := (q.2, m)) ?_, fun w hw => hq (q.2, w) (Prod.ext rfl hw) m
    (hw.trans hm.symm)⟩
  show (q.2, B.map q.2 m) ∈ N
  rw [hm]
  exact hqN

end BraneFamily

end SkeinsOnBranes
