import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The components of a compact side

Each component of a compact side is again a compact side, and inherits the bound on its spheres,
the injectivity of its edge and the retreat of discs.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_component`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N]

/-- A connected part of a set that meets a component lies in it. -/
theorem subset_component {s t P : Set N} (hP : ∃ x, P = connectedComponentIn s x)
    (ht : IsPreconnected t) (hts : t ⊆ s) (hne : (t ∩ P).Nonempty) : t ⊆ P := by
  obtain ⟨x, rfl⟩ := hP
  obtain ⟨y, hyt, hy⟩ := hne
  exact connectedComponentIn_eq hy ▸ ht.subset_connectedComponentIn hyt hts

/-- Discs retreat into the components of a set into which they retreat. -/
theorem DiscsRetreat.component {O S P : Set N} (hr : DiscsRetreat O S)
    (hP : ∃ x, P = connectedComponentIn S x) : DiscsRetreat O P := by
  obtain ⟨x, rfl⟩ := hP
  intro f hf hfO hfP
  obtain ⟨f', hf', hf'S, he⟩ := hr f hf hfO (hfP.mono_right (connectedComponentIn_subset _ _))
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
  exact ⟨f', hf', fun z hz => subset_component ⟨x, rfl⟩
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image f' hf') hf'S.image_subset
    ⟨f' 1, mem_image_of_mem f' (sphere_subset_closedBall h1), he h1 ▸ hfP h1⟩
    (mem_image_of_mem f' hz), he⟩

variable [T2Space N] [SigmaCompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A component of a compact side is a compact side, with the same function near it. -/
theorem IsCompactSide.exists_component_eqOn (hh : IsCompactSide h)
    [LocallyPathConnectedSpace {x | 0 ≤ h x}] {x : N} (hx : 0 ≤ h x) :
    ∃ h' : N → ℝ, IsCompactSide h' ∧
      (∃ U, IsOpen U ∧ connectedComponentIn {y | 0 ≤ h y} x ⊆ U ∧ EqOn h' h U) ∧
      {y | 0 ≤ h' y} = connectedComponentIn {y | 0 ≤ h y} x ∧
      {y | 0 < h' y} = connectedComponentIn {y | 0 ≤ h y} x ∩ {y | 0 < h y} ∧
      {y | h' y = 0} = connectedComponentIn {y | 0 ≤ h y} x ∩ {y | h y = 0} := by
  set X := {y | 0 ≤ h y}
  set P := connectedComponentIn X x with hPdef
  have hPX : P ⊆ X := connectedComponentIn_subset _ _
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : X)))
  have hOP : O ∩ X = P := by
    rw [hPdef, connectedComponentIn_eq_image (show x ∈ X from hx), ← hOc,
      Subtype.image_preimage_coe, inter_comm]
  have hP : IsClosed P := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal hPX (isClosed_le continuous_const hh.contMDiff.continuous)))
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    ((isClosed_le continuous_const hh.contMDiff.continuous).sdiff hO : IsClosed (X \ O)) hP
    (disjoint_left.2 fun y hy hyP => hy.2 (hOP.ge hyP).1)
  -- one near the component, zero near the rest
  let χ : N → ℝ := fun y => Real.smoothTransition (3 * f y - 1)
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ :=
    (Real.smoothTransition.contDiff.comp (by fun_prop :
      ContDiff ℝ ∞ fun s : ℝ => 3 * s - 1)).contMDiff.comp f.contMDiff
  have hone : ∀ y ∈ P, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy => by
    filter_upwards [f.contMDiff.continuous.continuousAt.eventually_const_lt
      (show 2 / 3 < f y by rw [hf1 hy]; norm_num)] with z hz
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hzero : ∀ y ∈ X, y ∉ P → χ y = 0 := fun y hy hyP => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [hf0 ⟨hy, fun hyO => hyP (hOP.le ⟨hyO, hy⟩)⟩]
    norm_num
  let h' : N → ℝ := fun y => χ y * (h y + 1) - 1
  have hP' : ∀ y ∈ P, h' y = h y := fun y hy => by simp [h', (hone y hy).self_of_nhds]
  have hneg : ∀ y ∉ P, h' y < 0 := fun y hy => by
    by_cases hyX : y ∈ X
    · simp [h', hzero y hyX hy]
    · have h1 : h y < 0 := not_le.1 hyX
      have h2 := Real.smoothTransition.nonneg (3 * f y - 1)
      have h3 := Real.smoothTransition.le_one (3 * f y - 1)
      rcases le_or_gt (h y + 1) 0 with hs | hs
      · linarith [mul_nonpos_of_nonneg_of_nonpos h2 hs]
      · linarith [mul_le_mul_of_nonneg_right h3 hs.le]
  have hside : {y | 0 ≤ h' y} = P := Set.ext fun y => by
    refine ⟨fun hy => by_contra fun hyP => (hneg y hyP).not_ge hy, fun hy => ?_⟩
    rw [mem_ofPred_eq, hP' y hy]
    exact hPX hy
  have hmem : ∀ y, 0 ≤ h' y → y ∈ P := fun y hy => hside.le hy
  refine ⟨h', ⟨(hχ.mul (hh.contMDiff.add contMDiff_const)).sub contMDiff_const, fun y hy => ?_,
    ?_⟩, ⟨{z | 2 / 3 < f z}, isOpen_lt continuous_const f.contMDiff.continuous,
      fun z hz => show 2 / 3 < f z by rw [hf1 hz]; norm_num, fun z hz => ?_⟩, hside, Set.ext fun y => ?_, Set.ext fun y => ?_⟩
  · have hyP := hmem y hy.ge
    rw [(show h' =ᶠ[𝓝 y] h from (hone y hyP).mono fun z hz => by simp [h', hz]).mfderiv_eq]
    exact hh.regular y (hP' y hyP ▸ hy)
  · rw [hside]
    exact hh.isCompact.of_isClosed_subset hP hPX
  · have hz' : χ z = 1 := Real.smoothTransition.one_of_one_le (by
      linarith [show 2 / 3 < f z from hz])
    simp [h', hz']
  · exact ⟨fun (hy : 0 < h' y) => ⟨hmem y hy.le, show 0 < h y from hP' y (hmem y hy.le) ▸ hy⟩,
      fun hy => show 0 < h' y from (hP' y hy.1).symm ▸ hy.2⟩
  · exact ⟨fun (hy : h' y = 0) => ⟨hmem y hy.ge, (hP' y (hmem y hy.ge)).symm.trans hy⟩,
      fun hy => (hP' y hy.1).trans hy.2⟩

/-- A component of a compact side is a compact side. -/
theorem IsCompactSide.exists_component (hh : IsCompactSide h)
    [LocallyPathConnectedSpace {x | 0 ≤ h x}] {x : N} (hx : 0 ≤ h x) :
    ∃ h' : N → ℝ, IsCompactSide h' ∧
      {y | 0 ≤ h' y} = connectedComponentIn {y | 0 ≤ h y} x ∧
      {y | 0 < h' y} = connectedComponentIn {y | 0 ≤ h y} x ∩ {y | 0 < h y} ∧
      {y | h' y = 0} = connectedComponentIn {y | 0 ≤ h y} x ∩ {y | h y = 0} :=
  have ⟨h', h₁, _, h₂⟩ := hh.exists_component_eqOn hx
  ⟨h', h₁, h₂⟩

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Spheres bound balls in the open part of a component of a side where they do in the side. -/
theorem SpheresBoundBalls.component (hb : SpheresBoundBalls {y | 0 < h y}) {P : Set N}
    (hP : ∃ x, P = connectedComponentIn {y | 0 ≤ h y} x) :
    SpheresBoundBalls (P ∩ {y | 0 < h y}) := by
  intro U f hU hf hreg hsub hsph
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hb U f hU hf hreg (hsub.trans inter_subset_right) hsph
  refine ⟨Φ, h1, h2, h3, h4, subset_inter ?_ h5⟩
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := 1)).2 zero_le_one
  refine subset_component hP ((convex_closedBall _ _).isPreconnected.image _
    (Φ.continuousOn_symm.mono (h3 ▸ subset_univ _))) (h5.trans fun y (hy : 0 < h y) => hy.le)
    ⟨Φ.symm v, mem_image_of_mem _ (sphere_subset_closedBall hv),
      (hsub (h4.superset (mem_image_of_mem _ hv))).1⟩

omit [T2Space N] [SigmaCompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] in
/-- A component of a side with injective edge has one. -/
theorem HasInjectiveEdge.component (hi : HasInjectiveEdge h) {h' : N → ℝ} {P : Set N}
    (hP : ∃ x, P = connectedComponentIn {y | 0 ≤ h y} x) (hside : {y | 0 ≤ h' y} = P)
    (hedge : {y | h' y = 0} = P ∩ {y | h y = 0}) : HasInjectiveEdge h' := by
  have hPX : P ⊆ {y | 0 ≤ h y} := by
    obtain ⟨x, rfl⟩ := hP
    exact connectedComponentIn_subset _ _
  intro F γ hF hF0 hγ
  have hFP : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, F p ∈ P := fun p hp =>
    hside.le (hF0 p hp)
  let γ' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // h y = 0}) :=
    ⟨fun p => ⟨γ p, (hedge.le (γ p).2).2⟩, by fun_prop⟩
  obtain ⟨y, ⟨K⟩⟩ := hi F γ' hF (fun p hp => hPX (hFP p hp)) hγ
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := 1)).2 zero_le_one
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hKP : ∀ q, (K q : N) ∈ P := fun q => subset_component hP
    (isPreconnected_univ.image (fun q => (K q : N)) (by fun_prop : Continuous _).continuousOn)
    (image_subset_iff.2 fun q _ => (K q).2.ge)
    ⟨γ ⟨v, hv⟩, ⟨(0, ⟨v, hv⟩), mem_univ _, by simp [γ']⟩,
      hγ ⟨v, hv⟩ ▸ hFP v (sphere_subset_closedBall hv)⟩
    (mem_image_of_mem _ (mem_univ q))
  have hy : (y : N) ∈ P := by simpa using hKP (1, ⟨v, hv⟩)
  exact ⟨⟨y, hedge.ge ⟨hy, y.2⟩⟩, ⟨{
    toFun := fun q => ⟨K q, hedge.ge ⟨hKP q, (K q).2⟩⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Subtype.ext (by simp [γ'])
    map_one_left := fun p => Subtype.ext (by simp) }⟩⟩

end Canon.Chartwise

end
