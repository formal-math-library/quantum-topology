/-
Tests for compact sides and for peripheral rigidity.
-/
import Canon.Export.Waldhausen.PathClassMatching.Sanity
import Canon.Lemmas.Manifold.RegularLevelTopology
import Canon.Lemmas.Manifold.SubdomainFunction
import Canon.Lemmas.Port.Manifold.PeripheralRigid.Base
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.PeripheralRigidity
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests for `Manifold3.IsCompactSide` and `Manifold3.IsPeripherallyRigid`

The closed unit ball of `ℝ³` is a compact side; a half-space, a point cut out by a critical level
and a ball cut out by a function that is not smooth are not. A compact side in `ℝ³` is a proper
subset and its frontier is its edge. A compact side of a smooth 3-manifold is a compact 3-manifold
with the edge for boundary, and the compact subsets that charts flatten to a half-space at their
frontier are exactly the compact sides. The empty side is rigid for every connected manifold, and the
closed ball is rigid with respect to space: an irreducible side with the sphere for edge is a ball,
and homeomorphisms of spheres extend by coning. A point with empty edge is not rigid, and neither is
a ball whose edge is taken to be an inner sphere:
its classes of paths match those of the unit ball with its boundary, and no homeomorphism realises
the matching.
-/

namespace Manifold3

noncomputable section

open scoped Manifold ContDiff
open Metric Set Topology
open Path.Homotopic (Quotient)

/-- Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The function cutting out the closed unit ball. -/
def ballFunction (x : E3) : ℝ := 1 - ‖x‖ ^ 2

theorem setOf_nonneg_ballFunction : {x : E3 | 0 ≤ ballFunction x} = closedBall 0 1 := by
  ext x
  simp [ballFunction]

theorem setOf_pos_ballFunction : {x : E3 | 0 < ballFunction x} = ball 0 1 := by
  ext x
  simp [ballFunction, abs_of_nonneg]

/-- Example: the closed unit ball is a compact side. -/
theorem isCompactSide_ballFunction : IsCompactSide ballFunction := by
  refine ⟨(contDiff_const.sub (contDiff_norm_sq ℝ)).contMDiff, fun x hx h0 => ?_,
    setOf_nonneg_ballFunction ▸ isCompact_closedBall _ _⟩
  have hd : HasFDerivAt ballFunction (-(2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
  rw [mfderiv_eq_fderiv] at h0
  have h1 : (-(2 • innerSL ℝ x)) x = 0 := by
    rw [← hd.fderiv]
    exact congrArg (fun L : E3 →L[ℝ] ℝ => L x) h0
  have hn : ‖x‖ ^ 2 = 1 := by simp only [ballFunction] at hx; linarith
  simp [hn] at h1

/-- Non-example: a half-space is not compact. -/
theorem not_isCompactSide_coord : ¬ IsCompactSide fun x : E3 => x 0 := fun h => by
  obtain ⟨C, hC⟩ := (h.isCompact.image (f := fun x : E3 => x 0) (by fun_prop)).bddAbove
  have := hC ⟨EuclideanSpace.single 0 (|C| + 1), by simp; positivity, rfl⟩
  simp at this
  linarith [le_abs_self C]

/-- Non-example: a point cut out by a critical level is not a compact side. -/
theorem not_isCompactSide_neg_norm_sq : ¬ IsCompactSide fun x : E3 => -‖x‖ ^ 2 := fun h => by
  refine h.mfderiv_ne_zero 0 (by simp) ?_
  rw [mfderiv_eq_fderiv]
  exact IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun y => by simp)

/-- Non-example: the ball cut out by a function that is not smooth. -/
theorem not_isCompactSide_one_sub_norm : ¬ IsCompactSide fun x : E3 => 1 - ‖x‖ := fun h => by
  have hs : ContDiff ℝ ∞ fun x : E3 => 1 - ‖x‖ := h.contMDiff.contDiff
  refine not_differentiableAt_norm_zero E3 ?_
  have := ((differentiableAt_const (1 : ℝ)).sub
    (hs.differentiable (by simp) (0 : E3)))
  simpa using this

/-- Property: the edge of a compact side is compact. -/
theorem IsCompactSide.isCompact_setOf_eq_zero {N : Type*} [TopologicalSpace N]
    [ChartedSpace E3 N] {h : N → ℝ} (hh : IsCompactSide h) : IsCompact {x | h x = 0} :=
  hh.isCompact.of_isClosed_subset (isClosed_eq hh.contMDiff.continuous continuous_const)
    fun _ hx => hx.ge

/-- Property: the frontier of a compact side in space is its edge. -/
theorem IsCompactSide.frontier_eq {h : E3 → ℝ} (hh : IsCompactSide h) :
    frontier {x | 0 ≤ h x} = {x | h x = 0} := by
  refine Subset.antisymm (fun x hx => ((frontier_le_subset_eq continuous_const
    hh.contMDiff.continuous) hx).symm) fun x hx => ?_
  refine ⟨subset_closure (le_of_eq hx.symm : (0 : ℝ) ≤ h x), fun hint => ?_⟩
  refine hh.mfderiv_ne_zero x hx ?_
  rw [mfderiv_eq_fderiv]
  refine IsLocalMin.fderiv_eq_zero ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 hint] with y hy
  rw [show h x = 0 from hx]
  exact hy

/-- Law: a compact side of a smooth 3-manifold is a compact 3-manifold, smoothly embedded, whose
boundary is the edge. -/
theorem IsCompactSide.exists_manifold {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} (hh : IsCompactSide h) :
    CompactSpace {x // 0 ≤ h x} ∧
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x})
        (_ : IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}),
        ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N) ∧
          (∀ x, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : {x // 0 ≤ h x} → N) x)) ∧
          (𝓡∂ 3).boundary {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0} := by
  refine ⟨isCompact_iff_compactSpace.1 hh.isCompact, ?_⟩
  obtain ⟨c, hc, hs, hb, hd, -⟩ := Manifold.exists_manifold_superlevel hh.contMDiff
    (K := {x | 0 ≤ h x}) (fun _ => Iff.rfl) fun x hx =>
      Manifold.surjective_mfderiv_of_ne_zero (hh.mfderiv_ne_zero x hx)
  exact ⟨c, hc, hs, hb, hd⟩

/-- Law: on a smooth 3-manifold the compact sides are the compact smooth domains, that is, the
compact subsets that charts flatten to a half-space at every point of their frontier. -/
theorem exists_isCompactSide_iff {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
    [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] {K : Set N} :
    (∃ h : N → ℝ, IsCompactSide h ∧ {x | 0 ≤ h x} = K) ↔
      IsCompact K ∧ ∀ x ∈ frontier K, ∃ c : Manifold.SubdomainChart 3 K, x ∈ c.toFlat.source := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨hh.isCompact, fun x hx => ?_⟩
    have h0 : h x = 0 :=
      (frontier_le_subset_eq continuous_const hh.contMDiff.continuous hx).symm
    obtain ⟨c, hc, -⟩ := Manifold.exists_subdomainChart_superlevel hh.contMDiff
      (K := {x | 0 ≤ h x}) (fun _ => Iff.rfl)
      (fun x hx => Manifold.surjective_mfderiv_of_ne_zero (hh.mfderiv_ne_zero x hx)) h0
    exact ⟨c, hc⟩
  · rintro ⟨hK, hc⟩
    obtain ⟨h, hs, hiff, hd⟩ := Manifold.exists_function_of_subdomainChart hK.isClosed hc
    have hKh : {x | 0 ≤ h x} = K := Set.ext fun x => (hiff x).symm
    exact ⟨h, ⟨hs, hd, hKh ▸ hK⟩, hKh⟩

/-- Property: a compact side in space is not all of space. -/
theorem IsCompactSide.setOf_nonneg_ne_univ {h : E3 → ℝ} (hh : IsCompactSide h) :
    {x | 0 ≤ h x} ≠ univ := fun he => noncompact_univ E3 (he ▸ hh.isCompact)

/-- Property: a proper side of a connected manifold with empty edge is empty. -/
theorem IsCompactSide.neg_of_forall_ne_zero {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [PreconnectedSpace M] {k : M → ℝ} (hk : IsCompactSide k) (hne : {x | 0 ≤ k x} ≠ univ)
    (h0 : ∀ x, k x ≠ 0) (x : M) : k x < 0 := by
  by_contra hx
  have he : {y | 0 ≤ k y} = {y | 0 < k y} :=
    Set.ext fun y => ⟨fun hy => lt_of_le_of_ne hy (h0 y).symm, fun (hy : 0 < k y) => hy.le⟩
  have hc : IsClopen {y | 0 ≤ k y} := ⟨isClosed_le continuous_const hk.contMDiff.continuous,
    he ▸ isOpen_lt continuous_const hk.contMDiff.continuous⟩
  exact hne (hc.eq_univ ⟨x, not_lt.1 hx⟩)

/-- Example: the empty side is rigid with respect to every connected manifold. -/
theorem isPeripherallyRigid_of_neg {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [PreconnectedSpace M] {N : Type*} [TopologicalSpace N] {h : N → ℝ} (hh : ∀ x, h x < 0) :
    IsPeripherallyRigid M h := by
  intro k hk _ hne b Θ
  have hempty : IsEmpty {x // 0 ≤ h x} := ⟨fun x => (hh x.1).not_ge x.2⟩
  have h0 : ∀ x, k x ≠ 0 := fun x hx => hempty.false (b ⟨⟨x, hx.ge⟩, hx⟩).1
  have : IsEmpty {x // 0 ≤ k x} := ⟨fun x => (hk.neg_of_forall_ne_zero hne h0 x.1).not_ge x.2⟩
  exact ⟨⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology,
    continuous_of_discreteTopology⟩, fun p => (this.false p.1).elim,
    fun p => (this.false p.1).elim⟩

/-- Property: a homeomorphism of the sides that carries edge to edge carries rigidity, so only
the pair of the side and its edge matters. -/
theorem IsPeripherallyRigid.of_homeomorph {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N'] {h : N → ℝ} {h' : N' → ℝ}
    (hR : IsPeripherallyRigid M h') (Φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h' x})
    (hΦ : ∀ p, h' (Φ p) = 0 ↔ h p = 0) : IsPeripherallyRigid M h := by
  intro k hk hir hne b Θ
  let e : {p : {x // 0 ≤ h x} | h p = 0} ≃ₜ {p : {x // 0 ≤ h' x} | h' p = 0} :=
    Φ.subtype fun p => (hΦ p).symm
  obtain ⟨Ψ, hΨe, hΨ⟩ :=
    Export.PathClassMatching.exists_isRealisedBy (h := e) Φ fun _ => rfl
  let Θ' : Export.PathClassMatching (b.trans e) :=
    { toEquiv := fun p q => (Θ.toEquiv p q).trans (Ψ.toEquiv (b p) (b q))
      map_trans := fun p q r γ δ => by
        show Ψ.toEquiv (b p) (b r) (Θ.toEquiv p r (γ.trans δ)) = _
        rw [Θ.map_trans, Ψ.map_trans]
        rfl
      map_subspace := fun p q α => by
        show Ψ.toEquiv (b p) (b q) (Θ.toEquiv p q _) = _
        rw [Θ.map_subspace, Ψ.map_subspace]
        induction α using Path.Homotopic.Quotient.ind with | mk a => rfl }
  obtain ⟨H', hH', hΘ'⟩ := hR k hk hir hne (b.trans e) Θ'
  refine ⟨H'.trans Φ.symm, fun p => ?_, fun p q γ => ?_⟩
  · show Φ.symm (H' p.1) = _
    rw [hH' p]
    exact Φ.symm_apply_apply _
  · refine (Ψ.toEquiv (b p) (b q)).injective ?_
    refine (hΘ' p q γ).trans ?_
    rw [hΨ]
    induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact (Φ.apply_symm_apply (H' (a t))).symm

/-- Non-example: a point with empty edge is not rigid with respect to space. -/
theorem not_isPeripherallyRigid_point :
    ¬ IsPeripherallyRigid E3 fun _ : Unit => (1 : ℝ) := fun hR => by
  have he : {x : E3 | 0 < (-1 : ℝ)} = ∅ := by ext; simp
  have hk : IsCompactSide fun _ : E3 => (-1 : ℝ) :=
    ⟨contMDiff_const, fun _ h => absurd h (by norm_num), by norm_num⟩
  have : IsEmpty {x : E3 // 0 ≤ (-1 : ℝ)} := ⟨fun x => absurd x.2 (by norm_num)⟩
  have : IsEmpty {p : {x : E3 // 0 ≤ (-1 : ℝ)} | (fun _ => (-1 : ℝ)) p.1 = 0} :=
    ⟨fun p => isEmptyElim p.1⟩
  have : IsEmpty {p : {_x : Unit // 0 ≤ (1 : ℝ)} | (fun _ => (1 : ℝ)) p.1 = 0} :=
    ⟨fun p => absurd p.2 (by simp)⟩
  let b : {p : {x : E3 // 0 ≤ (-1 : ℝ)} | (fun _ => (-1 : ℝ)) p.1 = 0} ≃ₜ
      {p : {_x : Unit // 0 ≤ (1 : ℝ)} | (fun _ => (1 : ℝ)) p.1 = 0} :=
    ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  let Θ : Export.PathClassMatching b :=
    ⟨fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  have hir : IsIrreducible {x : E3 | 0 < (-1 : ℝ)} := by
    have : IsEmpty {x : E3 | 0 < (-1 : ℝ)} := ⟨fun x => absurd x.2 (by norm_num)⟩
    exact isIrreducible_of_isEmpty
  obtain ⟨H, -⟩ := hR _ hk hir (by simp [Set.ext_iff]) b Θ
  exact (isEmptyElim (H.symm ⟨(), by norm_num⟩) : False)

/-- A closed ball with the sphere of radius a half as its edge. -/
def innerSphereFunction (x : E3) : ℝ := if ‖x‖ ≤ 1 then |‖x‖ - 1 / 2| else -1

theorem setOf_nonneg_innerSphereFunction :
    {x : E3 | 0 ≤ innerSphereFunction x} = closedBall 0 1 := by
  ext x
  simp only [innerSphereFunction, mem_ofPred_eq, mem_closedBall_zero_iff]
  split_ifs with h <;> simp [h]

theorem innerSphereFunction_eq_zero {x : E3} : innerSphereFunction x = 0 ↔ ‖x‖ = 1 / 2 := by
  unfold innerSphereFunction
  split_ifs with h
  · simp [sub_eq_zero]
  · simp; linarith [not_le.1 h]

theorem ballFunction_eq_zero {x : E3} : ballFunction x = 0 ↔ ‖x‖ = 1 := by
  rw [ballFunction, sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero]

/-- The homeomorphism of the unit sphere onto the sphere of radius a half. -/
def halveEdge : {p : {x : E3 // 0 ≤ ballFunction x} | ballFunction p = 0} ≃ₜ
    {p : {x : E3 // 0 ≤ innerSphereFunction x} | innerSphereFunction p = 0} where
  toFun p :=
    have h : innerSphereFunction ((1 / 2 : ℝ) • (p.1 : E3)) = 0 :=
      innerSphereFunction_eq_zero.2 (by simp [norm_smul, ballFunction_eq_zero.1 p.2])
    ⟨⟨(1 / 2 : ℝ) • (p.1 : E3), h.ge⟩, h⟩
  invFun p :=
    have h : ballFunction ((2 : ℝ) • (p.1 : E3)) = 0 :=
      ballFunction_eq_zero.2 (by simp [norm_smul, innerSphereFunction_eq_zero.1 p.2])
    ⟨⟨(2 : ℝ) • (p.1 : E3), h.ge⟩, h⟩
  left_inv p := Subtype.ext (Subtype.ext (by simp [smul_smul]))
  right_inv p := Subtype.ext (Subtype.ext (by simp [smul_smul]))
  continuous_toFun := (((continuous_subtype_val.comp continuous_subtype_val).const_smul
    (1 / 2 : ℝ)).subtype_mk _).subtype_mk _
  continuous_invFun := (((continuous_subtype_val.comp continuous_subtype_val).const_smul
    (2 : ℝ)).subtype_mk _).subtype_mk _

/-- Non-example: a ball whose edge is an inner sphere is not rigid with respect to space. -/
theorem not_isPeripherallyRigid_innerSphere :
    ¬ IsPeripherallyRigid E3 innerSphereFunction := fun hR => by
  have hball := fun (r : ℝ) (hr : 0 ≤ r) =>
    (convex_closedBall (0 : E3) r).contractibleSpace ⟨0, mem_closedBall_self hr⟩
  have : ContractibleSpace {x : E3 // 0 ≤ ballFunction x} := by
    have := hball 1 zero_le_one
    exact (Homeomorph.setCongr setOf_nonneg_ballFunction).contractibleSpace
  have : ContractibleSpace {x : E3 // 0 ≤ innerSphereFunction x} := by
    have := hball 1 zero_le_one
    exact (Homeomorph.setCongr setOf_nonneg_innerSphereFunction).contractibleSpace
  let Θ : Export.PathClassMatching halveEdge :=
    { toEquiv := fun p q =>
        { toFun := fun _ => .mk (PathConnectedSpace.somePath _ _)
          invFun := fun _ => .mk (PathConnectedSpace.somePath _ _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      map_trans := fun _ _ _ _ _ => Subsingleton.elim _ _
      map_subspace := fun _ _ _ => Subsingleton.elim _ _ }
  have hir : IsIrreducible {x : E3 | 0 < ballFunction x} :=
    (isIrreducible_euclideanSpace.of_homeomorph Homeomorph.unitBall).of_homeomorph
      (Homeomorph.setCongr setOf_pos_ballFunction.symm)
  obtain ⟨H, hH, -⟩ := hR _ isCompactSide_ballFunction hir
    isCompactSide_ballFunction.setOf_nonneg_ne_univ halveEdge Θ
  have : PreconnectedSpace (ball (0 : E3) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball (0 : E3) 1).isPreconnected
  let i : ball (0 : E3) 1 → {x : E3 // 0 ≤ ballFunction x} := fun x =>
    ⟨x, (setOf_pos_ballFunction.symm ▸ x.2 : (x : E3) ∈ {y | 0 < ballFunction y}).le⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let g : ball (0 : E3) 1 → ℝ := fun x => ‖(H (i x) : E3)‖
  have hg : Continuous g := (continuous_subtype_val.comp (H.continuous.comp hi)).norm
  have hout : ∀ z : {x : E3 // 0 ≤ innerSphereFunction x}, ‖(z : E3)‖ ≠ 1 / 2 →
      ∃ x, g x = ‖(z : E3)‖ := by
    intro z hz
    have hlt : ‖(H.symm z : E3)‖ < 1 := by
      refine lt_of_le_of_ne ?_ fun h1 => hz ?_
      · exact mem_closedBall_zero_iff.1 (setOf_nonneg_ballFunction ▸ (H.symm z).2)
      · have := hH ⟨H.symm z, ballFunction_eq_zero.2 h1⟩
        rw [Homeomorph.apply_symm_apply] at this
        exact innerSphereFunction_eq_zero.1 (this ▸ (halveEdge _).2)
    exact ⟨⟨_, mem_ball_zero_iff.2 hlt⟩, by simp [g, i]⟩
  obtain ⟨x₀, hx₀⟩ := hout ⟨0, by simp [innerSphereFunction]⟩ (by simp)
  obtain ⟨x₁, hx₁⟩ :=
    hout ⟨EuclideanSpace.single 0 1, by simp [innerSphereFunction]⟩ (by simp)
  obtain ⟨x, hx⟩ := intermediate_value_univ x₀ x₁ hg
    (show (1 / 2 : ℝ) ∈ Icc (g x₀) (g x₁) by rw [hx₀, hx₁]; norm_num)
  let p := halveEdge.symm ⟨H (i x), innerSphereFunction_eq_zero.2 hx⟩
  have hp : H p.1 = H (i x) := (hH p).trans (congrArg Subtype.val (halveEdge.apply_symm_apply _))
  have h1 : ‖(x : E3)‖ = 1 := by
    have := ballFunction_eq_zero.1 p.2
    rwa [H.injective hp] at this
  exact (mem_ball_zero_iff.1 x.2).ne h1

/-- A smooth sphere in an open subset of space, given by a global chart, has a bicollar there. -/
private theorem exists_bicollar_of_chart {Φ : OpenPartialHomeomorph E3 E3}
    (h3 : Φ.target = univ) {O : Set E3} (hO : IsOpen O) (hS : Φ.symm '' sphere 0 1 ⊆ O) :
    ∃ c : sphere (0 : E3) 1 × ℝ → O, IsOpenEmbedding c ∧
      ∀ x, (c (x, 0) : E3) = Φ.symm x := by
  have hΦ : IsOpenEmbedding Φ.symm := Φ.symm.isOpenEmbedding h3
  obtain ⟨δ, hδ, hA⟩ := (isCompact_sphere (0 : E3) 1).exists_thickening_subset_open
    (hO.preimage hΦ.continuous) (fun p hp => hS ⟨p, hp, rfl⟩)
  set e := min (δ / 2) (1 / 2)
  have he : 0 < e := lt_min (half_pos hδ) one_half_pos
  let u : ℝ → ℝ := fun t => 1 + e * (Homeomorph.unitBall t : ℝ)
  have hu : IsOpenEmbedding u :=
    ((Homeomorph.addLeft (1 : ℝ)).isOpenEmbedding.comp
      (Homeomorph.mulLeft₀ e he.ne').isOpenEmbedding).comp
        (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hlt : ∀ t, |u t - 1| < δ ∧ 0 < u t := fun t => by
    have hb : |(Homeomorph.unitBall t : ℝ)| < 1 := mem_ball_zero_iff.1 (Homeomorph.unitBall t).2
    have h1 : e ≤ δ / 2 := min_le_left _ _
    have h2 : e ≤ 1 / 2 := min_le_right _ _
    constructor
    · simp only [u, add_sub_cancel_left, abs_mul, abs_of_pos he]
      nlinarith [abs_nonneg (Homeomorph.unitBall t : ℝ)]
    · simp only [u]
      nlinarith [(abs_lt.1 hb).1]
  let w : ℝ → Ioi (0 : ℝ) := fun t => ⟨u t, (hlt t).2⟩
  have hw : IsOpenEmbedding w :=
    (IsOpenEmbedding.of_comp_iff w isOpen_Ioi.isOpenEmbedding_subtypeVal).1 hu
  let G : sphere (0 : E3) 1 × ℝ → E3 := fun q => u q.2 • (q.1 : E3)
  have hG : IsOpenEmbedding G :=
    ((isOpen_compl_singleton (x := (0 : E3))).isOpenEmbedding_subtypeVal.comp
      (homeomorphUnitSphereProd E3).symm.isOpenEmbedding).comp
        ((IsOpenEmbedding.id (X := sphere (0 : E3) 1)).prodMap hw)
  have hmem : ∀ q, Φ.symm (G q) ∈ O := fun q => hA <| mem_thickening_iff.2 ⟨q.1, q.1.2, by
    rw [dist_eq_norm]
    have : G q - (q.1 : E3) = (u q.2 - 1) • (q.1 : E3) := by simp [G, sub_smul]
    rw [this, norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one, Real.norm_eq_abs]
    exact (hlt q.2).1⟩
  refine ⟨fun q => ⟨Φ.symm (G q), hmem q⟩,
    (IsOpenEmbedding.of_comp_iff _ hO.isOpenEmbedding_subtypeVal).1 (hΦ.comp hG), fun x => ?_⟩
  simp [G, u]

/-- A preconnected set that misses the sphere of an embedded ball and meets its interior lies in
the interior. -/
private theorem subset_open_image {F : closedBall (0 : E3) 1 → E3} (hF : Continuous F)
    {P S W : Set E3} (hPo : IsOpen P) (hrange : range F = P ∪ S) (hW : IsPreconnected W)
    (hWS : Disjoint W S) (hne : (W ∩ P).Nonempty) : W ⊆ P := by
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine hW.subset_left_of_subset_union hPo (isCompact_range hF).isClosed.isOpen_compl
    ((disjoint_compl_right (a := range F)).mono_left (hrange ▸ subset_union_left))
    (fun y hy => ?_) hne
  by_cases h : y ∈ range F
  · exact Or.inl ((hrange.subset h).resolve_right (disjoint_left.1 hWS hy))
  · exact Or.inr h

/-- The open shell between the radii one and two is preconnected. -/
private theorem isPreconnected_shell : IsPreconnected {p : E3 | 1 < ‖p‖ ∧ ‖p‖ < 2} := by
  have : {p : E3 | 1 < ‖p‖ ∧ ‖p‖ < 2} =
      (fun q : E3 × ℝ => q.2 • q.1) '' (sphere 0 1 ×ˢ Ioo 1 2) := by
    ext p
    constructor
    · intro hp
      have hn : ‖p‖ ≠ 0 := (zero_lt_one.trans hp.1).ne'
      exact ⟨(‖p‖⁻¹ • p, ‖p‖), ⟨by simp [norm_smul, hn], hp⟩,
        by simp [smul_smul, hn]⟩
    · rintro ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
      simpa [norm_smul, mem_sphere_zero_iff_norm.1 hx,
        abs_of_pos (zero_lt_one.trans hr.1)] using hr
  rw [this]
  exact ((isPreconnected_sphere one_lt_rank_euclidean 0 1).prod isPreconnected_Ioo).image _
    (Continuous.continuousOn (by fun_prop))

/-- Near each point of the frontier of an embedded closed ball are values off the frontier. -/
private theorem exists_interior_value {F : closedBall (0 : E3) 1 → E3} (hF : Continuous F)
    (q : closedBall (0 : E3) 1) (hq : ‖(q : E3)‖ = 1) {V : Set E3} (hV : V ∈ 𝓝 (F q)) :
    ∃ q' : closedBall (0 : E3) 1, ‖(q' : E3)‖ < 1 ∧ F q' ∈ V := by
  obtain ⟨ε, hε, hεF⟩ := Metric.mem_nhds_iff.1 (hF.continuousAt.preimage_mem_nhds hV)
  obtain ⟨r, hr, hr0, hr1⟩ : ∃ r : ℝ, |r - 1| < ε ∧ 0 < r ∧ r < 1 := by
    have hm : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hp : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) one_half_pos
    refine ⟨1 - min (ε / 2) (1 / 2), ?_, by linarith, by linarith⟩
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hp]
    linarith [min_le_left (ε / 2) (1 / 2)]
  have hn : ‖r • (q : E3)‖ < 1 := by
    rwa [norm_smul, hq, mul_one, Real.norm_of_nonneg hr0.le]
  refine ⟨⟨r • (q : E3), mem_closedBall_zero_iff.2 hn.le⟩, hn, hεF ?_⟩
  rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
  have : r • (q : E3) - q = (r - 1) • (q : E3) := by simp [sub_smul]
  rw [this, norm_smul, hq, mul_one]
  exact hr

/-- In space the ball of a global chart lies in every topological ball with the same sphere. -/
private theorem image_closedBall_subset_range {Φ : OpenPartialHomeomorph E3 E3}
    (h3 : Φ.target = univ) {F : closedBall (0 : E3) 1 → E3} (hF : Continuous F)
    (hinj : Function.Injective F) (hPo : IsOpen (F '' {q | ‖(q : E3)‖ < 1}))
    (hFS : F '' {q | ‖(q : E3)‖ = 1} = Φ.symm '' sphere 0 1) :
    Φ.symm '' closedBall 0 1 ⊆ range F := by
  have hΦ : IsOpenEmbedding Φ.symm := Φ.symm.isOpenEmbedding h3
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set P := F '' {q | ‖(q : E3)‖ < 1}
  have hPS : Disjoint P (Φ.symm '' sphere 0 1) := by
    rw [← hFS]
    exact (disjoint_image_iff hinj).2 (disjoint_left.2 fun q hq hq' => ne_of_lt hq hq')
  have hrange : range F = P ∪ Φ.symm '' sphere 0 1 := by
    rw [← hFS, ← image_union, ← image_univ]
    congr 1
    ext q
    simpa using (mem_closedBall_zero_iff.1 q.2).lt_or_eq
  have hPc : IsPreconnected P := by
    refine IsPreconnected.image (IsInducing.subtypeVal.isPreconnected_image.1 ?_) _ hF.continuousOn
    have : Subtype.val '' {q : closedBall (0 : E3) 1 | ‖(q : E3)‖ < 1} = ball 0 1 := by
      ext y
      simpa using fun h : ‖y‖ < 1 => h.le
    exact this ▸ (convex_ball (0 : E3) 1).isPreconnected
  rcases Port.subset_ball_or_compl_closedBall h3 hPc hPS with hin | hout
  · rw [show Φ.symm '' closedBall 0 1 = Φ.symm '' ball 0 1 ∪ Φ.symm '' sphere 0 1 by
      rw [← image_union, ball_union_sphere], hrange]
    refine union_subset_union_left _ (subset_open_image hF hPo hrange
      ((convex_ball _ _).isPreconnected.image _ hΦ.continuous.continuousOn)
      ((disjoint_image_iff hΦ.injective).2
        (disjoint_left.2 fun p hp hp' => (mem_ball.1 hp).ne (mem_sphere.1 hp'))) ?_)
    obtain ⟨z, hz⟩ : P.Nonempty := ⟨F ⟨0, by simp⟩, _, by simp, rfl⟩
    exact ⟨z, hin hz, hz⟩
  exfalso
  set X := range F ∪ Φ.symm '' closedBall 0 1
  have hXc : IsCompact X :=
    (isCompact_range hF).union ((isCompact_closedBall _ _).image hΦ.continuous)
  have hW : Φ.symm '' {p : E3 | 1 < ‖p‖ ∧ ‖p‖ < 2} ⊆ P := by
    refine subset_open_image hF hPo hrange 
      (isPreconnected_shell.image _ hΦ.continuous.continuousOn)
      ((disjoint_image_iff hΦ.injective).2
        (disjoint_left.2 fun p hp hp' => hp.1.ne' (mem_sphere_zero_iff_norm.1 hp'))) ?_
    set q : closedBall (0 : E3) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hq : ‖(q : E3)‖ = 1 := by simp [q]
    obtain ⟨p, hp, hpq⟩ : F q ∈ Φ.symm '' sphere 0 1 := hFS.subset ⟨q, hq, rfl⟩
    obtain ⟨q', hq', p', hp', he⟩ := exists_interior_value hF q hq
      ((hΦ.isOpenMap _ isOpen_ball).mem_nhds
        ⟨p, mem_ball_zero_iff.2
          (by rw [mem_sphere_zero_iff_norm.1 hp]; norm_num : ‖p‖ < 2), hpq⟩)
    have hmemP : Φ.symm p' ∈ P := he ▸ ⟨q', hq', rfl⟩
    exact ⟨_, ⟨p', ⟨not_le.1 fun hle =>
      hout hmemP ⟨p', mem_closedBall_zero_iff.2 hle, rfl⟩,
      mem_ball_zero_iff.1 hp'⟩, rfl⟩, hmemP⟩
  have hX : X = P ∪ Φ.symm '' ball 0 2 := by
    refine Subset.antisymm (union_subset ?_ ?_) (union_subset ?_ ?_)
    · rw [hrange]
      exact union_subset_union_right _ (image_mono fun p hp => by
        simp [mem_sphere_zero_iff_norm.1 hp])
    · exact subset_union_of_subset_right (image_mono (closedBall_subset_ball one_lt_two)) _
    · exact subset_union_of_subset_left (hrange ▸ subset_union_left) _
    · rintro _ ⟨p, hp, rfl⟩
      rcases le_or_gt ‖p‖ 1 with h | h
      · exact Or.inr ⟨p, mem_closedBall_zero_iff.2 h, rfl⟩
      · exact Or.inl (hrange.ge (Or.inl (hW ⟨p, ⟨h, mem_ball_zero_iff.1 hp⟩, rfl⟩)))
  have huniv : X = univ :=
    IsClopen.eq_univ ⟨hXc.isClosed, hX ▸ hPo.union (hΦ.isOpenMap _ isOpen_ball)⟩
      ⟨_, Or.inr ⟨0, by simp, rfl⟩⟩
  exact noncompact_univ E3 (huniv ▸ hXc)

/-- In space, the open sets in which bicollared spheres bound balls have smooth spheres bounding
smooth balls. -/
private theorem spheresBoundBalls_of_isIrreducible {k : E3 → ℝ} (hk : Continuous k)
    (hirr : IsIrreducible {x | 0 < k x}) : Port.Chartwise.SpheresBoundBalls {x | 0 < k x} := by
  intro U g hU hg hreg hsub hs
  have hZ : Port.IsLevelSphere {x | x ∈ U ∧ g x = 0} := ⟨hs, U, g, hU, hg, hreg, rfl⟩
  obtain ⟨Φ, h1, h2, h3, -, h5⟩ := hZ.exists_chart
    (φ := OpenPartialHomeomorph.refl E3) contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn rfl
    (subset_univ _)
  refine ⟨Φ, h1, h2, h3, h5, ?_⟩
  have ho : IsOpen {x | 0 < k x} := isOpen_lt continuous_const hk
  obtain ⟨c, hc, hc0⟩ := exists_bicollar_of_chart h3 ho (h5 ▸ hsub)
  obtain ⟨f, hf, hfo, hfS⟩ := hirr c hc
  refine (image_closedBall_subset_range h3 (F := fun q => (f q : E3))
    (continuous_subtype_val.comp hf.continuous) (Subtype.val_injective.comp hf.injective) ?_
    ?_).trans
    (range_subset_iff.2 fun q => (f q).2)
  · rw [show (fun q => (f q : E3)) = Subtype.val ∘ f from rfl, image_comp]
    exact ho.isOpenMap_subtype_val _ hfo
  · rw [show (fun q => (f q : E3)) = Subtype.val ∘ f from rfl, image_comp, hfS, ← range_comp]
    ext y
    simp [hc0]

/-- Example: the closed ball with its boundary sphere is rigid with respect to space. -/
theorem isPeripherallyRigid_ballFunction : IsPeripherallyRigid E3 ballFunction := by
  intro k hk hir hne b Θ
  have hport : ∀ {f : E3 → ℝ}, IsCompactSide f → Port.Chartwise.IsCompactSide f := fun hf =>
    ⟨hf.contMDiff, hf.mfderiv_ne_zero, hf.isCompact⟩
  have hedge : {x : E3 | ballFunction x = 0} = sphere 0 1 := by
    ext x
    simp [ballFunction_eq_zero]
  have hball : Port.Chartwise.IsPeripherallyRigid E3 ballFunction := by
    have hc : IsConnected {x : E3 | 0 ≤ ballFunction x} :=
      setOf_nonneg_ballFunction ▸ (convex_closedBall _ _).isConnected ⟨0, by simp⟩
    have h0 : ballFunction (EuclideanSpace.single 0 1) = 0 := by simp [ballFunction]
    refine (hport isCompactSide_ballFunction).isPeripherallyRigid_of_sphere_mem_edge
      (spheresBoundBalls_of_isIrreducible isCompactSide_ballFunction.contMDiff.continuous ?_)
      hc h0 ⟨Homeomorph.setCongr ?_⟩
    · exact (isIrreducible_euclideanSpace.of_homeomorph Homeomorph.unitBall).of_homeomorph
        (Homeomorph.setCongr setOf_pos_ballFunction.symm)
    · rw [hedge]
      exact (isPreconnected_sphere one_lt_rank_euclidean 0 1).connectedComponentIn (by simp)
  let eK : {x // k x = 0} ≃ₜ {p : {x // 0 ≤ k x} | k p = 0} :=
    { toFun := fun x => ⟨⟨x.1, x.2.ge⟩, x.2⟩
      invFun := fun p => ⟨p.1.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eH : {x // ballFunction x = 0} ≃ₜ
      {p : {x // 0 ≤ ballFunction x} | ballFunction p = 0} :=
    { toFun := fun x => ⟨⟨x.1, x.2.ge⟩, x.2⟩
      invFun := fun p => ⟨p.1.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Θ' : Port.BoundaryPathIso (Port.Chartwise.edgeIncl k)
      (Port.Chartwise.edgeIncl ballFunction) ((eK.trans b).trans eH.symm : C(_, _)) :=
    { toEquiv := fun x y => Θ.toEquiv (eK x) (eK y)
      map_trans := fun x y z γ δ => Θ.map_trans (eK x) (eK y) (eK z) γ δ
      map_boundary := fun x y α => by
        induction α using Path.Homotopic.Quotient.ind with | mk a => ?_
        exact Θ.map_subspace (eK x) (eK y) (.mk (a.map eK.continuous)) }
  obtain ⟨H, hH, hΘ⟩ := hball k (hport hk)
    (spheresBoundBalls_of_isIrreducible hk.contMDiff.continuous hir) hne _ Θ'
  exact ⟨H, fun p => hH (eK.symm p), fun p q γ => hΘ (eK.symm p) (eK.symm q) γ⟩

end

end Manifold3
