/-
Collared surfaces separate a manifold without classes.
-/
import Canon.Lemmas.NormalSurfaces.Decide.CocycleSearch
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.TopologicalHaken.Proofs.CohomologyTest.Homs
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Separation

/-!
# Separation

When the fundamental group has no homomorphism to the integers but zero, as it happens in a closed
manifold as soon as all cocycles of a gluing modulo some `p ≥ 2` are exact, a connected collared
set has exactly two sides, and the whole of it is the frontier of each.  The same holds with an
open band about it taken out.

## Main results

* `NormalSurfaces.Haken.exists_sides`, `NormalSurfaces.Haken.exists_shrunk_sides`.
* `NormalSurfaces.Haken.addHom_int_eq_zero_of_hasExactCocyclesList`.
-/

open Set Topology Filter
open scoped Real

namespace NormalSurfaces.Haken

/-- **A modulus with exact cocycles leaves no homomorphism to the integers.** -/
theorem addHom_int_eq_zero_of_hasExactCocyclesList {n : ℕ} {g : TetrahedralGluing (Fin n)}
    (hg : TopManifold.IsClosedManifold 3 g.space) [ConnectedSpace g.space] {p : ℕ} (hp : 2 ≤ p)
    (hex : hasExactCocyclesList g.numberList p = true) (x : g.space)
    (ψ : Additive (FundamentalGroup g.space x) →+ ℤ) : ψ = 0 := by
  have hT := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hg).1
  have := hg.1
  have := hg.2.1
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hT
  have : PathConnectedSpace g.space := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : NeZero p := ⟨by omega⟩
  refine AddMonoidHom.ext fun γ => ?_
  -- every value is divisible by every power of `p`
  generalize hk : (ψ γ).natAbs = k
  induction k using Nat.strong_induction_on generalizing ψ with
  | _ k ih =>
    have hdvd : ∀ δ, (p : ℤ) ∣ ψ δ := fun δ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
      (DFunLike.congr_fun (addHom_eq_zero_of_forall_isExactCocycle hT.semilocallySimplyConnected
        ((hasExactCocyclesList_iff p).1 hex) x ((Int.castAddHom (ZMod p)).comp ψ)) δ)
    by_contra hne
    let ψ' : Additive (FundamentalGroup g.space x) →+ ℤ :=
      { toFun := fun δ => ψ δ / p
        map_zero' := by simp
        map_add' := fun δ δ' => by rw [map_add, Int.add_ediv_of_dvd_left (hdvd δ)] }
    have hmul : ψ γ = p * ψ' γ := (Int.mul_ediv_cancel' (hdvd γ)).symm
    have hne' : ψ' γ ≠ 0 := fun h => hne (by simp [hmul, h])
    have hlt : (ψ' γ).natAbs < k := by
      rw [← hk, hmul, Int.natAbs_mul, Int.natAbs_natCast]
      exact lt_mul_left (Int.natAbs_pos.2 hne') hp
    exact hne' (ih _ hlt ψ' rfl)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]

omit [T2Space M] in
/-- Without homomorphisms to the integers every map to the circle has angles. -/
theorem exists_angle_lift (h : ∀ (x : M) (ψ : Additive (FundamentalGroup M x) →+ ℤ), ψ = 0)
    (θ : C(M, Circle)) : ∃ L : C(M, ℝ), ∀ x, Circle.exp (L x) = θ x := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨e, he⟩ := Circle.exp_surjective (θ x)
  have hp := Circle.isAddQuotientCoveringMap_exp
  let toInt : AddSubgroup.zmultiples (2 * π) →+ ℤ :=
    { toFun := fun a => ⌊(a : ℝ) / (2 * π)⌋
      map_zero' := by simp
      map_add' := fun a b => by
        obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 a.2
        obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 b.2
        simp only [AddSubgroup.coe_add, ← hi, ← hj, zsmul_eq_mul, ← add_mul,
          mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), ← Int.cast_add,
          Int.floor_intCast] }
  have htoInt : Function.Injective toInt := (injective_iff_map_eq_zero _).2 fun a ha => by
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 a.2
    change ⌊(a : ℝ) / (2 * π)⌋ = 0 at ha
    rw [← hi, zsmul_eq_mul, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero),
      Int.floor_intCast] at ha
    exact Subtype.ext (by rw [← hi, ha, zero_smul]; rfl)
  let φ := hp.fundamentalGroupToMulOpposite (⟨e, he⟩ : Circle.exp ⁻¹' {θ x})
  let ψ : Additive (FundamentalGroup M x) →+ ℤ :=
    { toFun := fun a => toInt (φ (FundamentalGroup.map θ x (Additive.toMul a))).unop.toAdd
      map_zero' := by rw [toMul_zero, map_one, map_one, MulOpposite.unop_one, toAdd_one, map_zero]
      map_add' := fun a b => by
        simp only [toMul_add, map_mul, MulOpposite.unop_mul, toAdd_mul, map_add]
        exact add_comm _ _ }
  have htriv : ∀ γ, FundamentalGroup.map θ x γ = 1 := fun γ => by
    refine hp.fundamentalGroupToMulOpposite_injective (⟨e, he⟩ : Circle.exp ⁻¹' {θ x}) ?_
    rw [map_one]
    refine MulOpposite.unop_injective (Multiplicative.toAdd.injective (htoInt ?_))
    simpa [ψ, φ] using DFunLike.congr_fun (h x ψ) (Additive.ofMul γ)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp
    |>.existsUnique_continuousMap_lifts_of_range_le
    (f := θ) (a₀ := x) he (by
      rintro _ ⟨γ, rfl⟩
      rw [htriv]
      exact one_mem _)
  exact ⟨L, congrFun hL⟩

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- The angle across a collar is above the middle one exactly on the positive half. -/
theorem pi_lt_angle_iff {t : ℝ} : π < Canon.TwoSidedCut.angle t ↔ 0 < t := by
  rw [Canon.TwoSidedCut.angle, lt_mul_iff_one_lt_right Real.pi_pos, lt_add_iff_pos_right]
  simp

/-- Without homomorphisms to the integers the angle across a connected collar extends to a
function that takes the middle value exactly on the set. -/
theorem exists_cut_angle (C : Canon.TwoSidedCut M) [ConnectedSpace C.surface]
    (h : ∀ (x : M) (ψ : Additive (FundamentalGroup M x) →+ ℤ), ψ = 0) :
    ∃ (L : C(M, ℝ)) (a : ℝ), (∀ x, x ∈ C.surface ↔ L x = a) ∧
      ∀ s t, a < L (C.collar (s, t)) ↔ 0 < t := by
  classical
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.surface)
  -- the map to the circle
  set K := C.collar '' (univ ×ˢ Icc (-1 : ℝ) 1) with hK
  have hKc : IsClosed K := by
    have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
    exact ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  let θ : M → Circle := fun x => if hx : x ∈ range C.collar then
    Circle.exp (Canon.TwoSidedCut.angle (C.coord ⟨x, hx⟩).2) else 1
  have hθ : ∀ s t, θ (C.collar (s, t)) = Circle.exp (Canon.TwoSidedCut.angle t) := fun s t => by
    have hx : C.collar (s, t) ∈ range C.collar := mem_range_self _
    simp only [θ, dif_pos hx]
    rw [show C.coord ⟨_, hx⟩ = (s, t) from
      C.isOpenEmbedding.injective (C.collar_coord ⟨_, hx⟩)]
  have hθK : ∀ x ∈ Kᶜ, θ x = 1 := fun x hx => by
    by_cases hxr : x ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := hxr
      rw [hθ]
      exact Canon.TwoSidedCut.exp_angle_eq_one
        (not_lt.1 fun ht => hx ⟨(s, t), ⟨mem_univ _, abs_le.1 ht.le⟩, rfl⟩)
    · exact dif_neg hxr
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range C.collar
    · obtain ⟨z, rfl⟩ := hx
      rw [← C.isOpenEmbedding.continuousAt_iff]
      refine Continuous.continuousAt ?_
      rw [show θ ∘ C.collar = fun z => Circle.exp (Canon.TwoSidedCut.angle z.2) from
        funext fun z => hθ z.1 z.2]
      unfold Canon.TwoSidedCut.angle
      fun_prop
    · exact continuousAt_const.congr (eventuallyEq_of_mem
        (hKc.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)) hθK).symm
  obtain ⟨L, hL⟩ := exists_angle_lift h ⟨θ, hθc⟩
  -- on the collar the lift is the angle, moved by one amount
  set δ := L (C.collar (s₀, 0)) - Canon.TwoSidedCut.angle 0 with hδ
  have hcol : ∀ s t, L (C.collar (s, t)) = Canon.TwoSidedCut.angle t + δ := by
    have hc := Circle.isCoveringMap_exp.const_of_comp
      (g := fun z : C.surface × ℝ => L (C.collar z) - Canon.TwoSidedCut.angle z.2) (by
        have := C.isOpenEmbedding.continuous
        unfold Canon.TwoSidedCut.angle
        fun_prop) fun z w => by
      simp only [Circle.exp_sub, hL, ContinuousMap.coe_mk]
      rw [← Prod.mk.eta (p := z), ← Prod.mk.eta (p := w), hθ, hθ, div_self', div_self']
    intro s t
    have := hc (s, t) (s₀, 0)
    simp only [← hδ] at this
    linarith
  have hexpδ : Circle.exp δ = 1 := by
    rw [hδ, Circle.exp_sub, hL]
    exact (congrArg (· / _) (hθ s₀ 0)).trans (div_self' _)
  set a := π + δ with ha
  have hzero : ∀ x ∈ C.surface, L x = a := fun x hx => by
    have h0 := hcol ⟨x, hx⟩ 0
    rw [C.collar_zero] at h0
    rw [h0, ha]
    simp [Canon.TwoSidedCut.angle]
  have hoff : ∀ x, x ∉ C.surface → L x ≠ a := fun x hx e => by
    have hθx : θ x = Circle.exp π := by
      rw [show θ x = Circle.exp (L x) from (hL x).symm, e, ha, Circle.exp_add, hexpδ, mul_one]
    by_cases hxr : x ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := hxr
      rw [hθ, Canon.TwoSidedCut.exp_angle_eq_exp_pi_iff] at hθx
      exact hx (C.collar_mem_surface_iff.2 hθx)
    · rw [show θ x = 1 from dif_neg hxr] at hθx
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hθx.symm
      have h2 : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; nlinarith [Real.pi_pos]
      have h3 : 2 * k = 1 := by exact_mod_cast h2
      omega
  refine ⟨L, a, fun x => ⟨hzero x, fun e => by_contra fun hx => hoff x hx e⟩, fun s t => ?_⟩
  rw [hcol, ha, add_lt_add_iff_right, pi_lt_angle_iff]

omit [PathConnectedSpace M] in
/-- In a connected space each component off a collared set reaches the collar. -/
theorem exists_mem_component_collar [PreconnectedSpace M] (C : Canon.TwoSidedCut M)
    [Nonempty C.surface] {x : M} (hx : x ∉ C.surface) :
    ∃ s t, t ≠ 0 ∧ C.collar (s, t) ∈ connectedComponentIn C.surfaceᶜ x := by
  obtain ⟨s₀⟩ := ‹Nonempty C.surface›
  have hR := C.isOpenEmbedding.isOpen_range
  set U := connectedComponentIn C.surfaceᶜ x
  have hUo : IsOpen U := C.isCompact.isClosed.isOpen_compl.connectedComponentIn
  have hxU : x ∈ U := mem_connectedComponentIn hx
  by_cases hcl : closure U ∩ C.surface = ∅
  · have hclU : closure U = U := by
      refine Subset.antisymm ?_ subset_closure
      refine IsPreconnected.subset_connectedComponentIn
        isPreconnected_connectedComponentIn.closure (subset_closure hxU) fun y hy hyS => ?_
      exact hcl.subset ⟨hy, hyS⟩
    have := (IsClopen.eq_univ ⟨closure_eq_iff_isClosed.1 hclU, hUo⟩ ⟨x, hxU⟩)
    exact absurd s₀.2 (connectedComponentIn_subset _ _ (this.symm.subset (mem_univ (s₀ : M))))
  · obtain ⟨y, hy, hyS⟩ := nonempty_iff_ne_empty.2 hcl
    obtain ⟨w, ⟨⟨s, t⟩, rfl⟩, hw⟩ :=
      mem_closure_iff.1 hy _ hR (C.surface_subset_range hyS)
    exact ⟨s, t, fun ht => connectedComponentIn_subset _ _ hw
      (C.collar_mem_surface_iff.2 ht), hw⟩

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- An open part of the complement of a collared set, with open rest, that comes up to the set
along the collar has the whole set as frontier. -/
theorem frontier_eq_surface (C : Canon.TwoSidedCut M) {P Q : Set M} (hP : IsOpen P)
    (hQ : IsOpen Q) (hd : Disjoint P Q) (hPQ : P ∪ Q = C.surfaceᶜ)
    (hlim : ∀ s, ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ i, C.collar (s, t i) ∈ P) :
    frontier P = C.surface := by
  rw [hP.frontier_eq]
  refine Subset.antisymm (fun x ⟨hx, hxP⟩ => ?_) fun x hx => ?_
  · by_contra hxS
    exact disjoint_left.1 ((hd.closure_left hQ)) hx
      ((hPQ.symm.subset hxS).resolve_left hxP)
  · obtain ⟨t, ht, htP⟩ := hlim ⟨x, hx⟩
    refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun i => C.collar (⟨x, hx⟩, t i)) ?_
      (Eventually.of_forall htP), fun hxP => hPQ.subset (Or.inl hxP) hx⟩
    have := (C.isOpenEmbedding.continuous.tendsto (⟨x, hx⟩, 0)).comp
      (tendsto_const_nhds.prodMk_nhds ht)
    rwa [C.collar_zero] at this

/-- **Sides.** A connected collared set in a manifold without homomorphisms of its fundamental
group to the integers has two connected sides, each with the whole set as frontier. -/
theorem exists_sides (C : Canon.TwoSidedCut M) [ConnectedSpace C.surface]
    (h : ∀ (x : M) (ψ : Additive (FundamentalGroup M x) →+ ℤ), ψ = 0) :
    ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = C.surfaceᶜ ∧ frontier A = C.surface ∧ frontier B = C.surface ∧
      (∀ s t, 0 < t → C.collar (s, t) ∈ A) ∧ ∀ s t, t < 0 → C.collar (s, t) ∈ B := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.surface)
  obtain ⟨L, a, hsurf, hpos⟩ := exists_cut_angle C h
  set A := {x | a < L x} with hA
  set B := {x | L x < a} with hB
  have hAo : IsOpen A := isOpen_lt continuous_const L.continuous
  have hBo : IsOpen B := isOpen_lt L.continuous continuous_const
  have hAB : A ∪ B = C.surfaceᶜ := Set.ext fun x => by
    refine ⟨fun hx hxS => ?_, fun hx => (lt_or_gt_of_ne (mt (hsurf x).2 hx)).symm⟩
    rw [mem_union, hA, hB, mem_ofPred_eq, mem_ofPred_eq, (hsurf x).1 hxS] at hx
    exact hx.elim (lt_irrefl a) (lt_irrefl a)
  have hdis : Disjoint A B := disjoint_left.2 fun x (hx : a < L x) (hx' : L x < a) =>
    lt_asymm hx hx'
  have hApos : ∀ s t, C.collar (s, t) ∈ A ↔ 0 < t := hpos
  have hBneg : ∀ s t, C.collar (s, t) ∈ B ↔ t < 0 := fun s t => by
    constructor
    · intro hx
      refine lt_of_le_of_ne (not_lt.1 fun ht => disjoint_left.1 hdis ((hApos s t).2 ht) hx) ?_
      rintro rfl
      exact (hAB.subset (Or.inr hx)) (C.collar_mem_surface_iff.2 rfl)
    · intro ht
      exact (hAB.symm.subset fun h => ht.ne (C.collar_mem_surface_iff.1 h)).resolve_left fun hx =>
        lt_asymm ht ((hApos s t).1 hx)
  have hhalf : ∀ J : Set ℝ, IsPreconnected J → IsPreconnected (C.collar '' (univ ×ˢ J)) :=
    fun J hJ => (isPreconnected_univ.prod hJ).image _ C.isOpenEmbedding.continuous.continuousOn
  have hconn : ∀ (P : Set M) (J : Set ℝ) (t₀ : ℝ), t₀ ∈ J → IsPreconnected J →
      (∀ s t, C.collar (s, t) ∈ P ↔ t ∈ J) → P ⊆ C.surfaceᶜ →
      (∀ x ∈ P, connectedComponentIn C.surfaceᶜ x ⊆ P) → IsConnected P := by
    intro P J t₀ ht₀ hJ hP hPS hcomp
    have h0 : C.collar (s₀, t₀) ∈ P := (hP _ _).2 ht₀
    refine (congrArg IsConnected (?_ : connectedComponentIn C.surfaceᶜ (C.collar (s₀, t₀)) = P)).mp
      (isConnected_connectedComponentIn_iff.2 (hPS h0))
    refine Subset.antisymm (hcomp _ h0) fun x hx => ?_
    obtain ⟨s, t, -, hst⟩ := exists_mem_component_collar C (hPS hx)
    have htJ : t ∈ J := (hP s t).1 (hcomp x hx hst)
    have h1 : C.collar (s, t) ∈ connectedComponentIn C.surfaceᶜ (C.collar (s₀, t₀)) :=
      (hhalf J hJ).subset_connectedComponentIn ⟨(s₀, t₀), ⟨mem_univ _, ht₀⟩, rfl⟩
        (by rintro _ ⟨⟨s', t'⟩, ⟨-, ht'⟩, rfl⟩; exact hPS ((hP s' t').2 ht'))
        ⟨(s, t), ⟨mem_univ _, htJ⟩, rfl⟩
    rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq hst]
    exact mem_connectedComponentIn (hPS hx)
  have hcompA : ∀ x ∈ A, connectedComponentIn C.surfaceᶜ x ⊆ A := fun x hx =>
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hAo hBo hdis
      ((connectedComponentIn_subset _ _).trans hAB.symm.subset)
      ⟨x, mem_connectedComponentIn (hAB.subset (Or.inl hx)), hx⟩
  have hcompB : ∀ x ∈ B, connectedComponentIn C.surfaceᶜ x ⊆ B := fun x hx =>
    isPreconnected_connectedComponentIn.subset_right_of_subset_union hAo hBo hdis
      ((connectedComponentIn_subset _ _).trans hAB.symm.subset)
      ⟨x, mem_connectedComponentIn (hAB.subset (Or.inr hx)), hx⟩
  refine ⟨A, B, hAo, hBo,
    hconn A (Ioi 0) 1 (mem_Ioi.2 one_pos) isPreconnected_Ioi hApos
      (subset_union_left.trans hAB.subset) hcompA,
    hconn B (Iio 0) (-1) (mem_Iio.2 (by norm_num)) isPreconnected_Iio hBneg
      (subset_union_right.trans hAB.subset) hcompB,
    hdis, hAB,
    frontier_eq_surface C hAo hBo hdis hAB fun s => ⟨fun i => ((i : ℝ) + 1)⁻¹,
      by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      fun i => (hApos _ _).2 (by positivity)⟩,
    frontier_eq_surface C hBo hAo hdis.symm ((union_comm _ _).trans hAB) fun s =>
      ⟨fun i => -((i : ℝ) + 1)⁻¹,
        by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg,
        fun i => (hBneg _ _).2 (neg_lt_zero.2 (by positivity))⟩,
    fun s t => (hApos s t).2, fun s t => (hBneg s t).2⟩

omit [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- The complement of the set moves out of an open band into its sides. -/
theorem exists_pushOut (C : Canon.TwoSidedCut M) {a : ℝ} (ha : 0 < a) :
    ∃ Φ : M → M, ContinuousOn Φ C.surfaceᶜ ∧
      (∀ x, x ∉ C.collar '' (univ ×ˢ Ioo (-a) a) → Φ x = x) ∧
      ∀ s t, t ≠ 0 → |t| < a → Φ (C.collar (s, t)) =
        C.collar (s, if 0 < t then a else -a) := by
  classical
  set K := C.collar '' (univ ×ˢ Icc (-a) a) with hK
  have hKc : IsClosed K := by
    have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
    exact ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  let ρ : ℝ → ℝ := fun t => if 0 < t then max t a else min t (-a)
  let Φ : M → M := fun x => if hx : x ∈ range C.collar then
    C.collar ((C.coord ⟨x, hx⟩).1, ρ (C.coord ⟨x, hx⟩).2) else x
  have hΦ : ∀ s t, Φ (C.collar (s, t)) = C.collar (s, ρ t) := fun s t => by
    have hx : C.collar (s, t) ∈ range C.collar := mem_range_self _
    simp only [Φ, dif_pos hx]
    rw [show C.coord ⟨_, hx⟩ = (s, t) from
      C.isOpenEmbedding.injective (C.collar_coord ⟨_, hx⟩)]
  have hfix : ∀ x, x ∉ C.collar '' (univ ×ˢ Ioo (-a) a) → Φ x = x := fun x hx => by
    by_cases hxr : x ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := hxr
      rw [hΦ]
      congr 2
      have h : a ≤ |t| := not_lt.1 fun h => hx ⟨(s, t), ⟨mem_univ _, abs_lt.1 h⟩, rfl⟩
      rcases le_abs.1 h with h' | h'
      · simp [ρ, ha.trans_le h', h']
      · simp [ρ, show ¬ 0 < t by linarith, show t ≤ -a by linarith]
    · exact dif_neg hxr
  refine ⟨Φ, fun x hx => ContinuousAt.continuousWithinAt ?_, hfix, fun s t ht hta => ?_⟩
  · by_cases hxr : x ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := hxr
      have ht : t ≠ 0 := fun e => hx (C.collar_mem_surface_iff.2 e)
      rw [← C.isOpenEmbedding.continuousAt_iff]
      refine ContinuousAt.congr (f := fun z : C.surface × ℝ => C.collar (z.1, ρ z.2)) ?_
        (Eventually.of_forall fun z => (hΦ z.1 z.2).symm)
      refine C.isOpenEmbedding.continuous.continuousAt.comp
        (continuousAt_fst.prodMk (ContinuousAt.comp' (g := ρ) ?_ continuousAt_snd))
      rcases lt_or_gt_of_ne ht with h | h
      · refine ContinuousAt.congr (f := fun t => min t (-a)) (by fun_prop) ?_
        filter_upwards [eventually_lt_nhds h] with u hu
        simp [ρ, not_lt.2 hu.le]
      · refine ContinuousAt.congr (f := fun t => max t a) (by fun_prop) ?_
        filter_upwards [eventually_gt_nhds h] with u hu
        simp [ρ, hu]
    · refine continuousAt_id.congr (eventuallyEq_of_mem
        (hKc.isOpen_compl.mem_nhds fun h => hxr (image_subset_range _ _ h)) fun y hy => ?_)
      exact (hfix y fun h => hy (image_mono (prod_mono_right Ioo_subset_Icc_self) h)).symm
  · rw [hΦ]
    obtain ⟨h1, h2⟩ := abs_lt.1 hta
    rcases lt_or_gt_of_ne ht with h | h
    · simp [ρ, not_lt.2 h.le, h1.le]
    · simp [ρ, h, h2.le]

/-- **Sides with the band out.** The complement of an open band about the set has two closed
connected parts, and each end of the band is on one of them. -/
theorem exists_shrunk_sides (C : Canon.TwoSidedCut M) [ConnectedSpace C.surface]
    (h : ∀ (x : M) (ψ : Additive (FundamentalGroup M x) →+ ℤ), ψ = 0) {a : ℝ} (ha : 0 < a) :
    ∃ A B : Set M, IsClosed A ∧ IsClosed B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ ∧
      (∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t) ∧ ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a := by
  obtain ⟨A, B, hA, hB, hAc, hBc, hd, hAB, -, -, hpos, hneg⟩ := exists_sides C h
  set O := C.collar '' (univ ×ˢ Ioo (-a) a) with hO
  have hOo : IsOpen O := C.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hSO : C.surface ⊆ O := fun x hx =>
    ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, neg_lt_zero.2 ha, ha⟩, C.collar_zero ⟨x, hx⟩⟩
  have hmemO : ∀ s t, C.collar (s, t) ∈ O ↔ |t| < a := fun s t => by
    refine ⟨?_, fun h => ⟨(s, t), ⟨mem_univ _, abs_lt.1 h⟩, rfl⟩⟩
    rintro ⟨z, ⟨-, hz⟩, he⟩
    rw [C.isOpenEmbedding.injective he] at hz
    exact abs_lt.2 hz
  obtain ⟨Φ, hΦc, hfix, hband⟩ := exists_pushOut C ha
  have hside : ∀ P Q : Set M, IsOpen Q → Disjoint P Q → P ∪ Q = C.surfaceᶜ → IsConnected P →
      (∀ x ∈ P, Φ x ∈ P) → IsClosed (P \ O) ∧ IsConnected (P \ O) := by
    intro P Q hQ hPQd hPQ hP hmap
    constructor
    · rw [show P \ O = Oᶜ \ Q from Set.ext fun x => ⟨fun hx => ⟨hx.2, disjoint_left.1 hPQd hx.1⟩,
        fun hx => ⟨(hPQ.symm.subset fun h => hx.1 (hSO h)).resolve_right hx.2, hx.1⟩⟩]
      exact hOo.isClosed_compl.sdiff hQ
    · refine (congrArg IsConnected (?_ : Φ '' P = P \ O)).mp
        (hP.image Φ (hΦc.mono (subset_union_left.trans hPQ.subset)))
      refine Subset.antisymm ?_ fun x hx => ⟨x, hx.1, hfix x hx.2⟩
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hmap x hx, ?_⟩
      by_cases hxO : x ∈ O
      · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hxO
        have ht0 : t ≠ 0 := fun e => hPQ.subset (Or.inl hx) (C.collar_mem_surface_iff.2 e)
        rw [hband s t ht0 (abs_lt.2 ht), hmemO]
        split_ifs <;> simp [abs_of_pos ha]
      · rwa [hfix x hxO]
  have hsign : ∀ (P : Set M) x, x ∈ P →
      (∀ s t, 0 < t → C.collar (s, t) ∈ P → C.collar (s, a) ∈ P) →
      (∀ s t, t < 0 → C.collar (s, t) ∈ P → C.collar (s, -a) ∈ P) → P ⊆ C.surfaceᶜ → Φ x ∈ P := by
    intro P x hx h1 h2 hP
    by_cases hxO : x ∈ O
    · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hxO
      have ht0 : t ≠ 0 := fun e => hP hx (C.collar_mem_surface_iff.2 e)
      rw [hband s t ht0 (abs_lt.2 ht)]
      split_ifs with h
      · exact h1 s t h hx
      · exact h2 s t (lt_of_le_of_ne (not_lt.1 h) ht0) hx
    · rwa [hfix x hxO]
  obtain ⟨hAcl, hAcon⟩ := hside A B hB hd hAB hAc fun x hx =>
    hsign A x hx (fun s _ _ _ => hpos s a ha)
      (fun s t ht h => absurd (hneg s t ht) (disjoint_left.1 hd h))
      (subset_union_left.trans hAB.subset)
  obtain ⟨hBcl, hBcon⟩ := hside B A hA hd.symm ((union_comm _ _).trans hAB) hBc fun x hx =>
    hsign B x hx (fun s t ht h => absurd (hpos s t ht) (disjoint_right.1 hd h))
      (fun s _ _ _ => hneg s (-a) (neg_lt_zero.2 ha))
      (subset_union_right.trans hAB.subset)
  refine ⟨A \ O, B \ O, hAcl, hBcl, hAcon, hBcon, hd.mono sdiff_subset sdiff_subset, ?_,
    fun s t => ?_, fun s t => ?_⟩
  · rw [← union_sdiff_distrib, hAB]
    exact Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨fun h => hx (hSO h), hx⟩⟩
  · rw [Set.mem_sdiff, hmemO, not_lt]
    refine ⟨fun ⟨h1, h2⟩ => (le_abs.1 h2).resolve_right fun h3 =>
      disjoint_left.1 hd h1 (hneg s t (by linarith)), fun ht =>
        ⟨hpos s t (ha.trans_le ht), ht.trans (le_abs_self t)⟩⟩
  · rw [Set.mem_sdiff, hmemO, not_lt]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ht =>
        ⟨hneg s t (by linarith), le_abs.2 (Or.inr (by linarith))⟩⟩
    rcases le_abs.1 h2 with h3 | h3
    · exact absurd h1 (disjoint_left.1 hd (hpos s t (by linarith)))
    · linarith

end NormalSurfaces.Haken
