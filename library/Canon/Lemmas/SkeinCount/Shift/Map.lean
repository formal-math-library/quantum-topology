/-
Lemmas only: maps of surfaces that leave the four-chain of a brane at their boundary.
-/
import Canon.Lemmas.Manifold.TubeIntersection.Count
import Canon.Lemmas.SkeinCount.BraneFamily
import Canon.Lemmas.SkeinCount.Shift.Boundary

/-!
# Shifted maps of surfaces

A map of a surface with its boundary on a Lagrangian is shifted along `Jν` near its boundary.  If it
leaves the four-chain at its boundary, as holomorphic maps do, then the shifted maps meet the chain
only near the interior points where the map itself does.

## Main definitions

* `SkeinsOnBranes.BraneFamily.LeavesChain`: maps that leave the chain at their boundary.
* `SkeinsOnBranes.BraneFamily.ShiftsBoundary`: the shifts along `Jν`.

## Main results

* `SkeinsOnBranes.BraneFamily.LeavesChain.exists_notMem_range`: the shifted maps near the boundary.
* `SkeinsOnBranes.BraneFamily.LeavesChain.exists_intersectionSign_eq`: their signs.
* `SkeinsOnBranes.BraneFamily.LeavesChain.exists_transverse`: they are transverse to the chain.
* `SkeinsOnBranes.BraneFamily.leavesChain_of_isHolomorphic`: maps that are holomorphic along their
  boundary leave the chain.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → X}

/-- An alternating form of degree two, as a linear function of the second vector. -/
private def pairing (α : E [⋀^Fin 2]→L[ℝ] ℝ) (v : E) : E →ₗ[ℝ] ℝ where
  toFun w := α ![v, w]
  map_add' := (α.toAlternatingMap.curryLeft v).map_vecCons_add ![]
  map_smul' := (α.toAlternatingMap.curryLeft v).map_vecCons_smul ![]

omit [FiniteDimensional ℝ E] in
private theorem pairing_comm (α : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) :
    pairing α v w = -pairing α w v := by
  refine Eq.trans (congrArg α ?_)
    (α.toAlternatingMap.map_swap ![w, v] (i := 0) (j := 1) (by decide))
  ext k; fin_cases k <;> rfl

/-- The first coordinate vector points into the chain. -/
private theorem isOutwardPointing_boundaryParam (B : BraneFamily σ IM M) (m : M ⊕ M) :
    Manifold.IsOutwardPointing (𝓡∂ 4) (B.boundaryParam m)
      (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) := by
  have hb : B.boundaryParam m ∈ (𝓡∂ 4).boundary B.Chain :=
    (B.isBoundary.2.2.1 : range B.boundaryParam = _) ▸ mem_range_self m
  have h0 := (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
    (mem_chart_source _ (B.boundaryParam m))).1 hb
  refine ⟨hb, 1, one_pos, fun t ht _ => ?_⟩
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  show 0 < (extChartAt (𝓡∂ 4) (B.boundaryParam m) (B.boundaryParam m) -
    t • (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))) 0
  rw [smul_neg, sub_neg_eq_add, PiLp.add_apply, h0, zero_add, PiLp.smul_apply]
  simp [ht]

/-- At its boundary the chain leaves the Lagrangian in a direction which the form pairs with the
tangent vectors of the Lagrangian as the metric does with a multiple of the vector field. -/
theorem exists_form_chainMap_eq (B : BraneFamily σ IM M) (s : P) (m : M ⊕ M) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ w : TangentSpace IM (Sum.elim id id m : M),
      (σ s).toFun (B.map s (Sum.elim id id m))
        ![mfderiv IM 𝓘(ℝ, E) (B.map s) (Sum.elim id id m) w,
          (show EuclideanSpace ℝ (Fin 4) →L[ℝ] E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s)
            (B.boundaryParam m)) (EuclideanSpace.single 0 1)] =
        k * (B.metric s).inner _ (B.vectorField s (Sum.elim id id m)) w := by
  let β : E → E →ₗ[ℝ] ℝ := pairing ((σ s).toFun (B.map s (Sum.elim id id m)))
  let e₄ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam m)
  obtain ⟨r₀, hr₀, h'⟩ := B.startsAlongCovectors s m (-e₄ : EuclideanSpace ℝ (Fin 4))
    (isOutwardPointing_boundaryParam B m)
  refine ⟨sheetSign m * r₀, mul_ne_zero (by cases m <;> simp [sheetSign]) hr₀.ne', fun w => ?_⟩
  refine Eq.trans ?_ (h' w)
  have h1 : DC e₄ = -DC (-e₄) := by rw [map_neg, neg_neg]
  exact congrArg (β (mfderiv IM 𝓘(ℝ, E) (B.map s) (Sum.elim id id m) w)) h1

variable (E) in
/-- The derivative of a map of a surface along the `k`-th coordinate of the preferred chart: at a
boundary point `k = 1` runs along the boundary and `k = 0` points into the surface. -/
def surfaceDeriv (f : S → X) (p : S) (k : Fin 2) : E :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single k (1 : ℝ))

variable (B s f)

/-- The map `f` **leaves the chain at its boundary**: its boundary lies on the Lagrangian and meets
the chain in the boundary of the chain only, and there the form pairs the direction in which `f`
leaves the Lagrangian with the plane spanned by the boundary and `ξ` in another way than the
direction of the chain. -/
def LeavesChain : Prop :=
  MapsTo f ((𝓡∂ 2).boundary S) (range (B.map s)) ∧
    ∀ p ∈ (𝓡∂ 2).boundary S,
      (∀ w, f p = B.chainMap s w → w ∈ range B.boundaryParam) ∧
      ∀ m, B.map s m = f p → ∀ τ : TangentSpace IM m,
        (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m τ) = surfaceDeriv E f p 1 →
        (B.metric s).inner m (B.vectorField s m) τ * (σ s).toFun (B.map s m)
          ![mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m), surfaceDeriv E f p 0] ≠
        (B.metric s).inner m (B.vectorField s m) (B.vectorField s m) *
          (σ s).toFun (B.map s m) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m τ, surfaceDeriv E f p 0]

/-- The maps `Φ (t, ·)` **shift the boundary of `f` along `Jν`**, for unit vectors `ν` orthogonal to
the boundary and to `ξ`. -/
def ShiftsBoundary (Φ : ℝ × S → X) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ Φ ∧ (∀ p, Φ (0, p) = f p) ∧
    ∀ p ∈ (𝓡∂ 2).boundary S, ∃ (m : M) (τ ν : TangentSpace IM m), B.map s m = f p ∧
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m τ) = surfaceDeriv E f p 1 ∧
      ((B.metric s).inner m τ ν = 0 ∧ (B.metric s).inner m (B.vectorField s m) ν = 0 ∧
        (B.metric s).inner m ν ν = 1) ∧
      ∀ w : TangentSpace IM m, (σ s).toFun (B.map s m) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ (t, p)) 0 (1 : ℝ)] = (B.metric s).inner m w ν

variable {B s f}

/-- Near its boundary a map shifted along `Jν` leaves the chain, if the map leaves the Lagrangian in
a direction `v` for which the covectors of `v` and `ξ` are independent on the plane spanned by the
boundary and `ξ`. -/
theorem ShiftsBoundary.eventually_eq_zero [IsManifold (𝓡∂ 2) ∞ S] {Φ : ℝ × S → X}
    (hΦ : B.ShiftsBoundary s f Φ)
    (hL : MapsTo f ((𝓡∂ 2).boundary S) (range (B.map s))) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S)
    (h : ∀ m, B.map s m = f p → ∀ τ : TangentSpace IM m,
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m τ) = surfaceDeriv E f p 1 →
      (B.metric s).inner m (B.vectorField s m) τ * (σ s).toFun (B.map s m)
        ![mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m), surfaceDeriv E f p 0] ≠
      (B.metric s).inner m (B.vectorField s m) (B.vectorField s m) *
        (σ s).toFun (B.map s m) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m τ, surfaceDeriv E f p 0])
    {w : B.Chain} (hw : w ∈ range B.boundaryParam) (hpw : f p = B.chainMap s w) :
    ∀ᶠ x : ℝ × S × B.Chain in 𝓝 (0, p, w), Φ (x.1, x.2.1) = B.chainMap s x.2.2 →
      x.1 = 0 ∧ x.2.1 ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨hΦs, hΦ0, hΦν⟩ := hΦ
  obtain ⟨mm, rfl⟩ := hw
  obtain ⟨m, τ, ν, hm, hτ, ⟨hν1, hν2, hν3⟩, hV⟩ := hΦν p hp
  obtain rfl : m = Sum.elim id id mm :=
    B.injective_map s (hm.trans (hpw.trans (B.chainMap_boundaryParam s mm)))
  have hbd : range B.boundaryParam = (𝓡∂ 4).boundary B.Chain := B.isBoundary.2.2.1
  have hC : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (B.chainMap s) :=
    B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id)
  have hi : ContMDiff IM 𝓘(ℝ, E) ∞ (B.map s) :=
    B.contMDiff_map.comp (contMDiff_const.prodMk contMDiff_id)
  refine Manifold.eventually_eq_zero_and_mem_boundary (hΦs.of_le (by simp)) (hC.of_le (by simp))
    (B.isLagrangian s).1.isEmbedding (hi.of_le (by simp)) (fun q hq => hΦ0 q ▸ hL hq)
    (fun w' hw' => ?_) hp (hbd ▸ mem_range_self mm) (hm.trans (hΦ0 p).symm) ((hΦ0 p).trans hpw)
    (a := EuclideanSpace.single 0 1) (by simp) (b := EuclideanSpace.single 0 1) (by simp)
    fun d t y r hx => ?_
  · obtain ⟨n, rfl⟩ := hbd ▸ hw'
    exact ⟨_, (B.chainMap_boundaryParam s n).symm⟩
  let β : E → E →ₗ[ℝ] ℝ := pairing ((σ s).toFun (B.map s (Sum.elim id id mm)))
  let DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) (Sum.elim id id mm)
  let DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam mm)
  let g : F →L[ℝ] F →L[ℝ] ℝ := (B.metric s).inner (Sum.elim id id mm)
  let ξ : F := B.vectorField s (Sum.elim id id mm)
  let V : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ (t, p)) 0 (1 : ℝ)
  let e₄ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hLL (v w : F) : β (DL v) (DL w) = 0 := (B.isLagrangian s).2.2 _ v w
  have hV' (w : F) : β (DL w) V = g w ν := hV w
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℝ, k ≠ 0 ∧ ∀ w : F, β (DL w) (DC e₄) = k * g ξ w :=
    B.exists_form_chainMap_eq s mm
  have hΦ' : (show ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) Φ (0, p)) (t, y • EuclideanSpace.single 0 1) =
      t • V + y • surfaceDeriv E f p 0 := by
    have h1 : (fun q => Φ (0, q)) = f := funext hΦ0
    have h2 := mfderiv_prod_eq_add_apply
      (v := ((t, y • EuclideanSpace.single 0 1) : ℝ × EuclideanSpace ℝ (Fin 2)))
      (hΦs.mdifferentiable (by simp) (0, p))
    dsimp only at h2
    rw [h1] at h2
    let V' : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => Φ (s, p)) 0
    let Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p
    have h3 : V' t = t • V' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    exact h2.trans (congrArg₂ (· + ·) h3 (Du.map_smul y _))
  have hx' : DL d + (t • V + y • surfaceDeriv E f p 0) - r • DC e₄ = 0 :=
    (congrArg (fun z => DL d + z - r • DC e₄) hΦ'.symm).trans hx
  have key (w : F) : t * g w ν + y * β (DL w) (surfaceDeriv E f p 0) - r * (k * g ξ w) = 0 := by
    have := congrArg (β (DL w)) hx'
    simpa only [map_add, map_sub, map_smul, smul_eq_mul, map_zero, hLL, hV', hk', zero_add]
      using this
  have h0 : g ξ τ * β (DL ξ) (surfaceDeriv E f p 0) ≠ g ξ ξ * β (DL τ) (surfaceDeriv E f p 0) :=
    h _ hm τ hτ
  have h1 := key τ
  have h2 := key ξ
  have h3 := key ν
  rw [show g τ ν = 0 from hν1, mul_zero, zero_add] at h1
  rw [show g ξ ν = 0 from hν2, mul_zero, zero_add] at h2
  rw [show g ν ν = 1 from hν3, show g ξ ν = 0 from hν2] at h3
  have hy : y = 0 := by
    have h4 : y * (g ξ τ * β (DL ξ) (surfaceDeriv E f p 0) -
        g ξ ξ * β (DL τ) (surfaceDeriv E f p 0)) = 0 := by
      linear_combination g ξ τ * h2 - g ξ ξ * h1
    exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h0)
  have hξ : g ξ ξ ≠ 0 := fun h5 => by
    have h6 : ξ = 0 := by_contra fun h6 => ((B.metric s).pos _ ξ h6).ne' h5
    have h7 : g ξ τ = 0 := by rw [h6, map_zero]; rfl
    exact h0 (by rw [h7, h5, zero_mul, zero_mul])
  have hr : r = 0 := by
    rw [hy] at h2
    have h4 : r * (k * g ξ ξ) = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 h4).resolve_right (mul_ne_zero hk hξ)
  have ht : t = 0 := by
    rw [hy] at h3
    linear_combination h3
  rw [hy, hr, ht, zero_smul, zero_smul, zero_smul, add_zero, add_zero, sub_zero] at hx'
  rw [hy, hr, ht, (B.isLagrangian s).1.injective_mfderiv _ (hx'.trans (map_zero DL).symm)]
  rfl

/-- Near its boundary a shifted map does not meet the chain. -/
theorem LeavesChain.eventually_forall [T2Space X] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S]
    (h : B.LeavesChain s f)
    {Φ : ℝ × S → X} (hΦ : B.ShiftsBoundary s f Φ) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) :
    ∀ᶠ x : ℝ × S in 𝓝 (0, p), ∀ w, Φ x = B.chainMap s w →
      x.1 = 0 ∧ x.2 ∈ (𝓡∂ 2).boundary S := by
  have hC : Continuous (B.chainMap s) :=
    B.contMDiff_chainMap.continuous.comp (continuous_const.prodMk continuous_id)
  have hΦc := hΦ.1.continuous
  have hQ : IsCompact (B.chainMap s ⁻¹' (Φ '' (Icc (-1) 1 ×ˢ univ))) :=
    (isProperMap_slice B.isProperMap_chainMap s).isCompact_preimage
      ((isCompact_Icc.prod isCompact_univ).image hΦc)
  have h1 : ∀ᶠ x : ℝ × S in 𝓝 (0, p), ∀ w ∈ B.chainMap s ⁻¹' (Φ '' (Icc (-1) 1 ×ˢ univ)),
      Φ x = B.chainMap s w → x.1 = 0 ∧ x.2 ∈ (𝓡∂ 2).boundary S := by
    refine hQ.eventually_forall_of_forall_eventually fun w _ => ?_
    by_cases hw : f p = B.chainMap s w
    · have h2 := hΦ.eventually_eq_zero h.1 hp (h.2 p hp).2 ((h.2 p hp).1 w hw) hw
      have h3 : Tendsto (fun y : (ℝ × S) × B.Chain => (y.1.1, y.1.2, y.2)) (𝓝 ((0, p), w))
          (𝓝 (0, p, w)) := Continuous.tendsto (by fun_prop) _
      exact h3.eventually h2
    · have h2 : ∀ᶠ y : (ℝ × S) × B.Chain in 𝓝 ((0, p), w), Φ y.1 ≠ B.chainMap s y.2 :=
        (isOpen_ne_fun (hΦc.comp continuous_fst) (hC.comp continuous_snd)).mem_nhds
          (show Φ (0, p) ≠ B.chainMap s w by rwa [hΦ.2.1])
      exact h2.mono fun y hy hy' => absurd hy' hy
  filter_upwards [h1, continuous_fst.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)] with x hx hx1 w hw
  exact hx w ⟨x, ⟨hx1, mem_univ _⟩, hw⟩ hw

/-- **Shifted maps miss the chain near their boundary**, if the map leaves the chain there. -/
theorem LeavesChain.exists_notMem_range [T2Space X] [CompactSpace S] [T2Space S]
    [IsManifold (𝓡∂ 2) ∞ S] (h : B.LeavesChain s f) :
    ∃ K ∈ 𝓝ˢ ((𝓡∂ 2).boundary S), IsClosed K ∧ ∀ Φ, B.ShiftsBoundary s f Φ →
      (∀ p ∈ K, p ∈ (𝓡∂ 2).interior S → f p ∉ range (B.chainMap s)) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ K, Φ (t, p) ∉ range (B.chainMap s) := by
  by_cases h0 : ∃ Φ, B.ShiftsBoundary s f Φ
  swap
  · exact ⟨univ, univ_mem, isClosed_univ, fun Φ hΦ => absurd ⟨Φ, hΦ⟩ h0⟩
  obtain ⟨Φ₀, hΦ₀⟩ := h0
  have hr : IsClosed (range (B.chainMap s)) :=
    (isProperMap_slice B.isProperMap_chainMap s).isClosedMap.isClosed_range
  -- near the boundary no interior point of the surface is on the chain
  let U : Set S := {q | ∀ w, f q = B.chainMap s w → q ∈ (𝓡∂ 2).boundary S}
  have hU : (𝓡∂ 2).boundary S ⊆ interior U := fun p hp => mem_interior_iff_mem_nhds.2 <| by
    have h1 : Tendsto (fun q : S => ((0 : ℝ), q)) (𝓝 p) (𝓝 (0, p)) :=
      Continuous.tendsto (by fun_prop) p
    filter_upwards [h1.eventually (h.eventually_forall hΦ₀ hp)] with q hq w hw
    exact (hq w ((hΦ₀.2.1 q).trans hw)).2
  obtain ⟨V, hV, hbV, hVU⟩ := normal_exists_closure_subset
    ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)) isOpen_interior hU
  have hVf : ∀ p ∈ closure V, p ∈ (𝓡∂ 2).interior S → f p ∉ range (B.chainMap s) :=
    fun p hp hpi ⟨w, hw⟩ => (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.1 hpi
      (interior_subset (hVU hp) w hw.symm)
  refine ⟨closure V, mem_of_superset (hV.mem_nhdsSet.2 hbV) subset_closure, isClosed_closure,
    fun Φ hΦ => ⟨hVf, ?_⟩⟩
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ closure V, Φ (t, p) ∈ range (B.chainMap s) → t = 0 := by
    refine isClosed_closure.isCompact.eventually_forall_of_forall_eventually fun p hp => ?_
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hpi | hpb
    · have h1 : ∀ᶠ x : ℝ × S in 𝓝 (0, p), Φ x ∈ (range (B.chainMap s))ᶜ :=
        hΦ.1.continuous.continuousAt.preimage_mem_nhds (hr.isOpen_compl.mem_nhds
          (by rw [hΦ.2.1]; exact hVf p hp hpi))
      exact h1.mono fun x hx hx' => absurd hx' hx
    · exact (h.eventually_forall hΦ hpb).mono fun x hx ⟨w, hw⟩ => (hx w hw.symm).1
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds key, self_mem_nhdsWithin] with t ht ht0 p
    hp hp'
  exact (ne_of_gt ht0) (ht p hp hp')

/-- **Shifts along `Jν` do not change the signs of the points on the chain**, if the map leaves the
chain at its boundary. -/
theorem LeavesChain.exists_intersectionSign_eq [T2Space X] [CompactSpace S] [T2Space S]
    [IsManifold (𝓡∂ 2) ∞ S] (h : B.LeavesChain s f) (o : Manifold.Orientation (𝓡∂ 2) S)
    (o₁ : Manifold.Orientation (𝓡∂ 4) B.Chain) (o₂ : Manifold.Orientation 𝓘(ℝ, E) X) :
    ∃ K ∈ 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ Φ, B.ShiftsBoundary s f Φ → (∀ t, ∀ p ∉ K, Φ (t, p) = f p) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ (𝓡∂ 2).interior S, ∀ w,
        Manifold.intersectionSign o o₁ o₂ (fun p => Φ (t, p)) (B.chainMap s) p w =
          Manifold.intersectionSign o o₁ o₂ f (B.chainMap s) p w := by
  obtain ⟨K, hK, hKc, h⟩ := h.exists_notMem_range
  refine ⟨K, hK, fun Φ hΦ hΦK => (h Φ hΦ).2.mono fun t ht p hp w => ?_⟩
  have h1 (f : S → X) (hf : f p ∉ range (B.chainMap s)) :
      Manifold.intersectionSign o o₁ o₂ f (B.chainMap s) p w = 0 :=
    Manifold.intersectionSign_of_ne fun h' => hf ⟨w, h'.symm⟩
  by_cases hpK : p ∈ K
  · rw [h1 _ (ht p hpK), h1 _ ((h Φ hΦ).1 p hpK hp)]
  · exact Manifold.intersectionSign_congr_of_eventuallyEq
      (eventually_of_mem (hKc.isOpen_compl.mem_nhds hpK) fun p hp => hΦK t p hp)

/-- **Shifted maps are transverse to the chain**, if the map leaves the chain at its boundary and is
transverse to it elsewhere. -/
theorem LeavesChain.exists_transverse [T2Space X] [CompactSpace S] [T2Space S]
    [IsManifold (𝓡∂ 2) ∞ S] (h : B.LeavesChain s f)
    (hf : ∀ p ∈ (𝓡∂ 2).interior S, ∀ w, f p = B.chainMap s w → Surjective
      (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) f (B.chainMap s) p w)) :
    ∃ K ∈ 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ Φ, B.ShiftsBoundary s f Φ → (∀ t, ∀ p ∉ K, Φ (t, p) = f p) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ (t, p))
        (B.chainMap s) := by
  obtain ⟨K, hK, hKc, h⟩ := h.exists_notMem_range
  refine ⟨K, hK, fun Φ hΦ hΦK => (h Φ hΦ).2.mono fun t ht p w hpw => ?_⟩
  have hpK : p ∉ K := fun hpK => ht p hpK ⟨w, hpw.symm⟩
  have h1 : (fun p => Φ (t, p)) =ᶠ[𝓝 p] f :=
    eventually_of_mem (hKc.isOpen_compl.mem_nhds hpK) fun p hp => hΦK t p hp
  have h2 := hf p (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p).resolve_right fun hp =>
    hpK (subset_of_mem_nhdsSet hK hp)) w ((hΦK t p hpK).symm.trans hpw)
  unfold Manifold.sumDeriv at h2 ⊢
  rwa [h1.mfderiv_eq]

/-- For a compatible `J` the form pairs the vectors tangent to `L` with `Jξ` as the metric does with
`ξ`, up to a factor. -/
theorem IsCompatible.exists_form_eq
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hB : B.IsCompatible s J)
    (m : M) : ∃ k : ℝ, ∀ w : TangentSpace IM m, (σ s).toFun (B.map s m)
      ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w,
        J (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))] =
      k * (B.metric s).inner m (B.vectorField s m) w := by
  let β : E → E →ₗ[ℝ] ℝ := pairing ((σ s).toFun (B.map s m))
  let DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) m
  let g : F →L[ℝ] F →L[ℝ] ℝ := (B.metric s).inner m
  let ξ : F := B.vectorField s m
  let Jm : E →L[ℝ] E := J (B.map s m)
  have hLL (v w : F) : β (DL v) (DL w) = 0 := (B.isLagrangian s).2.2 m v w
  have hout := isOutwardPointing_boundaryParam B (.inl m)
  obtain ⟨r₀, -, h₀⟩ := B.startsAlongCovectors s (.inl m) _ hout
  obtain ⟨r₁, (w₁ : F), hr₁, h₁⟩ := hB.startsAlongRays (.inl m) _ hout
  let V : E := -(show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam (.inl m))
    (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))
  have h₀' (w : F) : β (DL w) V = r₀ * g ξ w := (h₀ w).trans (by
    show (1 : ℝ) * r₀ * _ = r₀ * _
    rw [one_mul]; rfl)
  have h₁' : V = r₁ • Jm (DL ξ) + DL w₁ := h₁.trans (by
    show ((1 : ℝ) * r₁) • _ + _ = r₁ • _ + _
    rw [one_mul]; rfl)
  refine ⟨r₁⁻¹ * r₀, fun (w : F) => ?_⟩
  have h2 := h₀' w
  rw [h₁', map_add, map_smul, hLL, add_zero, smul_eq_mul] at h2
  show β (DL w) (Jm (DL ξ)) = r₁⁻¹ * r₀ * g ξ w
  rw [mul_assoc, ← h2, inv_mul_cancel_left₀ hr₁.ne']

/-- A map which is holomorphic along its boundary leaves the chain there, if the direction of the
chain is dual to `Jξ`. -/
theorem leavesChain_of_isHolomorphic
    (hL : MapsTo f ((𝓡∂ 2).boundary S) (range (B.map s)))
    (hC : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ w, f p = B.chainMap s w →
      w ∈ range B.boundaryParam)
    (hξ : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, B.map s m = f p →
      LinearIndependent ℝ ![surfaceDeriv E f p 1,
        (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))])
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJ : (σ s).IsTamed J)
    (hB : ∀ m, ∃ k : ℝ, ∀ w : TangentSpace IM m, (σ s).toFun (B.map s m)
      ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w,
        J (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))] =
      k * (B.metric s).inner m (B.vectorField s m) w)
    (hf : ∀ p ∈ (𝓡∂ 2).boundary S, surfaceDeriv E f p 0 = J (f p) (surfaceDeriv E f p 1)) :
    B.LeavesChain s f := by
  refine ⟨hL, fun p hp => ⟨hC p hp, fun m hm (τ : F) hτ h => ?_⟩⟩
  let β : E → E →ₗ[ℝ] ℝ := pairing ((σ s).toFun (B.map s m))
  let DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) m
  let g : F →L[ℝ] F →L[ℝ] ℝ := (B.metric s).inner m
  let ξ : F := B.vectorField s m
  let Jm : E →L[ℝ] E := J (B.map s m)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ w : F, β (DL w) (Jm (DL ξ)) = k * g ξ w := hB m
  have hτ' : surfaceDeriv E f p 0 = Jm (DL τ) := by
    refine (hf p hp).trans ?_
    show J (f p) (surfaceDeriv E f p 1) = J (B.map s m) (DL τ)
    rw [← hm]
    exact congrArg (J (B.map s m)) hτ.symm
  have h' : g ξ τ * β (DL ξ) (Jm (DL τ)) = g ξ ξ * β (DL τ) (Jm (DL τ)) := by
    rw [← hτ']; exact h
  -- the component of the boundary orthogonal to the field
  let x : F := g ξ ξ • τ - g ξ τ • ξ
  have hβ (v v' z : E) (a a' : ℝ) : β (a • v - a' • v') z = a * β v z - a' * β v' z := by
    have hs (v z : E) : β v z = -β z v := pairing_comm _ v z
    rw [hs, map_sub, map_smul, map_smul, hs v z, hs v' z, smul_eq_mul, smul_eq_mul]
    ring
  have hx : β (DL x) (Jm (DL x)) = 0 := by
    have h1 : β (DL x) (Jm (DL ξ)) = 0 := by
      rw [hk]
      simp only [x, map_sub, map_smul, smul_eq_mul]
      ring
    have h2 : β (DL x) (Jm (DL τ)) = 0 := by
      simp only [x, map_sub, map_smul]
      rw [hβ, ← h', sub_self]
    have h3 : Jm (DL x) = g ξ ξ • Jm (DL τ) - g ξ τ • Jm (DL ξ) := by
      simp only [x, map_sub, map_smul]
    rw [h3, map_sub, map_smul, map_smul, h1, h2, smul_zero, smul_zero, sub_zero]
  have hx0 : DL x = 0 := by_contra fun h0 => (hJ (B.map s m) (DL x) h0).ne' hx
  have hli := LinearIndependent.pair_iff.1 (hξ p hp m hm) (g ξ ξ) (-g ξ τ) (by
    refine Eq.trans ?_ hx0
    simp only [x, map_sub, map_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    exact congrArg (fun v : E => g ξ ξ • v + -g ξ τ • DL ξ) hτ.symm)
  have hξ0 : ξ = 0 := by_contra fun h6 => ((B.metric s).pos m ξ h6).ne' hli.1
  exact (hξ p hp m hm).ne_zero 1 ((congrArg DL hξ0).trans (map_zero DL))

end SkeinsOnBranes.BraneFamily
