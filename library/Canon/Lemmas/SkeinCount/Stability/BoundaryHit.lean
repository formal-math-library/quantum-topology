/-
Curves near a transverse one meet the chain only at the boundary near their boundary.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.C1Limit
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# No chain hit near the boundary

Let a curve be transverse to a brane at a boundary point and holomorphic there for a compatible
tame `J`.  A nearby curve with boundary on a nearby Lagrangian meets the nearby chain, close to
that point, only on its own boundary: to first order such a hit is a zero of
`(d, y, r) ↦ dL d + y ∂₀u - r ∂₀c`, which is injective.

## Main results

* `SkeinsOnBranes.NodalMap.partialDeriv_one_mem_range`: the boundary is tangent to the Lagrangian.
* `SkeinsOnBranes.NodalMap.eventually_chain_hit_mem_boundary`: the hits near the boundary.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function Metric Manifold

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

section HalfSpace

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) 1 W]

/-- In an extended chart of a manifold with boundary the boundary is where the first coordinate
vanishes. -/
theorem mem_boundary_iff_extChartAt_zero {p q : W}
    (hq : q ∈ (chartAt (EuclideanHalfSpace n) p).source) :
    q ∈ (𝓡∂ n).boundary W ↔ extChartAt (𝓡∂ n) p q 0 = 0 := by
  have h : (𝓡∂ n).IsInteriorPoint q ↔ extChartAt (𝓡∂ n) p q ∈ interior (range (𝓡∂ n)) :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas _ p) hq).trans
      ⟨fun hc => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ hc,
        fun hc => (chartAt (EuclideanHalfSpace n) p).mem_interior_extend_target
          ((chartAt (EuclideanHalfSpace n) p).map_source hq) hc⟩
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
  have h0 : 0 ≤ extChartAt (𝓡∂ n) p q 0 := by
    have := mem_range_self (f := 𝓡∂ n) (chartAt (EuclideanHalfSpace n) p q)
    rw [range_modelWithCornersEuclideanHalfSpace] at this
    exact this
  change (𝓡∂ n).IsBoundaryPoint q ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h]
  exact ⟨fun hc => le_antisymm (not_lt.1 hc) h0, fun hc hlt => (ne_of_gt hlt) hc⟩

/-- The projection of the model to its boundary hyperplane. -/
private def flatten (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  z - z 0 • EuclideanSpace.single 0 (1 : ℝ)

omit [NeZero n] in
private theorem continuous_flatten [NeZero n] :
    Continuous (flatten : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  unfold flatten; fun_prop

private theorem flatten_zero (z : EuclideanSpace ℝ (Fin n)) : flatten z 0 = 0 := by
  simp [flatten]

private theorem flatten_of_zero {z : EuclideanSpace ℝ (Fin n)} (hz : z 0 = 0) : flatten z = z := by
  simp [flatten, hz]

private theorem flatten_mem_range (z : EuclideanSpace ℝ (Fin n)) : flatten z ∈ range (𝓡∂ n) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (flatten_zero z).ge

private theorem tendsto_flatten {z₀ : EuclideanSpace ℝ (Fin n)} (hz : z₀ 0 = 0) :
    Tendsto flatten (𝓝[range (𝓡∂ n)] z₀) (𝓝[range (𝓡∂ n)] z₀) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall flatten_mem_range⟩
  have := (continuous_flatten.tendsto z₀).mono_left (nhdsWithin_le_nhds (s := range (𝓡∂ n)))
  rwa [flatten_of_zero hz] at this

end HalfSpace

omit [FiniteDimensional ℝ E] in
/-- The mean value estimate on a small piece of a model. -/
private theorem norm_sub_sub_le_of_bound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ A H} {f : A → E}
    {D : A → A →L[ℝ] E} {L : A →L[ℝ] E} {z₀ : A} {r ε : ℝ}
    (h : ∀ z ∈ closedBall z₀ r ∩ range I, HasFDerivWithinAt f (D z) (range I) z ∧ ‖D z - L‖ ≤ ε)
    {x y : A} (hx : x ∈ closedBall z₀ r ∩ range I) (hy : y ∈ closedBall z₀ r ∩ range I)
    {fx fy : E} (hfx : f x = fx) (hfy : f y = fy) :
    ‖fy - fx - L (y - x)‖ ≤ ε * ‖y - x‖ := by
  subst hfx hfy
  exact ((convex_closedBall z₀ r).inter
    I.convex_range).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (h z hz).1.mono inter_subset_right) (fun z hz => (h z hz).2) hx hy

omit [FiniteDimensional ℝ E] in
/-- The mean value estimate along a unit vector. -/
private theorem norm_sub_sub_smul_le_of_bound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ A H} {f : A → E}
    {D : A → A →L[ℝ] E} {L : A →L[ℝ] E} {z₀ : A} {r ε : ℝ}
    (h : ∀ z ∈ closedBall z₀ r ∩ range I, HasFDerivWithinAt f (D z) (range I) z ∧ ‖D z - L‖ ≤ ε)
    {x y : A} (hx : x ∈ closedBall z₀ r ∩ range I) (hy : y ∈ closedBall z₀ r ∩ range I)
    {fx fy : E} (hfx : f x = fx) (hfy : f y = fy) {c : ℝ} {e : A} (he : ‖e‖ = 1)
    (hv : y - x = c • e) :
    ‖fy - fx - c • L e‖ ≤ ε * |c| := by
  have := norm_sub_sub_le_of_bound h hx hy hfx hfy
  rwa [hv, map_smul, norm_smul, he, mul_one, Real.norm_eq_abs] at this

namespace BraneFamily

variable (B : BraneFamily σ IM M)

/-- A point of `L_s` near a given one comes from a point of `M` near the given one. -/
theorem exists_nhds_forall_map_eq (s₀ : ℝ) (m₀ : M) {N : Set M} (hN : N ∈ 𝓝 m₀) :
    ∃ V ∈ 𝓝 (s₀, B.map s₀ m₀), ∀ s m, (s, B.map s m) ∈ V → m ∈ N := by
  have h : (univ ×ˢ N : Set (ℝ × M)) ∈ 𝓝 (s₀, m₀) := prod_mem_nhds univ_mem hN
  rw [B.isClosedEmbedding_map.isInducing.nhds_eq_comap] at h
  obtain ⟨V, hV, hVsub⟩ := mem_comap.1 h
  exact ⟨V, hV, fun s m hm => (hVsub (show (s, m) ∈ _ from hm)).2⟩

/-- The Lagrangians converge with their tangent maps. -/
theorem tendstoC1At_map {Λ : Type*} {l : Filter Λ} {s : Λ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s l (𝓝 s₀)) (m : M) :
    TendstoC1At IM 𝓘(ℝ, E) l (fun a => B.map (s a)) (B.map s₀) m :=
  (tendstoC1At_slice (n := ∞) B.contMDiff_map (by simp) s₀ m).comp_tendsto hs

/-- The chains converge with their tangent maps. -/
theorem tendstoC1At_chainMap {Λ : Type*} {l : Filter Λ} {s : Λ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s l (𝓝 s₀)) (w : B.Chain) :
    TendstoC1At (𝓡∂ 4) 𝓘(ℝ, E) l (fun a => B.chainMap (s a)) (B.chainMap s₀) w :=
  (tendstoC1At_slice (n := ∞) B.contMDiff_chainMap (by simp) s₀ w).comp_tendsto hs

end BraneFamily

namespace NodalMap

variable (u : NodalMap E X) (B : BraneFamily σ IM M) {s₀ : ℝ}

/-- The boundary of a curve on the Lagrangian is tangent to it. -/
theorem partialDeriv_one_mem_range
    (hmap : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s₀))) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) {m : M} (hm : B.map s₀ m = u.toFun p) :
    u.partialDeriv p 1 ∈ range (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) (B.map s₀) m) := by
  set L : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s₀) m with hL
  set a : E := u.partialDeriv p 1 with ha
  by_contra hnot
  have hLinj : Injective L := (B.isLagrangian s₀).1.injective_mfderiv m
  -- `(d, t) ↦ L d - t a` is bounded below
  let T : (F × ℝ) →ₗ[ℝ] E :=
    L.toLinearMap.comp (LinearMap.fst ℝ F ℝ) -
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight a).comp (LinearMap.snd ℝ F ℝ)
  have hT : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have hx' : L x.1 = x.2 • a := sub_eq_zero.1 hx
    by_cases h2 : x.2 = 0
    · rw [h2, zero_smul] at hx'
      exact Prod.ext (hLinj (hx'.trans (map_zero L).symm)) h2
    · exact absurd ⟨x.2⁻¹ • x.1, by rw [map_smul, hx', smul_smul, inv_mul_cancel₀ h2, one_smul]⟩
        hnot
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith hT
  set ε : ℝ := (4 * (K : ℝ))⁻¹ with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have Hu : TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) (𝓝 (0 : ℝ)) (fun _ => u.toFun) u.toFun p :=
    tendstoC1At_slice (G := fun (_ : ℝ) => u.toFun) (n := ∞)
      (u.contMDiff_toFun.comp contMDiff_snd) (by simp) 0 p
  have Hm := B.tendstoC1At_map (s := id) (tendsto_id (x := 𝓝 s₀)) m
  obtain ⟨r, ⟨hru, hrm⟩, hr⟩ := ((((Hu.eventually_norm_fderivWithin_sub_le hεpos).and
    (Hm.eventually_norm_fderivWithin_sub_le hεpos)).mono fun r hr =>
      And.intro hr.1.self_of_nhds hr.2.self_of_nhds).and self_mem_nhdsWithin).exists
  rw [hm] at hrm
  set α := extChartAt (𝓡∂ 2) p
  set μ := extChartAt IM m
  set φ := extChartAt 𝓘(ℝ, E) (u.toFun p)
  have hα0 : α p 0 = 0 := (mem_boundary_iff_extChartAt_zero (mem_chart_source _ p)).1 hp
  -- nearby boundary points and their preimages
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => α p + t • EuclideanSpace.single 1 (1 : ℝ)
  have hzran : ∀ t, z t ∈ range (𝓡∂ 2) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [z, hα0]
  have hz : Tendsto z (𝓝 0) (𝓝[range (𝓡∂ 2)] (α p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hzran⟩
    have : Continuous z := by fun_prop
    simpa [z] using this.tendsto 0
  have hbd : ∀ᶠ t in 𝓝 (0 : ℝ), α.symm (z t) ∈ (𝓡∂ 2).boundary u.carrier := by
    filter_upwards [hz.eventually (extChartAt_target_mem_nhdsWithin p)] with t ht
    have hs := α.map_target ht
    rw [mem_boundary_iff_extChartAt_zero (p := p) (by rwa [← extChartAt_source (𝓡∂ 2)]),
      α.right_inv ht]
    simp [z, hα0]
  obtain ⟨V, hV, hVm⟩ := B.exists_nhds_forall_map_eq s₀ m
    (inter_mem (extChartAt_source_mem_nhds (I := IM) m)
      ((continuousAt_extChartAt (I := IM) m).preimage_mem_nhds (closedBall_mem_nhds _ hr)))
  have hval : Tendsto (fun t => (s₀, u.toFun (α.symm (z t)))) (𝓝 0)
      (𝓝 (s₀, B.map s₀ m)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    rw [hm]
    refine (u.contMDiff_toFun.continuous.tendsto p).comp ?_
    have := ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).tendsto.mono_left
      nhdsWithin_le_nhds).comp hz
    rwa [α.left_inv (mem_extChartAt_source p)] at this
  obtain ⟨t, ⟨htb, htV, htz⟩, ht0⟩ := ((((hbd.and ((hval.eventually hV).and
    (hz.eventually (inter_mem_nhdsWithin _ (closedBall_mem_nhds _ hr))))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists :)
  obtain ⟨mt, hmt⟩ := hmap htb
  obtain ⟨hmts, hmtb⟩ := hVm s₀ mt (hmt.symm ▸ htV)
  set d := μ mt - μ m
  have e1' : ‖φ (u.toFun (α.symm (z t))) - φ (u.toFun p) - t • a‖ ≤ ε * t := by
    have := norm_sub_sub_smul_le_of_bound hru ⟨mem_closedBall_self hr.le, mem_range_self _⟩
      ⟨htz.2, hzran t⟩ (congrArg (fun q => φ (u.toFun q)) (α.left_inv (mem_extChartAt_source p)))
      rfl (c := t) (e := EuclideanSpace.single 1 (1 : ℝ)) (by simp) (by simp [z, α])
    rwa [abs_of_pos (show (0 : ℝ) < t from ht0)] at this
  have e2 : ‖φ (u.toFun (α.symm (z t))) - φ (u.toFun p) - L d‖ ≤ ε * ‖d‖ :=
    norm_sub_sub_le_of_bound hrm ⟨mem_closedBall_self hr.le, mem_range_self _⟩
      ⟨hmtb, extChartAt_target_subset_range m (μ.map_source hmts)⟩
      ((congrArg (fun q => φ (B.map s₀ q)) (μ.left_inv (mem_extChartAt_source m))).trans
        (congrArg φ hm))
      ((congrArg (fun q => φ (B.map s₀ q)) (μ.left_inv hmts)).trans (congrArg φ hmt))
  have hTle : ‖T (d, t)‖ ≤ ε * t + ε * ‖d‖ := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add e1' e2))
    congr 1
    change L d - t • a = _
    abel
  have h3 : ‖((d, t) : F × ℝ)‖ ≤ K * ‖T (d, t)‖ := by
    simpa using hK.le_mul_dist (d, t) 0
  have h4 : ‖d‖ ≤ ‖((d, t) : F × ℝ)‖ := norm_fst_le ((d, t) : F × ℝ)
  have h5 : t ≤ ‖((d, t) : F × ℝ)‖ := (le_abs_self t).trans (norm_snd_le ((d, t) : F × ℝ))
  have hKε : (K : ℝ) * ε = 4⁻¹ := by
    rw [hε, mul_inv, mul_comm (4 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h6 := h3.trans (mul_le_mul_of_nonneg_left hTle K.coe_nonneg)
  nlinarith [show (0 : ℝ) < t from ht0]

/-- At a boundary point of transversality the first order map of a hit near the boundary is
injective. -/
private theorem eq_zero_of_firstOrder_eq_zero {p₀ : u.carrier}
    (hp : p₀ ∈ (𝓡∂ 2).boundary u.carrier)
    (hmap : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s₀)))
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJt : (σ s₀).IsTamed J)
    (hJc : B.IsCompatible s₀ J)
    (hhol : u.partialDeriv p₀ 0 = J (u.toFun p₀) (u.partialDeriv p₀ 1))
    (mm : M ⊕ M) (hm : B.map s₀ (Sum.elim id id mm) = u.toFun p₀)
    (htr : LinearIndependent ℝ ![u.partialDeriv p₀ 1, (show E from mfderiv IM 𝓘(ℝ, E) (B.map s₀)
      (Sum.elim id id mm) (B.vectorField s₀ (Sum.elim id id mm)))])
    {x : F × ℝ × ℝ}
    (hx : (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) (B.map s₀) (Sum.elim id id mm)) x.1 +
      x.2.1 • u.partialDeriv p₀ 0 -
      x.2.2 • (show EuclideanSpace ℝ (Fin 4) →L[ℝ] E from
        mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s₀) (B.boundaryParam mm))
          (EuclideanSpace.single 0 1) = 0) : x = 0 := by
  set m := Sum.elim id id mm with hm_def
  set w₀ := B.boundaryParam mm with hw₀
  set β := extChartAt (𝓡∂ 4) w₀ with hβ
  set e₄ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 with he₄
  set DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s₀) m with hDL
  set DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s₀) w₀ with hDC
  have hw₀b : w₀ ∈ (𝓡∂ 4).boundary B.Chain := B.isBoundary.2.2.1 ▸ mem_range_self mm
  have hβ0 : β w₀ 0 = 0 := (mem_boundary_iff_extChartAt_zero (mem_chart_source _ w₀)).1 hw₀b
  have hout : IsOutwardPointing (𝓡∂ 4) w₀ (-e₄ : EuclideanSpace ℝ (Fin 4)) := by
    refine ⟨hw₀b, 1, one_pos, fun t ht _ => ?_⟩
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    show 0 < (β w₀ - t • (-e₄)) 0
    simp [hβ0, he₄, ht]
  obtain ⟨ρ, wv', hρ, heq⟩ := hJc.startsAlongRays mm (-e₄) hout
  obtain ⟨wv, heq'⟩ : ∃ wv : F, DC e₄ = (sheetSign mm * ρ) • (show E from
      J (B.map s₀ m) (mfderiv IM 𝓘(ℝ, E) (B.map s₀) m (B.vectorField s₀ m))) + DL wv := by
    refine ⟨wv', ?_⟩
    rw [← neg_neg (DC e₄), ← map_neg]
    exact heq
  have hk : sheetSign mm * ρ ≠ 0 := by
    refine mul_ne_zero ?_ hρ.ne'
    cases mm <;> simp [sheetSign]
  obtain ⟨a', ha'⟩ : ∃ a' : F, DL a' = u.partialDeriv p₀ 1 :=
    partialDeriv_one_mem_range u B hmap hp hm
  obtain ⟨d, y, r⟩ := x
  change DL d + y • u.partialDeriv p₀ 0 - r • DC e₄ = 0 at hx
  rw [heq'] at hx
  set k := sheetSign mm * ρ
  set ξ : F := B.vectorField s₀ m with hξ
  set Jm : E →L[ℝ] E := J (B.map s₀ m) with hJm
  have hb : u.partialDeriv p₀ 0 = Jm (DL a') := by
    rw [hJm, hm]
    exact hhol.trans (congrArg (J (u.toFun p₀)) ha'.symm)
  rw [hb] at hx
  set e : F := y • a' - (r * k) • ξ with he
  set d' : F := d - r • wv with hd'
  have hsum : DL d' + Jm (DL e) = 0 := by
    refine Eq.trans ?_ hx
    simp only [hd', he, map_sub, map_smul, smul_add]
    change _ = DL d + y • Jm (DL a') - (r • k • Jm (DL ξ) + r • DL wv)
    rw [smul_smul]
    abel
  have hv : DL e = 0 := by
    by_contra hne
    have hpos := hJt (B.map s₀ m) (DL e) hne
    have hj : Jm (DL e) = DL (-d') := by
      rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hsum)
    change 0 < (σ s₀).toFun (B.map s₀ m) ![DL e, Jm (DL e)] at hpos
    rw [hj] at hpos
    exact hpos.ne' ((B.isLagrangian s₀).2.2 m e (-d'))
  have hli := htr
  rw [LinearIndependent.pair_iff] at hli
  obtain ⟨hy, hr⟩ := hli y (-(r * k)) (by
    refine Eq.trans ?_ hv
    rw [he, map_sub, map_smul, map_smul, neg_smul, ← sub_eq_add_neg]
    exact congrArg (fun v : E => y • v - (r * k) • DL ξ) ha'.symm)
  have hr0 : r = 0 := (mul_eq_zero.1 (neg_eq_zero.1 hr)).resolve_right hk
  have hd : DL d = 0 := by
    simpa [hd', he, hy, hr0] using hsum
  have hd0 : d = 0 :=
    (B.isLagrangian s₀).1.injective_mfderiv m (hd.trans (map_zero DL).symm)
  simp [hy, hr0, hd0]

/-- Near a boundary point where a curve is transverse to the brane and holomorphic for a
compatible tame `J`, nearby curves with boundary on the nearby Lagrangians meet the nearby
chains, close to their boundary, only on their own boundary. -/
theorem eventually_chain_hit_mem_boundary {Λ : Type*} {l : Filter Λ} {s : Λ → ℝ}
    (hs : Tendsto s l (𝓝 s₀)) {h : Λ → u.carrier → X} {p₀ : u.carrier}
    (hh : TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) l h u.toFun p₀) {R : Set u.carrier} (hR : R ∈ 𝓝 p₀)
    (hhb : ∀ᶠ a in l, MapsTo (h a) ((𝓡∂ 2).boundary u.carrier ∩ R) (range (B.map (s a))))
    (hp : p₀ ∈ (𝓡∂ 2).boundary u.carrier)
    (hmap : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s₀)))
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJt : (σ s₀).IsTamed J)
    (hJc : B.IsCompatible s₀ J)
    (hhol : u.partialDeriv p₀ 0 = J (u.toFun p₀) (u.partialDeriv p₀ 1))
    (htr : ∀ m, B.map s₀ m = u.toFun p₀ → LinearIndependent ℝ ![u.partialDeriv p₀ 1,
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s₀) m (B.vectorField s₀ m))])
    {w₀ : B.Chain} (hw : w₀ ∈ range B.boundaryParam) (h₀ : u.toFun p₀ = B.chainMap s₀ w₀) :
    ∀ᶠ x : Λ × u.carrier × B.Chain in l ×ˢ (𝓝 p₀ ×ˢ 𝓝 w₀),
      h x.1 x.2.1 = B.chainMap (s x.1) x.2.2 → x.2.1 ∈ (𝓡∂ 2).boundary u.carrier := by
  obtain ⟨mm, rfl⟩ := hw
  set m := Sum.elim id id mm with hm_def
  have hm : B.map s₀ m = u.toFun p₀ := by rw [h₀, B.chainMap_boundaryParam]
  have hbdC : range B.boundaryParam = (𝓡∂ 4).boundary B.Chain := B.isBoundary.2.2.1
  have hw₀b : B.boundaryParam mm ∈ (𝓡∂ 4).boundary B.Chain := hbdC ▸ mem_range_self mm
  set w₀ := B.boundaryParam mm with hw₀
  set α := extChartAt (𝓡∂ 2) p₀ with hα
  set β := extChartAt (𝓡∂ 4) w₀ with hβ
  set μ := extChartAt IM m with hμ
  set φ := extChartAt 𝓘(ℝ, E) (u.toFun p₀) with hφ
  have hα0 : α p₀ 0 = 0 := (mem_boundary_iff_extChartAt_zero (mem_chart_source _ p₀)).1 hp
  have hβ0 : β w₀ 0 = 0 := (mem_boundary_iff_extChartAt_zero (mem_chart_source _ w₀)).1 hw₀b
  set e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he₂
  set e₄ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 with he₄
  set Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p₀ with hDu
  set DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s₀) m with hDL
  set DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s₀) w₀ with hDC
  -- the first order map is injective
  let T : (F × ℝ × ℝ) →ₗ[ℝ] E :=
    DL.toLinearMap.comp (LinearMap.fst ℝ F (ℝ × ℝ)) +
      ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ F (ℝ × ℝ))).smulRight (Du e₂) -
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ F (ℝ × ℝ))).smulRight (DC e₄)
  have hTapp : ∀ d y r, T (d, y, r) = DL d + y • Du e₂ - r • DC e₄ := fun d y r => rfl
  have hT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx =>
    eq_zero_of_firstOrder_eq_zero u B hp hmap hJt hJc hhol mm hm (htr m hm) hx
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith hT
  set ε : ℝ := (4 * (K : ℝ))⁻¹ with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have Hm := B.tendstoC1At_map hs m
  have Hc := B.tendstoC1At_chainMap hs w₀
  obtain ⟨r, ⟨hru, hrm, hrc⟩, hr⟩ := (((hh.eventually_norm_fderivWithin_sub_le hεpos).and
    ((Hm.eventually_norm_fderivWithin_sub_le hεpos).and
      (Hc.eventually_norm_fderivWithin_sub_le hεpos))).and self_mem_nhdsWithin).exists
  rw [hm] at hrm
  rw [← h₀] at hrc
  -- everything happens in the small pieces of the models
  set Fl := l ×ˢ (𝓝 p₀ ×ˢ 𝓝 w₀) with hFl
  have hfst : Tendsto (fun x : Λ × u.carrier × B.Chain => x.1) Fl l := tendsto_fst
  have hqx : Tendsto (fun x : Λ × u.carrier × B.Chain => x.2.1) Fl (𝓝 p₀) :=
    tendsto_fst.comp tendsto_snd
  have hwx : Tendsto (fun x : Λ × u.carrier × B.Chain => x.2.2) Fl (𝓝 w₀) :=
    tendsto_snd.comp tendsto_snd
  have hzq : Tendsto (fun x : Λ × u.carrier × B.Chain => α x.2.1) Fl
      (𝓝[range (𝓡∂ 2)] (α p₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt p₀).tendsto.comp hqx,
      Eventually.of_forall fun x => mem_range_self _⟩
  have hzw : Tendsto (fun x : Λ × u.carrier × B.Chain => β x.2.2) Fl
      (𝓝[range (𝓡∂ 4)] (β w₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt w₀).tendsto.comp hwx,
      Eventually.of_forall fun x => mem_range_self _⟩
  have hzq' := (tendsto_flatten hα0).comp hzq
  have hzw' := (tendsto_flatten hβ0).comp hzw
  obtain ⟨V, hV, hVm⟩ := B.exists_nhds_forall_map_eq s₀ m
    (inter_mem (extChartAt_source_mem_nhds (I := IM) m)
      ((continuousAt_extChartAt (I := IM) m).preimage_mem_nhds (closedBall_mem_nhds _ hr)))
  rw [hm] at hV
  have hq' : Tendsto (fun x : Λ × u.carrier × B.Chain => α.symm (flatten (α x.2.1))) Fl
      (𝓝 p₀) := by
    have := ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) p₀).tendsto.mono_left
      nhdsWithin_le_nhds).comp hzq'
    rwa [α.left_inv (mem_extChartAt_source p₀)] at this
  have hVq : ∀ᶠ x in Fl, (s x.1, h x.1 (α.symm (flatten (α x.2.1)))) ∈ V :=
    ((hs.comp hfst).prodMk_nhds (hh.tendsto_comp_symm.comp (hfst.prodMk hzq'))).eventually hV
  have hVw : ∀ᶠ x in Fl, (s x.1, B.chainMap (s x.1) (β.symm (flatten (β x.2.2)))) ∈ V :=
    ((hs.comp hfst).prodMk_nhds
      (h₀ ▸ Hc.tendsto_comp_symm.comp (hfst.prodMk hzw'))).eventually hV
  filter_upwards [hfst.eventually hru, hfst.eventually hrm, hfst.eventually hrc,
    hfst.eventually hhb, hq'.eventually hR, hVq, hVw,
    hqx.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p₀),
    hwx.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 4) w₀),
    hzq.eventually (inter_mem_nhdsWithin _ (closedBall_mem_nhds _ hr)),
    hzw.eventually (inter_mem_nhdsWithin _ (closedBall_mem_nhds _ hr)),
    hzq'.eventually (inter_mem (inter_mem_nhdsWithin _ (closedBall_mem_nhds _ hr))
      (extChartAt_target_mem_nhdsWithin p₀)),
    hzw'.eventually (inter_mem (inter_mem_nhdsWithin _ (closedBall_mem_nhds _ hr))
      (extChartAt_target_mem_nhdsWithin w₀))]
    with x hu' hm' hc' hb' hxR hxVq hxVw hqs hws hzq1 hzw1 hzq2 hzw2 hcross
  obtain ⟨a, q, w⟩ := x
  set q' := α.symm (flatten (α q)) with hq'_def
  set w' := β.symm (flatten (β w)) with hw'_def
  have hq'b : q' ∈ (𝓡∂ 2).boundary u.carrier := by
    rw [mem_boundary_iff_extChartAt_zero (p := p₀)
      (by rw [← extChartAt_source (𝓡∂ 2)]; exact α.map_target hzq2.2)]
    exact (congrFun (congrArg _ (α.right_inv hzq2.2)) 0).trans (flatten_zero _)
  have hw'b : w' ∈ range B.boundaryParam := by
    rw [hbdC, mem_boundary_iff_extChartAt_zero (p := w₀)
      (by rw [← extChartAt_source (𝓡∂ 4)]; exact β.map_target hzw2.2)]
    exact (congrFun (congrArg _ (β.right_inv hzw2.2)) 0).trans (flatten_zero _)
  obtain ⟨mq, hmq⟩ := hb' ⟨hq'b, hxR⟩
  obtain ⟨mc, hmc⟩ := hw'b
  have hmw : B.map (s a) (Sum.elim id id mc) = B.chainMap (s a) w' := by
    rw [← hmc, B.chainMap_boundaryParam]
  obtain ⟨hmqs, hmqb⟩ := hVm _ mq (hmq.symm ▸ hxVq)
  obtain ⟨hmws, hmwb⟩ := hVm _ (Sum.elim id id mc) (hmw.symm ▸ hxVw)
  set y := α q 0 with hy
  set t := β w 0 with ht
  set d := μ mq - μ (Sum.elim id id mc) with hd
  have eu : ‖φ (h a q) - φ (h a q') - y • Du e₂‖ ≤ ε * |y| :=
    norm_sub_sub_smul_le_of_bound hu' ⟨hzq2.1.2, hzq2.1.1⟩ ⟨hzq1.2, hzq1.1⟩ rfl
      (congrArg (fun z => φ (h a z)) (α.left_inv hqs)) (by simp [he₂])
      (show α q - flatten (α q) = y • e₂ by simp [flatten, hy, he₂])
  have em : ‖φ (h a q') - φ (B.chainMap (s a) w') - DL d‖ ≤ ε * ‖d‖ :=
    norm_sub_sub_le_of_bound hm'
      ⟨hmwb, extChartAt_target_subset_range m (μ.map_source hmws)⟩
      ⟨hmqb, extChartAt_target_subset_range m (μ.map_source hmqs)⟩
      ((congrArg (fun z => φ (B.map (s a) z)) (μ.left_inv hmws)).trans (congrArg φ hmw))
      ((congrArg (fun z => φ (B.map (s a) z)) (μ.left_inv hmqs)).trans (congrArg φ hmq))
  have ec : ‖φ (h a q) - φ (B.chainMap (s a) w') - t • DC e₄‖ ≤ ε * |t| :=
    norm_sub_sub_smul_le_of_bound hc' ⟨hzw2.1.2, hzw2.1.1⟩ ⟨hzw1.2, hzw1.1⟩ rfl
      ((congrArg (fun z => φ (B.chainMap (s a) z)) (β.left_inv hws)).trans
        (congrArg φ hcross.symm))
      (by simp [he₄]) (show β w - flatten (β w) = t • e₄ by simp [flatten, ht, he₄])
  have hTle : ‖T (d, y, t)‖ ≤ ε * |y| + ε * ‖d‖ + ε * |t| := by
    refine le_trans (le_of_eq ?_) ((norm_add₃_le).trans (add_le_add (add_le_add eu em)
      ((norm_neg _).trans_le ec)))
    rw [← norm_neg (T _), hTapp]
    congr 1
    abel
  set N := ‖((d, y, t) : F × ℝ × ℝ)‖ with hN
  have h3 : N ≤ K * ‖T (d, y, t)‖ := by simpa [hN] using hK.le_mul_dist (d, y, t) 0
  have hd' : ‖d‖ ≤ N := norm_fst_le ((d, y, t) : F × ℝ × ℝ)
  have hy' : |y| ≤ N := (norm_fst_le ((y, t) : ℝ × ℝ)).trans (norm_snd_le ((d, y, t) : F × ℝ × ℝ))
  have ht' : |t| ≤ N := (norm_snd_le ((y, t) : ℝ × ℝ)).trans (norm_snd_le ((d, y, t) : F × ℝ × ℝ))
  have hKε : (K : ℝ) * ε = 4⁻¹ := by
    rw [hε, mul_inv, mul_comm (4 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h6 := h3.trans (mul_le_mul_of_nonneg_left hTle K.coe_nonneg)
  have hN0 : N = 0 := by
    nlinarith [norm_nonneg ((d, y, t) : F × ℝ × ℝ)]
  rw [mem_boundary_iff_extChartAt_zero (p := p₀) (by rwa [← extChartAt_source (𝓡∂ 2)])]
  exact abs_eq_zero.1 (le_antisymm (hy'.trans hN0.le) (abs_nonneg _))

end NodalMap

end SkeinsOnBranes
