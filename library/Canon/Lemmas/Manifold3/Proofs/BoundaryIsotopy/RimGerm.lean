import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Lemmas.Manifold.InjectiveImage
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.RimCoordinates
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.RimLines
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.SurfaceSmoothing
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Corners.Lift

/-!
# The germ of a region between a surface and the boundary, near its sides

A region `R` of a three-manifold `M` lies between a properly embedded surface `S` and the boundary
of `M`, and a flow crosses it (`Manifold3.IsRimFlow`).  Near the surface and near the boundary the
lines of the flow parametrise the region by `[0, 1] × S`, pinched over the boundary of the surface,
once the lengths of the lines are prescribed by a height function on `S` which vanishes on the
boundary of `S` alone.

## Main results

* `Manifold3.IsRimFlow.exists_pushed_germ`: the parametrisation, with values in the manifold pushed
  into its interior.
* `Manifold3.exists_rimGerm`: the parametrisation, with values in the region.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A nonnegative function given near the boundary, where it vanishes exactly on the boundary, is
extended to one with small positive values inside. -/
theorem exists_height_eqOn {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {U V : Set S} (hU : IsOpen U)
    (hVU : closure V ⊆ U) (hbV : (𝓡∂ 2).boundary S ⊆ V) {v : S → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ v U) (hv0 : ∀ x ∈ U, 0 ≤ v x ∧ v x < c)
    (hvb : ∀ x ∈ U, v x = 0 ↔ x ∈ (𝓡∂ 2).boundary S) :
    ∃ w : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ w ∧ (∀ x, 0 ≤ w x ∧ w x < c) ∧
      (∀ x, w x = 0 ↔ x ∈ (𝓡∂ 2).boundary S) ∧ ∀ x ∈ V, w x = v x := by
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡∂ 2)
    hU.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hVU)
  have h0 : ∀ x ∉ U, χ x = 0 := fun x hx => hχ0.self_of_nhdsSet x hx
  have h1 : ∀ x ∈ V, χ x = 1 := fun x hx => hχ1.self_of_nhdsSet x (subset_closure hx)
  refine ⟨fun x => χ x * v x + (1 - χ x) * (c / 2), fun x => ContMDiffAt.add ?_
    ((contMDiffAt_const.sub χ.contMDiff.contMDiffAt).mul contMDiffAt_const), fun x => ?_,
    fun x => ?_, fun x hx => by simp [h1 x hx]⟩
  · by_cases hx : x ∈ U
    · exact χ.contMDiff.contMDiffAt.mul (hv.contMDiffAt (hU.mem_nhds hx))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact (hχ0.filter_mono (nhds_le_nhdsSet (s := Uᶜ) hx)).mono fun y hy => by simp [hy]
  · by_cases hx : x ∈ U
    · obtain ⟨h2, h3⟩ := hχ x
      obtain ⟨h4, h5⟩ := hv0 x hx
      constructor
      · nlinarith
      · nlinarith
    · simp only [h0 x hx]
      constructor <;> linarith
  · by_cases hx : x ∈ U
    · refine ⟨fun h => (hvb x hx).1 ?_, fun h => by simp [h1 x (hbV h), (hvb x hx).2 h]⟩
      obtain ⟨h2, h3⟩ := hχ x
      obtain ⟨h4, h5⟩ := hv0 x hx
      have h6 : χ x * v x = 0 := by nlinarith [mul_nonneg h2 h4]
      have h7 : (1 - χ x) * (c / 2) = 0 := by linarith
      have h8 : χ x = 1 := by
        rcases mul_eq_zero.1 h7 with h | h <;> linarith
      simpa [h8] using h6
    · simp only [h0 x hx]
      exact ⟨fun h => by linarith, fun h => absurd (hVU (subset_closure (hbV h))) hx⟩

/-- Two families that agree over an open set `V`, one used near time `0` and one near time `1`. -/
theorem exists_eventuallyEq_both {S M : Type*} [TopologicalSpace S] {A B : ℝ × S → M} {V : Set S}
    (hV : IsOpen V) (hAB : ∀ p : ℝ × S, p.2 ∈ V → A p = B p) {η : ℝ} (hη : η ≤ 1 / 2) :
    ∃ P : ℝ × S → M, (∀ p : ℝ × S, p.2 ∈ V ∨ p.1 < η → P =ᶠ[𝓝 p] A) ∧
      ∀ p : ℝ × S, p.2 ∈ V ∨ 1 - η < p.1 → P =ᶠ[𝓝 p] B := by
  classical
  have hVo : IsOpen {p : ℝ × S | p.2 ∈ V} := hV.preimage continuous_snd
  refine ⟨fun p => if p.2 ∈ V ∨ p.1 < 1 / 2 then A p else B p, fun p hp =>
    eventually_of_mem ((hVo.union (isOpen_lt continuous_fst continuous_const)).mem_nhds hp)
      fun q hq => if_pos (hq.imp_right fun h => lt_of_lt_of_le h hη), fun p hp =>
    eventually_of_mem ((hVo.union (isOpen_lt continuous_const continuous_fst)).mem_nhds hp)
      fun q hq => ?_⟩
  by_cases h : q.2 ∈ V
  · exact (if_pos (.inl h)).trans (hAB q h)
  · exact if_neg (not_or.2 ⟨h, by linarith [show 1 - η < q.1 from hq.resolve_left h]⟩)

/-- On the segments over a surface, a height function that does not vanish is a change of
coordinates. -/
theorem isLocalDiffeomorphAt_height {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {w : S → ℝ} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ w) (c : ℝ)
    {p : ℝ × S} (hp : w p.2 ≠ 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
      (fun q : ℝ × S => ((c - q.1) * w q.2, q.2)) p := by
  have hw' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × S => w q.2 :=
    hw.comp contMDiff_snd
  have ho : IsOpen {q : ℝ × S | w q.2 ≠ 0} := isOpen_ne_fun hw'.continuous continuous_const
  refine ⟨{ toFun := fun q => ((c - q.1) * w q.2, q.2)
            invFun := fun q => (c - q.1 / w q.2, q.2)
            source := {q | w q.2 ≠ 0}
            target := {q | w q.2 ≠ 0}
            map_source' := fun q hq => hq
            map_target' := fun q hq => hq
            left_inv' := fun q hq => ?_
            right_inv' := fun q hq => ?_
            open_source := ho
            open_target := ho
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, hp, fun q _ => rfl⟩
  · exact Prod.ext (by
      show c - (c - q.1) * w q.2 / w q.2 = q.1
      rw [mul_div_cancel_right₀ _ hq, sub_sub_cancel]) rfl
  · exact Prod.ext (by
      show (c - (c - q.1 / w q.2)) * w q.2 = q.1
      rw [sub_sub_cancel, div_mul_cancel₀ _ hq]) rfl
  · exact (((contMDiff_const.sub contMDiff_fst).mul hw').prodMk contMDiff_snd).contMDiffOn
  · exact (contMDiffOn_const.sub (contMDiffOn_fst.div₀ hw'.contMDiffOn fun q hq => hq)).prodMk
      contMDiffOn_snd

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [T2Space S]
  [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {i : S → M} {R : Set M} {e : M → M} {φ : ℝ → M → M} {ε : ℝ}

local instance chartedSpaceBoundaryGerm :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
  Manifold.BoundaryChart.boundaryChartedSpace 3 M

local instance isManifoldBoundaryGerm : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) :=
  Manifold.BoundaryChart.isManifold_boundary 3 M

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- For short times the lines from the surface stay in the pushed manifold, those from the boundary
stay in the region, and they do not meet, away from the boundary of the surface. -/
theorem IsRimFlow.exists_width (hf : IsRimFlow i R e φ ε) (hic : Continuous i)
    (hRo : IsOpen (R \ range i)) {w : S → ℝ} (hw : Continuous w) {d : S → (𝓡∂ 3).boundary M}
    (hd : Continuous d) (hdR : ∀ x, (d x : M) ∈ R) {V : Set S} (hV : IsOpen V)
    (hVi : ∀ x ∉ V, (𝓡∂ 3).IsInteriorPoint (i x)) (hVd : ∀ x ∉ V, ∀ y, (d x : M) ≠ i y) :
    ∃ η > 0, η ≤ 1 / 2 ∧
      (∀ t ∈ Ico 0 η, ∀ x ∉ V, φ (-(t * w x)) (e (i x)) ∈ e '' (𝓡∂ 3).interior M) ∧
      (∀ t ∈ Ioc (1 - η) 1, ∀ x ∉ V, φ ((1 - t) * w x) (e (d x)) ∈ range e →
        φ ((1 - t) * w x) (e (d x)) ∈ e '' R) ∧
      ∀ t ∈ Ico 0 η, ∀ x ∉ V, ∀ s ∈ Ioc (1 - η) 1, ∀ y ∉ V,
        φ (-(t * w x)) (e (i x)) ≠ φ ((1 - s) * w y) (e (d y)) := by
  have he := hf.contMDiff_push.continuous
  have hφ : Continuous fun q : ℝ × M => φ q.1 q.2 := hf.contMDiff_flow.continuous
  have hA : Continuous fun p : ℝ × S => φ (-(p.1 * w p.2)) (e (i p.2)) :=
    hφ.comp (show Continuous fun p : ℝ × S => (-(p.1 * w p.2), e (i p.2)) by fun_prop)
  have hB : Continuous fun p : ℝ × S => φ ((1 - p.1) * w p.2) (e (d p.2)) :=
    hφ.comp (show Continuous fun p : ℝ × S => ((1 - p.1) * w p.2, e (d p.2)) by fun_prop)
  have hC : IsCompact Vᶜ := hV.isClosed_compl.isCompact
  have hint : IsOpen (e '' (𝓡∂ 3).interior M) :=
    (Manifold.isOpen_image_and_isInteriorPoint (I := 𝓡∂ 3) (I' := 𝓡∂ 3) rfl
      ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)) (fun _ h => h) he.continuousOn
      hf.injective_push.injOn).1
  obtain ⟨O₁, O₂, hO₁, hO₂, hCO₁, hCO₂, hdis⟩ : SeparatedNhds ((fun x => e (i x)) '' Vᶜ)
      ((fun x => e (d x)) '' Vᶜ) := by
    refine .of_isCompact_isCompact (hC.image (he.comp hic))
      (hC.image (he.comp (continuous_subtype_val.comp hd))) (disjoint_left.2 ?_)
    rintro _ ⟨x, -, rfl⟩ ⟨y, hy, h⟩
    exact hVd y hy x (hf.injective_push h)
  obtain ⟨O₃, hO₃, hRO₃⟩ :=
    (he.isClosedEmbedding hf.injective_push).isInducing.isOpen_iff.1 hRo
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Vᶜ,
      φ (-(t * w x)) (e (i x)) ∈ e '' (𝓡∂ 3).interior M ∩ O₁ :=
    hC.eventually_forall_of_forall_eventually fun x hx =>
      hA.continuousAt.eventually_mem ((hint.inter hO₁).mem_nhds (by
        simp only [zero_mul, neg_zero, hf.flow_zero]
        exact ⟨mem_image_of_mem e (hVi x hx), hCO₁ ⟨x, hx, rfl⟩⟩))
  have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ x ∈ Vᶜ, φ ((1 - t) * w x) (e (d x)) ∈ O₃ ∩ O₂ :=
    hC.eventually_forall_of_forall_eventually fun x hx =>
      hB.continuousAt.eventually_mem ((hO₃.inter hO₂).mem_nhds (by
        simp only [sub_self, zero_mul, hf.flow_zero]
        refine ⟨?_, hCO₂ ⟨x, hx, rfl⟩⟩
        have h : (d x : M) ∈ e ⁻¹' O₃ := hRO₃ ▸ ⟨hdR x, fun ⟨y, hy⟩ => hVd x hx y hy.symm⟩
        exact h))
  obtain ⟨a, ha, h0⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨b, hb, h1⟩ := Metric.eventually_nhds_iff.1 h1
  have h0' : ∀ t ∈ Ico 0 (min (1 / 2) (min a b)), ∀ x ∉ V,
      φ (-(t * w x)) (e (i x)) ∈ e '' (𝓡∂ 3).interior M ∩ O₁ := fun t ht x hx => h0 (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) x hx
  have h1' : ∀ t ∈ Ioc (1 - min (1 / 2) (min a b)) 1, ∀ x ∉ V,
      φ ((1 - t) * w x) (e (d x)) ∈ O₃ ∩ O₂ := fun t ht x hx => h1 (by
    have : min (1 / 2) (min a b) ≤ b := (min_le_right _ _).trans (min_le_right _ _)
    rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.1]) x hx
  refine ⟨min (1 / 2) (min a b), by positivity, min_le_left _ _, fun t ht x hx => (h0' t ht x hx).1,
    fun t ht x hx ⟨q, hq⟩ => ?_, fun t ht x hx s hs y hy h =>
      disjoint_left.1 hdis (h0' t ht x hx).2 (h ▸ (h1' s hs y hy).2)⟩
  have h3 : q ∈ e ⁻¹' O₃ := by
    rw [mem_preimage, hq]
    exact (h1' t ht x hx).1
  rw [hRO₃] at h3
  exact ⟨q, h3.1, hq⟩

section Coordinates

variable {w : S → ℝ} {d : S → (𝓡∂ 3).boundary M}

omit [T2Space M] [CompactSpace M] [T2Space S] [CompactSpace S] in
/-- The lines from the surface, in times proportional to a height function, are coordinates. -/
theorem IsRimFlow.isLocalDiffeomorphAt_surface_height (hf : IsRimFlow i R e φ ε)
    (hi : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ i) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ w) {p : ℝ × S}
    (hp : w p.2 ≠ 0) (hx : (𝓡∂ 2).IsInteriorPoint p.2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞
      (fun p : ℝ × S => φ (-(p.1 * w p.2)) (e (i p.2))) p := by
  have h := (isLocalDiffeomorphAt_height hw 0 hp).comp (K := 𝓡∂ 3) (P := M)
    (hf.isLocalDiffeomorphAt_surface hi (q := ((0 - p.1) * w p.2, p.2)) hx)
  refine h.congr_of_eventuallyEq (.of_forall fun q => ?_)
  show φ (-(q.1 * w q.2)) (e (i q.2)) = φ ((0 - q.1) * w q.2) (e (i q.2))
  rw [zero_sub, neg_mul]

omit [T2Space M] [CompactSpace M] [T2Space S] [CompactSpace S] in
/-- The lines from the boundary, in times proportional to a height function, are coordinates. -/
theorem IsRimFlow.isLocalDiffeomorphAt_boundary_height (hf : IsRimFlow i R e φ ε)
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ w) (hd : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ d)
    (hd' : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) d x)) {p : ℝ × S} (hp : w p.2 ≠ 0)
    (hx : (𝓡∂ 2).IsInteriorPoint p.2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞
      (fun p : ℝ × S => φ ((1 - p.1) * w p.2) (e (d p.2))) p := by
  have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ d p.2 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx (.of_forall fun y => hd y)
      ⟨hd' _, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (show
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡∂ 2) (𝓡 2) d p.2).toLinearMap) rfl).1 (hd' _)⟩
  have h2 := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph ((1 - p.1) * w p.2)).prodMap h1
  exact ((isLocalDiffeomorphAt_height hw 1 hp).comp (K := 𝓘(ℝ, ℝ).prod (𝓡 2))
    (P := ℝ × (𝓡∂ 3).boundary M) h2).comp (K := 𝓡∂ 3) (P := M) (hf.isLocalDiffeomorph_boundary _)

omit [T2Space M] [CompactSpace M] [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The lines from the boundary, at a fixed part of their times, immerse the surface. -/
theorem IsRimFlow.injective_mfderiv_height (hf : IsRimFlow i R e φ ε)
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ w) (hd : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ d)
    (hd' : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) d x)) (t : ℝ) (x : S) :
    Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun x => φ ((1 - t) * w x) (e (d x))) x) := by
  let k : S → ℝ × (𝓡∂ 3).boundary M := fun x => ((1 - t) * w x, d x)
  have hk : MDifferentiableAt (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) k x :=
    ((contMDiff_const.mul hw).prodMk hd).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡∂ 2) (𝓡 2) d x =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) Prod.snd (k x)).comp
        (mfderiv (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) k x) :=
    mfderiv_comp x mdifferentiableAt_snd hk
  have h2 := mfderiv_comp x
    ((hf.isLocalDiffeomorph_boundary (k x)).contMDiffAt.mdifferentiableAt (by simp)) hk
  refine (congrArg (fun L : _ →L[ℝ] _ => Injective L) h2).mpr
    ((hf.injective_mfderiv_boundary (k x)).comp fun a b h => hd' x ?_)
  rw [h1]
  exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) Prod.snd (k x)) h

omit [T2Space M] [CompactSpace M] [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The pushed surface is immersed. -/
theorem IsRimFlow.injective_mfderiv_comp (hf : IsRimFlow i R e φ ε)
    (hi : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ i) (x : S) :
    Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (e ∘ i) x) := by
  let k : S → ℝ × S := fun x => (0, x)
  have hk : MDifferentiableAt (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) k x :=
    (contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
  have h0 : e ∘ i = (fun q : ℝ × S => φ q.1 (e (i q.2))) ∘ k :=
    funext fun x => (hf.flow_zero _).symm
  have h1 : mfderiv (𝓡∂ 2) (𝓡∂ 2) id x =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) Prod.snd (k x)).comp
        (mfderiv (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) k x) :=
    mfderiv_comp x mdifferentiableAt_snd hk
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ fun q : ℝ × S => φ q.1 (e (i q.2)) :=
    hf.contMDiff_flow.comp (contMDiff_fst.prodMk (hf.contMDiff_push.comp (hi.comp contMDiff_snd)))
  rw [h0]
  refine (congrArg (fun L : _ →L[ℝ] _ => Injective L)
    (mfderiv_comp x (hF.mdifferentiableAt (by simp)) hk)).mpr
    ((hf.injective_mfderiv_surface (k x)).comp fun a b h => ?_)
  have h2 := congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) Prod.snd (k x)) h
  have h3 : mfderiv (𝓡∂ 2) (𝓡∂ 2) id x a = mfderiv (𝓡∂ 2) (𝓡∂ 2) id x b := by
    rw [h1]
    exact h2
  rw [mfderiv_id] at h3
  exact h3

end Coordinates

omit [T2Space M] [CompactSpace M] [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The lines from the boundary are in the pushed manifold for short times. -/
theorem IsRimFlow.flow_boundary_mem (hf : IsRimFlow i R e φ ε) {y : M}
    (hy : y ∈ (𝓡∂ 3).boundary M) {s : ℝ} (hs : s ∈ Ico 0 ε) : φ s (e y) ∈ range e := by
  rcases hs.1.eq_or_lt with rfl | h
  · rw [hf.flow_zero]
    exact mem_range_self y
  · obtain ⟨q, -, hq⟩ := hf.flow_boundary y hy s ⟨h, hs.2⟩
    exact ⟨q, hq⟩

omit [T2Space M] [CompactSpace M] [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The lines back from the surface are in the region for short times, as long as they are in the
pushed manifold. -/
theorem IsRimFlow.flow_surface_mem (hf : IsRimFlow i R e φ ε) (hiR : range i ⊆ R) (x : S) {s : ℝ}
    (hs : s ∈ Ico 0 ε) (h : φ (-s) (e (i x)) ∈ range e) : φ (-s) (e (i x)) ∈ e '' R := by
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [neg_zero, hf.flow_zero]
    exact mem_image_of_mem e (hiR (mem_range_self x))
  · exact image_mono sdiff_subset (hf.flow_neg_surface x s ⟨h0, hs.2⟩ h)

omit [T2Space S] in
/-- The germ of the region near its sides, pushed into the interior: it follows the lines of the
flow from the surface and from the boundary. -/
theorem IsRimFlow.exists_pushed_germ (hf : IsRimFlow i R e φ ε)
    (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) (hiR : range i ⊆ R)
    (hRo : IsOpen (R \ range i)) {w : S → ℝ} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ w)
    (hw0 : ∀ x, 0 ≤ w x ∧ w x < ε / 2) (hwb : ∀ x, w x = 0 ↔ x ∈ (𝓡∂ 2).boundary S)
    {d : S → (𝓡∂ 3).boundary M} (hd : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ d) (hdi : Injective d)
    (hd' : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) d x)) (hdR : ∀ x, (d x : M) ∈ R) {V : Set S}
    (hV : IsOpen V) (hbV : (𝓡∂ 2).boundary S ⊆ V) (hVd : ∀ x ∈ V, e (i x) = φ (w x) (e (d x))) :
    ∃ (P : ℝ × S → M) (O : Set (ℝ × S)), IsOpen O ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1 → (t, x) ∈ O) ∧
      (∀ p ∈ O, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ P p) ∧
      (∀ x, P (0, x) = e (i x)) ∧ (∀ x, P (1, x) = e (d x)) ∧
      (∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, P (t, x) = e (i x)) ∧
      (∀ p ∈ O, p.1 ∈ Icc (0 : ℝ) 1 → P p ∈ e '' R) ∧
      (∀ p ∈ O, ∀ q ∈ O, p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 → P p = P q →
        p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1)) ∧
      (∀ p ∈ O, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∉ (𝓡∂ 2).boundary S →
        P p ∈ e '' (𝓡∂ 3).interior M ∧
          IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ P p) ∧
      ∀ t, ∀ x, x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1 →
        Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun x => P (t, x)) x) := by
  have hic : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ i := hi.isSmoothEmbedding.contMDiff
  have hib : ∀ x, i x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 2).boundary S := fun x =>
    Set.ext_iff.1 hi.preimage_boundary x
  obtain ⟨η, hη, hη2, hη0, hη1, hηd⟩ := hf.exists_width hic.continuous hRo hw.continuous
    hd.continuous hdR hV (fun x hx => by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun h => hx (hbV ((hib x).1 h))) fun x hx y h => by
      have hy : y ∈ (𝓡∂ 2).boundary S := (hib y).1 (h ▸ (d x).2)
      have h1 := hVd y (hbV hy)
      rw [(hwb y).2 hy, hf.flow_zero] at h1
      exact hx (hdi (Subtype.ext (h.trans (hf.injective_push h1))) ▸ hbV hy)
  -- the lines from the surface and those from the boundary
  let A : ℝ × S → M := fun p => φ (-(p.1 * w p.2)) (e (i p.2))
  let B : ℝ × S → M := fun p => φ ((1 - p.1) * w p.2) (e (d p.2))
  have hAB : ∀ p : ℝ × S, p.2 ∈ V → A p = B p := fun p hp => by
    simp only [A, B, hVd p.2 hp]
    rw [← hf.flow_add]
    congr 1
    ring
  obtain ⟨P, hPA, hPB⟩ := exists_eventuallyEq_both hV hAB hη2
  have hVo : IsOpen {p : ℝ × S | p.2 ∈ V} := hV.preimage continuous_snd
  have h1 : 1 - η < 1 := by linarith
  have hs : ∀ p : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → p.1 * w p.2 ∈ Ico 0 (ε / 2) := fun p hp =>
    ⟨mul_nonneg hp.1 (hw0 _).1, (mul_le_of_le_one_left (hw0 _).1 hp.2).trans_lt (hw0 _).2⟩
  have hs' : ∀ p : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → (1 - p.1) * w p.2 ∈ Ico 0 (ε / 2) := fun p hp =>
    hs (1 - p.1, p.2) ⟨sub_nonneg.2 hp.2, sub_le_self 1 hp.1⟩
  have hIco : Ico 0 (ε / 2) ⊆ Ico 0 ε := Ico_subset_Ico_right (half_le_self hf.pos.le)
  have hBr : ∀ p : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → B p ∈ range e := fun p hp =>
    hf.flow_boundary_mem (d p.2).2 (hIco (hs' p hp))
  have hBn : ∀ p : ℝ × S, p.1 ∈ Ico (0 : ℝ) 1 → p.2 ∉ (𝓡∂ 2).boundary S →
      B p ∈ e '' (𝓡∂ 3).interior M := fun p hp hx =>
    hf.flow_boundary (d p.2) (d p.2).2 _ ⟨mul_pos (sub_pos.2 hp.2)
      ((hw0 p.2).1.lt_of_ne fun h => hx ((hwb p.2).1 h.symm)),
      (hIco (hs' p ⟨hp.1, hp.2.le⟩)).2⟩
  let O : Set (ℝ × S) := {p | (p.2 ∈ V ∨ p.1 < η) ∨ (p.2 ∈ V ∨ 1 - η < p.1)}
  have hO : IsOpen O := (hVo.union (isOpen_lt continuous_fst continuous_const)).union
    (hVo.union (isOpen_lt continuous_const continuous_fst))
  refine ⟨P, O, hO, ?_, ?_, fun x => ?_, fun x => ?_, fun t x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rintro t ht x (hx | rfl | rfl)
    · exact .inl (.inl (hbV hx))
    · exact .inl (.inr hη)
    · exact .inr (.inr h1)
  · have hw' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × S => w p.2 :=
      hw.comp contMDiff_snd
    have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ A :=
      hf.contMDiff_flow.comp (((contMDiff_fst.mul hw').neg).prodMk
        (hf.contMDiff_push.comp (hic.comp contMDiff_snd)))
    have hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ B :=
      hf.contMDiff_flow.comp (((contMDiff_const.sub contMDiff_fst).mul hw').prodMk
        (hf.contMDiff_push.comp (contMDiff_boundary_val.comp (hd.comp contMDiff_snd))))
    rintro p (h | h)
    · exact (hA p).congr_of_eventuallyEq (hPA p h)
    · exact (hB p).congr_of_eventuallyEq (hPB p h)
  · rw [(hPA (0, x) (.inr hη)).eq_of_nhds]
    simp only [A, zero_mul, neg_zero, hf.flow_zero]
  · rw [(hPB (1, x) (.inr h1)).eq_of_nhds]
    simp only [B, sub_self, zero_mul, hf.flow_zero]
  · rw [(hPA (t, x) (.inl (hbV hx))).eq_of_nhds]
    simp only [A, (hwb x).2 hx, mul_zero, neg_zero, hf.flow_zero]
  · intro p hp hp1
    have hAR : A p ∈ range e → A p ∈ e '' R := hf.flow_surface_mem hiR p.2 (hIco (hs p hp1))
    by_cases hpV : p.2 ∈ V
    · rw [(hPA p (.inl hpV)).eq_of_nhds]
      exact hAR (hAB p hpV ▸ hBr p hp1)
    rcases hp with h | h
    · rw [(hPA p h).eq_of_nhds]
      exact hAR (image_subset_range _ _ (hη0 p.1 ⟨hp1.1, h.resolve_left hpV⟩ p.2 hpV))
    · rw [(hPB p h).eq_of_nhds]
      exact hη1 p.1 ⟨h.resolve_left hpV, hp1.2⟩ p.2 hpV (hBr p hp1)
  · have hiA : ∀ p q : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 → A p = A q →
        p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1) := fun p q hp hq h => by
      have ha : ∀ p : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → |-(p.1 * w p.2)| < ε / 2 := fun p hp => by
        rw [abs_neg, abs_of_nonneg (hs p hp).1]
        exact (hs p hp).2
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hf.injOn_surface hi.isSmoothEmbedding.isEmbedding.injective
        hiR (x₁ := (-(p.1 * w p.2), p.2)) (ha p hp) (x₂ := (-(q.1 * w q.2), q.2)) (ha q hq) h)
      rw [← e2, neg_inj, mul_eq_mul_right_iff, hwb] at e1
      exact ⟨e2, e1.symm⟩
    have hiB : ∀ p q : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 → B p = B q →
        p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1) := fun p q hp hq h => by
      have ha : ∀ p : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → |(1 - p.1) * w p.2| < ε / 2 := fun p hp => by
        rw [abs_of_nonneg (hs' p hp).1]
        exact (hs' p hp).2
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hf.injOn_boundary
        (x₁ := ((1 - p.1) * w p.2, d p.2)) (ha p hp) (x₂ := ((1 - q.1) * w q.2, d q.2)) (ha q hq) h)
      have e2 := hdi e2
      rw [← e2, mul_eq_mul_right_iff, hwb, sub_right_inj] at e1
      exact ⟨e2, e1.symm⟩
    intro p hp q hq hp1 hq1 h
    have hAA : p.2 ∈ V ∨ p.1 < η → q.2 ∈ V ∨ q.1 < η →
        p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1) := fun hp hq =>
      hiA p q hp1 hq1 (by rwa [← (hPA p hp).eq_of_nhds, ← (hPA q hq).eq_of_nhds])
    have hBB : p.2 ∈ V ∨ 1 - η < p.1 → q.2 ∈ V ∨ 1 - η < q.1 →
        p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1) := fun hp hq =>
      hiB p q hp1 hq1 (by rwa [← (hPB p hp).eq_of_nhds, ← (hPB q hq).eq_of_nhds])
    have hmix : ∀ p q : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 → p.2 ∉ V → q.2 ∉ V →
        p.2 ∈ V ∨ p.1 < η → q.2 ∈ V ∨ 1 - η < q.1 → P p ≠ P q := fun p q hp hq hpV hqV hpA hqB => by
      rw [(hPA p hpA).eq_of_nhds, (hPB q hqB).eq_of_nhds]
      exact hηd p.1 ⟨hp.1, hpA.resolve_left hpV⟩ p.2 hpV q.1 ⟨hqB.resolve_left hqV, hq.2⟩ q.2 hqV
    by_cases hpV : p.2 ∈ V
    · exact hq.elim (hAA (.inl hpV)) (hBB (.inl hpV))
    by_cases hqV : q.2 ∈ V
    · exact hp.elim (hAA · (.inl hqV)) (hBB · (.inl hqV))
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact hAA hp hq
    · exact absurd h (hmix p q hp1 hq1 hpV hqV hp hq)
    · exact absurd h.symm (hmix q p hq1 hp1 hqV hpV hq hp)
    · exact hBB hp hq
  · intro p hp hp1 hx
    have hwx : w p.2 ≠ 0 := fun h => hx ((hwb _).1 h)
    have hxi : (𝓡∂ 2).IsInteriorPoint p.2 :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hx
    have hLB := hf.isLocalDiffeomorphAt_boundary_height hw hd hd' hwx hxi
    have hBp := hBn p ⟨hp1.1.le, hp1.2⟩ hx
    by_cases hpV : p.2 ∈ V
    · rw [(hPB p (.inl hpV)).eq_of_nhds]
      exact ⟨hBp, hLB.congr_of_eventuallyEq (hPB p (.inl hpV))⟩
    rcases hp with h | h
    · rw [(hPA p h).eq_of_nhds]
      exact ⟨hη0 p.1 ⟨hp1.1.le, h.resolve_left hpV⟩ p.2 hpV,
        (hf.isLocalDiffeomorphAt_surface_height hic hw hwx hxi).congr_of_eventuallyEq (hPA p h)⟩
    · rw [(hPB p h).eq_of_nhds]
      exact ⟨hBp, hLB.congr_of_eventuallyEq (hPB p h)⟩
  · have hBm : ∀ t x, x ∈ V ∨ 1 - η < t →
        Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun x => P (t, x)) x) := fun t x hx => by
      have h := (hPB (t, x) hx).comp_tendsto (Continuous.prodMk_right t).continuousAt
      exact (Filter.EventuallyEq.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 3) h) ▸
        hf.injective_mfderiv_height hw hd hd' t x
    rintro t x (hx | rfl | rfl)
    · exact hBm t x (.inl (hbV hx))
    · have h : (fun x => P (0, x)) =ᶠ[𝓝 x] e ∘ i := .of_forall fun x => by
        show P (0, x) = e (i x)
        rw [(hPA (0, x) (.inr hη)).eq_of_nhds]
        simp only [A, zero_mul, neg_zero, hf.flow_zero]
      exact (Filter.EventuallyEq.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 3) h) ▸
        hf.injective_mfderiv_comp hic x
    · exact hBm 1 x (.inr h1)

/-- **The germ of a region near its sides.**  A region between a surface and the boundary of a
three-manifold that is crossed by a flow has, near the surface and near the boundary, a smooth
parametrisation by `[0, 1] × S`, pinched over the boundary of the surface.  It starts at the surface
and ends at a given embedding `d₀` of the surface into the boundary, made smooth by an isotopy. -/
theorem exists_rimGerm (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) (hiR : range i ⊆ R)
    (hRo : IsOpen (R \ range i)) (hf : IsRimFlow i R e φ ε) {d₀ : S → (𝓡∂ 3).boundary M}
    (hd₀ : Continuous d₀) (hinj : Injective d₀)
    (hr : ∀ y : (𝓡∂ 3).boundary M, y ∈ range d₀ ↔ (y : M) ∈ R)
    (heq : ∀ x ∈ (𝓡∂ 2).boundary S, (d₀ x : M) = i x) :
    ∃ (d : S → (𝓡∂ 3).boundary M) (g : S ≃ₜ S) (E : ℝ × S → M) (O : Set (ℝ × S)),
      Canon.IsIsotopicToIdRel ((𝓡∂ 2).boundary S) g ∧ (∀ x, d x = d₀ (g x)) ∧ IsOpen O ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1 → (t, x) ∈ O) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ E (O ∩ Icc 0 1 ×ˢ univ) ∧
      (∀ x, E (0, x) = i x) ∧ (∀ x, E (1, x) = d x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (𝓡∂ 2).boundary S, E (t, x) = i x) ∧
      (∀ p ∈ O, p.1 ∈ Icc (0 : ℝ) 1 → E p ∈ R) ∧
      (∀ p ∈ O, ∀ q ∈ O, p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 → E p = E q →
        p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1)) ∧
      (∀ p ∈ O, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∉ (𝓡∂ 2).boundary S →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ E p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1 →
        Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun x => E (t, x)) x) := by
  obtain ⟨U, v, δ, hU, hbU, hv, hδ, hvδ, hv0, hvb, hδR, hδi, hδ'⟩ := hf.exists_coordinates hi hiR d₀
  obtain ⟨d, g, hg, hdg, hd, hd', hdδ⟩ := exists_immersion_of_germ hd₀ hinj hU hbU hδ hδ'
    (fun x hx => (hr _).2 (hδR x hx)) fun x hx => Subtype.ext ((hδi x hx).trans (heq x hx).symm)
  have hdi : Injective d := (funext hdg : d = d₀ ∘ g) ▸ hinj.comp g.injective
  have hbc : IsClosed ((𝓡∂ 2).boundary S) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)
  obtain ⟨V, hV, hbV, hVU⟩ := normal_exists_closure_subset hbc
    (hU.inter (isOpen_interior (s := {x | d x = δ x})))
    fun x hx => ⟨hbU hx, mem_interior_iff_mem_nhds.2 (hdδ x hx)⟩
  obtain ⟨w, hw, hw0, hwb, hwv⟩ := exists_height_eqOn hU (hVU.trans inter_subset_left) hbV
    (half_pos hf.pos) hv hv0 hvb
  obtain ⟨P, O, hO, hOb, hP, hP0, hP1, hPb, hPR, hPi, hPd, hPm⟩ := hf.exists_pushed_germ hi hiR hRo
    hw hw0 hwb hd hdi hd' (fun x => (hr _).1 ⟨g x, (hdg x).symm⟩) hV hbV fun x hx => by
      have hx' := hVU (subset_closure hx)
      rw [hwv x hx, show d x = δ x from (interior_subset hx'.2 : x ∈ {x | d x = δ x})]
      exact hvδ x hx'.1
  rcases isEmpty_or_nonempty S with _ | ⟨⟨x₀⟩⟩
  · exact ⟨d, g, fun p => isEmptyElim p.2, univ, hg, hdg, isOpen_univ, fun _ _ x => isEmptyElim x,
      fun p => isEmptyElim p.2, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun _ _ x => isEmptyElim x, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2, fun _ _ x => isEmptyElim x⟩
  have : Nonempty M := ⟨i x₀⟩
  let E : ℝ × S → M := fun p => invFun e (P p)
  have hE : ∀ p q, e q = P p → E p = q := fun p q h => by
    simp only [E, ← h, leftInverse_invFun hf.injective_push q]
  have heE : ∀ p ∈ O, p.1 ∈ Icc (0 : ℝ) 1 → e (E p) = P p := fun p hp hp1 => by
    obtain ⟨q, -, hq⟩ := hPR p hp hp1
    rw [hE p q hq, hq]
  have hemb : IsEmbedding e :=
    (hf.contMDiff_push.continuous.isClosedEmbedding hf.injective_push).isEmbedding
  have hEs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ E (O ∩ Icc 0 1 ×ˢ univ) := fun p hp =>
    FurtherProofs.ClosedPositivity.contMDiffWithinAt_of_comp_isEmbedding hf.contMDiff_push hemb
      (Manifold.bijective_mfderiv_of_injective (hf.injective_mfderiv_push _))
      ((hP p hp.1).contMDiffWithinAt.congr (fun q hq => heE q hq.1 hq.2.1) (heE p hp.1 hp.2.1))
  refine ⟨d, g, E, O, hg, hdg, hO, hOb, hEs, fun x => hE _ _ (hP0 x).symm,
    fun x => hE _ _ (hP1 x).symm, fun t _ x hx => hE _ _ (hPb t x hx).symm, fun p hp hp1 => ?_,
    fun p hp q hq hp1 hq1 h => hPi p hp q hq hp1 hq1 (by rw [← heE p hp hp1, ← heE q hq hq1, h]),
    fun p hp hp1 hx => ?_, fun t ht x hx => ?_⟩
  · obtain ⟨q, hq, h⟩ := hPR p hp hp1
    rwa [hE p q h]
  · obtain ⟨⟨q, hq, h⟩, hl⟩ := hPd p hp hp1 hx
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hf.injective_push (K := 𝓡∂ 3) ?_
      (hl.congr_of_eventuallyEq ?_)
    · rw [hE p q h]
      exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hq
        (.of_forall fun y => hf.contMDiff_push y)
        (Manifold.bijective_mfderiv_of_injective (hf.injective_mfderiv_push _))
    · filter_upwards [hO.mem_nhds hp, (isOpen_Ioo.preimage continuous_fst).mem_nhds hp1]
        with r hr h1
      exact heE r hr (Ioo_subset_Icc_self h1)
  · have ho : ∀ᶠ y in 𝓝 x, (t, y) ∈ O :=
      (Continuous.prodMk_right t).continuousAt.eventually_mem (hO.mem_nhds (hOb t ht x hx))
    have h1 : (fun y => P (t, y)) =ᶠ[𝓝 x] e ∘ fun y => E (t, y) :=
      ho.mono fun y hy => (heE (t, y) hy ht).symm
    have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 3) (fun y => E (t, y)) x :=
      (((hEs (t, x) ⟨hOb t ht x hx, ht, mem_univ x⟩).comp x
        (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id)
        fun y (hy : (t, y) ∈ O) => ⟨hy, ht, mem_univ y⟩).contMDiffAt ho).mdifferentiableAt (by simp)
    have h3 := hPm t x hx
    rw [h1.mfderiv_eq, mfderiv_comp x (hf.contMDiff_push.mdifferentiableAt (by simp)) h2] at h3
    exact Injective.of_comp h3

end Manifold3
