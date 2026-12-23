import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.ImageFamily
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Bent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chart
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# Fine surfaces are nice

A fine surface has no critical point but the non-degenerate ones of its Morse events, which are
alone over their places and nowhere vertical, and the cusps, tangencies and triple points of its
moving slices are exactly what niceness allows.

## Main results

* `LinkCobordism.IsFine.isNice`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

open SurfaceDegeneration

attribute [local simp] CurveFamily.shadowPoint_spaceTimePoint

namespace CurveFamily

variable (F : CurveFamily)

/-- The time of a swept point. -/
@[simp] lemma snd_spaceTimePoint (a b : ℝ) (i : Fin F.numComponents) (q : ℝ × ℝ) :
    (F.spaceTimePoint a b i q).2 = a + q.1 * (b - a) := rfl

/-- The swept surface is immersed while the time advances. -/
lemma injective_fderiv_spaceTimePoint {a b : ℝ} (hab : a < b) (i : Fin F.numComponents) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) : Injective (fderiv ℝ (F.spaceTimePoint a b i) (s, u)) := by
  have hd := ((F.contDiff_spaceTimePoint a b i).differentiable (by simp) (s, u)).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : (fderiv ℝ (F.spaceTimePoint a b i) (s, u) v).2 = v.1 * (b - a) := by
    have := ((timeCLM.hasFDerivAt.comp (s, u) hd).unique
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, u) : ℝ × ℝ))).mul_const (b - a)).const_add a))
    simpa [mul_comm] using congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) this
  have hv1 : v.1 = 0 := by
    rw [hv, Prod.snd_zero, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_right (sub_ne_zero.2 hab.ne')
  have hp : v.2 • partialParam (F.plane i) (s, u) = 0 := by
    have := (shadowCLM.hasFDerivAt.comp (s, u) hd).unique
      (((F.contDiff_plane i).differentiable (by simp) (s, u)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [shadowPoint_spaceTimePoint]))
    have h2 := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ => M v) this
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero, fderiv_apply_eq, hv1, zero_smul,
      zero_add] at h2
    exact h2.symm
  have hh : v.2 • partialParam (F.height i) (s, u) = 0 := by
    have := ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt).comp (s, u) hd).unique
      (((F.contDiff_height i).differentiable (by simp) (s, u)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [spaceTimePoint]))
    have h2 := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) this
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero, fderiv_apply_eq, hv1, zero_smul,
      zero_add] at h2
    exact h2.symm
  refine Prod.ext hv1 (by_contra fun hne => ?_)
  rcases F.immersed s hs i u with h | h
  · exact h ((smul_eq_zero.1 hp).resolve_left hne)
  · exact h ((smul_eq_zero.1 hh).resolve_left hne)

end CurveFamily

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A level curve of order `n` is one of any lower order. -/
lemma IsLevelCurveAt.mono {p : SpaceTime} {c : ℝ → SpaceTime} {m n : ℕ}
    (hc : T.IsLevelCurveAt p n c) (h : m ≤ n) : T.IsLevelCurveAt p m c :=
  ⟨hc.contDiffAt, hc.apply_zero, hc.deriv_ne, hc.eventually_mem,
    fun j h1 h2 => hc.time_eq j h1 (h2.trans h)⟩

/-- The velocity of a curve in the surface is tangent to it. -/
lemma IsLevelCurveAt.deriv_mem {p : SpaceTime} {c : ℝ → SpaceTime} {n : ℕ}
    (hc : T.IsLevelCurveAt p n c) : deriv c 0 ∈ tangentSpan T.carrier p := by
  have := mem_tangentSpan_of_eventually
    (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt hc.eventually_mem
  rwa [hc.apply_zero] at this

/-- The velocities of a parametrisation are tangent to the surface. -/
lemma IsParamAt.fderiv_mem {p : SpaceTime} {f : ℝ × ℝ → SpaceTime} (hf : T.IsParamAt p f)
    (v : ℝ × ℝ) : fderiv ℝ f 0 v ∈ tangentSpan T.carrier p := by
  have hl : HasDerivAt (fun r : ℝ => f (r • v)) (fderiv ℝ f 0 v) 0 :=
    (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (f := fun r : ℝ => r • v) (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)) (zero_smul ℝ v).symm
  have h := mem_tangentSpan_of_eventually (S := T.carrier) hl
    ((Continuous.tendsto' (f := fun r : ℝ => r • v) (by fun_prop) 0 0
      (zero_smul ℝ v)).eventually hf.eventually_mem)
  rwa [zero_smul, hf.apply_zero] at h

/-- A germ of a map into the surface factors through any parametrisation at an inner point. -/
theorem IsParamAt.exists_lift {p : SpaceTime} {f : ℝ × ℝ → SpaceTime} (hf : T.IsParamAt p f)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) {c : ℝ → SpaceTime} (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = p)
    (hA : ∀ᶠ r in 𝓝 0, c r ∈ T.carrier) :
    ∃ γ : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = 0 ∧ c =ᶠ[𝓝 0] f ∘ γ := by
  obtain ⟨n, θ, hθ⟩ := T.exists_surfaceCharts
  obtain ⟨i, hs⟩ := hθ p (hc0 ▸ hA.self_of_nhds) hi
  obtain ⟨h, hh, hh0, hdom, hfh⟩ :=
    (θ i).exists_lift hf.contDiffAt (hf.apply_zero.symm ▸ hs) hf.eventually_mem
  obtain ⟨k, hk, hk0, -, hck⟩ := (θ i).exists_lift hc (hc0.symm ▸ hs) hA
  rw [hf.apply_zero] at hh0
  rw [hc0] at hk0
  have hθ' : DifferentiableAt ℝ (θ i).toFun (h 0) :=
    ((θ i).contDiffAt_toFun hdom).differentiableAt (by simp)
  have hinj : Injective (fderiv ℝ h 0) := fun a b hab => hf.injective (by
    rw [hfh.fderiv_eq, fderiv_comp (0 : ℝ × ℝ) hθ' (hh.differentiableAt (by simp))]
    simp [hab])
  let D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ h 0).toLinearMap hinj).toContinuousLinearEquiv
  have hd : HasFDerivAt h (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 :=
    (hh.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  let P := hh.toOpenPartialHomeomorph h hd (by simp)
  have hk0' : k 0 = h 0 := hk0.trans hh0.symm
  have hg : ContDiffAt ℝ ∞ P.symm (k 0) := hk0' ▸ hh.to_localInverse hd (by simp)
  refine ⟨P.symm ∘ k, hg.comp (0 : ℝ) hk, ?_, ?_⟩
  · simpa [hk0'] using! P.left_inv (hh.mem_toOpenPartialHomeomorph_source hd (by simp))
  have hinv : ∀ᶠ y in 𝓝 (k 0), h (P.symm y) = y := hk0' ▸
    (P.eventually_right_inverse (hh.image_mem_toOpenPartialHomeomorph_target hd (by simp))).mono
      fun y hy => hy
  have hzero : P.symm (k 0) = 0 := by
    rw [hk0']
    exact P.left_inv (hh.mem_toOpenPartialHomeomorph_source hd (by simp))
  have hev : ∀ᶠ r in 𝓝 0, f (P.symm (k r)) = (θ i).toFun (h (P.symm (k r))) := by
    have ht : Tendsto (fun r => P.symm (k r)) (𝓝 0) (𝓝 0) := by
      have h := (hg.continuousAt.comp hk.continuousAt).tendsto
      rw [comp_apply, hzero] at h
      exact h
    exact ht.eventually hfh
  filter_upwards [hck, hev, hk.continuousAt.eventually hinv] with r h1 h2 h3
  rw [h1]
  simp [h2, h3]

/-- The swept surfaces of the slices parametrise the surface. -/
lemma IsSliceFamily.isParamAt {a b : ℝ} {F : CurveFamily} (hF : T.IsSliceFamily a b F) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (i : Fin F.numComponents) (u : ℝ) :
    T.IsParamAt (F.spaceTimePoint a b i (s, u)) fun y => F.spaceTimePoint a b i ((s, u) + y) where
  contDiffAt := ((F.contDiff_spaceTimePoint a b i).comp (contDiff_const.add contDiff_id)).contDiffAt
  apply_zero := by simp
  injective := by
    simpa [fderiv_comp_add_left] using
      F.injective_fderiv_spaceTimePoint hF.1 i (Ioo_subset_Icc_self hs) u
  eventually_mem := by
    have ht : Tendsto (fun y : ℝ × ℝ => ((s, u) + y).1) (𝓝 0) (𝓝 s) :=
      Continuous.tendsto' (by fun_prop) 0 s (by simp)
    refine (ht.eventually (Icc_mem_nhds hs.1 hs.2)).mono fun y hy => ?_
    have h := (hF.2 _ hy).1
    exact h.symm.subset (mem_iUnion.2 ⟨i, ((s, u) + y).2, rfl⟩)

/-- A point of the surface at the time of a slice is swept. -/
lemma IsSliceFamily.exists_spaceTimePoint_eq {a b : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a b F) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : SpaceTime}
    (hp : p ∈ T.carrier) (hpt : p.2 = a + s * (b - a)) :
    ∃ i u, F.spaceTimePoint a b i (s, u) = p := by
  have hmem : p.1 ∈ {x | (x, a + s * (b - a)) ∈ T.carrier} := by
    show (p.1, a + s * (b - a)) ∈ T.carrier
    rwa [← hpt]
  rw [(hF.2 s hs).1] at hmem
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 hmem
  exact ⟨i, u, Prod.ext hu hpt.symm⟩

/-- There is no critical point at the time of a slice. -/
lemma IsSliceFamily.not_isCriticalPoint {a b : ℝ} {F : CurveFamily} (hF : T.IsSliceFamily a b F)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {p : SpaceTime} (hpt : p.2 = a + s * (b - a)) :
    ¬ T.IsCriticalPoint p := fun hc => by
  obtain ⟨i, u, rfl⟩ := hF.exists_spaceTimePoint_eq (Ioo_subset_Icc_self hs) hc.1 hpt
  have hl : HasDerivAt (fun r : ℝ => F.spaceTimePoint a b i ((s, u) + r • ((1 : ℝ), (0 : ℝ))))
      (fderiv ℝ (F.spaceTimePoint a b i) (s, u) (1, 0)) 0 :=
    ((F.contDiff_spaceTimePoint a b i).differentiable (by simp) (s, u)
      ).hasFDerivAt.comp_hasDerivAt_of_eq
      (f := fun r : ℝ => ((s, u) : ℝ × ℝ) + r • ((1 : ℝ), (0 : ℝ))) (0 : ℝ)
      ((((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ))).const_add
        ((s, u) : ℝ × ℝ)).congr_deriv (one_smul ℝ _)) (by simp)
  have hmem := mem_tangentSpan_of_eventually (S := T.carrier) hl
    ((Continuous.tendsto' (f := fun r : ℝ => r • ((1 : ℝ), (0 : ℝ))) (by fun_prop) 0 0
      (zero_smul ℝ _)).eventually (hF.isParamAt hs i u).eventually_mem)
  simp only [zero_smul, add_zero] at hmem
  have h0 := hc.2 _ hmem
  have h1 : (fderiv ℝ (F.spaceTimePoint a b i) (s, u) (1, 0)).2 = b - a := by
    have := ((timeCLM.hasFDerivAt.comp (s, u)
      ((F.contDiff_spaceTimePoint a b i).differentiable (by simp) (s, u)).hasFDerivAt).unique
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, u) : ℝ × ℝ))).mul_const (b - a)).const_add a))
    simpa using congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M (1, 0)) this
  exact sub_ne_zero.2 hF.1.ne' (h1.symm.trans h0)

/-- The first two derivatives of a projected level curve at the time of a slice. -/
theorem IsSliceFamily.exists_speed {a b : ℝ} {F : CurveFamily} (hF : T.IsSliceFamily a b F)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : a + s * (b - a) ∈ Ioo (0 : ℝ) 1)
    (i : Fin F.numComponents) (u : ℝ) {c : ℝ → SpaceTime} {n : ℕ} (hn : 1 ≤ n)
    (hc : T.IsLevelCurveAt (F.spaceTimePoint a b i (s, u)) n c) :
    ∃ v w : ℝ, v ≠ 0 ∧ shadowPoint (deriv c 0) = v • partialParam (F.plane i) (s, u) ∧
      (2 ≤ n → shadowPoint (iteratedDeriv 2 c 0) = w • partialParam (F.plane i) (s, u) +
        v ^ 2 • partialParam (partialParam (F.plane i)) (s, u)) := by
  have hf := hF.isParamAt hs i u
  obtain ⟨γ, hγ, hγ0, hcγ⟩ := hf.exists_lift (by simpa using ht) hc.contDiffAt hc.apply_zero
    hc.eventually_mem
  set σ : ℝ → ℝ := fun r => (γ r).2
  have hσ : ContDiffAt ℝ ∞ σ 0 := hγ.snd
  have h1 : ContDiffAt ℝ ∞ (fun r => (γ r).1) 0 := hγ.fst
  -- the time parameter stands still to order `n`
  have hfst : ∀ j, 1 ≤ j → j ≤ n → iteratedDeriv j (fun r => (γ r).1) 0 = 0 := fun j j1 jn => by
    have e : (fun r => timeCLM (c r)) =ᶠ[𝓝 0] fun r => (a + s * (b - a)) + (b - a) * (γ r).1 :=
      hcγ.mono fun r hr => by simp [hr]; ring
    have h := (iteratedDeriv_clm timeCLM hc.contDiffAt j).symm.trans (e.iteratedDeriv_eq j)
    rw [timeCLM_apply, hc.time_eq j j1 jn, iteratedDeriv_const_add (by omega),
      iteratedDeriv_const_mul_field, eq_comm, mul_eq_zero] at h
    exact h.resolve_left (sub_ne_zero.2 hF.1.ne')
  have hagree : AgreeToOrder (n + 1) γ fun r => ((0 : ℝ), σ r) := by
    refine AgreeToOrder.prodMk (c := fun r => (γ r).1) (c' := σ) ?_ (AgreeToOrder.refl _ _) h1
      contDiffAt_const hσ hσ
    exact AgreeToOrder.const_iff.2 ⟨by simp [hγ0], hfst⟩
  have hP : ContDiff ℝ ∞ fun y => F.plane i ((s, u) + y) :=
    (F.contDiff_plane i).comp (contDiff_const.add contDiff_id)
  have hagree' : AgreeToOrder (n + 1) (fun r => shadowCLM (c r))
      fun r => (fun t => F.plane i (s, u + t)) (σ r) := by
    refine ((AgreeToOrder.of_eventuallyEq (hcγ.mono fun r hr => ?_)).trans
      (AgreeToOrder.comp_left (f := fun y => F.plane i ((s, u) + y)) hP.contDiffAt hagree hγ
        (contDiffAt_const.prodMk hσ))).trans
      (AgreeToOrder.of_eventuallyEq (Eventually.of_forall fun r => ?_))
    · show shadowCLM (c r) = F.plane i ((s, u) + γ r)
      simp [hr]
    · simp
  let g : ℝ → ℝ × ℝ := fun t => F.plane i (s, u + t)
  have hg : ContDiff ℝ ∞ g :=
    (F.contDiff_plane i).comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
  have hg1 : deriv g = fun t => partialParam (F.plane i) (s, u + t) := funext fun t =>
    ((hasDerivAt_param ((F.contDiff_plane i).differentiable (by simp) _)).comp_const_add u t).deriv
  have hg2 : iteratedDeriv 2 g 0 = partialParam (partialParam (F.plane i)) (s, u) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hg1]
    simpa using ((hasDerivAt_param (t := u + 0)
      ((contDiff_partialParam (F.contDiff_plane i)).differentiable (by simp) _)).comp_const_add
        u 0).deriv
  have hσ0 : σ 0 = 0 := by simp [σ, hγ0]
  refine ⟨deriv σ 0, iteratedDeriv 2 σ 0, fun h0 => hc.deriv_ne ?_, ?_, fun h2 => ?_⟩
  · have hd : deriv γ 0 = 0 := by
      rw [((hγ.fst.differentiableAt (by simp)).hasDerivAt.prodMk
        (hσ.differentiableAt (by simp)).hasDerivAt).deriv, h0]
      have := hfst 1 le_rfl hn
      rw [iteratedDeriv_one] at this
      rw [this]
      rfl
    rw [hcγ.deriv_eq]
    exact (((hγ0.symm ▸ hf.contDiffAt).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hγ.differentiableAt (by simp)).hasDerivAt).deriv.trans (by rw [hd, map_zero])
  · have h := hagree' 1 (by omega)
    rw [iteratedDeriv_clm shadowCLM hc.contDiffAt, iteratedDeriv_one, iteratedDeriv_one,
      shadowCLM_apply] at h
    rw [h]
    refine ((hg.differentiable (by simp) _).hasDerivAt.scomp (0 : ℝ)
      (hσ.differentiableAt (by simp)).hasDerivAt).deriv.trans ?_
    simp [hg1, hσ0]
  · have h := hagree' 2 (by omega)
    rw [iteratedDeriv_clm shadowCLM hc.contDiffAt, shadowCLM_apply] at h
    rw [h]
    refine (iteratedDeriv_scomp_two (g := g) (f := σ)
      (hg.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (hσ.of_le (WithTop.coe_le_coe.2 le_top))).trans ?_
    rw [hσ0, hg2, hg1, add_comm]
    simp

namespace IsFine

variable (hT : T.IsFine)
include hT

/-- At a time of a fine surface the picture is in general position or one event takes place. -/
lemma isGenericOver_or_event {p : SpaceTime} (hp : p ∈ T.carrier) :
    T.IsGenericOver p.2 univ ∨
      (∃ m, m.2 = p.2 ∧ T.IsNondegenerateCriticalPoint m ∧ T.HasNoVerticalTangent m ∧
        (∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint m → q = m) ∧
        T.IsGenericOver p.2 {shadowPoint m}ᶜ) ∨
      ∃ (a b : ℝ) (F : CurveFamily) (s : ℝ), T.IsSliceFamily a b F ∧ s ∈ Ioo (0 : ℝ) 1 ∧
        a + s * (b - a) = p.2 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ ((∃ x, F.IsCuspAt s x) ∨
          (∃ x y, F.IsTangencyAt s x y) ∨ ∃ x y z, F.IsTripleAt s x y z) := by
  by_cases h : T.IsGenericOver p.2 univ
  · exact Or.inl h
  refine Or.inr ((hT.event _ (T.mem_slab p hp) h).imp id ?_)
  rintro ⟨a, b, F, s, hF, hs, he, hev⟩
  refine ⟨a, b, F, s, hF, hs, he, ⟨(T.mem_slab p hp).1.lt_of_ne' fun h0 => h ?_,
    (T.mem_slab p hp).2.lt_of_ne fun h1 => h ?_⟩, hev⟩
  · rw [h0]; exact hT.generic_zero
  · rw [h1]; exact hT.generic_one

/-- A critical point of a fine surface is non-degenerate, nowhere vertical and alone. -/
lemma of_isCriticalPoint {p : SpaceTime} (hp : T.IsCriticalPoint p) :
    T.IsNondegenerateCriticalPoint p ∧ T.HasNoVerticalTangent p ∧
      ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p := by
  rcases hT.isGenericOver_or_event hp.1 with h | ⟨m, hm, hnd, hv, hal, hgen⟩ |
    ⟨a, b, F, s, hF, hs, he, -⟩
  · exact ((h.1 p ⟨hp.1, rfl, trivial⟩).1 hp).elim
  · by_cases hs : shadowPoint p = shadowPoint m
    · obtain rfl := hal p hp.1 rfl hs
      exact ⟨hnd, hv, hal⟩
    · exact ((hgen.1 p ⟨hp.1, rfl, hs⟩).1 hp).elim
  · exact (hF.not_isCriticalPoint hs he.symm hp).elim

/-- Where a projected slice of a fine surface stops it turns back. -/
lemma cusp {p : SpaceTime} {c : ℝ → SpaceTime} (hc : T.IsLevelCurveAt p 2 c)
    (h1 : shadowPoint (deriv c 0) = 0) : shadowPoint (iteratedDeriv 2 c 0) ≠ 0 := by
  have hp : p ∈ T.carrier := hc.apply_zero ▸ hc.eventually_mem.self_of_nhds
  have ht : (deriv c 0).2 = 0 := by
    simpa [iteratedDeriv_one] using hc.time_eq 1 le_rfl (by norm_num)
  rcases hT.isGenericOver_or_event hp with h | ⟨m, hm, hnd, hv, hal, hgen⟩ |
    ⟨a, b, F, s, hF, hs, he, hi, hev⟩
  · exact absurd ((h.1 p ⟨hp, rfl, trivial⟩).2 _ hc.deriv_mem ht h1) hc.deriv_ne
  · refine absurd ?_ hc.deriv_ne
    by_cases hs : shadowPoint p = shadowPoint m
    · obtain rfl := hal p hp rfl hs
      exact hv _ hc.deriv_mem ht h1
    · exact (hgen.1 p ⟨hp, rfl, hs⟩).2 _ hc.deriv_mem ht h1
  obtain ⟨i, u, rfl⟩ := hF.exists_spaceTimePoint_eq (Ioo_subset_Icc_self hs) hp he.symm
  obtain ⟨v, w, hv, e1, e2⟩ := hF.exists_speed hs (he ▸ hi) i u (by norm_num) hc
  rw [e1, smul_eq_zero] at h1
  have hP := h1.resolve_left hv
  rcases hev with ⟨x, hx⟩ | ⟨x, y, hx⟩ | ⟨x, y, z, hx⟩
  · have hxu := hx.sameParam (i, u) hP
    have hxp : F.spaceTimePoint a b x.1 (s, x.2) = F.spaceTimePoint a b i (s, u) := by
      have h1 := CurveFamily.plane_eq_of_sameParam hxu s
      have h2 := CurveFamily.height_eq_of_sameParam hxu s
      simp [CurveFamily.spaceTimePoint, ← h1, ← h2]
    obtain ⟨v', w', hv', -, e2'⟩ :=
      hF.exists_speed hs (he ▸ hi) x.1 x.2 (by norm_num) (hxp ▸ hc)
    intro h0
    rw [e2' le_rfl, hx.eq_zero, smul_zero, zero_add, smul_eq_zero] at h0
    exact hx.third_ne (by simp [h0.resolve_left (pow_ne_zero 2 hv'), Link.planeCross])
  · exact absurd hP (hx.immersed i u)
  · exact absurd hP (hx.immersed i u)

/-- Two branches of a projected slice of a fine surface have contact of order at most two. -/
lemma contact {p q : SpaceTime} {c d : ℝ → SpaceTime} (hc : T.IsLevelCurveAt p 3 c)
    (hd : T.IsLevelCurveAt q 3 d) (hne : p ≠ q) (hpq : p.2 = q.2)
    (hs : shadowPoint p = shadowPoint q) :
    ∃ j, 1 ≤ j ∧ j ≤ 3 ∧
      shadowPoint (iteratedDeriv j c 0) ≠ shadowPoint (iteratedDeriv j d 0) := by
  by_contra hall
  push Not at hall
  have h1 := hall 1 le_rfl (by norm_num)
  have h2 := hall 2 (by norm_num) (by norm_num)
  simp only [iteratedDeriv_one] at h1
  have hp : p ∈ T.carrier := hc.apply_zero ▸ hc.eventually_mem.self_of_nhds
  have hq : q ∈ T.carrier := hd.apply_zero ▸ hd.eventually_mem.self_of_nhds
  have hcross : T.CrossesAt p q → False := fun hX =>
    (hX _ hc.deriv_mem _ hd.deriv_mem
      (by simpa [iteratedDeriv_one] using hc.time_eq 1 le_rfl (by norm_num))
      (by simpa [iteratedDeriv_one] using hd.time_eq 1 le_rfl (by norm_num))
      (by simp only [h1, Link.planeCross]; ring)).elim hc.deriv_ne hd.deriv_ne
  rcases hT.isGenericOver_or_event hp with h | ⟨m, hm, hnd, hv, hal, hgen⟩ |
    ⟨a, b, F, s, hF, hs', he, hi, hev⟩
  · exact hcross (h.2.1 p ⟨hp, rfl, trivial⟩ q ⟨hq, hpq.symm, trivial⟩ hs hne)
  · by_cases hsm : shadowPoint p = shadowPoint m
    · exact hne ((hal p hp rfl hsm).trans (hal q hq hpq.symm (hs ▸ hsm)).symm)
    · exact hcross (hgen.2.1 p ⟨hp, rfl, hsm⟩ q ⟨hq, hpq.symm, hs ▸ hsm⟩ hs hne)
  obtain ⟨i, u, rfl⟩ := hF.exists_spaceTimePoint_eq (Ioo_subset_Icc_self hs') hp he.symm
  obtain ⟨i', u', rfl⟩ := hF.exists_spaceTimePoint_eq (Ioo_subset_Icc_self hs') hq
    (hpq.symm.trans he.symm)
  have same : ∀ x y : Fin F.numComponents × ℝ, SameParam x y →
      F.spaceTimePoint a b x.1 (s, x.2) = F.spaceTimePoint a b y.1 (s, y.2) := fun x y hxy => by
    simp [CurveFamily.spaceTimePoint, CurveFamily.plane_eq_of_sameParam hxy,
      CurveFamily.height_eq_of_sameParam hxy]
  have hmeet : F.IsMeeting s (i, u) (i', u') :=
    ⟨by simpa using hs, fun h => hne (same _ _ h)⟩
  obtain ⟨v, w, hv, ec1, -⟩ := hF.exists_speed hs' (he ▸ hi) i u (by norm_num) hc
  obtain ⟨v', w', hv', ed1, -⟩ := hF.exists_speed hs' (he ▸ hi) i' u' (by norm_num) hd
  have hpar : v • partialParam (F.plane i) (s, u) = v' • partialParam (F.plane i') (s, u') :=
    ec1.symm.trans (h1.trans ed1)
  have hzero : F.cross s (i, u) (i', u') = 0 := by
    have e : partialParam (F.plane i) (s, u) =
        (v' / v) • partialParam (F.plane i') (s, u') := by
      rw [div_eq_inv_mul, mul_smul, ← hpar, smul_smul, inv_mul_cancel₀ hv, one_smul]
    simp [CurveFamily.cross, e, Link.planeCross]
    ring
  rcases hev with ⟨x, hx⟩ | ⟨x, y, hx⟩ | ⟨x, y, z, hx⟩
  · exact hx.cross_ne _ _ hmeet hzero
  · -- at a tangency the curvatures differ
    have key : ∀ {c d : ℝ → SpaceTime}, T.IsLevelCurveAt (F.spaceTimePoint a b x.1 (s, x.2)) 3 c →
        T.IsLevelCurveAt (F.spaceTimePoint a b y.1 (s, y.2)) 3 d →
        shadowPoint (deriv c 0) = shadowPoint (deriv d 0) →
        shadowPoint (iteratedDeriv 2 c 0) = shadowPoint (iteratedDeriv 2 d 0) → False := by
      intro c d hc hd h1 h2
      obtain ⟨v, w, hv, ec1, ec2⟩ := hF.exists_speed hs' (he ▸ hi) x.1 x.2 (by norm_num) hc
      obtain ⟨v', w', hv', ed1, ed2⟩ := hF.exists_speed hs' (he ▸ hi) y.1 y.2 (by norm_num) hd
      rw [ec1, ed1] at h1
      rw [ec2 (by norm_num), ed2 (by norm_num)] at h2
      refine hx.curvature_ne (v' / v) ?_ ?_
      · rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hv, one_smul]
      set A := partialParam (F.plane x.1) (s, x.2)
      set B := partialParam (F.plane y.1) (s, y.2)
      set A2 := partialParam (partialParam (F.plane x.1)) (s, x.2)
      set B2 := partialParam (partialParam (F.plane y.1)) (s, y.2)
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at h1 h2
      simp only [Link.planeCross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      have hAB : B.1 * A.2 - B.2 * A.1 = 0 := mul_left_cancel₀ hv (by
        linear_combination B.1 * h1.2 - B.2 * h1.1)
      field_simp
      linear_combination B.1 * h2.2 - B.2 * h2.1 - w * hAB
    rcases hx.sameParam _ _ hmeet hzero with ⟨hxp, hyq⟩ | ⟨hyp, hxq⟩
    · exact key ((same _ _ hxp).symm ▸ hc) ((same _ _ hyq).symm ▸ hd) h1 h2
    · exact key ((same _ _ hxq).symm ▸ hd) ((same _ _ hyp).symm ▸ hc) h1.symm h2.symm
  · exact hx.cross_ne _ _ hmeet hzero

/-- A fine surface is nice. -/
theorem isNice : T.IsNice := by
  refine ⟨hT.generic_zero, hT.generic_one, fun p hp f hf v hv hH => ?_,
    fun p hp hn => (hn (hT.of_isCriticalPoint hp).2.1).elim,
    fun p hp f hf v w hv hv0 _ => ?_,
    fun p hp hn => (hn (hT.of_isCriticalPoint hp).1).elim,
    fun p hp q hq hne hqt hqs => (hne ((hT.of_isCriticalPoint hp).2.2 q hq hqt hqs)).elim,
    fun p c hc h1 => hT.cusp hc h1, fun p q c d hc hd hne hpq hs => hT.contact hc hd hne hpq hs⟩
  swap
  · refine absurd ?_ hv
    have hmem := hf.fderiv_mem v
    exact hf.injective (((hT.of_isCriticalPoint hp).2.1 _ hmem (hp.2 _ hmem) hv0).trans
      (map_zero _).symm)
  obtain ⟨n, θ, hθ⟩ := T.exists_surfaceCharts
  have hnd := (hT.of_isCriticalPoint hp).1
  obtain ⟨i, hi⟩ := hθ p hp.1 hnd.2.1
  obtain ⟨hu, he⟩ := (θ i).right_inv p hi hp.1
  rw [← he] at hp hf hnd
  obtain ⟨D, hD, -, hH'⟩ := timeHessian_eq (θ i) hu ((isCriticalPoint_toFun_iff (θ i) hu).1 hp) hf
  have hinj := (isNondegenerateCriticalPoint_iff (θ i) hu hp).1 hnd
  refine absurd (hD.1 (a₂ := 0) (hinj ?_ : D v = D 0)) hv
  rw [map_zero, map_zero]
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨w, rfl⟩ := hD.2 w
  simp [← hH', hH]

end IsFine

end LinkCobordism

end Canon
