import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendMap

/-!
# Derivatives of blends

The derivative of a blend at equal parameters is the identity, so linear maps which are surjective
on a tangent space of the submanifold stay so on the tangent spaces carried by nearby blends. At
weight one the blend carries the tangent spaces over the first parameter onto those over the second.

## Main definitions

* `Canon.Bordism.IsBlending`: a chart given by blending along a retraction.

## Main results

* `Canon.Bordism.IsBlending.eventually_surjective`
* `Canon.Bordism.IsBlending.exists_preimage_tangent`
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {S : Set (E × P)} {τ : E →L[ℝ] ℝ} {U : Set (E × P)} {r : E × P → E}
  {G : OpenPartialHomeomorph ((E × ℝ) × (P × P)) ((E × ℝ) × (P × P))}

/-- `G` is the blend along the retraction `r`, with a smooth inverse. -/
structure IsBlending (S : Set (E × P)) (τ : E →L[ℝ] ℝ) (U : Set (E × P)) (r : E × P → E)
    (G : OpenPartialHomeomorph ((E × ℝ) × (P × P)) ((E × ℝ) × (P × P))) : Prop where
  retraction : IsRetractionPreserving S τ U r
  mem_domain : ∀ x ∈ G.source, (x.1.1, x.2.1) ∈ U ∧ (r (x.1.1, x.2.1), x.2.2) ∈ U
  apply_eq : ∀ x, G x = (blendPoint r x, x.2)
  smooth : IsSmoothAlongFibres (blendPoint r) G.source
  smooth_symm : IsSmoothAlongFibres (fun y ↦ (G.symm y).1) G.target

omit [FiniteDimensional ℝ E] [MetricSpace P] in
/-- A blend of weight zero is the identity. -/
theorem blendPoint_of_weight_zero {x : (E × ℝ) × (P × P)} (hx : x.1.2 = 0) :
    blendPoint r x = x.1 := by
  ext <;> simp [blendPoint, hx]

namespace IsBlending

variable (h : IsBlending S τ U r G) {x : (E × ℝ) × (P × P)}
include h

omit [FiniteDimensional ℝ E] in
/-- The blends keep the linear form. -/
theorem tau_blendPoint (hx : x ∈ G.source) : τ (blendPoint r x).1 = τ x.1.1 := by
  obtain ⟨h₁, h₂⟩ := h.mem_domain x hx
  simp [blendPoint, (h.retraction.2.2.1 _ h₁).2, (h.retraction.2.2.1 _ h₂).2]

omit [FiniteDimensional ℝ E] in
/-- Blends between equal parameters are the identity. -/
theorem blendPoint_of_eq (hx : x ∈ G.source) (heq : x.2.1 = x.2.2) :
    blendPoint r x = x.1 := by
  obtain ⟨h₁, h₂⟩ := h.mem_domain x hx
  rw [← heq] at h₂
  have h₃ := h.retraction.2.2.2 _ h₂ (h.retraction.2.2.1 _ h₁).1
  simp only at h₃
  simp [blendPoint, ← heq, h₃]

omit [FiniteDimensional ℝ E] in
/-- A blend of weight one retracts the members over the first parameter onto those over the
second. -/
theorem blendPoint_of_mem {e : E} {a b : P} (hx : ((e, (1 : ℝ)), (a, b)) ∈ G.source)
    (he : (e, a) ∈ S) : blendPoint r ((e, 1), (a, b)) = (r (e, b), 1) ∧ (r (e, b), b) ∈ S := by
  obtain ⟨h₁, h₂⟩ := h.mem_domain _ hx
  have h₃ : r (e, a) = e := h.retraction.2.2.2 _ h₁ he
  simp only [h₃] at h₂
  exact ⟨by simp [blendPoint, h₃], (h.retraction.2.2.1 _ h₂).1⟩

omit [FiniteDimensional ℝ E] in
/-- The slices of the blend are differentiable. -/
theorem hasFDerivAt (hx : x ∈ G.source) :
    HasFDerivAt (fun u ↦ blendPoint r (u, x.2)) (fibreDeriv (blendPoint r) x) x.1 :=
  h.smooth.hasFDerivAt hx

omit [FiniteDimensional ℝ E] in
/-- The derivative keeps the linear form. -/
theorem tau_fibreDeriv (hx : x ∈ G.source) (w : E × ℝ) :
    τ (fibreDeriv (blendPoint r) x w).1 = τ w.1 :=
  IsSmoothAlongFibres.fibreDeriv_section G.open_source h.smooth
    (τ.comp (ContinuousLinearMap.fst ℝ E ℝ)) (ι := τ.comp (ContinuousLinearMap.fst ℝ E ℝ))
    (fun _ hy ↦ h.tau_blendPoint hy) hx w

omit [FiniteDimensional ℝ E] in
/-- The derivative keeps the weight. -/
theorem fibreDeriv_snd (hx : x ∈ G.source) (w : E × ℝ) :
    (fibreDeriv (blendPoint r) x w).2 = w.2 :=
  IsSmoothAlongFibres.fibreDeriv_section G.open_source h.smooth
    (ContinuousLinearMap.snd ℝ E ℝ) (ι := ContinuousLinearMap.snd ℝ E ℝ)
    (fun _ _ ↦ rfl) hx w

omit [FiniteDimensional ℝ E] in
/-- Between equal parameters the derivative is the identity. -/
theorem fibreDeriv_of_eq (hx : x ∈ G.source) (heq : x.2.1 = x.2.2) :
    fibreDeriv (blendPoint r) x = ContinuousLinearMap.id ℝ (E × ℝ) :=
  ((hasFDerivAt_id x.1).congr_of_eventuallyEq
    (eventually_of_mem ((G.open_source.preimage (Continuous.prodMk_left x.2)).mem_nhds hx)
      fun u hu ↦ h.blendPoint_of_eq (x := (u, x.2)) hu heq)).fderiv

omit [FiniteDimensional ℝ E] in
/-- At weight zero the derivative fixes the vectors of weight zero. -/
theorem fibreDeriv_of_weight_zero (hx : x ∈ G.source) (hc : x.1.2 = 0) (v : E) :
    fibreDeriv (blendPoint r) x (v, 0) = (v, 0) := by
  have h₁ := HasFDerivAt.comp (g := fun u ↦ blendPoint r (u, x.2))
    (f := fun e : E ↦ (e, x.1.2)) x.1.1 (h.hasFDerivAt hx)
    ((hasFDerivAt_id x.1.1).prodMk (hasFDerivAt_const x.1.2 x.1.1))
  have h₂ : HasFDerivAt (fun e : E ↦ blendPoint r ((e, x.1.2), x.2))
      ((ContinuousLinearMap.id ℝ E).prod 0) x.1.1 := by
    have : (fun e : E ↦ blendPoint r ((e, x.1.2), x.2)) = fun e ↦ (e, x.1.2) :=
      funext fun e ↦ blendPoint_of_weight_zero hc
    rw [this]
    exact (hasFDerivAt_id x.1.1).prodMk (hasFDerivAt_const x.1.2 x.1.1)
  simpa using DFunLike.congr_fun (h₁.unique h₂) v

omit [FiniteDimensional ℝ E] in
/-- The derivative of the inverse inverts the derivative. -/
theorem fibreDeriv_symm_apply (hx : x ∈ G.source) (w : E × ℝ) :
    fibreDeriv (fun y ↦ (G.symm y).1) (G x) (fibreDeriv (blendPoint r) x w) = w := by
  have hGx : G x = (blendPoint r x, x.2) := h.apply_eq x
  have h₁ := h.smooth_symm.hasFDerivAt (G.map_source hx)
  rw [hGx] at h₁
  have h₂ := h₁.comp x.1 (h.hasFDerivAt hx)
  have h₃ : HasFDerivAt (fun u ↦ (G.symm (blendPoint r (u, x.2), x.2)).1)
      (ContinuousLinearMap.id ℝ (E × ℝ)) x.1 :=
    (hasFDerivAt_id x.1).congr_of_eventuallyEq
      (eventually_of_mem ((G.open_source.preimage (Continuous.prodMk_left x.2)).mem_nhds hx)
        fun u (hu : (u, x.2) ∈ G.source) ↦ by
          show (G.symm (blendPoint r (u, x.2), x.2)).1 = u
          rw [← h.apply_eq (u, x.2), G.left_inv hu])
  rw [hGx]
  exact DFunLike.congr_fun (h₂.unique h₃) w

omit [FiniteDimensional ℝ E] in
/-- The derivative of a blend with weight `χ` of the linear form. -/
theorem fibreDeriv_blendMap {P' : Type*} [TopologicalSpace P'] {α β : C(P', P)} {χ : C(ℝ, ℝ)}
    (hχ : ContDiff ℝ ∞ χ) {q : E × P'}
    (hq : ((q.1, χ (τ q.1)), (α q.2, β q.2)) ∈ G.source) (v : E) :
    fibreDeriv (fun x ↦ (blendMap h.apply_eq (fun _ hx ↦ h.tau_blendPoint hx) α β χ x).1) q v =
      (fibreDeriv (blendPoint r) ((q.1, χ (τ q.1)), (α q.2, β q.2))
        (v, deriv χ (τ q.1) * τ v)).1 := by
  have hd : HasDerivAt χ (deriv χ (τ q.1)) (τ q.1) :=
    ((hχ.differentiable (by simp)) _).hasDerivAt
  have h₁ : HasFDerivAt (fun e : E ↦ (e, χ (τ e)))
      ((ContinuousLinearMap.id ℝ E).prod (deriv χ (τ q.1) • τ)) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hd.comp_hasFDerivAt q.1 τ.hasFDerivAt)
  have h₂ := hasFDerivAt_fst.comp q.1 (HasFDerivAt.comp
    (g := fun u ↦ blendPoint r (u, (α q.2, β q.2))) q.1 (h.hasFDerivAt hq) h₁)
  have h₃ : fibreDeriv
      (fun x ↦ (blendMap h.apply_eq (fun _ hx ↦ h.tau_blendPoint hx) α β χ x).1) q = _ :=
    (h₂.congr_of_eventuallyEq (Eventually.of_forall fun e ↦ by
      show (G ((e, χ (τ e)), (α q.2, β q.2))).1.1 = _
      rw [h.apply_eq]
      rfl)).fderiv
  rw [h₃]
  rfl

/-- At weight one every tangent vector over the second parameter comes from a tangent vector over
the first. -/
theorem exists_preimage_tangent {d : ℕ} (hS : IsFibrewiseSubmanifold d S) {e : E} {a b : P}
    (hx : ((e, (1 : ℝ)), (a, b)) ∈ G.source) (he : (e, a) ∈ S) {z : E}
    (hz : z ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, b) ∈ S} (r (e, b)))) :
    (fibreDeriv (fun y ↦ (G.symm y).1) (G ((e, 1), (a, b))) (z, 0)).1 ∈
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, a) ∈ S} e) ∧
      (fibreDeriv (blendPoint r) ((e, 1), (a, b))
        ((fibreDeriv (fun y ↦ (G.symm y).1) (G ((e, 1), (a, b))) (z, 0)).1, 0)).1 = z := by
  set A := fibreDeriv (blendPoint r) ((e, 1), (a, b))
  set L : E →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E ℝ).comp (A.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have hA : ∀ v, A (v, 0) = (L v, 0) := fun v ↦ Prod.ext rfl (h.fibreDeriv_snd hx (v, 0))
  have hinj : Function.Injective L := fun v v' hv ↦ by
    have h₁ := h.fibreDeriv_symm_apply hx (v, 0)
    rw [hA, hv, ← hA, h.fibreDeriv_symm_apply hx (v', 0)] at h₁
    exact (congrArg Prod.fst h₁).symm
  set Ta := Submodule.span ℝ (tangentConeAt ℝ {e | (e, a) ∈ S} e)
  set Tb := Submodule.span ℝ (tangentConeAt ℝ {e | (e, b) ∈ S} (r (e, b)))
  have hle : Ta.map (L : E →ₗ[ℝ] E) ≤ Tb := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.subset_span ?_
    have hopen : IsOpen {v : E | ((v, (1 : ℝ)), (a, b)) ∈ G.source} :=
      G.open_source.preimage (by fun_prop)
    rw [← tangentConeAt_inter_nhds (hopen.mem_nhds hx)] at hu
    have hd : HasFDerivAt (fun v : E ↦ (blendPoint r ((v, 1), (a, b))).1) L e :=
      hasFDerivAt_fst.comp e (HasFDerivAt.comp (g := fun u ↦ blendPoint r (u, (a, b))) e
        (h.hasFDerivAt hx) ((hasFDerivAt_id e).prodMk (hasFDerivAt_const (1 : ℝ) e)))
    have hval : (blendPoint r ((e, 1), (a, b))).1 = r (e, b) := by
      rw [(h.blendPoint_of_mem hx he).1]
    rw [← hval]
    refine tangentConeAt_mono ?_ (hd.hasFDerivWithinAt.mapsTo_tangent_cone hu)
    rintro _ ⟨v, ⟨hv, hvs⟩, rfl⟩
    show ((blendPoint r ((v, 1), (a, b))).1, b) ∈ S
    rw [(h.blendPoint_of_mem hvs hv).1]
    exact (h.blendPoint_of_mem hvs hv).2
  have heq : Ta.map (L : E →ₗ[ℝ] E) = Tb := Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [← (Submodule.equivMapOfInjective _ hinj Ta).finrank_eq,
      hS.finrank_span_tangentConeAt (p := (e, a)) he,
      hS.finrank_span_tangentConeAt (p := (r (e, b), b)) (h.blendPoint_of_mem hx he).2]
  obtain ⟨v, hv, hvz⟩ := heq.symm ▸ hz
  rw [← hvz, ContinuousLinearMap.coe_coe, ← hA, h.fibreDeriv_symm_apply hx]
  exact ⟨hv, rfl⟩

/-- Linear maps surjective on a tangent space stay surjective after nearby blends on nearby
tangent spaces. -/
theorem eventually_surjective {d : ℕ} (hS : IsFibrewiseSubmanifold d S) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Λ : E →L[ℝ] F) {p : E × P}
    (hp : p ∈ S) {c : ℝ} (hx : ((p.1, c), (p.2, p.2)) ∈ G.source)
    (hΛ : ∀ w, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1), Λ v = w) :
    ∀ᶠ q : (E × P) × ℝ × P in 𝓝 (p, c, p.2), q.1 ∈ S → ∀ w,
      ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.1.2) ∈ S} q.1.1),
        Λ (fibreDeriv (blendPoint r) ((q.1.1, q.2.1), (q.1.2, q.2.2)) (v, 0)).1 = w := by
  set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) with hT
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype (Submodule.ker_subtype _)
  let π : E →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ x : T, π x = x := fun x ↦ DFunLike.congr_fun hπ₀ x
  obtain ⟨O, W, σ, hO, hW, hpW, hσ, hval, huniq⟩ := hS.exists_graph hp hT π hπ
  have htan : ∀ q ∈ W, q ∈ S → Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) =
      (fibreDeriv σ (π q.1, q.2)).range := fun q hqW hq ↦
    span_tangentConeAt_of_graph π hπ hO hW hσ hval huniq hqW hq
  have hpO : (π p.1, p.2) ∈ O := (huniq p hpW hp).1
  -- the composite with the derivative of the section
  let M : (E × P) × ℝ × P → T →L[ℝ] F := fun q ↦
    (Λ.comp ((ContinuousLinearMap.fst ℝ E ℝ).comp
      ((fibreDeriv (blendPoint r) ((q.1.1, q.2.1), (q.1.2, q.2.2))).comp
        (ContinuousLinearMap.inl ℝ E ℝ)))).comp (fibreDeriv σ (π q.1.1, q.1.2))
  have hsurj : Function.Surjective (M (p, c, p.2)) := fun w ↦ by
    obtain ⟨v, hv, hvw⟩ := hΛ w
    rw [hT, htan p hpW hp] at hv
    obtain ⟨u, rfl⟩ := hv
    refine ⟨u, ?_⟩
    simp only [M]
    rw [h.fibreDeriv_of_eq hx rfl]
    simpa using hvw
  obtain ⟨R₀, hR₀⟩ :=
    (M (p, c, p.2) : T →ₗ[ℝ] F).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hsurj)
  let R : F →L[ℝ] T := R₀.toContinuousLinearMap
  have hM : ContinuousAt (fun q ↦ (M q).comp R) (p, c, p.2) := by
    have h₁ : ContinuousAt (fun q : (E × P) × ℝ × P ↦
        fibreDeriv (blendPoint r) ((q.1.1, q.2.1), (q.1.2, q.2.2))) (p, c, p.2) :=
      ContinuousAt.comp (g := fibreDeriv (blendPoint r))
        (((h.smooth.fibreDeriv G.open_source).continuousOn).continuousAt
          (G.open_source.mem_nhds hx)) (by fun_prop)
    have h₂ : ContinuousAt (fun q : (E × P) × ℝ × P ↦ fibreDeriv σ (π q.1.1, q.1.2))
        (p, c, p.2) :=
      ContinuousAt.comp (g := fibreDeriv σ)
        (((hσ.fibreDeriv hO).continuousOn).continuousAt (hO.mem_nhds hpO)) (by fun_prop)
    exact ((continuousAt_const.clm_comp (continuousAt_const.clm_comp
      (h₁.clm_comp continuousAt_const))).clm_comp h₂).clm_comp continuousAt_const
  have hid : (M (p, c, p.2)).comp R = ContinuousLinearEquiv.refl ℝ F :=
    ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun hR₀ w
  filter_upwards [hM.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, hid.symm⟩),
    (continuous_fst.tendsto _).eventually (hW.eventually_mem hpW)] with q hq hqW hqS w
  obtain ⟨e, he⟩ := hq
  refine ⟨fibreDeriv σ (π q.1.1, q.1.2) (R (e.symm w)), ?_, ?_⟩
  · rw [htan q.1 hqW hqS]
    exact ⟨_, rfl⟩
  · calc Λ _ = (M q).comp R (e.symm w) := rfl
      _ = w := by rw [← he]; exact e.apply_symm_apply w

end IsBlending

end Canon.Bordism
