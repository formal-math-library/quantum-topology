import Canon.Lemmas.TangleGeneral.ContractPath

/-!
# The contraction of a family of maps to their differentials

A family of maps is given on an open set of points and parameters which contains with each point
the segment to the origin.  The map at the scaled point, less its value at the origin, divided by
the scale, is smooth down to scale `0`, where it is the differential at the origin, and its
differential at any scale is that of the given map at the scaled point.  Injective maps with
injective differential at the origin stay injective at every scale.

## Main definitions

* `TangleGeneral.contractMap`: the rescaled map.
* `TangleGeneral.contractAbout`: the same about a moving centre.
* `TangleGeneral.starCore`: the points joined to the centre inside a set.

## Main results

* `TangleGeneral.contractMap_zero`, `TangleGeneral.contractMap_eq`.
* `TangleGeneral.contDiffOn_contractMap`, `TangleGeneral.hasFDerivAt_contractAbout`.
* `TangleGeneral.injOn_contractAbout`.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

variable {V W F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The family along the rays from the origin, as a family of paths. -/
def rayFamily (f : V × W → F) (z : ℝ × (V × W)) : F :=
  f (z.1 • z.2.1, z.2.2)

/-- The map rescaled about its value at the origin: the point is shrunk by the scale `t` and the
increment divided by it. -/
def contractMap (f : V × W → F) (t : ℝ) (q : V × W) : F :=
  contraction (rayFamily f) 1 t (1, q)

variable {f : V × W → F} {U : Set (V × W)}

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The shrunk point of a starred set stays in it along the rays. -/
theorem mem_rayDomain (hstar : ∀ q ∈ U, ∀ a ∈ Icc (0 : ℝ) 1, (a • q.1, q.2) ∈ U) :
    ∀ z ∈ (fun z : ℝ × (V × W) ↦ (z.1 • z.2.1, z.2.2)) ⁻¹' U, ∀ a ∈ Icc (0 : ℝ) 1,
      (a * z.1, z.2) ∈ (fun z : ℝ × (V × W) ↦ (z.1 • z.2.1, z.2.2)) ⁻¹' U := fun z hz a ha ↦ by
  simpa [mul_smul] using hstar _ hz a ha

variable (hU : IsOpen U) (hstar : ∀ q ∈ U, ∀ a ∈ Icc (0 : ℝ) 1, (a • q.1, q.2) ∈ U)
  (hf : ContDiffOn ℝ ∞ f U)
include hU hstar hf

omit hU hstar in
/-- The rays are smooth. -/
theorem contDiffOn_rayFamily :
    ContDiffOn ℝ ∞ (rayFamily f) ((fun z : ℝ × (V × W) ↦ (z.1 • z.2.1, z.2.2)) ⁻¹' U) :=
  hf.comp ((contDiff_fst.smul contDiff_snd.fst).prodMk contDiff_snd.snd).contDiffOn fun _ hz ↦ hz

omit hstar in
/-- The velocity along a ray is the differential in the direction of the ray. -/
theorem fderiv_rayFamily {v : ℝ} {q : V × W} (hq : (v • q.1, q.2) ∈ U) :
    fderiv ℝ (rayFamily f) (v, q) (1, 0) = fderiv ℝ f (v • q.1, q.2) (q.1, 0) := by
  have hd := ((hf.differentiableOn (by simp) _ hq).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have hr : HasDerivAt (fun u : ℝ ↦ (u • q.1, q.2)) (q.1, (0 : W)) v := by
    simpa using ((hasDerivAt_id v).smul_const q.1).prodMk (hasDerivAt_const v q.2)
  have h₁ := hd.comp_hasDerivAt v hr
  have hd' := (((contDiffOn_rayFamily hf).differentiableOn (by simp) _
    (show (v, q) ∈ _ from hq)).differentiableAt
      ((hU.preimage (by fun_prop)).mem_nhds (show (v, q) ∈ _ from hq))).hasFDerivAt
  exact (hd'.comp_hasDerivAt v ((hasDerivAt_id v).prodMk (hasDerivAt_const v q))).unique h₁

variable [CompleteSpace F]

omit hstar in
/-- **At scale `0` the map is its differential at the origin.** -/
theorem contractMap_zero {q : V × W} (hq : ((0 : V), q.2) ∈ U) :
    contractMap f 0 q = f (0, q.2) + fderiv ℝ f (0, q.2) (q.1, 0) := by
  rw [contractMap, contraction_zero, fderiv_rayFamily hU hf (by simpa using hq)]
  simp [rayFamily]

/-- **At another scale it is the given map at the shrunk point, stretched.** -/
theorem contractMap_eq {t : ℝ} (ht : t ≠ 0) {q : V × W} (hq : (t • q.1, q.2) ∈ U) :
    contractMap f t q = f (0, q.2) + t⁻¹ • (f (t • q.1, q.2) - f (0, q.2)) := by
  rw [contractMap, contraction_eq (hU.preimage (by fun_prop)) (mem_rayDomain hstar)
    (contDiffOn_rayFamily hf) ht 1 (by simpa using hq)]
  simp [rayFamily]

/-- **The rescaled map is smooth jointly in the scale, the point and the parameter**, also at
scale `0`. -/
theorem contDiffOn_contractMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} {r : E → V × W} {O : Set E} (ht : ContDiffOn ℝ ∞ t O) (hr : ContDiffOn ℝ ∞ r O)
    (hmem : ∀ x ∈ O, (t x • (r x).1, (r x).2) ∈ U) :
    ContDiffOn ℝ ∞ (fun x ↦ contractMap f (t x) (r x)) O :=
  contDiffOn_contraction (hU.preimage (by fun_prop)) (mem_rayDomain hstar)
    (contDiffOn_rayFamily hf) (c := fun _ ↦ (1 : ℝ)) (t := t) (r := fun x ↦ (1, r x))
    contDiffOn_const ht (contDiffOn_const.prodMk hr) fun x hx ↦ by simpa using hmem x hx

end TangleGeneral

namespace TangleGeneral

variable {V W F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The point moved towards the centre, to the fraction `t` of its offset. -/
def shrinkPoint (z : W → V) (t : ℝ) (q : V × W) : V :=
  z q.2 + t • (q.1 - z q.2)

/-- The points whose segment to the centre lies in a set. -/
def starCore (U : Set (V × W)) (z : W → V) : Set (V × W) :=
  {q | ∀ a ∈ Icc (0 : ℝ) 1, (shrinkPoint z a q, q.2) ∈ U}

/-- The map rescaled about its value at a moving centre. -/
def contractAbout (f : V × W → F) (z : W → V) (t : ℝ) (q : V × W) : F :=
  contractMap (fun r ↦ f (r.1 + z r.2, r.2)) t (q.1 - z q.2, q.2)

variable {f : V × W → F} {U : Set (V × W)} {z : W → V}

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- It lies in the set. -/
theorem starCore_subset : starCore U z ⊆ U := fun q hq ↦ by
  simpa [shrinkPoint] using hq 1 (right_mem_Icc.2 zero_le_one)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- It contains with each point its segment to the centre. -/
theorem shrinkPoint_mem_starCore {q : V × W} (hq : q ∈ starCore U z) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) : (shrinkPoint z a q, q.2) ∈ starCore U z := fun b hb ↦ by
  simpa [shrinkPoint, mul_smul] using
    hq (b * a) ⟨mul_nonneg hb.1 ha.1, mul_le_one₀ hb.2 ha.1 ha.2⟩

omit [NormedSpace ℝ W] in
/-- It is open. -/
theorem isOpen_starCore (hU : IsOpen U) (hz : Continuous z) : IsOpen (starCore U z) := by
  refine isOpen_iff_eventually.2 fun q hq ↦
    isCompact_Icc.eventually_forall_of_forall_eventually fun a ha ↦ ?_
  have hc : Continuous fun r : (V × W) × ℝ ↦ (shrinkPoint z r.2 r.1, r.1.2) := by
    unfold shrinkPoint
    fun_prop
  exact (hc.tendsto (q, a)).eventually (hU.mem_nhds (hq a ha))

variable (hU : IsOpen U) (hz : ContDiff ℝ ∞ z)
  (hstar : ∀ q ∈ U, ∀ a ∈ Icc (0 : ℝ) 1, (shrinkPoint z a q, q.2) ∈ U)
  (hf : ContDiffOn ℝ ∞ f U)
include hU hz hstar hf

omit hz hstar in
/-- The map on one parameter has the differential along the points. -/
theorem hasFDerivAt_section {x : V} {s : W} (hx : (x, s) ∈ U) :
    HasFDerivAt (fun σ ↦ f (σ, s))
      ((fderiv ℝ f (x, s)).comp (ContinuousLinearMap.inl ℝ V W)) x :=
  HasFDerivAt.comp (g := f) x
    ((hf.differentiableOn (by simp) _ hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    (hasFDerivAt_prodMk_left x s)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] hz hf hU in
/-- The translated set is starred about the origin. -/
theorem mem_translatedDomain :
    ∀ q ∈ (fun r : V × W ↦ (r.1 + z r.2, r.2)) ⁻¹' U, ∀ a ∈ Icc (0 : ℝ) 1,
      (a • q.1, q.2) ∈ (fun r : V × W ↦ (r.1 + z r.2, r.2)) ⁻¹' U := fun q hq a ha ↦ by
  simpa [shrinkPoint, add_comm] using hstar _ hq a ha

omit hU hstar in
/-- The translated map is smooth. -/
theorem contDiffOn_translated :
    ContDiffOn ℝ ∞ (fun r ↦ f (r.1 + z r.2, r.2)) ((fun r : V × W ↦ (r.1 + z r.2, r.2)) ⁻¹' U) :=
  hf.comp ((contDiff_fst.add (hz.comp contDiff_snd)).prodMk contDiff_snd).contDiffOn
    fun _ hq ↦ hq

omit hstar hf in
/-- The translated set is open. -/
theorem isOpen_translatedDomain : IsOpen ((fun r : V × W ↦ (r.1 + z r.2, r.2)) ⁻¹' U) :=
  hU.preimage ((continuous_fst.add (hz.continuous.comp continuous_snd)).prodMk continuous_snd)

variable [CompleteSpace F]

omit hstar in
/-- **At scale `0` it is the differential at the centre.** -/
theorem contractAbout_zero {q : V × W} (hq : (z q.2, q.2) ∈ U) :
    contractAbout f z 0 q =
      f (z q.2, q.2) + fderiv ℝ f (z q.2, q.2) (q.1 - z q.2, 0) := by
  have hd : fderiv ℝ (fun r : V × W ↦ f (r.1 + z r.2, r.2)) (0, q.2) (q.1 - z q.2, 0) =
      fderiv ℝ f (z q.2, q.2) (q.1 - z q.2, 0) := by
    have hm : ((0 : V), q.2) ∈ (fun r : V × W ↦ (r.1 + z r.2, r.2)) ⁻¹' U := by simpa using hq
    have h := ((contDiffOn_translated hz hf).differentiableOn (by simp) _ hm).differentiableAt
      ((isOpen_translatedDomain hU hz).mem_nhds hm)
    have hl : HasFDerivAt (fun σ : V ↦ f (σ + z q.2, q.2))
        ((fderiv ℝ f (z q.2, q.2)).comp (ContinuousLinearMap.inl ℝ V W)) 0 :=
      (HasFDerivAt.comp (g := fun σ ↦ f (σ, q.2)) (f := fun σ : V ↦ σ + z q.2) (0 : V)
        (by simpa using hasFDerivAt_section hU hf hq)
        ((hasFDerivAt_id (0 : V)).add_const (z q.2))).congr_fderiv (by ext v; simp)
    have hc : HasFDerivAt (fun σ : V ↦ f (σ + z q.2, q.2))
        ((fderiv ℝ (fun r : V × W ↦ f (r.1 + z r.2, r.2)) (0, q.2)).comp
          (ContinuousLinearMap.inl ℝ V W)) 0 :=
      HasFDerivAt.comp (g := fun r : V × W ↦ f (r.1 + z r.2, r.2)) (f := fun σ : V ↦ (σ, q.2))
        (0 : V) h.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : V) q.2)
    exact DFunLike.congr_fun (hc.unique hl) (q.1 - z q.2)
  rw [contractAbout, contractMap_zero (isOpen_translatedDomain hU hz)
    (contDiffOn_translated hz hf) (by simpa using hq), hd]
  simp

/-- **At another scale it is the given map at the shrunk point, stretched.** -/
theorem contractAbout_eq {t : ℝ} (ht : t ≠ 0) {q : V × W}
    (hq : (shrinkPoint z t q, q.2) ∈ U) :
    contractAbout f z t q =
      f (z q.2, q.2) + t⁻¹ • (f (shrinkPoint z t q, q.2) - f (z q.2, q.2)) := by
  rw [contractAbout, contractMap_eq (isOpen_translatedDomain hU hz) (mem_translatedDomain hstar)
    (contDiffOn_translated hz hf) ht (by simpa [shrinkPoint, add_comm] using hq)]
  simp [shrinkPoint, add_comm]

/-- At scale `1` it is the given map. -/
theorem contractAbout_one {q : V × W} (hq : q ∈ U) : contractAbout f z 1 q = f q := by
  rw [contractAbout_eq hU hz hstar hf one_ne_zero (by simpa [shrinkPoint] using hq)]
  simp [shrinkPoint]

/-- **It is smooth jointly in the scale, the point and the parameter**, also at scale `0`. -/
theorem contDiffOn_contractAbout {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} {r : E → V × W} {O : Set E} (ht : ContDiffOn ℝ ∞ t O) (hr : ContDiffOn ℝ ∞ r O)
    (hmem : ∀ x ∈ O, (shrinkPoint z (t x) (r x), (r x).2) ∈ U) :
    ContDiffOn ℝ ∞ (fun x ↦ contractAbout f z (t x) (r x)) O :=
  contDiffOn_contractMap (isOpen_translatedDomain hU hz) (mem_translatedDomain hstar)
    (contDiffOn_translated hz hf) ht ((hr.fst.sub (hz.comp_contDiffOn hr.snd)).prodMk hr.snd)
    fun x hx ↦ by simpa [shrinkPoint, add_comm] using hmem x hx

/-- **Its differential along the points is that of the given map at the shrunk point.** -/
theorem hasFDerivAt_contractAbout (t : ℝ) {τ : V} {s : W}
    (hq : (shrinkPoint z t (τ, s), s) ∈ U) :
    HasFDerivAt (fun σ ↦ contractAbout f z t (σ, s))
      (fderiv ℝ (fun σ ↦ f (σ, s)) (shrinkPoint z t (τ, s))) τ := by
  have hev : ∀ᶠ σ in 𝓝 τ, (shrinkPoint z t (σ, s), s) ∈ U := by
    have hc : Continuous fun σ ↦ (shrinkPoint z t (σ, s), s) := by unfold shrinkPoint; fun_prop
    exact (hc.tendsto τ).eventually (hU.mem_nhds hq)
  rw [(hasFDerivAt_section hU hf hq).fderiv]
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : (z s, s) ∈ U := by simpa [shrinkPoint] using hq
    have hl := ((((fderiv ℝ f (z s, s)).comp (ContinuousLinearMap.inl ℝ V W)).hasFDerivAt).comp τ
      ((hasFDerivAt_id τ).sub_const (z s))).const_add (f (z s, s))
    rw [show shrinkPoint z 0 (τ, s) = z s by simp [shrinkPoint]]
    refine (hl.congr_fderiv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ ?_)
    simp [contractAbout_zero hU hz hf (q := (σ, s)) h0]
  · have hl : HasFDerivAt (fun σ ↦ shrinkPoint z t (σ, s)) (t • ContinuousLinearMap.id ℝ V) τ :=
      (((hasFDerivAt_id τ).sub_const (z s)).const_smul t).const_add (z s)
    have h := ((((hasFDerivAt_section hU hf hq).comp τ hl).sub_const (f (z s, s))).const_smul
      t⁻¹).const_add (f (z s, s))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (hev.mono fun σ hσ ↦ contractAbout_eq hU hz hstar hf ht (q := (σ, s)) hσ)
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
      inv_mul_cancel₀ ht, one_smul]

/-- **An injective map with injective differential at the centre stays injective.** -/
theorem injOn_contractAbout {s : W} (hinj : InjOn (fun σ ↦ f (σ, s)) {σ | (σ, s) ∈ U})
    (h₀ : Function.Injective (fderiv ℝ (fun σ ↦ f (σ, s)) (z s))) (t : ℝ) :
    InjOn (fun σ ↦ contractAbout f z t (σ, s)) {σ | (shrinkPoint z t (σ, s), s) ∈ U} := by
  intro σ hσ σ' hσ' e
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : (z s, s) ∈ U := by simpa [shrinkPoint] using hσ
    have hl := (hasFDerivAt_section hU hf h0).fderiv
    simp only [contractAbout_zero hU hz hf (q := (σ, s)) h0,
      contractAbout_zero hU hz hf (q := (σ', s)) h0, add_right_inj] at e
    exact sub_left_injective (h₀ (by simpa [hl] using e))
  · simp only [contractAbout_eq hU hz hstar hf ht (q := (σ, s)) hσ,
      contractAbout_eq hU hz hstar hf ht (q := (σ', s)) hσ', add_right_inj,
      smul_right_inj (inv_ne_zero ht), sub_left_inj] at e
    have e' := hinj hσ hσ' e
    simpa [shrinkPoint, smul_right_inj ht] using e'

end TangleGeneral
