/-
The Thom form and the angular form of a translated bump.
-/
import Canon.Lemmas.Manifold.AngularForm.AngularLocal
import Canon.Lemmas.Manifold.AngularForm.Data
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.ModelSpaceChart

/-!
# The Thom form and the angular form of a translated bump

For an oriented manifold immersed in `ℝᴺ`, a translation `s` and a bump `g`, the Thom form on
`M × ℝᴺ` is the integral of `g du` pulled back by `(y, u, c) ↦ u + c - s y` over the normal vectors
`c` at `y`.  The angular form is its integral along the rays `ρ ↦ (y, ρ u)` from `ρ = 1` on; it is
defined where `u` is not normal, and there `d ψ = -Θ`.

## Main results

* `AngularForm.Data.isSmoothForm_thom`, `AngularForm.Data.extDeriv_thom`: smooth and closed.
* `AngularForm.Data.contDiffWithinAt_angular`, `AngularForm.Data.extDeriv_angular`: smooth off the
  normal spaces, with differential minus the Thom form.
* `AngularForm.Data.contDiffOn_polar`, `AngularForm.Data.polar_eq`: the extension in polar
  coordinates.
* `AngularForm.Data.angular_ne_zero`, `AngularForm.Data.thom_ne_zero`: the supports.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace AngularForm

/-- Sets equal near a point give the same exterior derivative there. -/
theorem extDerivWithin_congr_nhds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
    (f : X → X [⋀^Fin k]→L[ℝ] ℝ) {s t : Set X} {x : X} (h : s =ᶠ[𝓝 x] t) :
    extDerivWithin f s x = extDerivWithin f t x := by
  simp only [extDerivWithin, fderivWithin_congr_set h]

/-- A change of coordinates in the base commutes with the integration along rays. -/
theorem radialValue_precomp {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {a : V → (E × V) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {u : V} {B : ℝ} (r c : ℝ) (T : E →L[ℝ] E)
    (hc : Continuous fun ρ : ℝ => a (ρ • u)) (h : ∀ ρ, B < |ρ| → a (ρ • u) = 0) :
    radialValue (fun v => c • (a v).compContinuousLinearMap
        (T.prodMap (ContinuousLinearMap.id ℝ V))) r u =
      c • (radialValue a r u).compContinuousLinearMap (T.prodMap (ContinuousLinearMap.id ℝ V)) := by
  have hk : Continuous (radialKernel a u) :=
    (Manifold.contDiff_alternating_compContinuousLinearMap (V := ℝ) (E := E × V) (E' := E × V)
        (k := n)).continuous.comp
      ((((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E × V) (F := ℝ)
        (n := n)).continuous.comp hc).clm_apply continuous_const).prodMk
        ((ContinuousLinearMap.prodMapL ℝ E E V V).continuous.comp
          (continuous_const.prodMk (continuous_id.smul continuous_const))))
  set L := ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin n)
    (T.prodMap (ContinuousLinearMap.id ℝ V)) with hL
  have hker : ∀ ρ, radialKernel (fun v => c • (a v).compContinuousLinearMap
      (T.prodMap (ContinuousLinearMap.id ℝ V))) u ρ = c • L (radialKernel a u ρ) := fun ρ => by
    ext ξ
    show (c • (a (ρ • u)).compContinuousLinearMap _) (Fin.cons _ _) = _
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply]
    refine congrArg (c • ·) ?_
    show a (ρ • u) _ = a (ρ • u) _
    refine congrArg (a (ρ • u)) (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [scaleSnd_apply]
  simp only [radialValue, hker, integral_smul]
  rw [L.integral_comp_comm (integrable_radialKernel hk h).integrableOn]
  rfl

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}

/-- The change of coordinates of `M × ℝᴺ` is that of the first factor. -/
theorem tangentCoordChange_prod_self {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (u₀ u : EuclideanSpace ℝ (Fin N)) :
    (show (EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin N) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) × (EuclideanSpace ℝ (Fin N)) from
      tangentCoordChange (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (x₀, u₀) (y, u) (y, u)) =
      (toCentre I x₀ y).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) := by
  refine (tangentCoordChange_prod (I := I) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
    (p := (x₀, u₀)) (q := (y, u)) (z := (y, u)) ⟨hy, mem_extChartAt_source y⟩
      ⟨by simp [chartAt_self_eq], mem_extChartAt_source u⟩).trans ?_
  exact congrArg _ (Manifold.tangentCoordChange_modelSpace_eq_id
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) u₀ u u)

namespace Data

variable (D : Data I M N)

/-- The range of the differential is paired with a vector as with its projection. -/
theorem inner_proj (y : M) (v : EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin N)) :
    ⟪derivAt I D.e y v, D.proj y u⟫ = ⟪derivAt I D.e y v, u⟫ := by
  have h := inner_sub_rangeProj (D.derivAt_mem_immersive y) u v
  rw [real_inner_comm, inner_sub_right, sub_eq_zero] at h
  exact h.symm

/-- The points off the normal spaces. -/
def domain : Set (M × EuclideanSpace ℝ (Fin N)) := {q | D.proj q.1 q.2 ≠ 0}

theorem isOpen_domain : IsOpen D.domain :=
  isOpen_ne_fun ((D.contMDiff_proj.continuous.comp continuous_fst).clm_apply continuous_snd)
    continuous_const

/-- **The Thom form.** -/
def thom (q : M × EuclideanSpace ℝ (Fin N)) :
    TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) q [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) [⋀^Fin (n + 1)]→L[ℝ] ℝ from
    D.chartSign q.1 • thomValue D.g (D.jet q.1) q.2

/-- **The angular form.** -/
def angular (q : M × EuclideanSpace ℝ (Fin N)) : TangentSpace
    (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) q [⋀^Fin n]→L[ℝ] ℝ :=
  show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ from
    D.chartSign q.1 • radialValue (thomValue D.g (D.jet q.1)) 1 q.2

/-- The angular form in polar coordinates, for every radius. -/
def polar (x₀ : M) (p : ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))) :
    (ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))) [⋀^Fin n]→L[ℝ] ℝ :=
  D.signIn x₀ p.2.1 • (polarLocal D.g (extChartAt I x₀).target (D.derivIn x₀) (D.transIn x₀)
    p).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)))

/-- The domain of the polar extension. -/
def polarDomain (x₀ : M) : Set (ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))) :=
  {p | p.2.1 ∈ (extChartAt I x₀).target ∧ D.proj ((extChartAt I x₀).symm p.2.1) p.2.2 ≠ 0}

theorem mem_angularDomain {y : M} {u : EuclideanSpace ℝ (Fin N)} (h : D.proj y u ≠ 0) :
    (D.jet y, u) ∈ angularDomain (n + 1) N :=
  ⟨D.derivAt_mem_immersive y, h⟩

theorem continuous_thomValue_line {δ : Jet (n + 1) N} (hδ : δ.1 ∈ immersive)
    (u : EuclideanSpace ℝ (Fin N)) :
    Continuous fun ρ : ℝ => thomValue D.g δ (ρ • u) := by
  have h : ContinuousOn (fun p : Jet (n + 1) N × (EuclideanSpace ℝ (Fin N)) => thomValue D.g p.1
      p.2)
      (thomDomain (n + 1) N) := (contDiffOn_thomValue D.contDiff_g D.support_g).continuousOn
  exact h.comp_continuous (f := fun ρ : ℝ => (δ, ρ • u))
    (continuous_const.prodMk (continuous_id.smul continuous_const)) fun _ => hδ

theorem thomValue_jetIn {x₀ : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt I x₀).target) (u : EuclideanSpace ℝ (Fin N)) :
    D.signIn x₀ z • thomValue D.g (D.jetIn x₀ z) u =
      (D.chartSign ((extChartAt I x₀).symm z) •
        thomValue D.g (D.jet ((extChartAt I x₀).symm z)) u).compContinuousLinearMap
          ((toCentre I x₀ ((extChartAt I x₀).symm z)).prodMap
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) := by
  obtain ⟨T, hT⟩ := exists_equiv_toCentre (I := I) ((extChartAt I x₀).map_target hz)
  have hd : LinearMap.det (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))).toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  rw [D.jetIn_eq_precomp hz hT, thomValue_precomp D.contDiff_g D.support_g
    (δ := D.jet ((extChartAt I x₀).symm z)) (D.derivAt_mem_immersive _) T u, signIn, ← hT,
    smul_smul]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  congr 1
  rcases lt_or_gt_of_ne hd with h | h
  · rw [abs_of_neg h, neg_div, div_self hd]
    ring
  · rw [abs_of_pos h, div_self hd]
    ring

/-- The Thom form in a chart. -/
theorem formInChart_thom (x₀ : M) (u₀ : EuclideanSpace ℝ (Fin N))
    {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)}
    (hq : q.1 ∈ (extChartAt I x₀).target) :
    Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (x₀, u₀) D.thom q =
      D.signIn x₀ q.1 •
        thomLocal D.g (extChartAt I x₀).target (D.derivIn x₀) (D.transIn x₀) q := by
  refine Eq.trans ?_ (D.thomValue_jetIn hq q.2).symm
  rw [Manifold.formInChartB, show (extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      (x₀, u₀)).symm q =
    ((extChartAt I x₀).symm q.1, q.2) by rw [extChartAt_prod]; rfl]
  exact congrArg _ (tangentCoordChange_prod_self ((extChartAt I x₀).map_target hq) u₀ q.2)

/-- The angular form in a chart. -/
theorem formInChart_angular (x₀ : M) (u₀ : EuclideanSpace ℝ (Fin N))
    {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)}
    (hq : q.1 ∈ (extChartAt I x₀).target)
    (hu : D.proj ((extChartAt I x₀).symm q.1) q.2 ≠ 0) :
    Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (x₀, u₀) D.angular q =
      D.signIn x₀ q.1 •
        angularLocal D.g (extChartAt I x₀).target (D.derivIn x₀) (D.transIn x₀) q := by
  set y := (extChartAt I x₀).symm q.1
  set δ := D.jetIn x₀ q.1
  set L := (toCentre I x₀ y).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
  have hdom : (δ, q.2) ∈ angularDomain (n + 1) N :=
    ⟨D.derivIn_mem_immersive hq, (DFunLike.congr_fun (D.rangeProj_derivIn hq) q.2).trans_ne hu⟩
  have hc := D.continuous_thomValue_line (δ := D.jet y) (D.derivAt_mem_immersive y) q.2
  have hv : ∀ ρ, rayBound D.ε (D.jet y, q.2) < |ρ| → thomValue D.g (D.jet y) (ρ • q.2) = 0 :=
    fun ρ hρ => thomValue_smul_eq_zero D.support_g (D.mem_angularDomain hu) hρ
  have h1 := radialValue_precomp (n := n) 1 (D.chartSign y) (toCentre I x₀ y) hc hv
  have h2 : radialValue (fun v => D.signIn x₀ q.1 • thomValue D.g δ v) 1 q.2 =
      D.signIn x₀ q.1 • radialValue (thomValue D.g δ) 1 q.2 := by
    simp only [radialValue, radialKernel, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    ext ξ
    rfl
  have h3 : (fun v => D.signIn x₀ q.1 • thomValue D.g δ v) =
      fun v => D.chartSign y • (thomValue D.g (D.jet y) v).compContinuousLinearMap L := by
    funext v
    rw [D.thomValue_jetIn hq v]
    rfl
  have h4 : D.signIn x₀ q.1 • radialValue (thomValue D.g δ) 1 q.2 =
      (D.chartSign y • radialValue (thomValue D.g (D.jet y)) 1 q.2).compContinuousLinearMap L := by
    rw [← h2, h3, h1]
    rfl
  refine Eq.trans ?_ h4.symm
  rw [Manifold.formInChartB, show (extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      (x₀, u₀)).symm q =
    (y, q.2) by rw [extChartAt_prod]; rfl]
  exact congrArg _ (tangentCoordChange_prod_self ((extChartAt I x₀).map_target hq) u₀ q.2)

omit [IsManifold I ∞ M] in
theorem target_prod_eq (x₀ : M) (u₀ : EuclideanSpace ℝ (Fin N)) :
    (extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (x₀, u₀)).target =
        (extChartAt I x₀).target ×ˢ univ := by
  rw [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id]
  rfl

theorem localDomain_eq (x₀ : M) :
    localDomain (extChartAt I x₀).target (D.derivIn x₀) =
      {q : EuclideanSpace ℝ (Fin (n + 1)) × (EuclideanSpace ℝ (Fin N)) | q.1 ∈
          (extChartAt I x₀).target ∧
        D.proj ((extChartAt I x₀).symm q.1) q.2 ≠ 0} := by
  ext q
  constructor
  · rintro ⟨⟨h, -⟩, h'⟩
    exact ⟨h, (DFunLike.congr_fun (D.rangeProj_derivIn h) q.2).symm.trans_ne h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨h, mem_univ _⟩, (DFunLike.congr_fun (D.rangeProj_derivIn h) q.2).trans_ne h'⟩

theorem contDiffOn_signIn (x₀ : M) :
    ContDiffOn ℝ ∞ (D.signIn x₀) (extChartAt I x₀).target := fun _ hz =>
  contDiffWithinAt_const.congr_of_eventuallyEq (D.signIn_eventuallyEq hz) rfl

/-- **The Thom form is smooth.** -/
theorem isSmoothForm_thom : Manifold.IsSmoothForm (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) D.thom
    := by
  rintro ⟨x₀, u₀⟩
  rw [target_prod_eq]
  refine ContDiffOn.congr ?_ fun q hq => D.formInChart_thom x₀ u₀ hq.1
  exact ((D.contDiffOn_signIn x₀).comp contDiff_fst.contDiffOn fun q hq => hq.1).smul
    (contDiffOn_thomLocal D.contDiff_g D.support_g (uniqueDiffOn_target x₀)
      (D.contDiffOn_derivIn x₀) (fun z hz => D.derivIn_mem_immersive hz) (D.contDiffOn_transIn x₀))

omit [IsManifold I ∞ M] in
theorem range_eventuallyEq (y : M) (u : EuclideanSpace ℝ (Fin N)) :
    range (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) =ᶠ[𝓝
        ((extChartAt I y y, u) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))]
      (extChartAt I y).target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) := by
  have h := (extChartAt_target_eventuallyEq (I := I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      (x := (y, u))).symm
  rw [target_prod_eq, extChartAt_prod] at h
  simpa [chartAt_self_eq] using h

/-- **The Thom form is closed.** -/
theorem extDeriv_thom : Manifold.extDeriv (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) D.thom = 0 := by
  funext q
  obtain ⟨y, u⟩ := q
  show extDerivWithin (Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (y, u)
      D.thom) _ _ = 0
  rw [show extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (y, u) (y, u) =
      (extChartAt I y y, u) by
    rw [extChartAt_prod]; simp [chartAt_self_eq]]
  set z := extChartAt I y y
  have hz : z ∈ (extChartAt I y).target := mem_extChartAt_target y
  rw [extDerivWithin_congr_nhds _ (range_eventuallyEq y u)]
  have hmem : (z, u) ∈ (extChartAt I y).target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
      ⟨hz, mem_univ _⟩
  have heq : Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (y, u) D.thom
      =ᶠ[𝓝[(extChartAt I y).target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))] (z, u)]
      D.signIn y z • thomLocal D.g (extChartAt I y).target (D.derivIn y) (D.transIn y) := by
    have h1 : ∀ᶠ p in 𝓝[(extChartAt I y).target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))] (z, u),
        D.signIn y p.1 = D.signIn y z :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun p hp => hp.1)).eventually (D.signIn_eventuallyEq hz)
    filter_upwards [h1, self_mem_nhdsWithin] with p hp hp'
    rw [D.formInChart_thom y u hp'.1, hp]
    rfl
  rw [heq.extDerivWithin_eq_of_mem hmem, extDerivWithin_smul _ _
    (((uniqueDiffOn_target y).prod uniqueDiffOn_univ) _ hmem), extDerivWithin_thomLocal D.contDiff_g
      D.support_g (uniqueDiffOn_target y) (target_subset_closure_interior y)
      (D.contDiffOn_derivIn y) (fun _ h => D.derivIn_mem_immersive h) (D.contDiffOn_transIn y)
      (q := (z, u)) hz, smul_zero]

/-- **The angular form is smooth off the normal spaces.** -/
theorem contDiffOn_angular (x₀ : M) (u₀ : EuclideanSpace ℝ (Fin N)) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (x₀, u₀)
        D.angular)
      (localDomain (extChartAt I x₀).target (D.derivIn x₀)) := by
  refine ContDiffOn.congr ?_ fun q hq => D.formInChart_angular x₀ u₀ hq.1.1
    ((D.localDomain_eq x₀).subset hq).2
  exact ((D.contDiffOn_signIn x₀).comp contDiff_fst.contDiffOn fun q hq => hq.1.1).smul
    (contDiffOn_angularLocal D.contDiff_g D.support_g (uniqueDiffOn_target x₀)
      (D.contDiffOn_derivIn x₀) (fun z hz => D.derivIn_mem_immersive hz) (D.contDiffOn_transIn x₀))

/-- The domain is a neighbourhood within the range of the model of the coordinates of its
points. -/
theorem localDomain_eventuallyEq {y : M} {u : EuclideanSpace ℝ (Fin N)} (h : D.proj y u ≠ 0) :
    range (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) =ᶠ[𝓝
        ((extChartAt I y y, u) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))]
      localDomain (extChartAt I y).target (D.derivIn y) := by
  obtain ⟨V, hV, hK⟩ := exists_isOpen_localDomain (D.contDiffOn_derivIn y).continuousOn
    (fun _ hz => D.derivIn_mem_immersive hz) (S := (extChartAt I y).target)
  have hmem : ((extChartAt I y y, u) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) ∈
      V := by
    have : ((extChartAt I y y, u) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) ∈
        localDomain (extChartAt I y).target (D.derivIn y) := by
      rw [D.localDomain_eq]
      exact ⟨mem_extChartAt_target y, by rwa [(extChartAt I y).left_inv (mem_extChartAt_source y)]⟩
    exact (hK ▸ this).2
  refine (range_eventuallyEq y u).trans ?_
  filter_upwards [hV.mem_nhds hmem] with p hp
  rw [hK]
  exact propext ⟨fun h => ⟨h, hp⟩, fun h => h.1⟩

/-- **The angular form is smooth near the points off the normal spaces.** -/
theorem contDiffWithinAt_angular {q : M × EuclideanSpace ℝ (Fin N)} (hq : q ∈ D.domain) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) q
        D.angular)
      (range (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))))
          (extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) q q) := by
  obtain ⟨y, u⟩ := q
  rw [show extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (y, u) (y, u) =
      (extChartAt I y y, u) by
    rw [extChartAt_prod]; simp [chartAt_self_eq]]
  have hmem : ((extChartAt I y y, u) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) ∈
      localDomain (extChartAt I y).target (D.derivIn y) := by
    rw [D.localDomain_eq]
    exact ⟨mem_extChartAt_target y, by rwa [(extChartAt I y).left_inv (mem_extChartAt_source y)]⟩
  exact (contDiffWithinAt_congr_set (D.localDomain_eventuallyEq hq)).2
    (D.contDiffOn_angular y u _ hmem)

/-- **The differential of the angular form.** -/
theorem extDeriv_angular {q : M × EuclideanSpace ℝ (Fin N)} (hq : q ∈ D.domain) :
    Manifold.extDeriv (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) D.angular q = -D.thom q := by
  obtain ⟨y, u⟩ := q
  show extDerivWithin (Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (y, u)
      D.angular) _ _ = _
  rw [show extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (y, u) (y, u) =
      (extChartAt I y y, u) by
    rw [extChartAt_prod]; simp [chartAt_self_eq]]
  set z := extChartAt I y y
  have hz : z ∈ (extChartAt I y).target := mem_extChartAt_target y
  set K := localDomain (extChartAt I y).target (D.derivIn y)
  have hmem : (z, u) ∈ K := by
    simp only [K]
    rw [D.localDomain_eq]
    exact ⟨hz, by rwa [(extChartAt I y).left_inv (mem_extChartAt_source y)]⟩
  rw [extDerivWithin_congr_nhds _ (D.localDomain_eventuallyEq hq)]
  have heq : Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (y, u) D.angular
      =ᶠ[𝓝[K] (z, u)]
      D.signIn y z • angularLocal D.g (extChartAt I y).target (D.derivIn y) (D.transIn y) := by
    have h1 : ∀ᶠ p in 𝓝[K] (z, u), D.signIn y p.1 = D.signIn y z :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun p hp => hp.1.1)).eventually (D.signIn_eventuallyEq hz)
    filter_upwards [h1, self_mem_nhdsWithin] with p hp hp'
    rw [D.formInChart_angular y u hp'.1.1 ((D.localDomain_eq y).subset hp').2, hp]
    rfl
  obtain ⟨V, hV, hK⟩ := exists_isOpen_localDomain (D.contDiffOn_derivIn y).continuousOn
    (fun _ h => D.derivIn_mem_immersive h) (S := (extChartAt I y).target)
  have hu : UniqueDiffOn ℝ K := by
    rw [show K = _ from hK]
    exact ((uniqueDiffOn_target y).prod uniqueDiffOn_univ).inter hV
  rw [heq.extDerivWithin_eq_of_mem hmem, extDerivWithin_smul _ _ (hu _ hmem),
    extDerivWithin_angularLocal D.contDiff_g D.support_g (uniqueDiffOn_target y)
      (target_subset_closure_interior y) (D.contDiffOn_derivIn y)
      (fun _ h => D.derivIn_mem_immersive h) (D.contDiffOn_transIn y) hmem, smul_neg]
  refine congrArg Neg.neg ((D.formInChart_thom y u (q := (z, u)) hz).symm.trans ?_)
  ext v
  refine (Manifold.formInChart_apply (y, u) D.thom (z, u) v).trans ?_
  rw [show (extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (y, u)).symm (z, u) = (y, u) by
    rw [extChartAt_prod]; simp [z, chartAt_self_eq]]
  refine congrArg (D.thom (y, u)) (funext fun i => ?_)
  exact tangentCoordChange_self (I := I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      (mem_extChartAt_source (y, u))

/-- **The polar extension is smooth for every radius.** -/
theorem contDiffOn_polar (x₀ : M) : ContDiffOn ℝ ∞ (D.polar x₀) (D.polarDomain x₀) := by
  have hsub : D.polarDomain x₀ ⊆
      (univ : Set ℝ) ×ˢ localDomain (extChartAt I x₀).target (D.derivIn x₀) := fun p hp =>
    ⟨mem_univ _, (D.localDomain_eq x₀).symm.subset hp⟩
  exact ((D.contDiffOn_signIn x₀).comp (contDiff_fst.comp contDiff_snd).contDiffOn
    fun p hp => hp.1).smul
      ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin n)
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)) ×
            EuclideanSpace ℝ (Fin N)))).contDiff.comp_contDiffOn
        ((contDiffOn_polarLocal D.contDiff_g D.support_g (uniqueDiffOn_target x₀)
          (D.contDiffOn_derivIn x₀) (fun z hz => D.derivIn_mem_immersive hz)
          (D.contDiffOn_transIn x₀)).mono hsub))

/-- **The polar law.** -/
theorem polar_eq (x₀ : M) {p : ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))}
    (hp : p ∈ D.polarDomain x₀) (hr : 0 < p.1)
    (u₀ : EuclideanSpace ℝ (Fin N)) :
    D.polar x₀ p = (Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (x₀, u₀)
        D.angular
      (p.2.1, p.1 • p.2.2)).compContinuousLinearMap
        (fderiv ℝ (fun p : ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) =>
            (p.2.1, p.1 • p.2.2)) p) := by
  obtain ⟨r, z, w⟩ := p
  have hne : D.proj ((extChartAt I x₀).symm z) (r • w) ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero hr.ne' hp.2
  rw [D.formInChart_angular x₀ u₀ (q := (z, r • w)) hp.1 hne]
  have hdom : (D.jetIn x₀ z, w) ∈ angularDomain (n + 1) N :=
    ⟨D.derivIn_mem_immersive hp.1, (DFunLike.congr_fun (D.rangeProj_derivIn hp.1) w).trans_ne hp.2⟩
  have h := radialValue_smul (a := thomValue D.g (D.jetIn x₀ z)) (z := z) (w := w) hr
    (D.continuous_thomValue_line (δ := D.jetIn x₀ z) (D.derivIn_mem_immersive hp.1) w)
    (fun ρ hρ => thomValue_smul_eq_zero D.support_g hdom hρ)
  refine (congrArg (D.signIn x₀ z • ·) h.symm).trans ?_
  ext v
  rfl

/-- The support of the Thom form. -/
theorem thom_ne_zero {y : M} {u : EuclideanSpace ℝ (Fin N)} (h : D.thom (y, u) ≠ 0) :
    ‖D.proj y u - D.proj y (D.s y)‖ ≤ D.ε :=
  thomValue_ne_zero D.support_g (δ := D.jet y) (D.derivAt_mem_immersive y)
    fun h0 => h (by
      show D.chartSign y • thomValue D.g (D.jet y) u = 0
      rw [h0, smul_zero])

/-- The support of the angular form. -/
theorem angular_ne_zero {y : M} {u : EuclideanSpace ℝ (Fin N)} (h : D.angular (y, u) ≠ 0) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ‖ρ • D.proj y u - D.proj y (D.s y)‖ ≤ D.ε := by
  obtain ⟨ρ, hρ, h'⟩ := exists_of_radialValue_ne_zero (a := thomValue D.g (D.jet y)) (r := 1)
    (u := u) fun h0 => h (by
      show D.chartSign y • radialValue (thomValue D.g (D.jet y)) 1 u = 0
      rw [h0, smul_zero])
  refine ⟨ρ, hρ.le, ?_⟩
  rw [← map_smul]
  exact thomValue_ne_zero D.support_g (δ := D.jet y) (D.derivAt_mem_immersive y) h'

/-- The support of the polar extension. -/
theorem polar_ne_zero {x₀ : M} {p : ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))}
    (hp : p.2.1 ∈ (extChartAt I x₀).target) (h : D.polar x₀ p ≠ 0) :
    ∃ ρ : ℝ, p.1 ≤ ρ ∧ ‖ρ • D.proj ((extChartAt I x₀).symm p.2.1) p.2.2 -
      D.proj ((extChartAt I x₀).symm p.2.1) (D.s ((extChartAt I x₀).symm p.2.1))‖ ≤ D.ε := by
  obtain ⟨ρ, hρ, h'⟩ := exists_of_radialValue_ne_zero (a := thomValue D.g (D.jetIn x₀ p.2.1))
    (r := p.1) (u := p.2.2) fun h0 => h (by
      rw [polar, polarLocal]
      rw [show jetField (extChartAt I x₀).target (D.derivIn x₀) (D.transIn x₀) p.2.1 =
        D.jetIn x₀ p.2.1 from rfl, h0]
      ext v
      simp)
  refine ⟨ρ, hρ.le, ?_⟩
  have h2 := thomValue_ne_zero D.support_g (δ := D.jetIn x₀ p.2.1)
    (D.derivIn_mem_immersive hp) h'
  rw [← map_smul, ← DFunLike.congr_fun (D.rangeProj_derivIn hp),
    ← DFunLike.congr_fun (D.rangeProj_derivIn hp)]
  exact h2

end Data

end AngularForm
