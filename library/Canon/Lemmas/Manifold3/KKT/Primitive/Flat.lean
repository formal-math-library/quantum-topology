/-
Forms that extend to the faces of a polar map and vanish on them.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold3.KKT.Families.Primitive
import Canon.Lemmas.Manifold3.KKT.Transport.Extension
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus

/-!
# Flat forms along a polar map

A form on a manifold is flat at a point of the domain of a polar map when near that point its
pull-back, given at the points with positive depths, extends smoothly and is zero on the tangent
vectors of the faces.

## Main definitions and results

* `Manifold3.KKT.IsFlatAt`, `Manifold3.KKT.IsFlatAlong`: the notion at a point and on the domain.
* `Manifold3.KKT.IsFlatAlong.of_isFlatAt`: it is local.
* `Manifold3.KKT.IsFlatAt.reparametrise`: change of the polar map.
* `Manifold3.KKT.IsFlatAt.fun_smul`, `Manifold3.KKT.IsFlatAt.extDeriv_fun_smul`: multiples by
  functions and their derivatives.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {m m' n : ℕ}

variable (I) in
/-- The form `α` is flat along `Q` at `q`: on the points of `dom` near `q` its pull-back at
positive depths extends smoothly and vanishes on the kernel of a vanishing depth. -/
def IsFlatAt (α : (x : X) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ) (Q : P → X) (dom : Set P)
    (depth : Fin m → P →L[ℝ] ℝ) (q : P) : Prop :=
  ∃ U, IsOpen U ∧ q ∈ U ∧ ∃ F : P → P [⋀^Fin n]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F (dom ∩ U) ∧
    (∀ x ∈ dom ∩ U, (∀ i, 0 < depth i x) → F x = pullback 𝓘(ℝ, P) I Q α x) ∧
    ∀ i, ∀ x ∈ dom ∩ U, depth i x = 0 → ∀ v : Fin n → P, (∀ j, depth i (v j) = 0) → F x v = 0

variable (I) in
/-- The form `α` is flat along `Q`: its pull-back at positive depths extends smoothly to the
domain and vanishes on the kernel of a vanishing depth. -/
def IsFlatAlong (α : (x : X) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ) (Q : P → X) (dom : Set P)
    (depth : Fin m → P →L[ℝ] ℝ) : Prop :=
  ∃ F : P → P [⋀^Fin n]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F dom ∧
    (∀ x ∈ dom, (∀ i, 0 < depth i x) → F x = pullback 𝓘(ℝ, P) I Q α x) ∧
    ∀ i, ∀ x ∈ dom, depth i x = 0 → ∀ v : Fin n → P, (∀ j, depth i (v j) = 0) → F x v = 0

variable {α α' : (x : X) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ} {Q : P → X} {dom : Set P}
  {depth : Fin m → P →L[ℝ] ℝ} {q : P}

omit [IsManifold I ∞ X] in
/-- Flatness along the domain is flatness at each point. -/
theorem IsFlatAlong.isFlatAt (h : IsFlatAlong I α Q dom depth) (q : P) :
    IsFlatAt I α Q dom depth q := by
  obtain ⟨F, hF, hFi, hFf⟩ := h
  exact ⟨univ, isOpen_univ, mem_univ q, F, hF.mono inter_subset_left,
    fun x hx => hFi x hx.1, fun i x hx => hFf i x hx.1⟩

omit [IsManifold I ∞ X] in
/-- **Flatness is local** when the points of positive depths are dense in the domain. -/
theorem IsFlatAlong.of_isFlatAt (hdense : dom ⊆ closure {q | q ∈ dom ∧ ∀ i, 0 < depth i q})
    (h : ∀ q ∈ dom, IsFlatAt I α Q dom depth q) : IsFlatAlong I α Q dom depth := by
  choose! U hUo hqU F hF hFi hFf using h
  obtain ⟨G, hG, hGi, hGF⟩ := exists_extension_of_local
    (T := {q | q ∈ dom ∧ ∀ i, 0 < depth i q}) hdense (fun q hq => hq.1)
    (fun x => (show P [⋀^Fin n]→L[ℝ] ℝ from pullback 𝓘(ℝ, P) I Q α x)) (G := F)
    (fun q hq => by
      filter_upwards [inter_mem_nhdsWithin dom ((hUo q hq).mem_nhds (hqU q hq))] with x hx hxT
        using hFi q hq x ⟨hx.1, hx.2⟩ hxT.2)
    (fun q hq => ⟨U q, hUo q hq, hqU q hq, hF q hq⟩)
  refine ⟨G, hG, fun x hx hpos => hGi x ⟨hx, hpos⟩, fun i x hx h0 v hv => ?_⟩
  rw [hGF x hx]
  exact hFf x hx i x ⟨hx, hqU x hx⟩ h0 v hv

omit [IsManifold I ∞ X] in
/-- A form that vanishes near the point at positive depths is flat there. -/
theorem IsFlatAt.of_eventually_eq_zero
    (h : ∀ᶠ x in 𝓝 q, x ∈ dom → (∀ i, 0 < depth i x) → α (Q x) = 0) :
    IsFlatAt I α Q dom depth q := by
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 h
  refine ⟨U, hUo, hqU, 0, contDiffOn_const, fun x hx hpos => ?_, fun _ _ _ _ _ _ => rfl⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (0 : ℝ) = α (Q x) _
  rw [hU x hx.2 hx.1 hpos]
  rfl

omit [IsManifold I ∞ X] in
/-- Forms that agree near the point at positive depths are flat there together. -/
theorem IsFlatAt.congr (h : IsFlatAt I α Q dom depth q)
    (he : ∀ᶠ x in 𝓝 q, x ∈ dom → (∀ i, 0 < depth i x) → α' (Q x) = α (Q x)) :
    IsFlatAt I α' Q dom depth q := by
  obtain ⟨U, hUo, hqU, F, hF, hFi, hFf⟩ := h
  obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 he
  refine ⟨U ∩ V, hUo.inter hVo, ⟨hqU, hqV⟩, F, hF.mono fun x hx => ⟨hx.1, hx.2.1⟩,
    fun x hx hpos => ?_, fun i x hx => hFf i x ⟨hx.1, hx.2.1⟩⟩
  rw [hFi x ⟨hx.1, hx.2.1⟩ hpos]
  ext v
  rw [pullback_apply, pullback_apply, hV x hx.2.2 hx.1 hpos]

omit [IsManifold I ∞ X] in
/-- Sums. -/
theorem IsFlatAt.add (h : IsFlatAt I α Q dom depth q) (h' : IsFlatAt I α' Q dom depth q) :
    IsFlatAt I (α + α') Q dom depth q := by
  obtain ⟨U, hUo, hqU, F, hF, hFi, hFf⟩ := h
  obtain ⟨V, hVo, hqV, F', hF', hFi', hFf'⟩ := h'
  refine ⟨U ∩ V, hUo.inter hVo, ⟨hqU, hqV⟩, F + F',
    (hF.mono fun x hx => ⟨hx.1, hx.2.1⟩).add (hF'.mono fun x hx => ⟨hx.1, hx.2.2⟩),
    fun x hx hpos => ?_, fun i x hx h0 v hv => ?_⟩
  · rw [Pi.add_apply, hFi x ⟨hx.1, hx.2.1⟩ hpos, hFi' x ⟨hx.1, hx.2.2⟩ hpos]
    ext v
    rfl
  · rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, hFf i x ⟨hx.1, hx.2.1⟩ h0 v hv,
      hFf' i x ⟨hx.1, hx.2.2⟩ h0 v hv, add_zero]

omit [IsManifold I ∞ X] in
/-- Multiples by numbers. -/
theorem IsFlatAt.smul (c : ℝ) (h : IsFlatAt I α Q dom depth q) :
    IsFlatAt I (c • α) Q dom depth q := by
  obtain ⟨U, hUo, hqU, F, hF, hFi, hFf⟩ := h
  refine ⟨U, hUo, hqU, c • F, hF.const_smul c, fun x hx hpos => ?_, fun i x hx h0 v hv => ?_⟩
  · rw [Pi.smul_apply, hFi x hx hpos]
    ext v
    rfl
  · rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, hFf i x hx h0 v hv, smul_zero]

omit [IsManifold I ∞ X] in
/-- Differences. -/
theorem IsFlatAt.sub (h : IsFlatAt I α Q dom depth q) (h' : IsFlatAt I α' Q dom depth q) :
    IsFlatAt I (α - α') Q dom depth q := by
  have := h.add (h'.smul (-1))
  rwa [show α + (-1 : ℝ) • α' = α - α' by rw [neg_one_smul, sub_eq_add_neg]] at this

omit [IsManifold I ∞ X] in
/-- **Change of the polar map.** A map `R` of parameters carrying domain, positive points and
faces to the domain, positive points and faces transports flatness. -/
theorem IsFlatAt.reparametrise {Q' : P' → X} {dom' : Set P'} {depth' : Fin m' → P' →L[ℝ] ℝ}
    {q' : P'} {R : P' → P} (h : IsFlatAt I α Q dom depth (R q')) {O : Set P'} (hO : IsOpen O)
    (hqO : q' ∈ O) (hR : ContDiffOn ℝ ∞ R O)
    (hQ : ∀ x ∈ dom' ∩ O, (∀ i, 0 < depth' i x) →
      (∀ j, 0 < depth j (R x)) ∧ MDifferentiableAt 𝓘(ℝ, P) I Q (R x) ∧ Q ∘ R =ᶠ[𝓝 x] Q')
    (hdom : ∀ x ∈ dom' ∩ O, R x ∈ dom)
    (hface : ∀ x ∈ dom' ∩ O, ∀ i, depth' i x = 0 → ∃ j, depth j (R x) = 0 ∧
      ∀ v, depth' i v = 0 → depth j (fderiv ℝ R x v) = 0) :
    IsFlatAt I α Q' dom' depth' q' := by
  obtain ⟨U, hUo, hqU, F, hF, hFi, hFf⟩ := h
  obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.1
    (inter_mem (hO.mem_nhds hqO) ((hR.continuousOn.continuousAt (hO.mem_nhds hqO)).preimage_mem_nhds
      (hUo.mem_nhds hqU)))
  have hRd : ContDiffOn ℝ ∞ (fderiv ℝ R) O := hR.fderiv_of_isOpen hO (by simp)
  have hmaps : MapsTo R (dom' ∩ V) (dom ∩ U) := fun x hx =>
    ⟨hdom x ⟨hx.1, (hV hx.2).1⟩, (hV hx.2).2⟩
  refine ⟨V, hVo, hqV, fun x => (F (R x)).compContinuousLinearMap (fderiv ℝ R x), ?_, ?_, ?_⟩
  · exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (f := fun x => (F (R x), fderiv ℝ R x))
      ((hF.comp (hR.mono fun x hx => (hV hx.2).1) hmaps).prodMk
        (hRd.mono fun x hx => (hV hx.2).1))
  · intro x hx hpos
    obtain ⟨hpos', hQd, hev⟩ := hQ x ⟨hx.1, (hV hx.2).1⟩ hpos
    show (F (R x)).compContinuousLinearMap (fderiv ℝ R x) = _
    rw [hFi (R x) (hmaps hx) hpos']
    have hd : DifferentiableAt ℝ R x :=
      (hR.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hV hx.2).1)
    refine ContinuousAlternatingMap.ext fun (v : Fin n → P') => ?_
    show α (Q (R x)) (fun i => mfderiv 𝓘(ℝ, P) I Q (R x) (fderiv ℝ R x (v i))) =
      α (Q' x) fun i => mfderiv 𝓘(ℝ, P') I Q' x (v i)
    rw [← hev.mfderiv_eq, mfderiv_comp x hQd hd.mdifferentiableAt,
      mfderiv_eq_fderiv]
    show _ = α (Q' x) _
    rw [← hev.self_of_nhds]
    rfl
  · intro i x hx h0 v hv
    obtain ⟨j, hj0, hjv⟩ := hface x ⟨hx.1, (hV hx.2).1⟩ i h0
    exact hFf j (R x) (hmaps hx) hj0 _ fun l => hjv _ (hv l)

omit [IsManifold I ∞ X] in
/-- The kernels correspond when a depth is a multiple of a depth. -/
theorem depth_fderiv_eq_zero {R : P' → P} {x : P'} {l : P →L[ℝ] ℝ} {l' : P' →L[ℝ] ℝ}
    (hR : DifferentiableAt ℝ R x) (hx : l' x = 0)
    (h : ∀ᶠ y in 𝓝 x, l' y = 0 → l (R y) = 0) {v : P'} (hv : l' v = 0) :
    l (fderiv ℝ R x v) = 0 := by
  have hc : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun s : ℝ => l (R (x + s • v))) (l (fderiv ℝ R x v)) 0 :=
    l.hasFDerivAt.comp_hasDerivAt 0
      ((hR.hasFDerivAt).comp_hasDerivAt_of_eq 0 hc (by simp))
  have hlim : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.continuousAt.tendsto
  have hz : (fun s : ℝ => l (R (x + s • v))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
    (hlim.eventually h).mono fun s hs => hs (by simp [hx, hv])
  exact (hd.congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const 0 0)

/-- A form smooth at a point of positive depths is flat there. -/
theorem IsFlatAt.of_isSmoothFormOn {W : Set X} (hW : IsOpen W) (hα : IsSmoothFormOn I W α)
    (hq : ∀ i, 0 < depth i q) (hQ : ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, P) I ∞ Q x)
    (hqW : Q q ∈ W) : IsFlatAt I α Q dom depth q := by
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1
    ((hQ.and (hQ.self_of_nhds.continuousAt.eventually (hW.eventually_mem hqW))).and
      (eventually_all.2 fun i => (depth i).continuous.continuousAt.eventually (lt_mem_nhds (hq i))))
  refine ⟨U, hUo, hqU, fun x => (show P [⋀^Fin n]→L[ℝ] ℝ from pullback 𝓘(ℝ, P) I Q α x),
    fun x hx => ?_, fun _ _ _ => rfl, fun i x hx h0 => absurd h0 ((hU x hx.2).2 i).ne'⟩
  have h1 := (hα.pullback hUo (fun y hy => (hU y hy).1.1) (fun y hy => (hU y hy).1.2)) x hx.2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h1
  set G : P → P [⋀^Fin n]→L[ℝ] ℝ := fun y => pullback 𝓘(ℝ, P) I Q α y
  rw [show formInChartB 𝓘(ℝ, P) x G = G from formInChart_modelSpace 𝓘(ℝ, P) (V := ℝ) (k := n) x G,
    show extChartAt 𝓘(ℝ, P) x x = x by simp [chartAt_self_eq]] at h1
  exact h1.contDiffWithinAt

omit [IsManifold I ∞ X] in
/-- Multiples by a function smooth near the image of the point. -/
theorem IsFlatAt.fun_smul {χ : X → ℝ} (h : IsFlatAt I α Q dom depth q)
    (hQ : ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, P) I ∞ Q x) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) :
    IsFlatAt I (fun x => χ x • α x) Q dom depth q := by
  obtain ⟨U, hUo, hqU, F, hF, hFi, hFf⟩ := h
  obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 hQ
  refine ⟨U ∩ V, hUo.inter hVo, ⟨hqU, hqV⟩, fun x => χ (Q x) • F x, fun x hx => ?_,
    fun x hx hpos => ?_, fun i x hx h0 v hv => ?_⟩
  · exact ((contMDiffAt_iff_contDiffAt.1 ((hχ _).comp x (hV x hx.2.2))).contDiffWithinAt).smul
      ((hF.mono fun y hy => ⟨hy.1, hy.2.1⟩) x hx)
  · show χ (Q x) • F x = _
    rw [hFi x ⟨hx.1, hx.2.1⟩ hpos]
    ext v
    rfl
  · rw [ContinuousAlternatingMap.smul_apply, hFf i x ⟨hx.1, hx.2.1⟩ h0 v hv, smul_zero]

/-- **The derivative of a multiple.** For a flat one-form whose derivative is flat the derivative
of its product with a smooth function is flat. -/
theorem IsFlatAt.extDeriv_fun_smul {μ : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    {γ : (x : X) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {χ : X → ℝ}
    (h : IsFlatAt I μ Q dom depth q) (h' : IsFlatAt I γ Q dom depth q)
    (hQ : ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, P) I ∞ Q x) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {W : Set X} (hμ : IsSmoothFormOn I W μ) (hd : ∀ p ∈ W, Manifold.extDeriv I μ p = γ p)
    (hW : ∀ᶠ x in 𝓝 q, x ∈ dom → (∀ i, 0 < depth i x) → Q x ∈ W) :
    IsFlatAt I (Manifold.extDeriv I fun x => χ x • μ x) Q dom depth q := by
  obtain ⟨U, hUo, hqU, F, hF, hFi, hFf⟩ := h
  obtain ⟨U', hUo', hqU', F', hF', hFi', hFf'⟩ := h'
  obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 (hQ.and hW)
  set φ : P → ℝ := fun x => χ (Q x)
  have hφ : ∀ x ∈ V, ContDiffAt ℝ ∞ φ x := fun x hx =>
    contMDiffAt_iff_contDiffAt.1 ((hχ _).comp x (hV x hx).1)
  let π : (P [⋀^Fin 1]→L[ℝ] ℝ) → (P →L[ℝ] ℝ) → P [⋀^Fin 2]→L[ℝ] ℝ := fun A l =>
    ContinuousAlternatingMap.alternatizeUncurryFin (l.smulRight A)
  have hπ : ∀ A l (v : Fin 2 → P), π A l v =
      ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (l (v i) * A (Fin.removeNth i v)) := fun A l v => by
    show ContinuousAlternatingMap.alternatizeUncurryFin (l.smulRight A) v = _
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rfl
  set O := U ∩ U' ∩ V
  refine ⟨O, (hUo.inter hUo').inter hVo, ⟨⟨hqU, hqU'⟩, hqV⟩,
    fun x => π (F x) (fderiv ℝ φ x) + φ x • F' x, fun x hx => ?_, fun x hx hpos => ?_,
    fun i x hx h0 v hv => ?_⟩
  · have hFx := (hF.mono fun y (hy : y ∈ dom ∩ O) => ⟨hy.1, hy.2.1.1⟩) x hx
    have hF'x := (hF'.mono fun y (hy : y ∈ dom ∩ O) => ⟨hy.1, hy.2.1.2⟩) x hx
    refine ContDiffWithinAt.add ?_ ((hφ x hx.2.2).contDiffWithinAt.smul hF'x)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ).contDiff.comp_contDiffWithinAt
      (((ContinuousLinearMap.smulRightL ℝ P (P [⋀^Fin 1]→L[ℝ] ℝ)).contDiff.comp_contDiffWithinAt
        ((hφ x hx.2.2).fderiv_right
          (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffWithinAt).clm_apply hFx)
  · have hQx := (hV x hx.2.2).1
    have hQW := (hV x hx.2.2).2 hx.1 hpos
    refine ContinuousAlternatingMap.ext fun (v : Fin 2 → P) => ?_
    show (π (F x) (fderiv ℝ φ x) + φ x • F' x) v =
      Manifold.extDeriv I (fun x => χ x • μ x) (Q x) fun i => mfderiv 𝓘(ℝ, P) I Q x (v i)
    rw [ContinuousAlternatingMap.add_apply, hπ,
      ContinuousAlternatingMap.smul_apply, hFi x ⟨hx.1, hx.2.1.1⟩ hpos,
      hFi' x ⟨hx.1, hx.2.1.2⟩ hpos]
    refine Eq.trans ?_ (extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ ℝ)
      ((hχ (Q x)).mdifferentiableAt (by simp)) ((hμ _ hQW).differentiableWithinAt (by simp))
      (fun i => mfderiv 𝓘(ℝ, P) I Q x (v i))).symm
    rw [hd _ hQW]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
    refine congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) ?_
    show fderiv ℝ φ x (v i) * _ = (show ℝ from mfderiv I 𝓘(ℝ, ℝ) χ (Q x)
      (mfderiv 𝓘(ℝ, P) I Q x (v i))) * _
    rw [show φ = χ ∘ Q from rfl, ← mfderiv_eq_fderiv,
      mfderiv_comp x ((hχ (Q x)).mdifferentiableAt (by simp)) (hQx.mdifferentiableAt (by simp))]
    rfl
  · rw [ContinuousAlternatingMap.add_apply, hπ, ContinuousAlternatingMap.smul_apply,
      hFf' i x ⟨hx.1, hx.2.1.2⟩ h0 v hv, smul_zero, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : F x (Fin.removeNth j v) = 0 := hFf i x ⟨hx.1, hx.2.1.1⟩ h0 _ fun l => hv _
    rw [h1, mul_zero, smul_zero]

end Manifold3.KKT

end
