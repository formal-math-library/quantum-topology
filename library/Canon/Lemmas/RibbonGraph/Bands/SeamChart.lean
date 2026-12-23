/-
Charts of space along surfaces that are joined along a seam.
-/
import Canon.Lemmas.RibbonGraph.Tail.Cont
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Charts along surfaces with a seam

Two surfaces of space that have a curve in common, with the same tangent planes along it, form a
surface of class `C¹`.  With a normal field it is part of a chart of space, in which it is a plane.

## Main definitions

* `RibbonGraphB.thicken σ n`: the surface `σ` thickened along the field `n`.

## Main results

* `HasStrictFDerivAt.ite_fst_lt`: maps joined along a hyperplane.
* `exists_openPartialHomeomorph_of_injOn`: partial homeomorphisms around a compact set.
* `RibbonGraphB.exists_contDiff_jets`: a map of the strip with given values and derivatives at its
  two ends.
* `RibbonGraphB.exists_chart_thicken`: a thickened surface is a chart of space.
* `RibbonGraphB.exists_chart_seam`: so are two surfaces with a seam.
-/

open Set Filter Topology
open scoped ContDiff

section

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Two maps that agree on a hyperplane and are strictly differentiable at a point of it, with the
same derivative, can be joined along the hyperplane: the map which is one of them on either side has
this derivative too. -/
theorem HasStrictFDerivAt.ite_fst_lt {f g : ℝ × G → F} {L : ℝ × G →L[ℝ] F} {a : ℝ} {y : G}
    (hf : HasStrictFDerivAt f L (a, y)) (hg : HasStrictFDerivAt g L (a, y))
    (h : ∀ z, f (a, z) = g (a, z)) :
    HasStrictFDerivAt (fun q => if q.1 < a then f q else g q) L (a, y) := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  have hf' := Asymptotics.isLittleO_iff.1 hf.isLittleO (half_pos hc)
  have hg' := Asymptotics.isLittleO_iff.1 hg.isLittleO (half_pos hc)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf'.and hg')
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, ?_⟩
  -- the case of points on different sides
  have key (p q : ℝ × G) (hp : p ∈ Metric.ball (a, y) ε) (hq : q ∈ Metric.ball (a, y) ε)
      (hpa : p.1 < a) (hqa : a ≤ q.1) :
      ‖f p - g q - L (p - q)‖ ≤ c * ‖p - q‖ := by
    obtain ⟨t, ht, hta⟩ : ∃ t ∈ Icc (0 : ℝ) 1, (p + t • (q - p)).1 = a := by
      refine ⟨(a - p.1) / (q.1 - p.1), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      have : q.1 - p.1 ≠ 0 := by linarith
      show p.1 + _ * (q.1 - p.1) = a
      rw [div_mul_cancel₀ _ this]
      ring
    set z := p + t • (q - p)
    have hz : z ∈ Metric.ball (a, y) ε :=
      (convex_ball _ _).segment_subset hp hq (segment_eq_image' ℝ p q ▸ ⟨t, ht, rfl⟩)
    have e1 : p - z = t • (p - q) := by
      simp only [z]
      rw [sub_add_cancel_left, ← smul_neg, neg_sub]
    have e2 : z - q = (1 - t) • (p - q) := by
      simp only [z, sub_smul, one_smul, smul_sub]
      abel
    have h1 := (hball (p, z) (by rw [← ball_prod_same]; exact ⟨hp, hz⟩)).1
    have h2 := (hball (z, q) (by rw [← ball_prod_same]; exact ⟨hz, hq⟩)).2
    have hfg : f z = g z := by
      have : z = (a, z.2) := Prod.ext hta rfl
      rw [this, h]
    simp only [e1, e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
      abs_of_nonneg (sub_nonneg.2 ht.2)] at h1 h2
    have e3 : f p - g q - L (p - q) = (f p - f z - L (t • (p - q))) +
        (g z - g q - L ((1 - t) • (p - q))) := by
      rw [hfg, map_smul, map_smul, sub_smul, one_smul]
      abel
    rw [e3]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have := norm_nonneg (p - q)
    have h3 : c / 2 * (t * ‖p - q‖) + c / 2 * ((1 - t) * ‖p - q‖) = c / 2 * ‖p - q‖ := by ring
    rw [h3]
    nlinarith
  rintro ⟨p, q⟩ hpq
  have hb := hball _ hpq
  rw [← ball_prod_same] at hpq
  have h0 := norm_nonneg (p - q)
  have hle : c / 2 * ‖p - q‖ ≤ c * ‖p - q‖ := by nlinarith
  dsimp only at hb ⊢
  split_ifs with h1 h2 h2
  · exact hb.1.trans hle
  · exact key p q hpq.1 hpq.2 h1 (not_lt.1 h2)
  · have := key q p hpq.2 hpq.1 h2 (not_lt.1 h1)
    have e4 : g p - f q - L (p - q) = -(f q - g p - L (q - p)) := by
      rw [map_sub, map_sub]
      abel
    rwa [e4, norm_neg, norm_sub_rev p q]
  · exact hb.2.trans hle

end

/-- A map that is injective on a compact set and a partial homeomorphism near each of its points is
a partial homeomorphism around the whole set. -/
theorem exists_openPartialHomeomorph_of_injOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty X] {f : X → Y} {K : Set X} (hK : IsCompact K)
    (hi : InjOn f K)
    (hl : ∀ x ∈ K, ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ EqOn f e e.source) :
    ∃ e : OpenPartialHomeomorph X Y, K ⊆ e.source ∧ ⇑e = f := by
  have hcont (x) (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source) (he : EqOn f e e.source) :
      ContinuousAt f x :=
    (e.continuousAt hx).congr (he.symm.eventuallyEq_of_mem (e.open_source.mem_nhds hx))
  obtain ⟨t, ht, hinj⟩ := hi.exists_mem_nhdsSet hK
    (fun x hx => let ⟨e, h1, h2⟩ := hl x hx; hcont x e h1 h2)
    fun x hx => let ⟨e, h1, h2⟩ := hl x hx
      ⟨e.source, e.open_source.mem_nhds h1, h2.injOn_iff.2 e.injOn⟩
  obtain ⟨U, hU, hKU, hUt⟩ := mem_nhdsSet_iff_exists.1 ht
  let V : Set X := {x | ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ EqOn f e e.source}
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun x ⟨e, h1, h2⟩ =>
    mem_of_superset (e.open_source.mem_nhds h1) fun y hy => ⟨e, hy, h2⟩
  have hW := hU.inter hV
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hinj.mono fun y (hy : y ∈ U ∩ V) => hUt hy.1).toPartialEquiv f (U ∩ V))
    (fun y ⟨_, e, h1, h2⟩ => (hcont y e h1 h2).continuousWithinAt) ?_ hW,
    fun x hx => ⟨hKU hx, hl x hx⟩, rfl⟩
  refine IsOpenMap.of_nhds_le fun x => ?_
  obtain ⟨e, h1, h2⟩ := x.2.2
  intro s hs
  rw [Filter.mem_map] at hs
  obtain ⟨v, hv, hvs⟩ := mem_nhds_subtype _ _ _ |>.1 hs
  have himg : e '' (v ∩ (U ∩ V ∩ e.source)) ∈ 𝓝 (e x.1) :=
    e.image_mem_nhds h1 (inter_mem hv ((hW.inter e.open_source).mem_nhds ⟨x.2, h1⟩))
  refine mem_of_superset (h2 h1 ▸ himg : _ ∈ 𝓝 (f x.1)) ?_
  rintro _ ⟨y, ⟨hyv, hyW, hye⟩, rfl⟩
  have := hvs (show (⟨y, hyW⟩ : ↥(U ∩ V)) ∈ Subtype.val ⁻¹' v from hyv)
  rw [← h2 hye]
  exact this

namespace RibbonGraphB

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first partial derivative of a map of the plane. -/
theorem hasDerivAt_slice_fst {b : ℝ × ℝ → V} (hb : ContDiff ℝ ∞ b) (t s : ℝ) :
    HasDerivAt (fun t => b (t, s)) (fderiv ℝ b (t, s) (1, 0)) t :=
  (hb.differentiable (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))

/-- The second partial derivative of a map of the plane. -/
theorem hasDerivAt_slice_snd {b : ℝ × ℝ → V} (hb : ContDiff ℝ ∞ b) (t s : ℝ) :
    HasDerivAt (fun s => b (t, s)) (fderiv ℝ b (t, s) (0, 1)) s :=
  (hb.differentiable (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

/-- Two maps of the plane that agree on a line and have the same derivative across it at a point
have the same derivative there. -/
theorem fderiv_eq_of_eq_on_line {b A : ℝ × ℝ → V} (hb : ContDiff ℝ ∞ b) (hA : ContDiff ℝ ∞ A)
    {a s : ℝ} (h : ∀ s, b (a, s) = A (a, s))
    (h' : fderiv ℝ b (a, s) (1, 0) = fderiv ℝ A (a, s) (1, 0)) :
    fderiv ℝ b (a, s) = fderiv ℝ A (a, s) := by
  have h2 : fderiv ℝ b (a, s) (0, 1) = fderiv ℝ A (a, s) (0, 1) :=
    (hasDerivAt_slice_snd hb a s).unique (funext h ▸ hasDerivAt_slice_snd hA a s)
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h', h2]

/-- Along a line a map of the plane and its expansion to first order across the line have the same
derivative. -/
theorem hasFDerivAt_lineJet {R : ℝ × ℝ → V} (hR : ContDiff ℝ ∞ R) (a s : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => R (a, q.2) + (q.1 - a) • fderiv ℝ R (a, q.2) (1, 0))
      (fderiv ℝ R (a, s)) (a, s) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => R (a, q.2)) ((fderiv ℝ R (a, s)).comp
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (a, s) :=
    HasFDerivAt.comp (g := R) (a, s) (hR.differentiable (by simp) (a, s)).hasFDerivAt
      ((hasFDerivAt_const a _).prodMk hasFDerivAt_snd)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ R (a, q.2) (1, 0) :=
    ((hR.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_snd)).clm_apply
      contDiff_const
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a, s))).sub_const a |>.smul
    (h2.differentiable (by simp) (a, s)).hasFDerivAt
  refine (h1.add h3).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hv : v = (0, v.2) + v.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul]
  simp

/-- A map of the plane which agrees to first order with given maps at both ends of some lines across
the strip `[0, 1] × ℝ` can be changed off these lines so that it does so at the ends of all. -/
theorem exists_contDiff_jets {β : ℝ × ℝ → V} {A : Bool → ℝ × ℝ → V} (hβ : ContDiff ℝ ∞ β)
    (hA : ∀ e, ContDiff ℝ ∞ (A e)) {S : Set ℝ}
    (h : ∀ e, ∀ s ∈ S, A e (level e, s) = β (level e, s) ∧
      fderiv ℝ (A e) (level e, s) (1, 0) = fderiv ℝ β (level e, s) (1, 0)) :
    ∃ β' : ℝ × ℝ → V, ContDiff ℝ ∞ β' ∧ (∀ t, ∀ s ∈ S, β' (t, s) = β (t, s)) ∧
      ∀ e s, β' (level e, s) = A e (level e, s) ∧
        fderiv ℝ β' (level e, s) = fderiv ℝ (A e) (level e, s) := by
  have hR (e) : ContDiff ℝ ∞ (A e - β) := (hA e).sub hβ
  let T (e : Bool) (q : ℝ × ℝ) : V :=
    (A e - β) (level e, q.2) + (q.1 - level e) • fderiv ℝ (A e - β) (level e, q.2) (1, 0)
  have hT (e) : ContDiff ℝ ∞ (T e) :=
    ((hR e).comp (contDiff_const.prodMk contDiff_snd)).add ((contDiff_fst.sub contDiff_const).smul
      ((((hR e).fderiv_right (m := ∞) (by simp)).comp
        (contDiff_const.prodMk contDiff_snd)).clm_apply contDiff_const))
  have hR' (e q) : fderiv ℝ (A e - β) q = fderiv ℝ (A e) q - fderiv ℝ β q :=
    fderiv_sub ((hA e).differentiable (by simp) q) (hβ.differentiable (by simp) q)
  have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition (3 * q.1 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  refine ⟨fun q => β q + ((1 - Real.smoothTransition (3 * q.1 - 1)) • T false q +
    Real.smoothTransition (3 * q.1 - 1) • T true q), hβ.add (((contDiff_const.sub hχ).smul
      (hT false)).add (hχ.smul (hT true))), fun t s hs => ?_, fun e s => ?_⟩
  · have hT0 (e) : T e (t, s) = 0 := by
      simp only [T, hR', sub_apply, Pi.sub_apply, (h e s hs).1, (h e s hs).2,
        sub_self, smul_zero, add_zero]
    simp only [hT0, smul_zero, add_zero]
  · have h1 : (fun q => β q + ((1 - Real.smoothTransition (3 * q.1 - 1)) • T false q +
        Real.smoothTransition (3 * q.1 - 1) • T true q)) =ᶠ[𝓝 (level e, s)] β + T e := by
      have hcont : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 (level e, s)) (𝓝 (level e)) :=
        continuous_fst.tendsto _
      cases e
      · filter_upwards [hcont.eventually (gt_mem_nhds (by simp [level] : level false < 1 / 3))]
          with q hq
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        simp
      · filter_upwards [hcont.eventually (lt_mem_nhds (by norm_num [level] : 2 / 3 < level true))]
          with q hq
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        simp
    refine ⟨h1.self_of_nhds.trans (by simp [T]), ?_⟩
    rw [h1.fderiv_eq, fderiv_add (hβ.differentiable (by simp) _)
      ((hT e).differentiable (by simp) _), (hasFDerivAt_lineJet (hR e) (level e) s).fderiv, hR',
      add_sub_cancel]

/-- A linear map of the plane into space is injective if the images of the coordinate vectors are
part of a basis. -/
theorem injective_of_det3_ne_zero {L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {n : ℝ × ℝ × ℝ}
    (h : det3 (L (1, 0)) (L (0, 1)) n ≠ 0) : Function.Injective L := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [hv', map_add, map_smul, map_smul] at hv
  have h2 := congrArg (det3Mid (L (1, 0)) n) hv
  simp only [map_add, map_smul, det3Mid_apply, det3_self_left, mul_zero, zero_add, map_zero,
    smul_eq_mul] at h2
  have h3 : v.2 = 0 := (mul_eq_zero.1 h2).resolve_right h
  rw [h3, zero_smul, add_zero] at hv
  exact Prod.ext ((smul_eq_zero.1 hv).resolve_right fun h0 => h (by rw [h0, det3_zero_left])) h3

/-- The surface `σ` thickened along the field `n`. -/
def thicken (σ n : ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  σ (p.1, p.2.1) + p.2.2 • n (p.1, p.2.1)

/-- Where a surface has an injective derivative and the field is its normal vector, the thickened
surface is a chart of space. -/
theorem exists_chart_thicken {σ n : ℝ × ℝ → ℝ × ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {q : ℝ × ℝ}
    (hσ : HasStrictFDerivAt σ L q) (hL : Function.Injective L) (hn : ContDiff ℝ ∞ n)
    (hnq : n q = cross3 (L (1, 0)) (L (0, 1))) :
    ∃ c : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), (q.1, q.2, 0) ∈ c.source ∧
      ⇑c = thicken σ n := by
  let pr : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let ht : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ => σ (p.1, p.2.1)) _ (q.1, q.2, (0 : ℝ)) :=
    HasStrictFDerivAt.comp (g := σ) (q.1, q.2, (0 : ℝ)) hσ pr.hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ => n (p.1, p.2.1)) _ (q.1, q.2, (0 : ℝ)) :=
    HasStrictFDerivAt.comp (g := n) (q.1, q.2, (0 : ℝ)) (hn.contDiffAt.hasStrictFDerivAt (by simp))
      pr.hasStrictFDerivAt
  have key : LinearIndependent ℝ ![L (1, 0), L (0, 1)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have : L (s, t) = 0 := by
      rw [← hst, ← map_smul, ← map_smul, ← map_add]
      simp
    have := hL (this.trans (map_zero L).symm)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hLv (v : ℝ × ℝ) : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hinj : Function.Injective (L.comp pr + ht.smulRight (n q) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : L (v.1, v.2.1) + v.2.2 • n q = 0 := hv
    have h0 := congrArg (det3Last (L (1, 0)) (L (0, 1))) hv'
    rw [hLv (v.1, v.2.1), hnq] at h0
    simp only [map_add, map_smul, det3Last_apply, det3_self_outer, det3_self_right,
      zero_add, map_zero, smul_eq_mul, mul_zero] at h0
    have h3 : v.2.2 = 0 := (mul_eq_zero.1 h0).resolve_right (det3_cross3_pos key).ne'
    rw [h3, zero_smul, add_zero] at hv'
    have h5 := hL (hv'.trans (map_zero L).symm)
    obtain ⟨h6, h7⟩ := Prod.mk_eq_zero.1 h5
    exact Prod.ext h6 (Prod.ext h7 h3)
  have h4 : HasStrictFDerivAt (thicken σ n)
      ((LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv : _ →L[ℝ] _)
      (q.1, q.2, (0 : ℝ)) := by
    refine (h1.add ((ht.hasStrictFDerivAt (x := (q.1, q.2, (0 : ℝ)))).smul h2)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    show L (pr v) + (ht (q.1, q.2, (0 : ℝ)) • _ + ht v • n q) = L (pr v) + ht v • n q
    rw [show ht (q.1, q.2, (0 : ℝ)) = 0 from rfl, zero_smul, zero_add]
  exact ⟨h4.toOpenPartialHomeomorph _, h4.mem_toOpenPartialHomeomorph_source, rfl⟩

/-- Two surfaces that have the line over the end `e` in common, and the same tangent plane at a point
of it, are the two halves of a plane in a chart of space. -/
theorem exists_chart_seam {b A : ℝ × ℝ → ℝ × ℝ × ℝ} (hb : ContDiff ℝ ∞ b) (hA : ContDiff ℝ ∞ A)
    {e : Bool} {s : ℝ} (h : ∀ s, b (level e, s) = A (level e, s))
    (h' : fderiv ℝ b (level e, s) = fderiv ℝ A (level e, s))
    (hi : Function.Injective (fderiv ℝ b (level e, s))) :
    ∃ c : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), (level e, s, 0) ∈ c.source ∧
      (∀ q : ℝ × ℝ, 0 ≤ outward e * (q.1 - level e) → c (q.1, q.2, 0) = A q) ∧
      ∀ q : ℝ × ℝ, outward e * (q.1 - level e) ≤ 0 → c (q.1, q.2, 0) = b q := by
  have hb' := hb.contDiffAt (x := (level e, s)) |>.hasStrictFDerivAt (by simp)
  have hA' := hA.contDiffAt (x := (level e, s)) |>.hasStrictFDerivAt (by simp)
  rw [← h'] at hA'
  let σ (q : ℝ × ℝ) := if q.1 < level e then cond e (b q) (A q) else cond e (A q) (b q)
  have hσ : HasStrictFDerivAt σ (fderiv ℝ b (level e, s)) (level e, s) := by
    cases e
    · exact hA'.ite_fst_lt hb' fun z => (h z).symm
    · exact hb'.ite_fst_lt hA' h
  obtain ⟨c, hc, hcσ⟩ := exists_chart_thicken hσ hi (contDiff_chartNormal hb) rfl
  have hcq (q : ℝ × ℝ) : c (q.1, q.2, 0) = σ q := by
    rw [hcσ]
    simp [thicken]
  have heq (q : ℝ × ℝ) (hq : q.1 = level e) : b q = A q := by
    have := h q.2
    rwa [← hq] at this
  refine ⟨c, hc, fun q hq => (hcq q).trans ?_, fun q hq => (hcq q).trans ?_⟩ <;> cases e
  · rcases (by simpa [outward, level] using hq : q.1 ≤ 0).lt_or_eq with h1 | h1
    exacts [if_pos h1, (if_neg h1.not_lt).trans (heq q h1)]
  · exact if_neg (by simpa [outward, level] using hq : 1 ≤ q.1).not_gt
  · exact if_neg (by simpa [outward, level] using hq : 0 ≤ q.1).not_gt
  · rcases (by simpa [outward, level] using hq : q.1 ≤ 1).lt_or_eq with h1 | h1
    exacts [if_pos h1, (if_neg h1.not_lt).trans (heq q h1).symm]

end RibbonGraphB
