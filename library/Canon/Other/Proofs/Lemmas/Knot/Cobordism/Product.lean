import Canon.Other.Proofs.Knot.Cobordism.Basic
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Revolution
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tangent
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood

/-!
# The product cobordism of a link

The product of a link with the interval `[0, 1]` is a cobordism from the link to itself, all of
whose slices are that link. Framed coordinates straighten the link about each of its points, and
the velocity of the link orients the product.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

open Revolution (wedge timeCoord)

namespace Link

variable (L : Link)

open Classical in
/-- The velocity of the link at one of its points, and zero elsewhere. -/
def velocityAt (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if h : ∃ i s, L.curve i s = x then deriv (L.curve h.choose) h.choose_spec.choose else 0

theorem velocityAt_curve (i : Fin L.numComponents) (s : ℝ) :
    L.velocityAt (L.curve i s) = deriv (L.curve i) s := by
  have h : ∃ j t, L.curve j t = L.curve i s := ⟨i, s, rfl⟩
  rw [velocityAt, dif_pos h]
  obtain ⟨hj, k, hk⟩ := L.eq_imp _ _ _ _ h.choose_spec.choose_spec
  generalize h.choose_spec.choose = t at hk ⊢
  generalize h.choose = j at hj ⊢
  subst hj hk
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · t) (funext fun y => by simpa using ((L.periodic j).int_mul k y).symm)

theorem exists_eq_curve {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.image) :
    ∃ i s, L.curve i s = x := by
  simpa [Link.image] using hx

theorem mem_image_curve (i : Fin L.numComponents) (s : ℝ) : L.curve i s ∈ L.image :=
  mem_iUnion.2 ⟨i, mem_range_self s⟩

/-- Near each of its points a link is straight in smooth coordinates, the first of which is the
parameter. -/
theorem exists_straightening (i : Fin L.numComponents) (s : ℝ) :
    ∃ P : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℂ),
      L.curve i s ∈ P.source ∧ ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      (∀ x ∈ P.source, x ∈ L.image ↔ (P x).2 = 0) ∧
      ∀ t, (t, (0 : ℂ)) ∈ P.target → P.symm (t, 0) = L.curve i t := by
  obtain ⟨v, hv⟩ := exists_forall_ne_smul_deriv (L.smooth i)
  set f := tubeCoordinates (L.curve i) (fun _ => v) with hf
  have hfs : ContDiff ℝ ∞ f :=
    (((L.smooth i).comp contDiff_fst).add
      ((Complex.reCLM.contDiff.comp contDiff_snd).smul contDiff_const)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul
        ((contDiff_normalVector (L.smooth i) (contDiff_const (c := v))).comp contDiff_fst))
  have hf0 : ∀ t, f (t, 0) = L.curve i t := fun t => by simp [hf, tubeCoordinates]
  obtain ⟨e, he⟩ := exists_hasStrictFDerivAt_tubeCoordinates (L.smooth i) (contDiff_const (c := v)) s
    (L.deriv_ne_zero i s) (hv s)
  set Q := hfs.contDiffAt.toOpenPartialHomeomorph f he.hasFDerivAt (by simp) with hQ
  have hsQ : (s, (0 : ℂ)) ∈ Q.source :=
    hfs.contDiffAt.mem_toOpenPartialHomeomorph_source he.hasFDerivAt (by simp)
  have hQf : ⇑Q = f := rfl
  let good : Set (ℝ × ℂ) := fderiv ℝ f ⁻¹' range ContinuousLinearEquiv.toContinuousLinearMap
  have hgood : IsOpen good := ContinuousLinearEquiv.isOpen.preimage (hfs.continuous_fderiv (by simp))
  obtain ⟨ε, hε, hε', hball⟩ : ∃ ε > 0, ε < 1 / 2 ∧
      ∀ t ∈ Ioo (s - ε) (s + ε), (t, (0 : ℂ)) ∈ Q.source := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1
      (Q.open_source.preimage (f := fun t : ℝ => (t, (0 : ℂ))) (by fun_prop)) s hsQ
    refine ⟨min (ε / 2) (1 / 4), lt_min (half_pos hε) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun t ht => h ?_⟩
    have := min_le_left (ε / 2) (1 / 4 : ℝ)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2]
  let far : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ j, L.curve j ''
    (Icc (s - 1 / 2) (s + 1 / 2) \ {t | j = i ∧ t ∈ Ioo (s - ε) (s + ε)})
  have hfar : IsClosed far := by
    refine isClosed_iUnion_of_finite fun j => ((IsCompact.diff isCompact_Icc ?_).image
      (L.smooth j).continuous).isClosed
    by_cases hj : j = i
    · convert isOpen_Ioo (a := s - ε) (b := s + ε) using 1
      ext t; simp [hj]
    · simp [hj]
  let U : Set (EuclideanSpace ℝ (Fin 3)) := (Q.target ∩ Q.symm ⁻¹' good) \ far
  have hU : IsOpen U := (Q.isOpen_inter_preimage_symm hgood).sdiff hfar
  have hsU : L.curve i s ∈ U := by
    have hmem : L.curve i s ∈ Q.target := hf0 s ▸ Q.map_source hsQ
    refine ⟨⟨hmem, ?_⟩, ?_⟩
    · show Q.symm (L.curve i s) ∈ good
      rw [← hf0, ← hQf, Q.left_inv hsQ]
      exact ⟨e, he.hasFDerivAt.fderiv.symm⟩
    · simp only [far, mem_iUnion, mem_image, not_exists, not_and]
      rintro j t ⟨ht, hne⟩ ht'
      obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ ht'
      obtain rfl : k = 0 := by
        have h1 : (k : ℝ) < 1 := by linarith [ht.1]
        have h2 : (-1 : ℝ) < k := by linarith [ht.2]
        norm_cast at h1 h2
        omega
      exact hne ⟨rfl, by constructor <;> simp at hk <;> linarith⟩
  refine ⟨Q.symm.restrOpen U hU, ⟨hsU.1.1, hsU⟩, ?_, hfs.contDiffOn, fun x hx => ?_,
    fun t ht => hf0 t⟩
  · intro x hx
    obtain ⟨e', he'⟩ := hx.2.1.2
    refine (Q.contDiffAt_symm hx.1 (f₀' := e') ?_ ?_).contDiffWithinAt
    · rw [hQf, he']
      exact (hfs.differentiable (by simp) _).hasFDerivAt
    · exact hfs.contDiffAt
  · show x ∈ L.image ↔ (Q.symm x).2 = 0
    constructor
    · intro hxL
      obtain ⟨j, t, rfl⟩ := L.exists_eq_curve hxL
      obtain ⟨t', ht', hj⟩ : ∃ t' ∈ Icc (s - 1 / 2) (s + 1 / 2), L.curve j t' = L.curve j t := by
        refine ⟨t - ⌊t - (s - 1 / 2)⌋, ⟨?_, ?_⟩, ?_⟩
        · linarith [Int.floor_le (t - (s - 1 / 2))]
        · linarith [Int.lt_floor_add_one (t - (s - 1 / 2))]
        · simpa using (L.periodic j).sub_int_mul_eq ⌊t - (s - 1 / 2)⌋ (x := t)
      obtain ⟨rfl, hI⟩ : j = i ∧ t' ∈ Ioo (s - ε) (s + ε) := by
        by_contra hn
        exact hx.2.2 (mem_iUnion.2 ⟨j, t', ⟨ht', hn⟩, hj⟩)
      rw [← hj, ← hf0, ← hQf, Q.left_inv (hball t' hI)]
    · intro h0
      rw [← Q.right_inv hx.1, hQf, ← Prod.mk.eta (p := Q.symm x), h0, hf0]
      exact L.mem_image_curve i _

theorem continuousOn_velocityAt : ContinuousOn L.velocityAt L.image := by
  intro x hx
  obtain ⟨i, s, rfl⟩ := L.exists_eq_curve hx
  obtain ⟨P, hs, hP, -, hmem, hline⟩ := L.exists_straightening i s
  have heq : ∀ y ∈ P.source ∩ L.image, L.velocityAt y = deriv (L.curve i) (P y).1 := by
    rintro y ⟨hy, hyL⟩
    have e : P y = ((P y).1, 0) := Prod.ext rfl ((hmem y hy).1 hyL)
    have hy' := hline (P y).1 (e ▸ P.map_source hy)
    rw [← e, P.left_inv hy] at hy'
    conv_lhs => rw [hy']
    exact L.velocityAt_curve i _
  refine ContinuousWithinAt.congr_of_eventuallyEq
    (f := fun y => deriv (L.curve i) (P y).1) ?_ ?_ (heq _ ⟨hs, hx⟩)
  · exact (((L.smooth i).continuous_deriv (by simp)).comp continuous_fst).continuousAt
      |>.comp_continuousWithinAt ((P.continuousAt hs).continuousWithinAt)
  · filter_upwards [nhdsWithin_le_nhds (P.open_source.mem_nhds hs), self_mem_nhdsWithin]
      with y hy hyL using heq y ⟨hy, hyL⟩

end Link

namespace LinkCobordism

namespace Product

variable (L : Link)

/-- The two-form that orients the product: a vector rising in time, then the velocity, is
positive. -/
def form (p : SpaceTime) : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ :=
  wedge timeCoord
    ((innerSL ℝ (L.velocityAt p.1)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))

theorem form_apply (p u v : SpaceTime) : form L p u v =
    u.2 * inner ℝ (L.velocityAt p.1) v.1 - v.2 * inner ℝ (L.velocityAt p.1) u.1 := by
  simp [form, wedge, timeCoord]
  ring

theorem continuousOn_form : ContinuousOn (form L) (L.image ×ˢ Icc (0 : ℝ) 1) := by
  have h : Continuous fun τ : EuclideanSpace ℝ (Fin 3) => wedge timeCoord
      ((innerSL ℝ τ).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) := by
    unfold wedge
    exact ((ContinuousLinearMap.smulRightL ℝ SpaceTime (SpaceTime →L[ℝ] ℝ) timeCoord).continuous.comp
      ((innerSL ℝ).continuous.clm_comp continuous_const)).sub
      (((ContinuousLinearMap.smulRightL ℝ SpaceTime (SpaceTime →L[ℝ] ℝ)).continuous.comp
        ((innerSL ℝ).continuous.clm_comp continuous_const)).clm_apply continuous_const)
  exact h.comp_continuousOn (L.continuousOn_velocityAt.comp continuousOn_fst fun _ hp => hp.1)

/-- A tangent vector of the product is horizontally a multiple of the velocity. -/
theorem exists_eq_smul {p u : SpaceTime} (hp : p ∈ L.image ×ˢ Icc (0 : ℝ) 1)
    (hu : u ∈ tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) p) :
    ∃ a : ℝ, u.1 = a • L.velocityAt p.1 := by
  obtain ⟨i, s, hs⟩ := L.exists_eq_curve hp.1
  obtain ⟨P, hsP, hP, hP', hmem, hline⟩ := L.exists_straightening i s
  rw [hs] at hsP
  have hz : (P p.1).2 = 0 := (hmem _ hsP).1 hp.1
  have hzt : ((P p.1).1, (0 : ℂ)) ∈ P.target :=
    (Prod.ext rfl hz : P p.1 = ((P p.1).1, 0)) ▸ P.map_source hsP
  have hpt : L.curve i (P p.1).1 = p.1 := by
    rw [← hline _ hzt, ← (Prod.ext rfl hz : P p.1 = ((P p.1).1, 0)), P.left_inv hsP]
  set A := fderiv ℝ P p.1 with hA
  set B := fderiv ℝ P.symm (P p.1) with hB
  have hA' : HasFDerivAt P A p.1 :=
    ((hP.differentiableOn (by simp)).differentiableAt (P.open_source.mem_nhds hsP)).hasFDerivAt
  have hB' : HasFDerivAt P.symm B (P p.1) := ((hP'.differentiableOn (by simp)).differentiableAt
    (P.open_target.mem_nhds (P.map_source hsP))).hasFDerivAt
  have hBA : B.comp A = ContinuousLinearMap.id ℝ _ :=
    ((hB'.comp p.1 hA').congr_of_eventuallyEq (eventually_of_mem
      (P.open_source.mem_nhds hsP) fun x hx => (P.left_inv hx).symm)).unique (hasFDerivAt_id _)
  have hB1 : B (1, 0) = L.velocityAt p.1 := by
    have h1 : HasDerivAt (fun t : ℝ => P.symm (t, 0)) (B (1, 0)) (P p.1).1 :=
      hB'.comp_hasDerivAt_of_eq (P p.1).1 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (0 : ℂ)))
        (Prod.ext rfl hz)
    have h2 := h1.congr_of_eventuallyEq (f₁ := L.curve i) <| eventually_of_mem
      ((P.open_target.preimage (f := fun t : ℝ => (t, (0 : ℂ))) (by fun_prop)).mem_nhds hzt) fun t ht => (hline t ht).symm
    rw [← hpt, L.velocityAt_curve]
    exact h2.deriv.symm
  have hker : (A u.1).2 = 0 := by
    have h := tangentSpan_le_ker (S := L.image ×ˢ Icc (0 : ℝ) 1) (f := fun q : SpaceTime =>
      (P q.1).2) ((hasFDerivAt_snd.comp p.1 hA').comp p hasFDerivAt_fst) ?_ hu
    · simpa using h
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((continuous_fst.tendsto p).eventually (P.open_source.mem_nhds hsP))] with q hq hqs
      rw [(hmem _ hqs).1 hq.1, hz]
  refine ⟨(A u.1).1, ?_⟩
  calc u.1 = B (A u.1) := (congrArg (· u.1) hBA).symm
    _ = B ((A u.1).1 • ((1 : ℝ), (0 : ℂ))) := congrArg B (Prod.ext (by simp) (by simp [hker]))
    _ = _ := by rw [map_smul, hB1]

theorem form_ne_zero {p u v : SpaceTime} (hp : p ∈ L.image ×ˢ Icc (0 : ℝ) 1)
    (hu : u ∈ tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) p)
    (hv : v ∈ tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) p) (h : LinearIndependent ℝ ![u, v]) :
    form L p u v ≠ 0 := by
  obtain ⟨i, s, hs⟩ := L.exists_eq_curve hp.1
  obtain ⟨a, ha⟩ := exists_eq_smul L hp hu
  obtain ⟨c, hc⟩ := exists_eq_smul L hp hv
  set τ := L.velocityAt p.1 with hτdef
  have hτ : τ ≠ 0 := by
    rw [hτdef, ← hs, L.velocityAt_curve]
    exact L.deriv_ne_zero i s
  intro h0
  rw [form_apply, ← hτdef, ha, hc, inner_smul_right, inner_smul_right] at h0
  have h1 : u.2 * c - v.2 * a = 0 :=
    (mul_eq_zero.1 (by linear_combination h0 :
      (u.2 * c - v.2 * a) * inner ℝ τ τ = 0)).resolve_right (inner_self_ne_zero.2 hτ)
  rw [LinearIndependent.pair_iff] at h
  by_cases ht : u.2 = 0
  · by_cases hvt : v.2 = 0
    · have := h c (-a) (Prod.ext (by simp [ha, hc, smul_smul]; rw [mul_comm, add_neg_cancel])
        (by simp [ht, hvt]))
      obtain rfl : a = 0 := by linarith [this.2]
      exact absurd (h 1 0 (Prod.ext (by simp [ha]) (by simp [ht]))).1 one_ne_zero
    · have ha0 : a = 0 := by
        simpa [ht, hvt] using h1
      exact absurd (h 1 0 (Prod.ext (by simp [ha, ha0]) (by simp [ht]))).1 one_ne_zero
  · have := h (-v.2) u.2 (Prod.ext (by
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, ha, hc, smul_smul, ← add_smul]
        rw [show -v.2 * a + u.2 * c = 0 by linarith, zero_smul])
      (by simp; ring))
    exact ht this.2

/-- The positive frames of the product for its form. -/
def IsPositive (p u v : SpaceTime) : Prop :=
  p ∈ L.image ×ˢ Icc (0 : ℝ) 1 ∧ u ∈ tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) p ∧
    v ∈ tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) p ∧ 0 < form L p u v

/-- At each time the product is the link, with its orientation. -/
theorem isOrientedSlice {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsOrientedSlice (L.image ×ˢ Icc (0 : ℝ) 1) (IsPositive L) t L := by
  refine ⟨by ext x; simp [ht.1, ht.2], fun i s =>
    ⟨((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)), one_pos, ⟨L.mem_image_curve i s, ht⟩, ?_, ?_, ?_⟩⟩
  · exact mem_tangentSpan_of_hasDerivWithinAt (γ := fun r => (L.curve i s, r)) (A := Icc 0 1)
      ((hasDerivAt_const t (L.curve i s)).prodMk (hasDerivAt_id t)).hasDerivWithinAt
      (uniqueDiffOn_Icc one_pos t ht).accPt fun r hr => ⟨L.mem_image_curve i s, hr⟩
  · exact mem_tangentSpan_of_eventually (γ := fun r => (L.curve i r, t))
      ((((L.smooth i).differentiable (by simp)) s).hasDerivAt.prodMk (hasDerivAt_const s t))
      (Eventually.of_forall fun r => ⟨L.mem_image_curve i r, ht⟩)
  · rw [form_apply, L.velocityAt_curve]
    simp [L.deriv_ne_zero i s]

/-- Coordinates at a point of the product, for a time change `σ` that turns the slab near that
time into the non-negative numbers. -/
theorem exists_chart_of_involutive {p : SpaceTime} (hp : p.1 ∈ L.image) {σ : ℝ → ℝ}
    (hσ : Function.Involutive σ) (hσs : ContDiff ℝ ∞ σ) {T : Set ℝ} (hT : IsOpen T) (hpT : p.2 ∈ T)
    (hslab : ∀ t ∈ T, t ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ σ t) :
    ∃ φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ L.image ×ˢ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  obtain ⟨i, s, hs⟩ := L.exists_eq_curve hp
  obtain ⟨P, hsP, hP, hP', hmem, -⟩ := L.exists_straightening i s
  rw [hs] at hsP
  let r : EuclideanSpace ℝ (Fin 4) → ℝ × ℂ := fun q => (q 1, Complex.equivRealProdCLM.symm (q 2, q 3))
  have hr : ContDiff ℝ ∞ r :=
    (contDiff_euclidean.1 contDiff_id 1).prodMk (Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_euclidean.1 contDiff_id 2).prodMk (contDiff_euclidean.1 contDiff_id 3)))
  let f : SpaceTime → EuclideanSpace ℝ (Fin 4) := fun x =>
    !₂[σ x.2, (P x.1).1, (P x.1).2.re, (P x.1).2.im]
  let g : EuclideanSpace ℝ (Fin 4) → SpaceTime := fun q => (P.symm (r q), σ (q 0))
  have hf : ContDiffOn ℝ ∞ f (P.source ×ˢ T) := by
    have h : ContDiffOn ℝ ∞ (fun x : SpaceTime => P x.1) (P.source ×ˢ T) :=
      hP.comp contDiff_fst.contDiffOn fun x hx => hx.1
    refine contDiffOn_euclidean.2 fun k => ?_
    fin_cases k <;> simp only [f, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    exacts [(hσs.comp contDiff_snd).contDiffOn, h.fst,
      Complex.reCLM.contDiff.comp_contDiffOn h.snd, Complex.imCLM.contDiff.comp_contDiffOn h.snd]
  have hrf : ∀ x, r (f x) = P x.1 := fun x =>
    Prod.ext rfl (Complex.ext (by simp [r, f]) (by simp [r, f]))
  have hg : ContDiffOn ℝ ∞ g {q | r q ∈ P.target ∧ σ (q 0) ∈ T} :=
    (hP'.comp hr.contDiffOn fun q hq => hq.1).prodMk
      (hσs.comp (contDiff_euclidean.1 contDiff_id 0)).contDiffOn
  let φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)) :=
    { toFun := f
      invFun := g
      source := P.source ×ˢ T
      target := {q | r q ∈ P.target ∧ σ (q 0) ∈ T}
      map_source' := fun x hx => by
        show r (f x) ∈ P.target ∧ σ (σ x.2) ∈ T
        rw [hrf, hσ]
        exact ⟨P.map_source hx.1, hx.2⟩
      map_target' := fun q hq => ⟨P.map_target hq.1, hq.2⟩
      left_inv' := fun x hx => by
        show (P.symm (r (f x)), σ (σ x.2)) = x
        rw [hrf, hσ, P.left_inv hx.1]
      right_inv' := fun q hq => by
        show f (P.symm (r q), σ (q 0)) = q
        ext k
        fin_cases k <;> simp [f, r, hσ (q 0), P.right_inv hq.1]
      open_source := P.open_source.prod hT
      open_target := (P.open_target.preimage hr.continuous).inter
        (hT.preimage (hσs.continuous.comp (show Continuous fun q : EuclideanSpace ℝ (Fin 4) => q 0 by fun_prop)))
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hg.continuousOn }
  refine ⟨φ, ⟨hsP, hpT⟩, hf, hg, fun x hx => hslab _ hx.2, fun x hx => ?_⟩
  show x ∈ L.image ×ˢ Icc (0 : ℝ) 1 ↔ 0 ≤ σ x.2 ∧ (P x.1).2.re = 0 ∧ (P x.1).2.im = 0
  rw [mem_prod, hmem _ hx.1, hslab _ hx.2, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  tauto

/-- Coordinates at a point of the product. -/
theorem exists_productChart {p : SpaceTime} (hp : p ∈ L.image ×ˢ Icc (0 : ℝ) 1) :
    ∃ φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ L.image ×ˢ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  rcases hp.2.2.lt_or_eq with h | h
  · exact exists_chart_of_involutive L hp.1 (σ := id) (fun _ => rfl) contDiff_id isOpen_Iio h
      fun t ht => ⟨fun h => h.1, fun h => ⟨h, le_of_lt ht⟩⟩
  · exact exists_chart_of_involutive L hp.1 (σ := fun t => 1 - t) (fun t => by ring)
      (contDiff_const.sub contDiff_id) isOpen_Ioi (show (0 : ℝ) < p.2 by rw [h]; exact one_pos)
      fun t ht => ⟨fun h => by linarith [h.2], fun h => ⟨le_of_lt ht, by linarith⟩⟩

end Product

open Product

/-- The product cobordism of a link with the interval. -/
@[simps carrier]
def product (L : Link) : LinkCobordism L L where
  carrier := L.image ×ˢ Icc (0 : ℝ) 1
  IsPositiveFrame := IsPositive L
  isCompact := L.isCompact_image.prod isCompact_Icc
  exists_chart := fun _ hp => exists_productChart L hp
  exists_form := ⟨form L, continuousOn_form L, fun p _ u => by rw [form_apply]; ring,
    fun _ hp _ hu _ hv h => form_ne_zero L hp hu hv h, fun _ _ _ => Iff.rfl⟩
  slice_zero := isOrientedSlice L (by simp)
  slice_one := isOrientedSlice L (by simp)

/-- The product covers the link at every time of the interval. -/
theorem slice_product (L : Link) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (product L).slice t = L.image :=
  (isOrientedSlice L ht).1

/-- Every slice of the product is the link, orientation included. -/
theorem isSliceAt_product (L : Link) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (product L).IsSliceAt t L :=
  isOrientedSlice L ht

end LinkCobordism

end Canon
