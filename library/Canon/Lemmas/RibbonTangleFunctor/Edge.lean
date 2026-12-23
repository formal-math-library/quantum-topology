/-
The edges of the components of a ribbon tangle.
-/
import Canon.RibbonGraph.Boundary
import Canon.Topology.Knot.RibbonTangle.Core
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The edges of a ribbon tangle

The edge of a band or of an annulus of a ribbon tangle is the curve `s = 0` of its second
parameter.  Isotopies, stacking and juxtaposition carry edges to edges, so a tangle can be studied
through its edges and through the directions in which its components leave them.

## Main definitions

* `RibbonTangle.sheet`: a component as a map of the plane.
* `RibbonTangle.surf`: a smooth map of the plane that extends a component.
* `RibbonTangle.edge`, `RibbonTangle.side`: the edge and the derivative across it.
* `RibbonTangle.edgeFigure`: the points of the edges with their tangent directions, the directions
  into the component, and colours.
-/

open Set Topology RibbonGraphB
open scoped unitInterval ContDiff

noncomputable section

universe w

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

variable {Lab : Type w} (T : RibbonTangle Lab)

/-- An injective linear map carries independent vectors to independent vectors. -/
theorem linearIndependent_pair_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} (hL : Function.Injective L) {a b : E}
    (h : LinearIndependent ℝ ![a, b]) : LinearIndependent ℝ ![L a, L b] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  exact fun s t hst => h s t (hL (by simpa using hst))

/-- The component `c` as a map of the plane: on a band both parameters are projected to `[0, 1]`,
on an annulus the first one is the angle divided by `2π`. -/
def sheet : Fin T.bands ⊕ Fin T.annuli → ℝ × ℝ → ℝ × ℝ × ℝ
  | .inl b, p => T.toFun
      (.inl (b, projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2))
  | .inr j, p => T.toFun (.inr (j, Circle.exp (2 * Real.pi * p.1), projIcc 0 1 zero_le_one p.2))

/-- The parameters of a component: the unit square for a band, a strip for an annulus. -/
def strip : Fin T.bands ⊕ Fin T.annuli → Set (ℝ × ℝ)
  | .inl _ => Icc 0 1 ×ˢ Icc 0 1
  | .inr _ => univ ×ˢ Icc 0 1

/-- The unit square consists of parameters of every component. -/
theorem mem_strip_of_mem {c : Fin T.bands ⊕ Fin T.annuli} {p : ℝ × ℝ}
    (h : p.1 ∈ Icc (0 : ℝ) 1) (h' : p.2 ∈ Icc (0 : ℝ) 1) : p ∈ T.strip c := by
  rcases c with b | j
  · exact ⟨h, h'⟩
  · exact ⟨mem_univ _, h'⟩

/-- The edge `s = 0` of an annulus has all real parameters. -/
theorem mem_strip_inr (j : Fin T.annuli) (t : ℝ) : (t, (0 : ℝ)) ∈ T.strip (.inr j) :=
  ⟨mem_univ _, le_rfl, zero_le_one⟩

/-- Derivatives within the parameters of a component are unique. -/
theorem uniqueDiffOn_strip (c : Fin T.bands ⊕ Fin T.annuli) : UniqueDiffOn ℝ (T.strip c) := by
  rcases c with b | j
  · exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  · exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

/-- A component extends to a smooth map of the plane, immersed at the parameters of the
component. -/
theorem exists_surf (c : Fin T.bands ⊕ Fin T.annuli) : ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ,
    ContDiff ℝ ∞ g ∧ EqOn g (T.sheet c) (T.strip c) ∧
      ∀ p ∈ T.strip c, Function.Injective (fderiv ℝ g p) := by
  rcases c with b | j
  · obtain ⟨g, hg, he, hi⟩ := T.smooth_band b
    refine ⟨g, hg, ?_, ?_⟩
    · rintro ⟨t, s⟩ ⟨ht, hs⟩
      simpa [sheet, projIcc_of_mem zero_le_one ht, projIcc_of_mem zero_le_one hs] using
        he ⟨t, ht⟩ ⟨s, hs⟩
    · rintro ⟨t, s⟩ ⟨ht, hs⟩
      exact hi ⟨t, ht⟩ ⟨s, hs⟩
  · obtain ⟨g, hg, he, hi⟩ := T.smooth_annulus j
    let l : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)
    have hl : ∀ p : ℝ × ℝ, l p = (2 * Real.pi * p.1, p.2) := fun p => rfl
    refine ⟨g ∘ l, hg.comp l.contDiff, ?_, ?_⟩
    · rintro ⟨t, s⟩ ⟨-, hs⟩
      simpa [sheet, hl, projIcc_of_mem zero_le_one hs] using he (2 * Real.pi * t) ⟨s, hs⟩
    · rintro ⟨t, s⟩ ⟨-, hs⟩
      rw [l.comp_right_fderiv]
      exact (hi (2 * Real.pi * t) ⟨s, hs⟩).comp l.injective

/-- A smooth map of the plane that extends the component `c`. -/
def surf (c : Fin T.bands ⊕ Fin T.annuli) : ℝ × ℝ → ℝ × ℝ × ℝ := (T.exists_surf c).choose

/-- The extension of a component is smooth. -/
theorem contDiff_surf (c : Fin T.bands ⊕ Fin T.annuli) : ContDiff ℝ ∞ (T.surf c) :=
  (T.exists_surf c).choose_spec.1

/-- The extension agrees with the component at the parameters of the component. -/
theorem surf_eq {c : Fin T.bands ⊕ Fin T.annuli} {p : ℝ × ℝ} (hp : p ∈ T.strip c) :
    T.surf c p = T.sheet c p := (T.exists_surf c).choose_spec.2.1 hp

/-- The extension is immersed at the parameters of the component. -/
theorem injective_fderiv_surf {c : Fin T.bands ⊕ Fin T.annuli} {p : ℝ × ℝ} (hp : p ∈ T.strip c) :
    Function.Injective (fderiv ℝ (T.surf c) p) := (T.exists_surf c).choose_spec.2.2 p hp

/-- The derivative of a component at a parameter does not depend on the extension. -/
theorem fderiv_surf_eq {c : Fin T.bands ⊕ Fin T.annuli} {p : ℝ × ℝ} (hp : p ∈ T.strip c)
    {f : ℝ × ℝ → ℝ × ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (hf : HasFDerivWithinAt f L (T.strip c) p)
    (h : f =ᶠ[𝓝[T.strip c] p] T.sheet c) : fderiv ℝ (T.surf c) p = L := by
  have h1 : HasFDerivWithinAt (T.surf c) L (T.strip c) p := by
    refine hf.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [h, self_mem_nhdsWithin] with q hq hq'
      rw [T.surf_eq hq', hq]
    · rw [T.surf_eq hp, h.self_of_nhdsWithin hp]
  have h2 : HasFDerivWithinAt (T.surf c) (fderiv ℝ (T.surf c) p) (T.strip c) p :=
    (((T.contDiff_surf c).differentiable (by simp)) p).hasFDerivAt.hasFDerivWithinAt
  exact (T.uniqueDiffOn_strip c p hp).eq h2 h1

/-- The edge `s = 0` of the component `c`. -/
def edge (c : Fin T.bands ⊕ Fin T.annuli) (t : ℝ) : ℝ × ℝ × ℝ := T.surf c (t, 0)

/-- The derivative of the component `c` across its edge `s = 0`. -/
def side (c : Fin T.bands ⊕ Fin T.annuli) (t : ℝ) : ℝ × ℝ × ℝ := fderiv ℝ (T.surf c) (t, 0) (0, 1)

/-- The edge of a component is a smooth curve. -/
theorem contDiff_edge (c : Fin T.bands ⊕ Fin T.annuli) : ContDiff ℝ ∞ (T.edge c) :=
  (T.contDiff_surf c).comp (contDiff_id.prodMk contDiff_const)

/-- The derivative across the edge depends smoothly on the point of the edge. -/
theorem contDiff_side (c : Fin T.bands ⊕ Fin T.annuli) : ContDiff ℝ ∞ (T.side c) :=
  (((T.contDiff_surf c).fderiv_right (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- The velocity of the edge is a partial derivative of the component. -/
theorem deriv_edge (c : Fin T.bands ⊕ Fin T.annuli) (t : ℝ) :
    deriv (T.edge c) t = fderiv ℝ (T.surf c) (t, 0) (1, 0) := by
  have h : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t 0)
  exact ((((T.contDiff_surf c).differentiable (by simp)) (t, 0)).hasFDerivAt.comp_hasDerivAt t
    h).deriv

/-- The derivative of a component at its edge, in terms of the velocity of the edge and the
derivative across it. -/
theorem fderiv_surf_apply (c : Fin T.bands ⊕ Fin T.annuli) (t : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (T.surf c) (t, 0) v = v.1 • deriv (T.edge c) t + v.2 • T.side c t := by
  rw [deriv_edge, side, ← map_smul, ← map_smul, ← map_add]
  simp

/-- The edge of an annulus is defined at all parameters, that of a band at those of `[0, 1]`. -/
theorem linearIndependent_edge {c : Fin T.bands ⊕ Fin T.annuli} {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ T.strip c) : LinearIndependent ℝ ![deriv (T.edge c) t, T.side c t] := by
  rw [LinearIndependent.pair_iff]
  intro x y h
  have h1 : fderiv ℝ (T.surf c) (t, 0) (x, y) = 0 := by rw [fderiv_surf_apply]; exact h
  have h2 := (injective_iff_map_eq_zero _).1 (T.injective_fderiv_surf ht) _ h1
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-! ### The ends of the bands -/

/-- Whether the band `b` points upwards at its end `e`. -/
def endUp (b : Fin T.bands) (e : Bool) : Bool :=
  match T.slot (b, e) with
  | .inl _ => !e
  | .inr _ => e

/-- Whether the end `e` of the band `b` lies on the top level. -/
def endTop (b : Fin T.bands) (e : Bool) : Bool := (T.slot (b, e)).isRight

/-- The number of the slot at the end `e` of the band `b`. -/
def endSlot (b : Fin T.bands) (e : Bool) : ℕ :=
  match T.slot (b, e) with
  | .inl k => k
  | .inr k => k

/-- The first coordinate of the edge `s = 0` of a band at the slot `k`, where the band points
upwards if `up` is true. -/
def edgeEnd (k : ℕ) (up : Bool) : ℝ := k - outward up / 4

/-- The map of the plane that parametrises a band near an end: a vertical strip over the slot `k`
of the level `top`, which points upwards there if `up` is true. -/
def endStrip (k : ℕ) (up top e : Bool) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (edgeEnd k up + outward up / 2 * p.2, 0, level top + outward up * (p.1 - level e))

/-- The derivative of the parametrisation of a band near an end. -/
theorem hasFDerivAt_endStrip (k : ℕ) (up top e : Bool) (p : ℝ × ℝ) :
    HasFDerivAt (endStrip k up top e) (((outward up / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (outward up • ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
  refine HasFDerivAt.prodMk ((hasFDerivAt_snd.const_mul _).const_add _) (HasFDerivAt.prodMk
    (hasFDerivAt_const _ _) (((hasFDerivAt_fst.sub_const _).const_mul _).const_add _))

/-- Near its ends a band is a vertical strip, and all points near the two levels lie near the ends
of the bands. -/
theorem exists_sheet_eq_endStrip : ∃ ε : ℝ, 0 < ε ∧
    (∀ (b : Fin T.bands) (e : Bool) (p : ℝ × ℝ), p ∈ T.strip (.inl b) → |p.1 - level e| < ε →
      T.sheet (.inl b) p = endStrip (T.endSlot b e) (T.endUp b e) (T.endTop b e) e p) ∧
    ∀ c, ∀ p ∈ T.strip c, ((T.sheet c p).2.2 < ε ∨ 1 - ε < (T.sheet c p).2.2) →
      ∃ b e, c = .inl b ∧ |p.1 - level e| < ε := by
  obtain ⟨ε, hε, h, h'⟩ := T.straight
  refine ⟨ε, hε, ?_, ?_⟩
  · rintro b e ⟨t, s⟩ ⟨ht, hs⟩ hte
    have h1 := h b e ⟨t, ht⟩ ⟨s, hs⟩ (by cases e <;> simpa [level] using hte)
    have ht' : (0 : ℝ) ≤ t ∧ t ≤ 1 := ht
    simp only [sheet, projIcc_of_mem zero_le_one ht, projIcc_of_mem zero_le_one hs]
    rcases hk : T.slot (b, e) with k | k <;> rw [hk] at h1 <;> simp only at h1 <;>
      simp only [endSlot, endUp, endTop, hk, h1] <;> cases e <;>
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;>
      simp [ribbonEnd, endStrip, edgeEnd, outward, level, abs_of_nonneg, abs_of_nonpos, ht'] <;>
      ring
  · rintro (b | j) ⟨t, s⟩ hp hx
    · obtain ⟨b', e, t', s', h1, h2⟩ := h' _ hx
      simp only [Sum.inl.injEq, Prod.mk.injEq, projIcc_of_mem zero_le_one hp.1] at h2
      obtain ⟨rfl, rfl, -⟩ := h2
      exact ⟨b, e, rfl, by cases e <;> simpa [level] using h1⟩
    · obtain ⟨b', e, t', s', h1, h2⟩ := h' _ hx
      cases h2

/-- Near the ends of a band its edge is vertical, with the speed `1`, and the side vector is
horizontal, in the plane of the slots; all points of edges near the two levels are near these
ends. -/
theorem exists_edge_end : ∃ ε : ℝ, 0 < ε ∧
    (∀ (b : Fin T.bands) (e : Bool), ∀ t ∈ Icc (0 : ℝ) 1, |t - level e| < ε →
      T.edge (.inl b) t = (edgeEnd (T.endSlot b e) (T.endUp b e), 0,
        level (T.endTop b e) + outward (T.endUp b e) * (t - level e)) ∧
      deriv (T.edge (.inl b)) t = (0, 0, outward (T.endUp b e)) ∧
      T.side (.inl b) t = (outward (T.endUp b e) / 2, 0, 0)) ∧
    ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ((T.edge c t).2.2 < ε ∨ 1 - ε < (T.edge c t).2.2) →
      ∃ b e, c = .inl b ∧ |t - level e| < ε := by
  obtain ⟨ε, hε, h, h'⟩ := T.exists_sheet_eq_endStrip
  refine ⟨ε, hε, fun b e t ht hte => ?_, fun c t ht hx => h' c (t, 0)
    (T.mem_strip_of_mem ht ⟨le_rfl, zero_le_one⟩)
    (by rwa [← T.surf_eq (T.mem_strip_of_mem ht ⟨le_rfl, zero_le_one⟩)])⟩
  have h0 : (t, (0 : ℝ)) ∈ T.strip (.inl b) := ⟨ht, le_rfl, zero_le_one⟩
  have h1 := T.fderiv_surf_eq h0 (hasFDerivAt_endStrip (T.endSlot b e) (T.endUp b e) (T.endTop b e)
    e (t, 0)).hasFDerivWithinAt (by
      have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), |p.1 - level e| < ε :=
        (by fun_prop : Continuous fun p : ℝ × ℝ => |p.1 - level e|).continuousAt.eventually
          (gt_mem_nhds hte)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with p hp hp'
      exact (h b e p hp' hp).symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [edge, T.surf_eq h0, h b e _ h0 hte]
    simp [endStrip]
  · rw [deriv_edge, h1]
    simp
  · rw [side, h1]
    simp

/-! ### The edges as embedded curves -/

/-- The edge of a component at a parameter of it. -/
theorem edge_eq {c : Fin T.bands ⊕ Fin T.annuli} {t : ℝ} (ht : (t, (0 : ℝ)) ∈ T.strip c) :
    T.edge c t = T.sheet c (t, 0) := T.surf_eq ht

/-- The edge of an annulus is a closed curve. -/
theorem periodic_edge (j : Fin T.annuli) : Function.Periodic (T.edge (.inr j)) 1 := by
  intro t
  rw [T.edge_eq (T.mem_strip_inr j _), T.edge_eq (T.mem_strip_inr j _)]
  simp [sheet, mul_add]

/-- The velocity of the edge of an annulus is periodic. -/
theorem periodic_deriv_edge (j : Fin T.annuli) :
    Function.Periodic (deriv (T.edge (.inr j))) 1 := fun t => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f t) (funext (T.periodic_edge j))

/-- The side vectors of an annulus are periodic. -/
theorem periodic_side (j : Fin T.annuli) : Function.Periodic (T.side (.inr j)) 1 := by
  intro t
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => T.surf (.inr j) (p + (1, 0)))
      ((fderiv ℝ (T.surf (.inr j)) ((t, 0) + (1, 0))).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
      (t, 0) :=
    (((T.contDiff_surf (.inr j)).differentiable (by simp)) _).hasFDerivAt.comp (t, (0 : ℝ))
      ((hasFDerivAt_id _).add_const _)
  have h2 := T.fderiv_surf_eq (T.mem_strip_inr j t) h1.hasFDerivWithinAt (by
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [T.surf_eq (show p + (1, 0) ∈ T.strip (.inr j) from ⟨mem_univ _, by simpa using hp.2⟩)]
    simp [sheet, mul_add])
  rw [side, side, h2]
  simp

/-- Distinct parameters give distinct points, except that the angle on an annulus counts up to full
turns. -/
theorem sheet_injective {c c' : Fin T.bands ⊕ Fin T.annuli} {p p' : ℝ × ℝ} (hp : p ∈ T.strip c)
    (hp' : p' ∈ T.strip c') (h : T.sheet c p = T.sheet c' p') :
    c = c' ∧ p.2 = p'.2 ∧ ∃ n : ℤ, p.1 = p'.1 + n ∧ (n = 0 ∨ c.isRight = true) := by
  rcases c with b | j <;> rcases c' with b' | j' <;>
    have h1 := T.isEmbedding.injective h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h1
  · obtain ⟨rfl, h2, h3⟩ := h1
    rw [projIcc_of_mem zero_le_one hp.1, projIcc_of_mem zero_le_one hp'.1] at h2
    rw [projIcc_of_mem zero_le_one hp.2, projIcc_of_mem zero_le_one hp'.2] at h3
    exact ⟨rfl, congrArg Subtype.val h3, 0, by simpa using h2, Or.inl rfl⟩
  · obtain ⟨rfl, h2, h3⟩ := h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    rw [projIcc_of_mem zero_le_one hp.2, projIcc_of_mem zero_le_one hp'.2] at h3
    refine ⟨rfl, congrArg Subtype.val h3, m, ?_, Or.inr rfl⟩
    have := Real.two_pi_pos.ne'
    field_simp at hm
    linarith

/-- Except for the two ends of an annulus, distinct parameters give distinct points of the
edges. -/
theorem edge_injective {c c' : Fin T.bands ⊕ Fin T.annuli} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : T.edge c t = T.edge c' t') :
    c = c' ∧ (t = t' ∨ c.isRight = true ∧ |t - t'| = 1) := by
  have hm := fun c {t : ℝ} ht => T.mem_strip_of_mem (c := c) (p := (t, 0)) ht ⟨le_rfl, zero_le_one⟩
  rw [T.edge_eq (hm c ht), T.edge_eq (hm c' ht')] at h
  obtain ⟨h1, -, n, h2, h3⟩ := T.sheet_injective (hm c ht) (hm c' ht') h
  replace h2 : t = t' + n := h2
  refine ⟨h1, or_iff_not_imp_left.2 fun h4 => ?_⟩
  have h5 : n ≠ 0 := fun h5 => h4 (by rw [h2, h5]; simp)
  refine ⟨h3.resolve_left h5, ?_⟩
  have h6 : |(n : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  have h7 : |n| = 1 := le_antisymm (by exact_mod_cast h6) (Int.one_le_abs h5)
  rw [h2, add_sub_cancel_left]
  exact_mod_cast h7

/-- The edges lie strictly between the levels, except for the ends of the bands. -/
theorem edge_height {c : Fin T.bands ⊕ Fin T.annuli} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.edge c t).2.2 ∈ Ioo (0 : ℝ) 1 ∨ c.isLeft = true ∧ ∃ e, t = level e := by
  rw [T.edge_eq (T.mem_strip_of_mem ht ⟨le_rfl, zero_le_one⟩)]
  rcases c with b | j
  · refine (T.mem_Ioo _).imp_right ?_
    rintro ⟨b', e, s, h⟩
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    refine ⟨rfl, e, ?_⟩
    have h1 := congrArg Subtype.val h.2.1
    rw [projIcc_of_mem zero_le_one ht] at h1
    cases e <;> simpa [level] using h1
  · refine (T.mem_Ioo _).imp_right ?_
    rintro ⟨b', e, s, h⟩
    cases h

/-! ### The edge figure -/

/-- The edge figure of a ribbon tangle: the points of the edges of its components with the positive
multiples of the velocity there, the vectors that point into the component, and the colour. -/
def edgeFigure : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Lab) :=
  {z | ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ r : ℝ,
    z = (T.edge c t, x • deriv (T.edge c) t, y • T.side c t + r • deriv (T.edge c) t, T.label c)}

/-- The edges lie in the slab. -/
theorem height_mem_of_mem_edgeFigure {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Lab}
    (hz : z ∈ T.edgeFigure) : z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨c, t, ht, x, hx, y, hy, r, rfl⟩ := hz
  rw [T.edge_eq (T.mem_strip_of_mem ht ⟨le_rfl, zero_le_one⟩)]
  rcases c with b | j <;> exact T.mem_Icc _

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
