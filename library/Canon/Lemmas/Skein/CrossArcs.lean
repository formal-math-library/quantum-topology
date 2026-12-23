import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Skein.SimpleMulticurveClass
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Two arcs which cross, and the cross in the plane

* Two arcs which do not meet themselves and meet each other transversely away from the marked
  points form a transverse multicurve with at most one strand of each at a point.
* In the plane with all points marked but those of the open cross on the two axes, the segments
  of the cross are such arcs.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.CrossArcs

open HomotopicMulticurves

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

section Pair

variable {c d : MarkedCurve I S M}

open Classical in
/-- A member of a pair of curves is one of the two. -/
theorem eq_or_eq_of_pair (x : ({c, d} : Multiset (MarkedCurve I S M))) : x.1 = c ∨ x.1 = d :=
  (Multiset.mem_cons.1 (Multiset.coe_mem (x := x))).imp_right Multiset.mem_singleton.1

open Classical in
/-- The strands at one point of a pair of arcs which do not meet themselves lie on different
curves. -/
theorem injOn_strands_pair (hc : c.loop = false) (hd : d.loop = false) (hcd : c ≠ d)
    (hic : InjOn c.toFun (Icc 0 1)) (hid : InjOn d.toFun (Icc 0 1)) (p : S) :
    InjOn (fun a : ({c, d} : Multiset (MarkedCurve I S M)) × ℝ => a.1.1)
      (multicurveStrands {c, d} p) := by
  intro a ha b hb h
  simp only at h
  refine Prod.ext (PlaneMarkedCurve.coe_injective_of_nodup (by simp [hcd]) h) ?_
  have he : a.1.1.toFun a.2 = b.1.1.toFun b.2 := ha.2.trans hb.2.symm
  have ha' := ha.1
  have hb' := hb.1
  rw [← h] at he hb'
  rcases eq_or_eq_of_pair a.1 with e | e
  · rw [e, hc] at ha' hb'
    rw [e] at he
    exact hic ha' hb' he
  · rw [e, hd] at ha' hb'
    rw [e] at he
    exact hid ha' hb' he

open Classical in
/-- Two arcs which do not meet themselves, and meet each other only at points which are not
marked and with different tangent lines, form a transverse multicurve. -/
theorem isTransverseMulticurve_pair (hc : c.loop = false) (hd : d.loop = false) (hcd : c ≠ d)
    (hic : InjOn c.toFun (Icc 0 1)) (hid : InjOn d.toFun (Icc 0 1))
    (hmeet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, c.toFun t = d.toFun u →
      c.toFun t ∉ M ∧ Submodule.span ℝ {c.outward t} ≠ Submodule.span ℝ {d.outward u}) :
    IsTransverseMulticurve ({c, d} : Multiset (MarkedCurve I S M)) := by
  intro p
  have hinj := injOn_strands_pair hc hd hcd hic hid p
  refine ⟨fun s hs s' hs' hne => ?_, fun _ => ?_⟩
  · have hdiff : s.1.1 ≠ s'.1.1 := fun h => hne (hinj hs hs' h)
    have key : ∀ {x y : MarkedCurve I S M} {t u : ℝ}, x = c → y = d →
        t ∈ MarkedCurve.params x.loop → u ∈ MarkedCurve.params y.loop →
        x.toFun t = p → y.toFun u = p → p ∉ M ∧
          Submodule.span ℝ {x.outward t} ≠ Submodule.span ℝ {y.outward u} := by
      intro x y t u hx hy ht hu htp hup
      subst hx hy
      rw [hc] at ht
      rw [hd] at hu
      have h := hmeet t ht u hu (htp.trans hup.symm)
      rw [htp] at h
      exact h
    have h : p ∉ M ∧ Submodule.span ℝ {s.1.1.outward s.2} ≠
        Submodule.span ℝ {s'.1.1.outward s'.2} := by
      rcases eq_or_eq_of_pair s.1 with e | e <;> rcases eq_or_eq_of_pair s'.1 with e' | e'
      · exact absurd (e.trans e'.symm) hdiff
      · exact key e e' hs.1 hs'.1 hs.2 hs'.2
      · exact ⟨(key e' e hs'.1 hs.1 hs'.2 hs.2).1, (key e' e hs'.1 hs.1 hs'.2 hs.2).2.symm⟩
      · exact absurd (e.trans e'.symm) hdiff
    exact ⟨fun hp => absurd hp h.1, fun _ => h.2⟩
  · exact le_trans (encard_le_encard_of_injOn (t := ({c, d} : Set _))
      (fun s _ => eq_or_eq_of_pair s.1) hinj) (le_of_eq (encard_pair hcd))

end Pair

section Cross

attribute [local instance] Complex.finrank_real_complex_fact

/-- The open cross on the two axes. -/
def cross : Set ℂ := {z | (z.im = 0 ∧ |z.re| < 1) ∨ (z.re = 0 ∧ |z.im| < 1)}

/-- The velocity of a segment. -/
theorem deriv_segment (w : ℂ) (t : ℝ) :
    deriv (fun t : ℝ => (Complex.ofRealCLM (2 * t - 1)) * w) t = (2 : ℂ) * w := by
  have h := (((hasDerivAt_id t).const_mul 2).sub_const 1).ofReal_comp.mul_const w
  simpa using h.deriv

/-- The segment of the cross along a unit vector `w`, from `-w` to `w`. -/
def crossArc (w : ℂ) (hw : w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I) :
    MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ :=
  PlaneMarkedCurve.arc crossᶜ (fun t : ℝ => (Complex.ofRealCLM (2 * t - 1)) * w)
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      contDiff_const)
    (fun t _ => by
      rw [deriv_segment]
      rcases hw with rfl | rfl | rfl | rfl <;> simp)
    (by rcases hw with rfl | rfl | rfl | rfl <;> norm_num [cross])
    (by rcases hw with rfl | rfl | rfl | rfl <;> norm_num [cross])
    (fun t ht => by
      have h : |2 * t - 1| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [notMem_compl_iff]
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨by simp, by simpa using h⟩
      · exact Or.inl ⟨by simp, by simpa [abs_neg, abs_sub_comm] using h⟩
      · exact Or.inr ⟨by simp, by simpa using h⟩
      · exact Or.inr ⟨by simp, by simpa [abs_neg, abs_sub_comm] using h⟩)

variable {w : ℂ} {hw : w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I}

/-- The points of a segment of the cross. -/
theorem crossArc_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (crossArc w hw).toFun t = ((2 * t - 1 : ℝ) : ℂ) * w :=
  PlaneMarkedCurve.arc_toFun_of_mem ht

/-- A segment of the cross does not meet itself. -/
theorem injOn_crossArc : InjOn (crossArc w hw).toFun (Icc 0 1) := by
  intro t ht u hu h
  rw [crossArc_apply ht, crossArc_apply hu] at h
  have hw0 : w ≠ 0 := by rcases hw with rfl | rfl | rfl | rfl <;> simp
  have := Complex.ofReal_inj.1 (mul_right_cancel₀ hw0 h)
  linarith

/-- The tangent line of a segment of the cross. -/
theorem span_outward_crossArc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Submodule.span ℝ {(crossArc w hw).outward t} = Submodule.span ℝ {(2 : ℂ) * w} := by
  have h : (crossArc w hw).outward t =
      if t = 1 then -((2 : ℂ) * w) else (2 : ℂ) * w := by
    have key := PlaneMarkedCurve.mfderivWithin_of_arc_eq (c := crossArc w hw)
      (γ := fun t : ℝ => (Complex.ofRealCLM (2 * t - 1)) * w) rfl
      (fun u hu => PlaneMarkedCurve.arc_toFun_of_mem hu)
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
        contDiff_const) ht
    rw [deriv_segment] at key
    by_cases h1 : t = 1
    · exact (if_pos h1).trans ((congrArg (fun v : ℂ => -v) key).trans (if_pos h1).symm)
    · exact (if_neg h1).trans (key.trans (if_neg h1).symm)
  rw [h]
  split_ifs
  · rw [← neg_one_smul ℝ ((2 : ℂ) * w)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  · rfl

/-- The horizontal segment, in either direction, and the vertical one cross transversely. -/
theorem transverse_crossArc {v : ℂ} {hv : v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I}
    (hv' : v.im = 0) :
    crossArc v hv ≠ crossArc Complex.I (by simp) ∧ IsTransverseMulticurve
      ({crossArc v hv, crossArc Complex.I (by simp)} :
        Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)) := by
  have hv0 : v.re ≠ 0 := by rcases hv with rfl | rfl | rfl | rfl <;> simp at hv' ⊢
  have hne : crossArc v hv ≠ crossArc Complex.I (by simp) := fun e => by
    have h := congrArg (fun x : MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ => (x.toFun 0).re) e
    simp only [crossArc_apply (left_mem_Icc.2 zero_le_one)] at h
    simp at h
    exact hv0 h
  refine ⟨hne, isTransverseMulticurve_pair rfl rfl hne injOn_crossArc injOn_crossArc
    fun t ht u hu he => ⟨?_, ?_⟩⟩
  · rw [crossArc_apply ht, crossArc_apply hu] at he
    have h1 := congrArg Complex.re he
    simp [hv', hv0] at h1
    rw [crossArc_apply ht, notMem_compl_iff, show (2 * t - 1 : ℝ) = 0 by linarith]
    left
    norm_num
  · rw [span_outward_crossArc ht, span_outward_crossArc hu]
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_span_singleton_self ((2 : ℂ) * v))
    have := congrArg Complex.re ha
    simp at this
    exact hv0 this

/-- The point `1` or `i`. -/
def cornerTip (b : Bool) : ℂ := if b then 1 else Complex.I

/-- The marked points `0`, `1` and `i`. -/
def cornerMarked : Set ℂ := {0, 1, Complex.I}

/-- An interior point of a segment from `0` to `1` or `i` is not one of those three. -/
theorem corner_notMem (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Complex.ofRealCLM t * cornerTip b ∉ cornerMarked := by
  intro h
  simp only [cornerMarked, mem_insert_iff, mem_singleton_iff] at h
  cases b <;> rcases h with h | h | h <;>
    simp [cornerTip, Complex.ext_iff] at h <;> linarith [ht.1, ht.2]

/-- The velocity of such a segment. -/
theorem deriv_corner (b : Bool) (t : ℝ) :
    deriv (fun t : ℝ => Complex.ofRealCLM t * cornerTip b) t = cornerTip b := by
  have h := (hasDerivAt_id t).ofReal_comp.mul_const (cornerTip b)
  simpa using h.deriv

/-- The segments from `0` to `1` and from `0` to `i`. -/
def cornerArc (b : Bool) : MarkedCurve 𝓘(ℝ, ℂ) ℂ cornerMarked :=
  PlaneMarkedCurve.arc cornerMarked (fun t : ℝ => Complex.ofRealCLM t * cornerTip b)
    ((Complex.ofRealCLM.contDiff.comp contDiff_id).mul contDiff_const)
    (fun t _ => by rw [deriv_corner]; cases b <;> simp [cornerTip])
    (by simp [cornerMarked]) (by cases b <;> simp [cornerMarked, cornerTip])
    fun t ht => corner_notMem b ht

/-- The points of such a segment. -/
theorem cornerArc_apply (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (cornerArc b).toFun t = (t : ℂ) * cornerTip b :=
  PlaneMarkedCurve.arc_toFun_of_mem ht

/-- The two segments meet only at `0`. -/
theorem eq_zero_of_cornerArc_eq {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : (cornerArc true).toFun t = (cornerArc false).toFun u) : t = 0 ∧ u = 0 := by
  rw [cornerArc_apply _ ht, cornerArc_apply _ hu] at h
  simp [cornerTip, Complex.ext_iff] at h
  exact ⟨h.1, h.2.symm⟩

/-- A segment does not meet itself. -/
theorem injOn_cornerArc (b : Bool) : InjOn (cornerArc b).toFun (Icc 0 1) := by
  intro t ht u hu h
  rw [cornerArc_apply b ht, cornerArc_apply b hu] at h
  exact Complex.ofReal_inj.1 (mul_right_cancel₀ (by cases b <;> simp [cornerTip]) h)

/-- The two segments are different. -/
theorem cornerArc_ne : cornerArc true ≠ cornerArc false := fun e => by
  have h := congrArg (fun c : MarkedCurve 𝓘(ℝ, ℂ) ℂ cornerMarked => c.toFun 1) e
  simp only [cornerArc_apply _ (right_mem_Icc.2 zero_le_one)] at h
  simp [cornerTip, Complex.ext_iff] at h

/-- The vector along which a segment leaves. -/
theorem outward_cornerArc (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (cornerArc b).outward t = if t = 1 then -cornerTip b else cornerTip b := by
  have key := PlaneMarkedCurve.mfderivWithin_of_arc_eq (c := cornerArc b)
    (γ := fun t : ℝ => Complex.ofRealCLM t * cornerTip b) rfl
    (fun u hu => PlaneMarkedCurve.arc_toFun_of_mem hu)
    ((Complex.ofRealCLM.contDiff.comp contDiff_id).mul contDiff_const) ht
  rw [deriv_corner] at key
  by_cases h1 : t = 1
  · exact (if_pos h1).trans ((congrArg (fun v : ℂ => -v) key).trans (if_pos h1).symm)
  · exact (if_neg h1).trans (key.trans (if_neg h1).symm)

/-- The two segments form a transverse multicurve. -/
theorem transverse_corner :
    IsTransverseMulticurve
      ({cornerArc true, cornerArc false} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ cornerMarked)) := by
  intro p
  have hinj := injOn_strands_pair rfl rfl cornerArc_ne (injOn_cornerArc _) (injOn_cornerArc _) p
  refine ⟨fun s hs s' hs' hne => ?_, fun _ => le_trans (encard_le_encard_of_injOn
    (t := ({cornerArc true, cornerArc false} : Set _)) (fun s _ => eq_or_eq_of_pair s.1) hinj)
    (le_of_eq (encard_pair cornerArc_ne))⟩
  have key : ∀ {x y : MarkedCurve 𝓘(ℝ, ℂ) ℂ cornerMarked} {t u : ℝ}, x = cornerArc true →
      y = cornerArc false → t ∈ MarkedCurve.params x.loop → u ∈ MarkedCurve.params y.loop →
      x.toFun t = p → y.toFun u = p →
      p ∈ cornerMarked ∧ x.outward t = 1 ∧ y.outward u = Complex.I := by
    intro x y t u hx hy ht hu htp hup
    subst hx hy
    obtain ⟨rfl, rfl⟩ := eq_zero_of_cornerArc_eq ht hu (htp.trans hup.symm)
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    rw [cornerArc_apply _ h0] at htp
    exact ⟨by rw [← htp]; simp [cornerMarked],
      by rw [outward_cornerArc _ h0]; simp [cornerTip],
      by rw [outward_cornerArc _ h0]; simp [cornerTip]⟩
  have hray : ∀ {a b : ℂ}, a = 1 → b = Complex.I → ¬SameRay ℝ a b := by
    intro a b ha hb h
    subst ha hb
    obtain ⟨r, hr, hr'⟩ := h.exists_pos_left one_ne_zero Complex.I_ne_zero
    have := congrArg Complex.im hr'
    simp at this
  have hdiff : s.1.1 ≠ s'.1.1 := fun h => hne (hinj hs hs' h)
  rcases eq_or_eq_of_pair s.1 with e | e <;> rcases eq_or_eq_of_pair s'.1 with e' | e'
  · exact absurd (e.trans e'.symm) hdiff
  · obtain ⟨hp, h1, h2⟩ := key e e' hs.1 hs'.1 hs.2 hs'.2
    exact ⟨fun _ => hray h1 h2, fun h => absurd hp h⟩
  · obtain ⟨hp, h1, h2⟩ := key e' e hs'.1 hs.1 hs'.2 hs.2
    exact ⟨fun _ h => hray h1 h2 h.symm, fun h => absurd hp h⟩
  · exact absurd (e.trans e'.symm) hdiff

end Cross

end

end Skein.CrossArcs
