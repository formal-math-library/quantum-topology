/-
Two arcs from a marked point which swap their order by crossing once.
-/
import Canon.Lemmas.Skein.CrossArcs

/-!
# Arcs from a marked point in either order

The points of the closed left half-plane and the two points `1 ± i` are marked.  For a number `r`
the arcs `t ↦ t ± i t (1 - 2 r + 2 r t)` join `0` to `1 ± i`.  For `r < 1 / 2` they meet only at
`0`; for `r = 1` they leave `0` in the reverse order and cross once, at `1 / 2`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.SwappedEnds

open HomotopicMulticurves

noncomputable section

open Classical in
/-- The bijection between two pairs which sends first to first and second to second. -/
theorem exists_equiv_pair {α β : Type*} {a b : α} {a' b' : β} (h : a ≠ b) (h' : a' ≠ b') :
    ∃ e : ({a, b} : Multiset α) ≃ ({a', b'} : Multiset β),
      ∀ x, (e x).1 = if x.1 = a then a' else b' := by
  have hor : ∀ x : ({a, b} : Multiset α), x.1 = a ∨ x.1 = b := fun x =>
    (Multiset.mem_cons.1 (Multiset.coe_mem (x := x))).imp_right Multiset.mem_singleton.1
  have hor' : ∀ x : ({a', b'} : Multiset β), x.1 = a' ∨ x.1 = b' := fun x =>
    (Multiset.mem_cons.1 (Multiset.coe_mem (x := x))).imp_right Multiset.mem_singleton.1
  obtain ⟨x', hx'⟩ := PlaneMarkedCurve.exists_coe_eq (Multiset.mem_cons_self a' ({b'} : Multiset β))
  obtain ⟨y', hy'⟩ := PlaneMarkedCurve.exists_coe_eq
    (Multiset.mem_cons_of_mem (b := a') (Multiset.mem_singleton_self b'))
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (Multiset.mem_cons_self a ({b} : Multiset α))
  obtain ⟨y, hy⟩ := PlaneMarkedCurve.exists_coe_eq
    (Multiset.mem_cons_of_mem (b := a) (Multiset.mem_singleton_self b))
  have hc := PlaneMarkedCurve.coe_injective_of_nodup (m := ({a, b} : Multiset α)) (by simp [h])
  have hc' := PlaneMarkedCurve.coe_injective_of_nodup (m := ({a', b'} : Multiset β)) (by simp [h'])
  let g : ({a, b} : Multiset α) → ({a', b'} : Multiset β) := fun z => if z.1 = a then x' else y'
  refine ⟨Equiv.ofBijective g ⟨fun u v huv => hc ?_, fun z => ?_⟩, fun z => ?_⟩
  · show u.1 = v.1
    have e := congrArg (fun w : ({a', b'} : Multiset β) => w.1) huv
    rcases hor u with hu | hu <;> rcases hor v with hv | hv <;>
      simp [g, hu, hv, hx', hy', h', h'.symm, h.symm] at e ⊢
  · rcases hor' z with hz | hz
    · exact ⟨x, hc' (by simp [g, hx, hx', hz])⟩
    · exact ⟨y, hc' (by simp [g, hy, hy', hz, h.symm])⟩
  · show (g z).1 = _
    simp only [g]
    split_ifs <;> assumption

attribute [local instance] Complex.finrank_real_complex_fact

/-- The marked points. -/
def swapMarked : Set ℂ := {z | z.re ≤ 0 ∨ (z.re = 1 ∧ |z.im| = 1)}

/-- The side on which an arc ends. -/
def endSide (first : Bool) : ℝ := if first then 1 else -1

/-- The path of an arc. -/
def swapPath (r : ℝ) (first : Bool) (t : ℝ) : ℂ :=
  (t : ℂ) + ((endSide first * (t * (1 - 2 * r + 2 * r * t)) : ℝ) : ℂ) * Complex.I

/-- The coordinates of a point of an arc. -/
theorem re_im_swapPath (r : ℝ) (first : Bool) (t : ℝ) :
    (swapPath r first t).re = t ∧
      (swapPath r first t).im = endSide first * (t * (1 - 2 * r + 2 * r * t)) := by
  simp [swapPath]

/-- The velocity of an arc. -/
theorem hasDerivAt_swapPath (r : ℝ) (first : Bool) (t : ℝ) :
    HasDerivAt (swapPath r first)
      (1 + ((endSide first * (1 - 2 * r + 4 * r * t) : ℝ) : ℂ) * Complex.I) t := by
  have h2 : HasDerivAt (fun t : ℝ => endSide first * (t * (1 - 2 * r + 2 * r * t)))
      (endSide first * (1 - 2 * r + 4 * r * t)) t :=
    (((hasDerivAt_id' t).mul (((hasDerivAt_id' t).const_mul (2 * r)).const_add
      (1 - 2 * r))).const_mul (endSide first)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  exact h1.add (h2.ofReal_comp.mul_const Complex.I)

/-- The arcs depend smoothly on the number and the parameter together. -/
theorem contDiff_swapPath_uncurry (first : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => swapPath p.1 first p.2 :=
  (Complex.ofRealCLM.contDiff.comp contDiff_snd).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.mul
      ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).add
        ((contDiff_const.mul contDiff_fst).mul contDiff_snd))))).mul contDiff_const)

/-- The path is smooth. -/
theorem contDiff_swapPath (r : ℝ) (first : Bool) : ContDiff ℝ ∞ (swapPath r first) :=
  (contDiff_swapPath_uncurry first).comp (contDiff_const.prodMk contDiff_id)

/-- An arc. -/
def swapArc (r : ℝ) (first : Bool) : MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked :=
  PlaneMarkedCurve.arc swapMarked (swapPath r first) (contDiff_swapPath r first)
    (fun t _ h => by
      have := congrArg Complex.re h
      simp [(hasDerivAt_swapPath r first t).deriv] at this)
    (Or.inl (by rw [(re_im_swapPath r first 0).1]))
    (Or.inr ⟨(re_im_swapPath r first 1).1, by
      rw [(re_im_swapPath r first 1).2]; cases first <;> simp [endSide]⟩)
    (fun t ht h => by
      rcases h with h | h <;> rw [(re_im_swapPath r first t).1] at h <;> linarith [ht.1, ht.2])

/-- The points of an arc. -/
theorem swapArc_apply (r : ℝ) (first : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (swapArc r first).toFun t = swapPath r first t :=
  PlaneMarkedCurve.arc_toFun_of_mem ht

/-- An arc starts at `0` and ends at `1 ± i`. -/
theorem swapArc_ends (r : ℝ) (first : Bool) : (swapArc r first).toFun 0 = 0 ∧
    (swapArc r first).toFun 1 = 1 + (endSide first : ℂ) * Complex.I := by
  rw [swapArc_apply _ _ (left_mem_Icc.2 zero_le_one),
    swapArc_apply _ _ (right_mem_Icc.2 zero_le_one)]
  simp [swapPath]

/-- The vector along which an arc leaves. -/
theorem outward_swapArc (r : ℝ) (first : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (swapArc r first).outward t = if t = 1
      then -(1 + ((endSide first * (1 - 2 * r + 4 * r * t) : ℝ) : ℂ) * Complex.I)
      else 1 + ((endSide first * (1 - 2 * r + 4 * r * t) : ℝ) : ℂ) * Complex.I := by
  have key := PlaneMarkedCurve.mfderivWithin_of_arc_eq (c := swapArc r first)
    (γ := swapPath r first) rfl (fun u hu => PlaneMarkedCurve.arc_toFun_of_mem hu)
    (contDiff_swapPath r first) ht
  rw [(hasDerivAt_swapPath r first t).deriv] at key
  by_cases h1 : t = 1
  · exact (if_pos h1).trans ((congrArg (fun v : ℂ => -v) key).trans (if_pos h1).symm)
  · exact (if_neg h1).trans (key.trans (if_neg h1).symm)

/-- An arc does not meet itself. -/
theorem injOn_swapArc (r : ℝ) (first : Bool) : InjOn (swapArc r first).toFun (Icc 0 1) := by
  intro t ht u hu h
  rw [swapArc_apply _ _ ht, swapArc_apply _ _ hu] at h
  simpa [(re_im_swapPath r first t).1, (re_im_swapPath r first u).1] using congrArg Complex.re h

/-- The two arcs are different. -/
theorem swapArc_ne (r : ℝ) : swapArc r true ≠ swapArc r false := fun e => by
  have h := congrArg (fun c : MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked => c.toFun 1) e
  simp only [(swapArc_ends r _).2] at h
  simp [endSide, Complex.ext_iff] at h
  norm_num at h

/-- The two arcs meet at `0` and where the factor vanishes. -/
theorem eq_of_swapArc_eq (r : ℝ) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : (swapArc r true).toFun t = (swapArc r false).toFun u) :
    t = u ∧ (t = 0 ∨ 1 - 2 * r + 2 * r * t = 0) := by
  rw [swapArc_apply _ _ ht, swapArc_apply _ _ hu] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [(re_im_swapPath r _ _).1, (re_im_swapPath r _ _).2, endSide] at hre him
  subst hre
  refine ⟨rfl, ?_⟩
  simpa using (mul_eq_zero.1 (show t * (1 - 2 * r + 2 * r * t) = 0 by simp at him; linarith))

/-- Two vectors `1 + a i` and `1 + b i` with `a ≠ b` span different lines and different rays. -/
theorem slope_ne {a b : ℝ} (hab : a ≠ b) :
    Submodule.span ℝ {(1 : ℂ) + (a : ℂ) * Complex.I} ≠
        Submodule.span ℝ {(1 : ℂ) + (b : ℂ) * Complex.I} ∧
      ¬SameRay ℝ ((1 : ℂ) + (a : ℂ) * Complex.I) ((1 : ℂ) + (b : ℂ) * Complex.I) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_span_singleton_self ((1 : ℂ) + (a : ℂ) * Complex.I))
    simp [Complex.ext_iff] at hc
    obtain ⟨rfl, hc⟩ := hc
    exact hab (by linarith)
  · obtain ⟨c, -, hc⟩ := h.exists_nonneg_left (fun e => by simp [Complex.ext_iff] at e)
    simp [Complex.ext_iff] at hc
    obtain ⟨rfl, hc⟩ := hc
    exact hab (by linarith)

open Classical in
/-- Before the swap, and after it, the two arcs form a transverse multicurve. -/
theorem transverse_swap {r : ℝ} (hr : r < 1 / 2 ∨ r = 1) :
    IsTransverseMulticurve
      ({swapArc r true, swapArc r false} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked)) := by
  intro p
  have hinj := CrossArcs.injOn_strands_pair rfl rfl (swapArc_ne r) (injOn_swapArc _ _)
    (injOn_swapArc _ _) p
  refine ⟨fun s hs s' hs' hne => ?_, fun _ => le_trans (encard_le_encard_of_injOn
    (t := ({swapArc r true, swapArc r false} : Set _))
    (fun s _ => CrossArcs.eq_or_eq_of_pair s.1) hinj) (le_of_eq (encard_pair (swapArc_ne r)))⟩
  have key : ∀ {x y : MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked} {t u : ℝ},
      x = swapArc r true → y = swapArc r false → t ∈ MarkedCurve.params x.loop →
      u ∈ MarkedCurve.params y.loop → x.toFun t = p → y.toFun u = p →
      Submodule.span ℝ {x.outward t} ≠ Submodule.span ℝ {y.outward u} ∧
        ¬SameRay ℝ (x.outward t) (y.outward u) := by
    intro x y t u hx hy ht hu htp hup
    subst hx hy
    obtain ⟨rfl, h0⟩ := eq_of_swapArc_eq r ht hu (htp.trans hup.symm)
    have ht1 : t ≠ 1 := by
      rintro rfl
      rcases h0 with h | h
      · exact one_ne_zero h
      · linarith
    rw [outward_swapArc _ _ ht, outward_swapArc _ _ hu, if_neg ht1, if_neg ht1]
    refine slope_ne fun h => ?_
    simp [endSide] at h
    rcases h0 with rfl | h0
    · rcases hr with hr | hr <;> linarith
    · rcases hr with hr | rfl
      · nlinarith [ht.1, ht.2]
      · linarith
  have hdiff : s.1.1 ≠ s'.1.1 := fun h => hne (hinj hs hs' h)
  rcases CrossArcs.eq_or_eq_of_pair s.1 with e | e <;>
    rcases CrossArcs.eq_or_eq_of_pair s'.1 with e' | e'
  · exact absurd (e.trans e'.symm) hdiff
  · exact ⟨fun _ => (key e e' hs.1 hs'.1 hs.2 hs'.2).2, fun _ => (key e e' hs.1 hs'.1 hs.2 hs'.2).1⟩
  · obtain ⟨h1, h2⟩ := key e' e hs'.1 hs.1 hs'.2 hs.2
    exact ⟨fun _ h => h2 h.symm, fun _ => h1.symm⟩
  · exact absurd (e.trans e'.symm) hdiff

open Classical in
/-- For `r < 1 / 2` the two arcs form a simple multicurve. -/
theorem simple_swap {r : ℝ} (hr : r < 1 / 2) :
    IsSimpleMulticurve
      ({swapArc r true, swapArc r false} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked)) := by
  refine ⟨transverse_swap (Or.inl hr), fun p hp s hs s' hs' => ?_, fun c hc => ?_⟩
  · have hinj := CrossArcs.injOn_strands_pair rfl rfl (swapArc_ne r) (injOn_swapArc _ _)
      (injOn_swapArc _ _) p
    refine hinj hs hs' ?_
    have key : ∀ {x y : MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked} {t u : ℝ},
        x = swapArc r true → y = swapArc r false → t ∈ MarkedCurve.params x.loop →
        u ∈ MarkedCurve.params y.loop → x.toFun t = p → y.toFun u = p → False := by
      intro x y t u hx hy ht hu htp hup
      subst hx hy
      obtain ⟨-, rfl | h0⟩ := eq_of_swapArc_eq r ht hu (htp.trans hup.symm)
      · exact hp (htp ▸ (swapArc_ends r true).1 ▸ Or.inl le_rfl)
      · rcases le_or_gt r 0 with h | h <;> nlinarith [ht.1, ht.2]
    rcases CrossArcs.eq_or_eq_of_pair s.1 with e | e <;>
      rcases CrossArcs.eq_or_eq_of_pair s'.1 with e' | e'
    · exact e.trans e'.symm
    · exact (key e e' hs.1 hs'.1 hs.2 hs'.2).elim
    · exact (key e' e hs'.1 hs.1 hs'.2 hs.2).elim
    · exact e.trans e'.symm
  · obtain ⟨first, rfl⟩ : ∃ first, c = swapArc r first := by
      rcases Multiset.mem_cons.1 hc with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, Multiset.mem_singleton.1 h⟩
    refine ⟨fun h => Bool.false_ne_true h.1, fun h => ?_⟩
    have := congrArg Complex.re h.2.2.1
    rw [(swapArc_ends r first).1, (swapArc_ends r first).2] at this
    simp at this

/-- The arcs with the numbers from `r` to `r'` form a homotopy of curves. -/
theorem isRegularHomotopy_swap (r r' : ℝ) (first : Bool) :
    MarkedCurve.IsRegularHomotopy fun s : unitInterval => swapArc (r + s * (r' - r)) first := by
  refine ⟨fun _ => rfl, ?_, fun _ s => ?_⟩
  · rw [show (swapArc (r + ((0 : unitInterval) : ℝ) * (r' - r)) first).loop = false from rfl,
      PlaneMarkedCurve.domain_false, contMDiffOn_iff_contDiffOn]
    have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (r + p.1 * (r' - r), p.2) :=
      (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
    refine ((contDiff_swapPath_uncurry first).comp hg).contDiffOn.congr ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    simp only [Function.comp_apply]
    rw [swapArc_apply _ _ ht, projIcc_of_mem _ hs]
  · simp only [(swapArc_ends _ first).1, (swapArc_ends _ first).2, and_self]

end

end Skein.SwappedEnds
