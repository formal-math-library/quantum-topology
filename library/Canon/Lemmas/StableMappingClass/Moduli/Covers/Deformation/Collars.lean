/-
Deformations from an embedding of a core and collars round the branches.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Cut

/-!
# Deformations from a core and collars

Remove from `C` the open discs of radius `r` of coordinates at the branches.  If the rest is
embedded in `D` and each rim bounds a collar in `D`, the two collars of a node ending in one node
or in one circle, then squeezing the collars is a deformation of `D` onto `C`.

## Main results

* `StableMappingClass.Moduli.isDeformationWithin_of_collars`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- The direction of a nonzero number. -/
def circleDirection (w : {w : ℂ // w ≠ 0}) : Circle :=
  ⟨w.1 / ‖w.1‖, by simp [Submonoid.unitSphere, norm_ne_zero_iff.2 w.2]⟩

/-- The direction depends continuously on the number. -/
theorem continuous_circleDirection : Continuous circleDirection :=
  (continuous_subtype_val.div₀ (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    fun w => by simpa using w.2).subtype_mk _

/-- The direction of a positive multiple of a point of the circle is that point. -/
theorem circleDirection_mul {a : ℝ} (ha : 0 < a) (ζ : Circle) (h : (a : ℂ) * ζ ≠ 0) :
    circleDirection ⟨(a : ℂ) * ζ, h⟩ = ζ := by
  apply Subtype.ext
  change (a : ℂ) * ζ / ((‖(a : ℂ) * (ζ : ℂ)‖ : ℝ) : ℂ) = ζ
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le,
    mul_div_assoc, mul_div_cancel₀ _ (by exact_mod_cast ha.ne')]

/-- **Deformations from collars.**  The map `h` embeds the core of `C`, `E p` is the collar of
the branch `p`, its end `s = 1` on the rim; collars meet only in their ends `s = 0`, which form
one node or one circle for each node of `C`.  Then `D` deforms onto `C`. -/
theorem isDeformationWithin_of_collars {C D : StableNodalCurve g n}
    {z : Fin C.nodes × Bool → OpenPartialHomeomorph C.carrier ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ∀ p, (toNodalCurve C).branch p ∈ (z p).source ∧ z p ((toNodalCurve C).branch p) = 0)
    (htarget : ∀ p, closedBall 0 r ⊆ (z p).target)
    (hdisj : Pairwise (Disjoint on fun p => (z p).symm '' closedBall 0 r))
    {h : C.carrier → D.carrier} (hh : ContinuousOn h (core z r)) (hinj : InjOn h (core z r))
    (hbranch : Disjoint (h '' core z r) D.branchSet)
    (hmark : ∀ i, C.mark i ∈ core z r ∧ h (C.mark i) = D.mark i)
    {E : Fin C.nodes × Bool → Circle × ℝ → D.carrier}
    (hE : ∀ p, ContinuousOn (E p) (univ ×ˢ Icc 0 1))
    (hE1 : ∀ p (ζ : Circle), E p (ζ, 1) = h ((z p).symm ((r : ℂ) * ζ)))
    (hEinj : ∀ p q ζ ξ s t, s ∈ Ioc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      E p (ζ, s) = E q (ξ, t) → p = q ∧ ζ = ξ ∧ s = t)
    (hE0 : ∀ p q ζ ξ, E p (ζ, 0) = E q (ξ, 0) → p.1 = q.1)
    (hEbranch : ∀ p ζ s, s ∈ Ioc (0 : ℝ) 1 → E p (ζ, s) ∉ D.branchSet)
    (hcore : ∀ p ζ s, s ∈ Icc (0 : ℝ) 1 → E p (ζ, s) ∈ h '' core z r → s = 1)
    (hcover : ∀ y, y ∈ h '' core z r ∨ ∃ p ζ s, s ∈ Icc (0 : ℝ) 1 ∧ E p (ζ, s) = y)
    (hends : ∀ k, (∃ j, {y | ∃ b ζ, E (k, b) (ζ, 0) = y} = {(D.node j).1, (D.node j).2}) ∨
      ∃ c : C(Circle, D.carrier), Injective c ∧ Disjoint (range c) D.branchSet ∧
        {y | ∃ b ζ, E (k, b) (ζ, 0) = y} = range c)
    {U K : Set C.carrier} (hU : IsOpen U) (hKU : K ⊆ U) (hUc : U ⊆ core z r) {ε : ℝ}
    (hhU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U) (hdil : HasDilatationLE h K ε) :
    C.IsDeformationWithin K ε D := by
  classical
  have := C.compactSpace
  let br := (toNodalCurve C).branch
  let pt : Fin C.nodes × Bool → Circle → ℝ → C.carrier := fun p ζ s =>
    (z p).symm ((((1 + s) / 2 * r : ℝ) : ℂ) * ζ)
  let sq : Fin C.nodes × Bool → Circle → ℝ → C.carrier := fun p ζ s =>
    (z p).symm (((s * r : ℝ) : ℂ) * ζ)
  have hnorm : ∀ (a : ℝ) (ζ : Circle), 0 ≤ a → ‖(a : ℂ) * ζ‖ = a := fun a ζ ha => by
    simp [abs_of_nonneg ha, Circle.norm_coe]
  have hsymm : ∀ p (w : ℂ), ‖w‖ ≤ r →
      (z p).symm w ∈ (z p).source ∧ z p ((z p).symm w) = w := fun p w hw =>
    ⟨(z p).map_target (htarget p (by simpa using hw)),
      (z p).right_inv (htarget p (by simpa using hw))⟩
  have huniq : ∀ p q (w v : ℂ), ‖w‖ ≤ r → ‖v‖ ≤ r → (z p).symm w = (z q).symm v →
      p = q ∧ w = v := by
    intro p q w v hw hv e
    have hpq : p = q := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) ⟨w, by simpa using hw, rfl⟩
        (e ▸ ⟨v, by simpa using hv, rfl⟩)
    subst hpq
    exact ⟨rfl, by rw [← (hsymm p w hw).2, e, (hsymm p v hv).2]⟩
  have hzero : ∀ p, (z p).symm 0 = br p := fun p => by
    change _ = (toNodalCurve C).branch p
    rw [← (hz p).2, (z p).left_inv (hz p).1]
  have hbrcore : ∀ p, br p ∉ core z r := fun p hp =>
    hp p ⟨0, mem_ball_self hr, hzero p⟩
  have hbrset : C.branchSet = range br := by
    rw [← toNodalCurve_branchSet C]
    rfl
  let H : C.carrier → D.carrier := fun x =>
    if hx : ∃ p, x ∈ (z p).symm '' ball 0 r then
      if hw : z hx.choose x ≠ 0 then
        E hx.choose (circleDirection ⟨_, hw⟩, 2 * ‖z hx.choose x‖ / r - 1)
      else h x
    else h x
  let P : C.carrier → C.carrier := fun x =>
    if hx : ∃ p, x ∈ (z p).symm '' ball 0 r then
      (z hx.choose).symm ((((2 * ‖z hx.choose x‖ - r) / ‖z hx.choose x‖ : ℝ) : ℂ) *
        z hx.choose x)
    else x
  have hHcore : ∀ x ∈ core z r, H x = h x ∧ P x = x := fun x hx => by
    have hx' : ¬∃ p, x ∈ (z p).symm '' ball 0 r := fun ⟨p, hp⟩ => hx p hp
    simp only [H, P, dif_neg hx', and_self]
  have hpt : ∀ p ζ s, s ∈ Icc (0 : ℝ) 1 → H (pt p ζ s) = E p (ζ, s) ∧
      P (pt p ζ s) = sq p ζ s := by
    intro p ζ s hs
    have ha : 0 < (1 + s) / 2 * r := by nlinarith [hs.1]
    have har : (1 + s) / 2 * r ≤ r := by nlinarith [hs.2]
    rcases hs.2.lt_or_eq with hs1 | rfl
    · have hball : pt p ζ s ∈ (z p).symm '' ball 0 r :=
        ⟨_, by rw [mem_ball_zero_iff, hnorm _ _ ha.le]; nlinarith, rfl⟩
      have hx : ∃ q, pt p ζ s ∈ (z q).symm '' ball 0 r := ⟨p, hball⟩
      have hq : hx.choose = p := by
        obtain ⟨v, hv, e⟩ := hx.choose_spec
        exact (huniq _ _ _ _ (mem_ball_zero_iff.1 hv).le ((hnorm _ _ ha.le).trans_le har) e).1
      have hv : z p (pt p ζ s) = (((1 + s) / 2 * r : ℝ) : ℂ) * ζ :=
        (hsymm p _ ((hnorm _ _ ha.le).trans_le har)).2
      have hne : (((1 + s) / 2 * r : ℝ) : ℂ) * ζ ≠ 0 := fun e => by
        have := hnorm _ ζ ha.le
        rw [e, norm_zero] at this
        linarith
      constructor
      · have key : ∀ q, q = p → ∀ hw : z q (pt p ζ s) ≠ 0,
            E q (circleDirection ⟨_, hw⟩, 2 * ‖z q (pt p ζ s)‖ / r - 1) = E p (ζ, s) := by
          rintro q rfl hw
          simp only [hv, hnorm _ _ ha.le, circleDirection_mul ha]
          congr 2
          field_simp
          ring
        simp only [H, dif_pos hx]
        rw [dif_pos (by rw [hq, hv]; exact hne)]
        exact key _ hq _
      · simp only [P, dif_pos hx, hq, hv, hnorm _ _ ha.le, sq, ← mul_assoc, ← Complex.ofReal_mul]
        congr 3
        rw [mul_assoc _ ((1 + s) / 2) r, div_mul_cancel₀ _ ha.ne']
        ring
    · have e : pt p ζ 1 = (z p).symm ((r : ℂ) * ζ) := by norm_num [pt]
      have hmem : pt p ζ 1 ∈ core z r := by
        rintro q ⟨v, hv, e'⟩
        have hv' := mem_ball_zero_iff.1 hv
        obtain ⟨-, rfl⟩ := huniq _ _ _ _ hv'.le (hnorm _ _ hr.le).le (e'.trans e)
        exact absurd hv' (by rw [hnorm _ _ hr.le]; exact lt_irrefl r)
      rw [(hHcore _ hmem).1, (hHcore _ hmem).2, hE1, e]
      simp [sq]
  let A : Fin C.nodes × Bool → Set C.carrier := fun p =>
    (z p).symm '' (closedBall 0 r \ ball 0 (r / 2))
  have hA : ∀ p, ∀ x ∈ A p, ∃ ζ s, s ∈ Icc (0 : ℝ) 1 ∧ x = pt p ζ s := by
    rintro p _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, not_lt] at hw'
    have hw0 : w ≠ 0 := fun e => by rw [e, norm_zero] at hw'; linarith
    refine ⟨circleDirection ⟨w, hw0⟩, 2 * ‖w‖ / r - 1, ⟨?_, ?_⟩, congrArg _ ?_⟩
    · rw [sub_nonneg, le_div_iff₀ hr]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hr]; linarith
    · change w = (((1 + (2 * ‖w‖ / r - 1)) / 2 * r : ℝ) : ℂ) * (w / ‖w‖)
      rw [show (1 + (2 * ‖w‖ / r - 1)) / 2 * r = ‖w‖ by field_simp; ring,
        mul_div_cancel₀ _ (by simpa using hw0)]
  have hAc : ∀ p, IsCompact (A p) := fun p =>
    ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      ((z p).continuousOn_symm.mono (sdiff_subset.trans (htarget p)))
  have hcorec : IsClosed (core z r) :=
    isClosed_core fun p => ball_subset_closedBall.trans (htarget p)
  let X := core z r ∪ ⋃ p, A p
  have hcases : ∀ x ∈ X, (x ∈ core z r ∧ H x = h x ∧ P x = x) ∨ ∃ p ζ s, s ∈ Ico (0 : ℝ) 1 ∧
      x = pt p ζ s ∧ H x = E p (ζ, s) ∧ P x = sq p ζ s := by
    intro x hx
    by_cases hxc : x ∈ core z r
    · exact Or.inl ⟨hxc, hHcore x hxc⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hx.resolve_left hxc)
    obtain ⟨ζ, s, hs, rfl⟩ := hA p x hp
    rcases hs.2.lt_or_eq with hs1 | rfl
    · exact Or.inr ⟨p, ζ, s, ⟨hs.1, hs1⟩, rfl, hpt p ζ s hs⟩
    · refine absurd ?_ hxc
      rintro q ⟨v, hv, e⟩
      have hv' := mem_ball_zero_iff.1 hv
      have e₁ : ((((1 + 1) / 2 * r : ℝ)) : ℂ) = r := by norm_num
      simp only [pt, e₁] at e
      obtain ⟨-, rfl⟩ := huniq _ _ _ _ hv'.le (hnorm _ _ hr.le).le e
      exact absurd hv' (by rw [hnorm _ _ hr.le]; exact lt_irrefl r)
  have hptmem : ∀ p ζ s, s ∈ Icc (0 : ℝ) 1 → pt p ζ s ∈ X := fun p ζ s hs =>
    Or.inr (mem_iUnion.2 ⟨p, _, ⟨by
      rw [mem_closedBall_zero_iff, hnorm _ _ (by nlinarith [hs.1])]; nlinarith [hs.2], by
      rw [mem_ball_zero_iff, hnorm _ _ (by nlinarith [hs.1]), not_lt]; nlinarith [hs.1]⟩, rfl⟩)
  have hsqbr : ∀ p ζ s, s ∈ Icc (0 : ℝ) 1 → sq p ζ s ∈ C.branchSet → s = 0 := by
    intro p ζ s hs hb
    rw [hbrset] at hb
    obtain ⟨q, hq⟩ := hb
    rw [← hzero] at hq
    have hle : s * r ≤ r := by nlinarith [hs.2]
    have := (huniq _ _ _ _ (by simpa using hr.le)
      ((hnorm _ _ (by nlinarith [hs.1])).trans_le hle) hq).2
    have h' := hnorm (s * r) ζ (by nlinarith [hs.1])
    rw [← this, norm_zero] at h'
    exact (mul_eq_zero.1 h'.symm).resolve_right hr.ne'
  have hsq0 : ∀ p ζ, sq p ζ 0 = br p := fun p ζ => by simp [sq, hzero]
  have hbrk : ∀ k x, (x = (C.node k).1 ∨ x = (C.node k).2) ↔ ∃ b, x = br (k, b) := fun k x => by
    simp [br, NodalCurve.branch, Bool.exists_bool]
  refine isDeformationWithin_of_cut (X := X) (H := H) (P := P)
    (hcorec.isCompact.union (isCompact_iUnion hAc)) ?_ (fun y => ?_) ?_ (fun w => ?_) ?_
    (fun j => ?_) ?_ (fun i => ?_) (fun k => ?_) hU hKU (fun x hx => Or.inl (hUc hx))
    (fun x hx => (hHcore x (hUc hx)).2) (hhU.congr fun x hx => (hHcore x (hUc hx)).1) ?_
  · -- continuity of `H`
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcorec
      (isClosed_iUnion_of_finite fun p => (hAc p).isClosed)
    · exact hh.congr fun x hx => (hHcore x hx).1
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun p => (hAc p).isClosed) fun p => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have hne : ∀ x : A p, z p x ≠ 0 := by
      rintro ⟨_, w, ⟨hw, hw'⟩, rfl⟩
      rw [(hsymm p w (by simpa using hw)).2]
      exact fun e => hw' (by simp [e, hr])
    have hzc : Continuous fun x : A p => z p x :=
      continuous_iff_continuousAt.2 fun x => by
        have hx : (x : C.carrier) ∈ (z p).source := by
          obtain ⟨w, ⟨hw, -⟩, e⟩ := x.2
          exact e ▸ (hsymm p w (by simpa using hw)).1
        exact ((z p).continuousAt hx).comp continuous_subtype_val.continuousAt
    refine ((hE p).comp_continuous (f := fun x : A p => (circleDirection ⟨z p x, hne x⟩,
      2 * ‖z p x‖ / r - 1)) ((continuous_circleDirection.comp (hzc.subtype_mk _)).prodMk
        (((continuous_const.mul hzc.norm).div_const r).sub continuous_const)) ?_).congr ?_
    · rintro ⟨_, w, ⟨hw, hw'⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff, not_lt] at hw'
      simp only [mem_prod, mem_univ, true_and, mem_Icc, (hsymm p w hw).2]
      rw [sub_nonneg, le_div_iff₀ hr, sub_le_iff_le_add, div_le_iff₀ hr]
      constructor <;> linarith
    · intro x
      obtain ⟨ζ, s, hs, hx⟩ := hA p x.1 x.2
      have ha : 0 < (1 + s) / 2 * r := by nlinarith [hs.1]
      have har : (1 + s) / 2 * r ≤ r := by nlinarith [hs.2]
      have hv := (hsymm p _ ((hnorm _ ζ ha.le).trans_le har)).2
      change _ = H x.1
      rw [hx, (hpt p ζ s hs).1]
      simp only [comp_apply, hx, pt, hv, hnorm _ _ ha.le, circleDirection_mul ha]
      congr 2
      field_simp
      ring
  · rcases hcover y with ⟨x, hx, rfl⟩ | ⟨p, ζ, s, hs, rfl⟩
    exacts [⟨x, Or.inl hx, (hHcore x hx).1⟩, ⟨_, hptmem p ζ s hs, (hpt p ζ s hs).1⟩]
  · -- continuity of `P`
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcorec
      (isClosed_iUnion_of_finite fun p => (hAc p).isClosed)
    · exact continuousOn_id.congr fun x hx => (hHcore x hx).2
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun p => (hAc p).isClosed) fun p => ?_
    have hzc : ContinuousOn (z p) (A p) := (z p).continuousOn.mono (by
      rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
      exact (hsymm p w (by simpa using hw)).1)
    refine ((z p).continuousOn_symm.comp (f := fun x => (((2 * ‖z p x‖ - r) / ‖z p x‖ : ℝ) : ℂ) *
      z p x) ?_ ?_).congr ?_
    · refine (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop)
        hzc.norm ?_)).mul hzc
      rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
      rw [(hsymm p w (by simpa using hw)).2, norm_ne_zero_iff]
      exact fun e => hw' (by simp [e, hr])
    · rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff, not_lt] at hw'
      refine htarget p ?_
      rw [mem_closedBall_zero_iff]
      simp only [(hsymm p w hw).2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : 0 < ‖w‖ := by linarith
      rw [abs_of_nonneg (div_nonneg (by linarith) this.le), div_mul_cancel₀ _ this.ne']
      linarith
    · intro x hx
      obtain ⟨ζ, s, hs, rfl⟩ := hA p x hx
      have ha : 0 < (1 + s) / 2 * r := by nlinarith [hs.1]
      have har : (1 + s) / 2 * r ≤ r := by nlinarith [hs.2]
      rw [(hpt p ζ s hs).2]
      simp only [comp_apply, pt, sq, (hsymm p _ ((hnorm _ ζ ha.le).trans_le har)).2,
        hnorm _ _ ha.le, ← mul_assoc, ← Complex.ofReal_mul]
      congr 3
      rw [mul_assoc _ ((1 + s) / 2) r, div_mul_cancel₀ _ ha.ne']
      ring
  · by_cases hw : w ∈ core z r
    · exact ⟨w, Or.inl hw, by rw [(hHcore w hw).2]⟩
    obtain ⟨p, v, hv, rfl⟩ : ∃ p, w ∈ (z p).symm '' ball 0 r := by
      simpa only [core, mem_ofPred_eq, not_forall, not_not] using hw
    rw [mem_ball_zero_iff] at hv
    rcases eq_or_ne v 0 with rfl | hv0
    · refine ⟨pt p 1 0, hptmem _ _ _ (by simp), ?_⟩
      rw [(hpt p 1 0 (by simp)).2, hsq0, hzero]
    · have hs : ‖v‖ / r ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_iff₀ hr]; linarith⟩
      refine ⟨pt p (circleDirection ⟨v, hv0⟩) _, hptmem _ _ _ hs, ?_⟩
      rw [(hpt p _ _ hs).2]
      refine congrArg C.toGlued (congrArg (z p).symm ?_)
      change (((‖v‖ / r * r : ℝ)) : ℂ) * (v / ‖v‖) = v
      rw [div_mul_cancel₀ _ hr.ne', mul_div_cancel₀ _ (by simpa using hv0)]
  · intro x hx y hy e
    rcases hcases x hx with ⟨hxc, hx₁, hx₂⟩ | ⟨p, ζ, s, hs, rfl, hx₁, hx₂⟩ <;>
      rcases hcases y hy with ⟨hyc, hy₁, hy₂⟩ | ⟨q, ξ, t, ht, rfl, hy₁, hy₂⟩
    · rw [hx₂, hy₂, hinj hxc hyc (by rw [← hx₁, ← hy₁, e])]
    · exact absurd (hcore q ξ t (Ico_subset_Icc_self ht) ⟨x, hxc, by rw [← hx₁, e, hy₁]⟩)
        ht.2.ne
    · exact absurd (hcore p ζ s (Ico_subset_Icc_self hs) ⟨y, hyc, by rw [← hy₁, ← e, hx₁]⟩)
        hs.2.ne
    · rw [hx₁, hy₁] at e
      rw [hx₂, hy₂]
      rcases hs.1.lt_or_eq with hs0 | rfl
      · obtain ⟨rfl, rfl, rfl⟩ := hEinj p q ζ ξ s t ⟨hs0, hs.2.le⟩ (Ico_subset_Icc_self ht) e
        rfl
      · rcases ht.1.lt_or_eq with ht0 | rfl
        · exact absurd (hEinj q p ξ ζ t 0 ⟨ht0, ht.2.le⟩ (by simp) e.symm).2.2 ht0.ne'
        rw [hsq0, hsq0, toGlued_eq_node_iff.2 ((hbrk p.1 _).2 ⟨p.2, rfl⟩)]
        exact (toGlued_eq_node_iff.2 ((hbrk p.1 _).2
          ⟨q.2, by rw [show (p.1, q.2) = q from Prod.ext (hE0 p q ζ ξ e) rfl]⟩)).symm
  · -- nodes of `D` go to nodes of `C`
    have hkey : ∀ y ∈ D.branchSet, ∃ p ζ, E p (ζ, 0) = y := by
      intro y hy
      rcases hcover y with h' | ⟨p, ζ, s, hs, rfl⟩
      · exact absurd hy (disjoint_left.1 hbranch h')
      rcases hs.1.lt_or_eq with hs0 | rfl
      exacts [absurd hy (hEbranch p ζ s ⟨hs0, hs.2⟩), ⟨p, ζ, rfl⟩]
    obtain ⟨⟨k, b⟩, ζ, hk⟩ := hkey (D.node j).1 (Or.inl ⟨j, rfl⟩)
    refine ⟨k, fun x hx e => ?_⟩
    rcases hends k with ⟨j', hj'⟩ | ⟨c, -, hcd, hcr⟩
    · obtain rfl : j' = j := by
        have : (D.node j).1 ∈ ({(D.node j').1, (D.node j').2} : Set D.carrier) :=
          hj' ▸ ⟨b, ζ, hk⟩
        rcases this with h' | h'
        · exact ((Prod.mk.inj (D.injective_branch (a₁ := (j, false)) (a₂ := (j', false))
            h')).1).symm
        · exact absurd (Prod.mk.inj (D.injective_branch (a₁ := (j, false)) (a₂ := (j', true))
            h')).2 (by simp)
      have hmem : H x ∈ {y | ∃ b ζ, E (k, b) (ζ, 0) = y} := hj'.symm ▸ e
      have hxb : H x ∈ D.branchSet :=
        e.elim (fun h' => Or.inl ⟨j', h'.symm⟩) fun h' => Or.inr ⟨j', h'.symm⟩
      rcases hcases x hx with ⟨hxc, hx₁, -⟩ | ⟨p, ξ, s, hs, rfl, hx₁, hx₂⟩
      · exact absurd (hx₁ ▸ hxb) (disjoint_left.1 hbranch ⟨x, hxc, rfl⟩)
      obtain ⟨b', ξ', hb'⟩ := hmem
      rw [hx₁] at hb' hxb
      rcases hs.1.lt_or_eq with hs0 | rfl
      · exact absurd hxb (hEbranch p ξ s ⟨hs0, hs.2.le⟩)
      rw [hx₂, hsq0, hbrk]
      have hk' := hE0 _ _ _ _ hb'.symm
      exact ⟨p.2, congrArg br (Prod.ext hk' rfl)⟩
    · exact absurd (Or.inl ⟨j, rfl⟩ : (D.node j).1 ∈ D.branchSet)
        (disjoint_left.1 hcd (hcr ▸ ⟨b, ζ, hk⟩))
  · intro x hx y hy e hsm
    rcases hcases x hx with ⟨hxc, hx₁, hx₂⟩ | ⟨p, ζ, s, hs, rfl, hx₁, hx₂⟩ <;>
      rcases hcases y hy with ⟨hyc, hy₁, hy₂⟩ | ⟨q, ξ, t, ht, rfl, hy₁, hy₂⟩
    · rw [hx₁, hy₁, show x = y by rw [← hx₂, e, hy₂]]
    · refine absurd hxc fun hxc => hxc q ⟨_, ?_, (hy₂.symm.trans (e.symm.trans hx₂))⟩
      rw [mem_ball_zero_iff, hnorm _ _ (by nlinarith [ht.1])]
      nlinarith [ht.2]
    · refine absurd hyc fun hyc => hyc p ⟨_, ?_, (hx₂.symm.trans (e.trans hy₂))⟩
      rw [mem_ball_zero_iff, hnorm _ _ (by nlinarith [hs.1])]
      nlinarith [hs.2]
    · rw [hx₂, hy₂] at e
      have hs0 : s ≠ 0 := fun e0 => hsm (by rw [hx₂, e0, hsq0, hbrset]; exact mem_range_self _)
      obtain ⟨rfl, e'⟩ := huniq _ _ _ _ ((hnorm _ _ (by nlinarith [hs.1])).trans_le
        (by nlinarith [hs.2])) ((hnorm _ _ (by nlinarith [ht.1])).trans_le
        (by nlinarith [ht.2])) e
      have hst : s = t := by
        have := congrArg norm e'
        rw [hnorm _ _ (by nlinarith [hs.1]), hnorm _ _ (by nlinarith [ht.1])] at this
        exact mul_right_cancel₀ hr.ne' this
      subst hst
      have hζ : ζ = ξ := Subtype.ext (mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (mul_ne_zero hs0 hr.ne')) e')
      rw [hx₁, hy₁, hζ]
  · obtain ⟨hi, hi'⟩ := hmark i
    exact ⟨_, Or.inl hi, by rw [(hHcore _ hi).1, hi'], (hHcore _ hi).2⟩
  · have hset : H '' {x ∈ X | P x = (C.node k).1 ∨ P x = (C.node k).2} =
        {y | ∃ b ζ, E (k, b) (ζ, 0) = y} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, ⟨hx, hPx⟩, rfl⟩
        obtain ⟨b, hb⟩ := (hbrk k _).1 hPx
        rcases hcases x hx with ⟨hxc, -, hx₂⟩ | ⟨p, ζ, s, hs, rfl, hx₁, hx₂⟩
        · rw [hx₂] at hb
          exact absurd (hb ▸ hxc) (hbrcore _)
        rw [hx₂] at hb
        obtain rfl := hsqbr p ζ s (Ico_subset_Icc_self hs)
          (by rw [hb, hbrset]; exact mem_range_self _)
        rw [hsq0] at hb
        obtain rfl : p = (k, b) := (toNodalCurve C).injective_branch hb
        exact ⟨b, ζ, hx₁.symm⟩
      · rintro _ ⟨b, ζ, rfl⟩
        refine ⟨pt (k, b) ζ 0, ⟨hptmem _ _ _ (by simp), ?_⟩, (hpt _ _ _ (by simp)).1⟩
        rw [(hpt _ _ _ (by simp : (0:ℝ) ∈ Icc (0:ℝ) 1)).2, hsq0, hbrk]
        exact ⟨b, rfl⟩
    rcases hends k with ⟨j, hj⟩ | ⟨c, hc, hcd, hcr⟩
    · refine Or.inl ⟨j, fun x hx hPx => ?_⟩
      have : H x ∈ ({(D.node j).1, (D.node j).2} : Set D.carrier) :=
        hj ▸ hset ▸ ⟨x, ⟨hx, hPx⟩, rfl⟩
      exact this
    · exact Or.inr ⟨c, hc, hcd, hset.trans hcr⟩
  · intro x hx L hL
    refine hdil x hx L (hL.trans ?_)
    have he : H =ᶠ[𝓝 x] h := Filter.eventuallyEq_of_mem (hU.mem_nhds (hKU hx))
      fun y hy => (hHcore y (hUc hy)).1
    exact he.mfderiv_eq

end StableMappingClass.Moduli
