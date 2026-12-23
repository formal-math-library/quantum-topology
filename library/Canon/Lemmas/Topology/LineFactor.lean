/-
A factor of an open set of the plane with the line is a curve.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Topology.ArcInPath
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# A factor of the plane with the line is a curve

If near `(p, 0)` the product of a Hausdorff space `S` and the line is homeomorphic to an open
set of the plane, an arc through `p` is a neighbourhood of it.  Such an `S` is path connected
near `p`, so it has arcs from `p`.  By invariance of domain the inner points of an arc in `S`
are interior, and `p` is not a free end, since a product with a half-line is not open in the
plane.

## Main results

* `Topology.LineFactor.isOpen_image_Ioo`: the inner part of an arc is open.
* `Topology.LineFactor.exists_arc_mem_nhds`: an arc is a neighbourhood.
-/

open Set Filter Metric

open scoped Topology

namespace Topology.LineFactor

/-- No injective map of an open set of the plane takes values in the closed right half plane and
at one of the points on its edge. -/
theorem not_re_nonneg {W : Set ℂ} (hW : IsOpen W) {z : ℂ} (hz : z ∈ W) {g : ℂ → ℂ}
    (hg : ContinuousOn g W) (hinj : InjOn g W) (h0 : (g z).re = 0) (h : ∀ w ∈ W, 0 ≤ (g w).re) :
    False := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW hg hinj) _ (mem_image_of_mem g hz)
  obtain ⟨w, hw, he⟩ : g z - (ε / 2 : ℝ) ∈ g '' W := hb (by
    simp [abs_of_pos hε, hε])
  have := h w hw
  simp only [he, Complex.sub_re, h0, Complex.ofReal_re] at this
  linarith

variable {S : Type*} [TopologicalSpace S] [T2Space S] (e : OpenPartialHomeomorph (S × ℝ) ℂ)
  {U : Set S} {δ : ℝ}

variable (hU : U ×ˢ Ioo (-δ) δ ⊆ e.source) (hδ : 0 < δ)
include hU hδ

omit [T2Space S] in
/-- **The inner part of an arc is open.** -/
theorem isOpen_image_Ioo {γ : ℝ → S} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) (hsub : MapsTo γ (Icc a b) U) : IsOpen (γ '' Ioo a b) := by
  set g : ℝ × ℝ → ℂ := fun q => e (γ q.1, q.2)
  set B : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (-δ) δ
  have hB : MapsTo (fun q : ℝ × ℝ => (γ q.1, q.2)) B e.source := fun q hq =>
    hU ⟨hsub (Ioo_subset_Icc_self hq.1), hq.2⟩
  have hopen : IsOpen (g '' B) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp [Complex.finrank_real_complex])
      (isOpen_Ioo.prod isOpen_Ioo) ?_ ?_
    · exact e.continuousOn.comp (((hγ.mono Ioo_subset_Icc_self).comp continuousOn_fst
        fun q hq => hq.1).prodMk continuousOn_snd) hB
    · intro q hq q' hq' he
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (e.injOn (hB hq) (hB hq') he)
      exact Prod.ext (hinj (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq'.1) h₁) h₂
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨r, hr, rfl⟩
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hsrc : (γ r, (0 : ℝ)) ∈ e.source := hU ⟨hsub (Ioo_subset_Icc_self hr), h0⟩
  have hi : Continuous fun s : S => (s, (0 : ℝ)) := Continuous.prodMk_left 0
  filter_upwards [hi.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc),
    hi.continuousAt.preimage_mem_nhds ((e.continuousAt hsrc).preimage_mem_nhds
      (hopen.mem_nhds ⟨(r, 0), ⟨hr, h0⟩, rfl⟩))] with s hs ⟨q, hq, he⟩
  exact ⟨q.1, hq.1, congrArg Prod.fst (e.injOn (hB hq) hs he)⟩

omit hU hδ [T2Space S] in
/-- About a point there are path connected neighbourhoods, arbitrarily small. -/
theorem exists_isPathConnected_nhds {p : S} (hp : (p, (0 : ℝ)) ∈ e.source) {O : Set S}
    (hO : O ∈ 𝓝 p) : ∃ N ∈ 𝓝 p, IsPathConnected N ∧ N ⊆ O := by
  have hc : ContinuousAt (fun z => (e.symm z).1) (e (p, 0)) :=
    continuous_fst.continuousAt.comp (e.continuousAt_symm (e.map_source hp))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (e.open_target.mem_nhds (e.map_source hp))
    (hc.preimage_mem_nhds (by simpa [e.left_inv hp] using hO)))
  refine ⟨(fun z => (e.symm z).1) '' ball (e (p, 0)) ε, ?_,
    (isPathConnected_ball hε).image' (continuous_fst.comp_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hball hz).1)), ?_⟩
  · have hi : Continuous fun s : S => (s, (0 : ℝ)) := Continuous.prodMk_left 0
    filter_upwards [hi.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp),
      hi.continuousAt.preimage_mem_nhds
        ((e.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ hε))]
      with s hs hs'
    exact ⟨e (s, 0), hs', congrArg Prod.fst (e.left_inv hs)⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball hz).2

omit hU hδ in
/-- In a path connected set two points are joined by an arc. -/
theorem exists_arc {N : Set S} (hN : IsPathConnected N) {p q : S} (hp : p ∈ N) (hq : q ∈ N)
    (hne : p ≠ q) : ∃ γ : ℝ → S, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      MapsTo γ (Icc 0 1) N ∧ γ 0 = p ∧ γ 1 = q := by
  obtain ⟨P, hP⟩ := hN.joinedIn p hp q hq
  obtain ⟨P', hinj, hsub⟩ := P.exists_injective_range_subset hne
  refine ⟨P'.extend, P'.continuous_extend.continuousOn, fun r hr r' hr' he => ?_, fun r hr => ?_,
    P'.extend_zero, P'.extend_one⟩
  · rw [P'.extend_apply hr, P'.extend_apply hr'] at he
    exact congrArg Subtype.val (hinj he)
  · obtain ⟨t, ht⟩ := hsub ⟨⟨r, hr⟩, rfl⟩
    rw [P'.extend_apply hr, ← ht]
    exact hP t

omit [T2Space S] in
/-- A point is not isolated. -/
theorem not_eventually_eq {p : S} (hpU : p ∈ U) : ¬ ∀ᶠ s in 𝓝 p, s = p := by
  intro h
  have hp : (p, (0 : ℝ)) ∈ e.source := hU ⟨hpU, by linarith, hδ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (e.open_target.mem_nhds (e.map_source hp))
    (((continuous_fst.continuousAt).comp (e.continuousAt_symm (e.map_source hp))).preimage_mem_nhds
      (show {s | s = p} ∈ 𝓝 ((e.symm (e (p, 0))).1) by rw [e.left_inv hp]; exact h)))
  refine not_re_nonneg (W := ball (e (p, 0)) ε) isOpen_ball (mem_ball_self hε)
    (g := fun z => ((e.symm z).2 : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp continuous_snd).comp_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hball hz).1) |>.mul continuousOn_const)
    (fun z hz w hw he => e.symm.injOn (hball hz).1 (hball hw).1 (Prod.ext ?_ ?_))
    (by simp) (fun _ _ => by simp)
  · exact (hball hz).2.trans (hball hw).2.symm
  · exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero he

/-- A neighbourhood is not a half-open arc with the point at its end. -/
theorem not_subset_halfOpen {γ : ℝ → S} {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) (ha : γ a ∈ U) {N : Set S} (hN : N ∈ 𝓝 (γ a)) :
    ¬ N ⊆ γ '' Icc a b := by
  intro hsub
  set f := Function.invFunOn γ (Icc a b)
  have hf : ContinuousOn f (γ '' Icc a b) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨γ '' (Icc a b ∩ C), ((isCompact_Icc.inter_right hC).image_of_continuousOn
      (hγ.mono inter_subset_left)).isClosed, ?_⟩
    ext s
    constructor
    · rintro ⟨hs, r, hr, rfl⟩
      exact ⟨⟨r, ⟨hr, hinj.leftInvOn_invFunOn hr ▸ hs⟩, rfl⟩, r, hr, rfl⟩
    · rintro ⟨⟨r, ⟨hr, hrC⟩, rfl⟩, hs⟩
      exact ⟨show f (γ r) ∈ C by rw [show f (γ r) = r from hinj.leftInvOn_invFunOn hr]; exact hrC,
        hs⟩
  have hp : (γ a, (0 : ℝ)) ∈ e.source := hU ⟨ha, by linarith, hδ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (e.open_target.mem_nhds (e.map_source hp))
    (((continuous_fst.continuousAt).comp (e.continuousAt_symm (e.map_source hp))).preimage_mem_nhds
      (show N ∈ 𝓝 ((e.symm (e (γ a, 0))).1) by rwa [e.left_inv hp])))
  have hmem : ∀ z ∈ ball (e (γ a, 0)) ε, f (e.symm z).1 ∈ Icc a b ∧
      γ (f (e.symm z).1) = (e.symm z).1 := fun z hz =>
    ⟨Function.invFunOn_mem (hsub (hball hz).2), Function.invFunOn_eq (hsub (hball hz).2)⟩
  refine not_re_nonneg (W := ball (e (γ a, 0)) ε) isOpen_ball (mem_ball_self hε)
    (g := fun z => ((f (e.symm z).1 - a : ℝ) : ℂ) + ((e.symm z).2 : ℂ) * Complex.I) ?_
    (fun z hz w hw he => e.symm.injOn (hball hz).1 (hball hw).1 ?_) ?_ ?_
  · have h := e.continuousOn_symm.mono fun z hz => (hball hz).1
    exact (Complex.continuous_ofReal.comp_continuousOn ((hf.comp
      (continuous_fst.comp_continuousOn h) fun z hz => hsub (hball hz).2).sub
        continuousOn_const)).add
      (((Complex.continuous_ofReal.comp continuous_snd).comp_continuousOn h).mul continuousOn_const)
  · have h₁ := congrArg Complex.re he
    have h₂ := congrArg Complex.im he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, sub_left_inj] at h₁
    simp at h₂
    exact Prod.ext (by rw [← (hmem z hz).2, ← (hmem w hw).2, h₁]) h₂
  · simp [e.left_inv hp, f, hinj.leftInvOn_invFunOn (left_mem_Icc.2 hab.le)]
  · intro z hz
    simpa using (hmem z hz).1.1

/-- **An arc is a neighbourhood.** -/
theorem exists_arc_mem_nhds (hUo : IsOpen U) {p : S} (hpU : p ∈ U) :
    ∃ (γ : ℝ → S) (a b : ℝ), a < 0 ∧ 0 < b ∧ ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧
      MapsTo γ (Icc a b) U ∧ γ 0 = p ∧ γ '' Ioo a b ∈ 𝓝 p := by
  suffices ∃ (γ : ℝ → S) (a b : ℝ), a < 0 ∧ 0 < b ∧ ContinuousOn γ (Icc a b) ∧
      InjOn γ (Icc a b) ∧ MapsTo γ (Icc a b) U ∧ γ 0 = p by
    obtain ⟨γ, a, b, ha, hb, h₁, h₂, h₃, h₄⟩ := this
    exact ⟨γ, a, b, ha, hb, h₁, h₂, h₃, h₄,
      (isOpen_image_Ioo e hU hδ h₁ h₂ h₃).mem_nhds ⟨0, ⟨ha, hb⟩, h₄⟩⟩
  have hp : (p, (0 : ℝ)) ∈ e.source := hU ⟨hpU, by linarith, hδ⟩
  obtain ⟨N, hN, hNc, hNU⟩ := exists_isPathConnected_nhds e hp (hUo.mem_nhds hpU)
  obtain ⟨q, hq, hne⟩ : ∃ q ∈ N, p ≠ q := by
    by_contra! h
    exact not_eventually_eq e hU hδ hpU (mem_of_superset hN fun s hs => (h s hs).symm)
  obtain ⟨γ, hγ, hinj, hmaps, h0, h1⟩ := exists_arc hNc (mem_of_mem_nhds hN) hq hne
  obtain ⟨N', hN', hN'c, hN'U⟩ := exists_isPathConnected_nhds e hp
    (inter_mem hN ((isOpen_compl_singleton (x := q)).mem_nhds hne))
  -- a second arc that leaves `p` outside the first
  have hsubU : MapsTo γ (Icc 0 1) U := fun r hr => hNU (hmaps hr)
  by_contra hnot
  refine not_subset_halfOpen e hU hδ one_pos hγ hinj (h0 ▸ hpU) (h0 ▸ hN') fun w hw => ?_
  by_contra hwγ
  obtain ⟨γ', hγ', hinj', hmaps', h0', h1'⟩ := exists_arc hN'c (mem_of_mem_nhds hN') hw
    fun h => hwγ ⟨0, left_mem_Icc.2 zero_le_one, h0.trans h⟩
  have hq' : ∀ r ∈ Icc (0 : ℝ) 1, γ' r ≠ q := fun r hr => (hN'U (hmaps' hr)).2
  have hsubU' : MapsTo γ' (Icc 0 1) U := fun r hr => hNU (hN'U (hmaps' hr)).1
  by_cases hd : ∃ r ∈ Ioo (0 : ℝ) 1, γ' r ∈ γ '' Icc 0 1
  · -- the second arc stays on the first
    refine hwγ ?_
    set A := γ '' Ioo (0 : ℝ) 1
    have hA : IsOpen A := isOpen_image_Ioo e hU hδ hγ hinj hsubU
    have hcl : IsClosed (γ '' Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn hγ).isClosed
    have hin : ∀ r ∈ Ioo (0 : ℝ) 1, γ' r ∈ γ '' Icc 0 1 → γ' r ∈ A := by
      rintro r hr ⟨t, ht, he⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he⟩
      · rintro rfl
        exact hr.1.ne (hinj' (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hr)
          (h0'.trans (h0.symm.trans he)))
      · rintro rfl
        exact hq' r (Ioo_subset_Icc_self hr) (he.symm.trans h1)
    have hall : Ioo (0 : ℝ) 1 ⊆ γ' ⁻¹' A := by
      have ho := (hγ'.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hA
      have hc := (hγ'.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hcl.isOpen_compl
      rcases isPreconnected_Ioo.subset_or_subset ho hc
        (Set.disjoint_left.2 fun r h h' => h'.2 (image_mono Ioo_subset_Icc_self h.2))
        (fun r hr => (em (γ' r ∈ γ '' Icc 0 1)).imp (fun h => ⟨hr, hin r hr h⟩) fun h => ⟨hr, h⟩)
        with h | h
      · exact h.trans inter_subset_right
      · obtain ⟨r, hr, hrγ⟩ := hd
        exact absurd hrγ (h hr).2
    have := hγ'.mono (closure_Ioo (zero_ne_one' ℝ)).subset |>.image_closure
      |>.trans (closure_minimal ((image_subset_iff.2 hall).trans (image_mono Ioo_subset_Icc_self))
        hcl)
    rw [closure_Ioo zero_ne_one] at this
    exact h1' ▸ this ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  · -- the two arcs make one through `p`
    push Not at hd
    refine hnot ⟨fun t => if t ≤ 0 then γ' (-t) else γ t, -1, 1, by norm_num, one_pos, ?_, ?_,
      ?_, by simp [h0']⟩
    · refine ContinuousOn.if ?_ ?_ ?_
      · rintro t ⟨-, ht⟩
        rw [show {t : ℝ | t ≤ 0} = Iic 0 from rfl, frontier_Iic] at ht
        rw [show t = 0 from ht, neg_zero, h0', h0]
      · rw [show {t : ℝ | t ≤ 0} = Iic 0 from rfl, closure_Iic]
        exact hγ'.comp continuous_neg.continuousOn fun t ht =>
          ⟨neg_nonneg.2 ht.2, neg_le.1 ht.1.1⟩
      · rw [show {t : ℝ | ¬t ≤ 0} = Ioi 0 by ext; simp, closure_Ioi]
        exact hγ.mono fun t ht => ⟨ht.2, ht.1.2⟩
    · have key : ∀ t ∈ Icc (-1 : ℝ) 0, ∀ t' ∈ Ioc (0 : ℝ) 1, γ' (-t) ≠ γ t' := by
        intro t ht t' ht' he
        rcases ht.2.eq_or_lt with h | h
        · rw [h, neg_zero, h0', ← h0] at he
          exact ht'.1.ne (hinj (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self ht') he)
        · rcases ht.1.eq_or_lt with h' | h'
          · rw [← h', neg_neg, h1'] at he
            exact hwγ ⟨t', Ioc_subset_Icc_self ht', he.symm⟩
          · exact hd (-t) ⟨by linarith, by linarith⟩ ⟨t', Ioc_subset_Icc_self ht', he.symm⟩
      intro t ht t' ht' he
      simp only at he
      split_ifs at he with h h' h'
      · exact neg_inj.1 (hinj' ⟨neg_nonneg.2 h, neg_le.1 ht.1⟩ ⟨neg_nonneg.2 h', neg_le.1 ht'.1⟩ he)
      · exact absurd he (key t ⟨ht.1, h⟩ t' ⟨not_le.1 h', ht'.2⟩)
      · exact absurd he.symm (key t' ⟨ht'.1, h'⟩ t ⟨not_le.1 h, ht.2⟩)
      · exact hinj ⟨(not_le.1 h).le, ht.2⟩ ⟨(not_le.1 h').le, ht'.2⟩ he
    · intro t ht
      dsimp only
      split_ifs with h
      · exact hsubU' ⟨neg_nonneg.2 h, neg_le.1 ht.1⟩
      · exact hsubU ⟨(not_le.1 h).le, ht.2⟩

end Topology.LineFactor
