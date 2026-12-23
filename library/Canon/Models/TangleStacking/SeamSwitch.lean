import Canon.Models.TangleStacking.SeamEdge
import Canon.Models.TangleStacking.StackingChains

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A point of the side circle of an annulus of `R` that is a point of the lower factor `A`,
placed through the stacking with `A'`, on the top plane of `A`, lies over an end of the segment
of its slot. -/
theorem side_circle_seam_edge {R A A' : RibbonTangle Lab} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFpos : ∀ p, 0 < fderiv ℝ F p (1, 0))
    (hA : A.target = A'.source)
    (hsubA : flagMap (lowPlace fun q => F (q.1, q.2 / 2)) '' ⋃ c, A.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hsubA' : flagMap (highPlace fun q => F (q.1, (1 + q.2) / 2)) '' ⋃ c, A'.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    {ε : ℝ} (hεA : StraightAt A ε) (hεA' : StraightAt A' ε) (hε : ε ≤ 1 / 2)
    {j : Fin R.annuli} {z₀ : Circle} {W : (Fin A.bands × I × I) ⊕ (Fin A.annuli × Circle × I)}
    (he : R.toFun (.inr (j, z₀, 0)) = lowPlace (fun q => F (q.1, q.2 / 2)) (A.toFun W))
    (h1 : (A.toFun W).2.2 = 1) :
    ∃ k : Fin A.target.length, (A.toFun W).1 = (k : ℝ) - 1 / 4 ∨
      (A.toFun W).1 = (k : ℝ) + 1 / 4 := by
  have hε0 := hεA.1
  obtain ⟨b, e, t, s, hte, rfl⟩ := hεA.2.2 W (Or.inr (by rw [h1]; linarith))
  have hb := hεA.2.1 b e t s hte
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases hs : A.slot (b, e) with k | k
  · exfalso
    simp only [hs] at hb
    rw [hb] at h1
    have : (ribbonEnd k (!e) |(t : ℝ) - (if e then 1 else 0)| s).2.2 =
        |(t : ℝ) - (if e then 1 else 0)| := rfl
    rw [this] at h1
    linarith
  simp only [hs] at hb
  have hheight : 1 - |(t : ℝ) - (if e then 1 else 0)| = 1 := by
    rw [hb] at h1
    exact h1
  have hzero : |(t : ℝ) - (if e then 1 else 0)| = 0 := by linarith
  cases e
  ·
    simp only [Bool.false_eq_true, if_false, sub_zero, abs_eq_zero] at hzero
    set x := (A.toFun (.inl (b, t, s))).1 with hxdef
    have hxseg : InSeg k x := by
      rw [hxdef, hb]
      exact ribbonEnd_fst_mem k false _ s
    have hApt : A.toFun (.inl (b, t, s)) = (x, 0, 1) := by
      rw [hxdef, hb]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show 1 - |(t : ℝ) - (if false then 1 else 0)| = 1
      simp only [Bool.false_eq_true, if_false, sub_zero, hzero, abs_zero, sub_zero]
    have hlen : A.target.length = A'.source.length := congrArg List.length hA
    obtain ⟨W', hW'⟩ := exists_of_low hεA' hε (Fin.cast hlen k) (x₁ := x) (h := 0) hxseg le_rfl
      hε0
    obtain ⟨b', e', t', s', hte', rfl⟩ := hεA'.2.2 W' (Or.inl (by rw [hW']; exact hε0))
    have hb' := hεA'.2.1 b' e' t' s' hte'
    have ht0' := t'.2.1
    have ht1' := t'.2.2
    rcases hs' : A'.slot (b', e') with k'' | k''
    · simp only [hs'] at hb'
      have hh0 : |(t' : ℝ) - (if e' then 1 else 0)| = 0 := by
        have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hb'.symm.trans hW')
        exact this
      have hx'' : InSeg k'' x := by
        have := ribbonEnd_fst_mem k'' (!e') |(t' : ℝ) - (if e' then 1 else 0)| s'
        rw [← hb', hW'] at this
        exact this
      have hkk : (k'' : ℕ) = (k : ℕ) := eq_of_inSeg hx'' hxseg
      have l1 := target_getElem_of_slot hs
      have l2 := source_getElem_of_slot hs'
      have l3 : A'.source[(k'' : ℕ)] = A.target[(k : ℕ)] := by
        have := List.getElem_of_eq hA.symm (i := (k'' : ℕ)) k''.2
        rw [this]
        simp only [hkk]
      cases e'
      · exfalso
        have l1' : A.target[(k : ℕ)] = (A.label (.inl b), false) := l1
        have l2' : A'.source[(k'' : ℕ)] = (A'.label (.inl b'), !false) := l2
        have := congrArg Prod.snd (l2'.symm.trans (l3.trans l1'))
        simp at this
      · simp only [if_true] at hh0
        have ht'1 : (t' : ℝ) = 1 := by
          have := abs_eq_zero.1 hh0
          linarith
        have he' : R.toFun (.inr (j, z₀, 0)) =
            highPlace (fun q => F (q.1, (1 + q.2) / 2)) (A'.toFun (.inl (b', t', s'))) := by
          rw [he, hApt, hW']
          simp only [lowPlace, highPlace]
          norm_num
        have hs'0 : s' = 0 := side_edge_of_side_circle (highPlace_half_injective hF hFpos)
          hsubA' (by rw [ht'1]; norm_num) he'
        refine ⟨k, ?_⟩
        have hxe : x = (ribbonEnd k'' (!true) |(t' : ℝ) - (if true then 1 else 0)| 0).1 := by
          have := congrArg Prod.fst (hb'.symm.trans hW')
          rw [hs'0] at this
          exact this.symm
        rw [hxe, ← hkk]
        exact ribbonEnd_fst_zero k'' _ _
    · exfalso
      simp only [hs'] at hb'
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hb'.symm.trans hW')
      simp only at this
      have hlt : |(t' : ℝ) - (if e' then 1 else 0)| < ε := hte'
      have : (ribbonEnd k'' e' (1 - |(t' : ℝ) - (if e' then 1 else 0)|) s').2.2 =
          1 - |(t' : ℝ) - (if e' then 1 else 0)| := rfl
      linarith
  ·
    simp only [if_true, abs_eq_zero] at hzero
    have htpos : (0 : ℝ) < t := by linarith
    have hs0 : s = 0 := side_edge_of_side_circle (lowPlace_half_injective hF hFpos) hsubA htpos he
    refine ⟨k, ?_⟩
    rw [hb, hs0]
    exact ribbonEnd_fst_zero k true _

end TangleStacking
