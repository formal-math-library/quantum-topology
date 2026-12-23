/-
A stated tangle of the bigon with a left state sum above the number of its right ends is zero.
-/
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonCoproductTheorem
import Canon.Lemmas.Skein.BigonSpanTop
import Canon.Lemmas.Skein.MullerRestrict
import Canon.Lemmas.Skein.StateGrading

/-!
# The bigon with more states on the left than ends on the right

By the counit property the class of a stated tangle of the bigon with `k` right ends is a
combination of classes of `k` parallel arcs, whose left state sums are at most `k`; the stated
skein module is graded by the left state sum, so a tangle with a larger left state sum has the
class `0`.

## Main statements

* `Skein.Bigon.mk_eq_zero_of_lt_stateSum_left`: the vanishing, with the right ends counted by a
  cover by connected sets.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein.Bigon

/-- The left edge of the bigon. -/
private def leftLine : Set (Icc (0 : ℝ) 1 × ℝ) :=
  {z | (z.1 : ℝ) = 0}

/-- The left state sum of `n` parallel arcs is at most `n`. -/
private theorem stateSum_leftLine_arcs_le {n : ℕ} (η μ : Fin n → ℤˣ) :
    (arcs.tangle 1 η μ).stateSum leftLine ≤ n := by
  rw [StatedTangle.stateSum_eq (arcs.tangle 1 η μ)
    (isTangleParam_band (hl := fun j : Fin n => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ))
      (hr := fun j : Fin n => ((j : ℕ) : ℝ)) (fun _ _ h => one_le_abs_units_mul_sub 1 h)
      (fun _ _ h => one_le_abs_sub h) (fun i : Fin 0 => i.elim0))
    (σ := fun j e => bif e then μ j else η j) rfl]
  rw [paramStateSum]
  calc
    _ ≤ ∑ e : Fin n × Bool, (if e.2 = false then (1 : ℤ) else 0) := by
      refine Finset.sum_le_sum fun e _ => ?_
      obtain ⟨j, b⟩ := e
      cases b
      · rw [if_pos rfl]
        split_ifs
        · rcases Int.units_eq_one_or (η j) with h | h <;> simp [h]
        · exact zero_le_one
      · rw [if_neg (by simp : ¬ (true = false))]
        rw [if_neg]
        simp [leftLine, band, endParam, path]
    _ = n := by
      rw [Fintype.sum_prod_type]
      simp

/-- **More states on the left than ends on the right.**  If the ends of a stated tangle of the
bigon over the right edge are covered by `k` connected sets of these ends, and the state sum
over the left edge exceeds `k`, the class of the tangle is zero. -/
theorem mk_eq_zero_of_lt_stateSum_left (R : Type*) [CommRing R] (r : Rˣ)
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) {k : ℕ}
    (Y : Fin k → Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)) (hY : ∀ i, IsPreconnected (Y i))
    (hYsub : ∀ i, Y i ⊆ {p | p ∈ T.1.1 ∧ (p.1.1 : ℝ) = 1})
    (hcov : ∀ p ∈ T.1.1, (p.1.1 : ℝ) = 1 → ∃ i, p ∈ Y i)
    (hlt : (k : ℤ) < T.stateSum {z | (z.1 : ℝ) = 0}) :
    StatedSkein.mk orientation R r T = 0 := by
  classical
  obtain ⟨T₁, δ, nL, nR, n', m', c', a', σ', hiso, h', hT₁, hcol⟩ := exists_isCollaredParam T
  have hmkeq := StatedSkein.mk_eq_of_isotopic (o := orientation) (R := R) (r := r) hiso
  have hisoB := hiso
  obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := hiso
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the middles of the ends keep their edge
  have hside : ∀ e : Fin m × Bool, ((a 1 e.1 (endParam e.2, 0)).1.1 : ℝ) =
      ((a 0 e.1 (endParam e.2, 0)).1.1 : ℝ) := by
    intro e
    have hc := IsTangleParam.connectedComponentIn_end_eq hsm hpar e ho
    rw [connectedComponentIn_boundary_strip ((hpar 0 hz).end_mem e),
      connectedComponentIn_boundary_strip ((hpar 1 ho).end_mem e)] at hc
    have hm : (a 1 e.1 (endParam e.2, 0)).1 ∈
        {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((a 1 e.1 (endParam e.2, 0)).1.1 : ℝ)} := rfl
    rw [← hc] at hm
    exact hm
  -- the ends on the right at the start, each in a set of the cover of its own
  have hB0 : T.1.1 = bandSystemSet (c 0) (a 0) := congrArg Prod.fst h0
  let E : Finset (Fin m × Bool) :=
    Finset.univ.filter fun e => ((a 0 e.1 (endParam e.2, 0)).1.1 : ℝ) = 1
  let seg : Fin m × Bool → Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) := fun e =>
    (fun s => a 0 e.1 (endParam e.2, s)) '' Icc (-1 : ℝ) 1
  have hsegc : ∀ e, IsClosed (seg e) := fun e =>
    (isCompact_Icc.image_of_continuousOn
      (((hpar 0 hz).1.continuousOn_arc e.1).comp (by fun_prop)
        fun s hs => endParam_mem_bandRect e.2 hs)).isClosed
  have hsegd : ∀ e e', (seg e ∩ seg e').Nonempty → e = e' := by
    rintro e e' ⟨_, ⟨s, hs, rfl⟩, ⟨s', hs', hss⟩⟩
    obtain ⟨he, hp⟩ := (hpar 0 hz).1.2.2.2.1 e.1 e'.1 _ (endParam_mem_bandRect e.2 hs) _
      (endParam_mem_bandRect e'.2 hs') hss.symm
    refine Prod.ext he ?_
    have := (Prod.ext_iff.1 hp).1
    revert this
    cases e.2 <;> cases e'.2 <;> simp [endParam]
  have hmem : ∀ e : Fin m × Bool, a 0 e.1 (endParam e.2, 0) ∈ T.1.1 := fun e => by
    rw [hB0]
    exact Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩,
      rfl⟩)
  have hcard : E.card ≤ k := by
    have hsel : ∀ e : E, ∃ i, a 0 e.1.1 (endParam e.1.2, 0) ∈ Y i := fun e =>
      hcov _ (hmem e.1) (Finset.mem_filter.1 e.2).2
    choose ι hι using hsel
    have hι' : Function.Injective ι := by
      intro e e' hee
      apply Subtype.ext
      have hunion : Y (ι e) ⊆ seg e.1 ∪ ⋃ f : {f : Fin m × Bool // f ≠ e.1}, seg f.1 := by
        intro p hp
        obtain ⟨hpT, hp1⟩ := hYsub _ hp
        rw [hB0] at hpT
        obtain ⟨j, t, ht, s, hs, rfl⟩ := (hpar 0 hz).exists_end_of_mem_boundary hpT
          (TangleStack.mem_boundary_prod_real_iff.2 ((mem_boundary_strip_iff _).2 (Or.inr hp1)))
        obtain ⟨b, rfl⟩ : ∃ b : Bool, endParam b = t := by
          rcases ht with rfl | rfl
          · exact ⟨false, rfl⟩
          · exact ⟨true, rfl⟩
        by_cases hje : (j, b) = e.1
        · exact Or.inl ⟨s, hs, by rw [← hje]⟩
        · exact Or.inr (mem_iUnion.2 ⟨⟨(j, b), hje⟩, s, hs, rfl⟩)
      by_contra hne
      obtain ⟨p, -, hpe, hpu⟩ := isPreconnected_closed_iff.1 (hY (ι e)) (seg e.1)
        (⋃ f : {f : Fin m × Bool // f ≠ e.1}, seg f.1) (hsegc e.1)
        (isClosed_iUnion_of_finite fun f => hsegc f.1) hunion
        ⟨_, hι e, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
        ⟨_, hee ▸ hι e', mem_iUnion.2 ⟨⟨e'.1, fun h : e'.1 = e.1 => hne h.symm⟩, 0,
          ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      obtain ⟨f, hf⟩ := mem_iUnion.1 hpu
      exact f.2 (hsegd e.1 f.1 ⟨p, hpe, hf⟩).symm
    simpa using Fintype.card_le_of_injective ι hι'
  -- every standard right end of the collared tangle comes from one of them
  have hsys : bandSystemSet c' a' = bandSystemSet (c 1) (a 1) :=
    (congrArg Prod.fst hT₁).symm.trans (congrArg Prod.fst h1)
  have hnR : nR ≤ k := by
    have hsel : ∀ i : Fin nR, ∃ e ∈ E, (a 1 e.1 (endParam e.2, 0)).1.2 = ((i : ℕ) : ℝ) := by
      intro i
      let x : Icc (0 : ℝ) 1 × ℝ := (⟨1, ho⟩, ((i : ℕ) : ℝ))
      have hx : (x, ((i : ℕ) : ℝ)) ∈ bandSystemSet (c 1) (a 1) := by
        rw [← hsys]
        exact (hcol.right _ (by show 1 - δ ≤ (1 : ℝ); linarith [hcol.pos])).2
          ⟨i, i.2, rfl, by simp⟩
      obtain ⟨j, t, ht, s, hs, he⟩ := (hpar 1 ho).exists_end_of_mem_boundary hx
        (TangleStack.mem_boundary_prod_real_iff.2 ((mem_boundary_strip_iff x).2 (Or.inr rfl)))
      obtain ⟨b, rfl⟩ : ∃ b : Bool, endParam b = t := by
        rcases ht with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      have hfst : (a 1 j (endParam b, 0)).1 = x := by
        rw [← ((hpar 1 ho).2.1 j _ ht s hs).2, he]
      refine ⟨(j, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by rw [hfst]⟩
      rw [← hside (j, b), hfst]
    choose ι hιE hι using hsel
    have : Function.Injective fun i => (⟨ι i, hιE i⟩ : E) := fun i i' h => by
      have hιi : ι i = ι i' := congrArg Subtype.val h
      have := hι i
      rw [hιi, hι i'] at this
      exact Fin.ext (Nat.cast_inj.1 this).symm
    exact le_trans (by simpa using Fintype.card_le_of_injective _ this) hcard
  -- a combination of `nR` parallel arcs
  obtain ⟨ε, hε⟩ := exists_counit R r
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  choose Tl hTl using hcol.exists_isStdRelabel_left h' hT₁
  choose Tr hTr using hcol.exists_isStdRelabel_right h' hT₁
  have hself : Tl (fun j : Fin nL => leftState T₁ j) = T₁ :=
    (hTl _).unique (hcol.isStdRelabel_left_self (congrArg Prod.fst hT₁))
  have key := (hcol.coproduct_eq_sum_left h' hT₁ R r Δ hΔ Tl hTl).symm.trans
    (hcol.coproduct_eq_sum_right h' hT₁ R r Δ hΔ Tr hTr)
  obtain ⟨Λ, hΛ⟩ := exists_contractLeft ε
  have hc := congrArg Λ key
  simp only [map_sum, hΛ, hε] at hc
  rw [Finset.sum_eq_single (fun j : Fin nL => leftState T₁ j)
    (fun ν _ hν => by rw [if_neg (Ne.symm hν), zero_smul])
    (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl, one_smul, hself] at hc
  -- none of which has the left state sum of the tangle
  let C : Unit → Set (Icc (0 : ℝ) 1 × ℝ) := fun _ => leftLine
  have hC : ∀ i, ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ), x ∈ C i →
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x ⊆ C i := by
    intro i x hx hxC z hz'
    rw [connectedComponentIn_boundary_strip hx] at hz'
    exact (show (z.1 : ℝ) = x.1 from hz').trans hxC
  have hdeg : ∀ ν μ : Fin nR → ℤˣ, StatedTangle.stateDegree C (arcs.tangle 1 ν μ) ≠
      StatedTangle.stateDegree C T₁ := fun ν μ h => by
    have h2 : (arcs.tangle 1 ν μ).stateSum leftLine = T₁.stateSum leftLine := congrFun h ()
    rw [← (hisoB.stateSum_eq (hC ()) : T.stateSum leftLine = T₁.stateSum leftLine)] at h2
    have h3 := stateSum_leftLine_arcs_le ν μ
    have h4 : (k : ℤ) < T.stateSum leftLine := hlt
    omega
  have hpart := StatedSkein.stateSumPart_mk_self orientation R r C hC T₁
  rw [hmkeq, ← hpart, hc, map_sum]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [map_smul, arcs, StatedSkein.stateSumPart_mk, if_neg (hdeg _ _), smul_zero]

end Skein.Bigon

end
