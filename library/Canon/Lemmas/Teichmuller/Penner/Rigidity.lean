/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaVectors
import Canon.Lemmas.Teichmuller.Moebius

/-!
# Horocycle vectors along a triangulation: order and rigidity

Let vectors of the plane be attached to the cusps of a triangulation on a Farey set so that,
beyond every edge `a b`, the vectors of the cusps lie in the cyclic order of the cusps.  Then
every three of them do.  Two such families with the same lambda lengths along the edges differ by
one matrix of `SL(2, ℝ)` and signs; so a family with lambda lengths invariant under the deck
group carries a representation of this group in `SL(2, ℝ)` up to sign.

## Main statements

* `Teichmuller.vecDet3_pos_of_sbtw`: the order of every triple.
* `Teichmuller.exists_mobVec_eq_or_neg`: rigidity.
* `Teichmuller.exists_mobVec_smul`: the matrix of a deck transformation.
-/

open FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped MatrixGroups

namespace Teichmuller

/-- A matrix acts on vectors linearly: it commutes with the sign. -/
theorem mobVec_neg (g : SL(2, ℝ)) (u : ℝ × ℝ) : mobVec g (-u) = -mobVec g u := by
  simp only [mobVec, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, Prod.mk.injEq]
  constructor <;> ring

/-- Two matrices act on vectors one after the other. -/
theorem mobVec_mul (g h : SL(2, ℝ)) (u : ℝ × ℝ) : mobVec (g * h) u = mobVec g (mobVec h u) := by
  simp only [mobVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Prod.mk.injEq]
  constructor <;> ring

/-- The identity matrix fixes every vector. -/
theorem mobVec_one (u : ℝ × ℝ) : mobVec 1 u = u := by
  simp [mobVec]

/-- A vector with given determinants against two independent vectors. -/
theorem eq_of_vecDet_eq {p q v w : ℝ × ℝ} (h : vecDet p q ≠ 0) (hp : vecDet p v = vecDet p w)
    (hq : vecDet q v = vecDet q w) : v = w := by
  simp only [vecDet] at h hp hq
  have h1 : (v.1 - w.1) * (p.1 * q.2 - p.2 * q.1) = 0 := by
    linear_combination q.1 * hp - p.1 * hq
  have h2 : (v.2 - w.2) * (p.1 * q.2 - p.2 * q.1) = 0 := by
    linear_combination q.2 * hp - p.2 * hq
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h))
    (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h))

/-- A vector is determined up to sign by the absolute values of its determinants against two
independent vectors and the orientation of the triple. -/
theorem eq_or_eq_neg_of_abs_vecDet {p q v w : ℝ × ℝ} (h : vecDet p q ≠ 0)
    (hv : 0 < vecDet3 p v q) (hw : 0 < vecDet3 p w q) (hp : |vecDet p v| = |vecDet p w|)
    (hq : |vecDet v q| = |vecDet w q|) : v = w ∨ v = -w := by
  have hd : vecDet p v * vecDet v q = vecDet p w * vecDet w q := by
    have e : ∀ x, vecDet3 p x q = vecDet p x * vecDet x q * (-vecDet p q) := fun x => by
      simp only [vecDet3, vecDet]; ring
    have h2 : |vecDet p v * vecDet v q| = |vecDet p w * vecDet w q| := by
      rw [abs_mul, abs_mul, hp, hq]
    rcases abs_eq_abs.1 h2 with h2 | h2
    · exact h2
    · rw [e, h2] at hv
      rw [e] at hw
      linarith
  have sw : ∀ x, vecDet q x = -vecDet x q := fun x => vecDet_swap x q
  rcases abs_eq_abs.1 hp with h1 | h1
  · left
    have hne : vecDet p w ≠ 0 := fun e => hw.ne' (by simp [vecDet3, e])
    rw [h1] at hd
    exact eq_of_vecDet_eq h h1 (by rw [sw, sw, mul_left_cancel₀ hne hd])
  · right
    have hne : vecDet p w ≠ 0 := fun e => hw.ne' (by simp [vecDet3, e])
    rw [h1] at hd
    have h2 : vecDet v q = -vecDet w q := by
      apply mul_left_cancel₀ hne
      linarith
    refine eq_of_vecDet_eq h ?_ ?_
    · rw [h1]
      simp only [vecDet, Prod.fst_neg, Prod.snd_neg]
      ring
    · rw [sw, sw, h2]
      simp only [vecDet, Prod.fst_neg, Prod.snd_neg]
      ring

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  {u : C → ℝ × ℝ}

/-- **The vectors of any three cusps in cyclic order are in cyclic order**, if this holds for the
triples whose two outer cusps span an edge. -/
theorem vecDet3_pos_of_sbtw
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b)) {a b c : C}
    (h : sbtw a c b) : 0 < vecDet3 (u a) (u c) (u b) := by
  induction hn : {t : Sym2 C | (T.label t).isSome ∧ Crosses s(a, b) t}.ncard using
    Nat.strong_induction_on generalizing a b c with
  | _ n ih =>
    by_cases he : T.IsEdge s(a, b)
    · exact hu a b c he h
    have hab : a ≠ b := fun e => sbtw_irrefl_left_right (e ▸ h)
    obtain ⟨x, y, hx, hy, hxy, hax, hay⟩ := T.exists_first_crossed hab he
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    have ord : sbtw a x y ∧ sbtw x b y := by
      have := hbot x; have := hbot y; have := hbot b
      simp only [hL] at hx hy ⊢
      grind
    have g1 : 0 < vecDet3 (u a) (u x) (u b) := by
      have h1 : 0 < orient (u x) (u b) (u y) := hu x y b hxy ord.2
      have h2 : 0 < orient (u x) (u y) (u a) := by
        have : 0 < vecDet3 (u a) (u x) (u y) := hu a y x hay ord.1
        simp only [orient, hdet, vecDet3, vecDet] at this ⊢
        linarith
      have h3 := orient_trans h1 h2
      simp only [orient, hdet, vecDet3, vecDet] at h3 ⊢
      linarith
    have sub : {t : Sym2 C | (T.label t).isSome ∧ Crosses s(x, b) t} ⊂
        {t : Sym2 C | (T.label t).isSome ∧ Crosses s(a, b) t} := by
      refine (Set.ssubset_iff_of_subset ?_).mpr
        ⟨s(x, y), ⟨hxy, crosses_iff.2 (Or.inl ⟨hx, hy⟩)⟩, fun ht =>
          not_crosses_of_mem (Sym2.mem_mk_left x b) (Sym2.mem_mk_left x y) ht.2⟩
      intro t
      induction t using Sym2.ind with
      | _ r r' =>
        rintro ⟨ht, hc⟩
        have n1 := T.not_crosses _ _ ht hax
        have n2 := T.not_crosses _ _ ht hxy
        refine ⟨ht, ?_⟩
        have := hbot x; have := hbot y; have := hbot b; have := hbot r; have := hbot r'
        simp only [crosses_iff, hL] at hc n1 n2 ord hx hy ⊢
        grind
    have hlt := hn ▸ Set.ncard_lt_ncard sub (T.finite_crosses _)
    rcases eq_or_ne c x with rfl | hcx
    · exact g1
    have h' : sbtw a c x ∨ sbtw x c b := by
      have := hbot x; have := hbot b; have := hbot c
      simp only [hL] at h hx ⊢
      grind
    rcases h' with h' | h'
    · exact orient_trans (hu a x c hax h') g1
    · exact orient_trans' (ih _ hlt h' rfl) g1

/-- Two pairs of independent vectors with the same determinant differ by a matrix of
`SL(2, ℝ)`. -/
theorem exists_mobVec_eq {a b a' b' : ℝ × ℝ} (h : vecDet a b ≠ 0)
    (he : vecDet a' b' = vecDet a b) : ∃ g : SL(2, ℝ), mobVec g a = a' ∧ mobVec g b = b' := by
  refine ⟨⟨!![(a'.1 * b.2 - b'.1 * a.2) / vecDet a b, (b'.1 * a.1 - a'.1 * b.1) / vecDet a b;
    (a'.2 * b.2 - b'.2 * a.2) / vecDet a b, (b'.2 * a.1 - a'.2 * b.1) / vecDet a b], ?_⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div,
      div_eq_one_iff_eq (mul_ne_zero h h)]
    calc _ = (a.1 * b.2 - a.2 * b.1) * (a'.1 * b'.2 - a'.2 * b'.1) := by ring
      _ = vecDet a b * vecDet a b := congrArg (vecDet a b * ·) he
  all_goals
    simp only [mobVec, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.of_apply]
    ext <;> dsimp only <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;>
      simp only [vecDet] <;> ring

/-- The product of the three determinants does not change when a matrix is applied. -/
theorem vecDet3_mobVec (g : SL(2, ℝ)) (U V W : ℝ × ℝ) :
    vecDet3 (mobVec g U) (mobVec g V) (mobVec g W) = vecDet3 U V W := by
  simp only [vecDet3, vecDet_mobVec]

variable (B : BaseFace T)

include B in
/-- **Rigidity.**  Two families of vectors in the cyclic order of the cusps with the same lambda
lengths along the edges differ by a matrix of `SL(2, ℝ)` and signs. -/
theorem exists_mobVec_eq_or_neg {u' : C → ℝ × ℝ}
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b))
    (hu' : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u' a) (u' c) (u' b))
    (hd : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| = |vecDet (u' a) (u' b)|) :
    ∃ g : SL(2, ℝ), ∀ c, mobVec g (u c) = u' c ∨ mobVec g (u c) = -u' c := by
  obtain ⟨hb, e1, e2, e3⟩ := B.2
  set a := B.1.1
  set b := B.1.2.1
  set o := B.1.2.2
  have hab : vecDet (u a) (u b) ≠ 0 := by
    have := hu o b a (T.isEdge_comm.mp e2) (sbtw_cyclic_right hb)
    exact (vecDet3_ne_zero this).2.1
  obtain ⟨ε, hε, heq⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      vecDet (u' a) (ε • u' b) = vecDet (u a) (u b) := by
    rcases abs_eq_abs.1 (hd a b e1) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_smul, h]⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [h]
      simp only [vecDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  obtain ⟨g, hga, hgb⟩ := exists_mobVec_eq hab heq
  refine ⟨g, ?_⟩
  -- a third vertex follows from two
  have step : ∀ p q c, T.IsEdge s(p, q) → T.IsEdge s(p, c) → T.IsEdge s(c, q) → sbtw p c q →
      (mobVec g (u p) = u' p ∨ mobVec g (u p) = -u' p) →
      (mobVec g (u q) = u' q ∨ mobVec g (u q) = -u' q) →
      mobVec g (u c) = u' c ∨ mobVec g (u c) = -u' c := by
    intro p q c hpq hpc hcq hs hp hq
    have h1 := hu p q c hpq hs
    have h2 := hu' p q c hpq hs
    rw [← vecDet3_mobVec g] at h1
    have neg3 : ∀ x y z : ℝ × ℝ, vecDet3 (-x) y z = vecDet3 x y z ∧
        vecDet3 x y (-z) = vecDet3 x y z := fun x y z => by
      constructor <;> simp only [vecDet3, vecDet, Prod.fst_neg, Prod.snd_neg] <;> ring
    have negd : ∀ x y : ℝ × ℝ, |vecDet (-x) y| = |vecDet x y| ∧
        |vecDet x (-y)| = |vecDet x y| := fun x y => by
      constructor <;>
        · rw [← abs_neg (vecDet x y)]
          simp only [vecDet, Prod.fst_neg, Prod.snd_neg]
          ring_nf
    have h3 : vecDet (u' p) (u' q) ≠ 0 := fun e => h2.ne'
      (by rw [vecDet3, vecDet_swap (u' p) (u' q), e]; simp)
    refine eq_or_eq_neg_of_abs_vecDet h3 ?_ h2 ?_ ?_
    · rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at h1 <;>
        simpa [neg3] using h1
    · rw [← hd p c hpc, ← vecDet_mobVec g (u p) (u c)]
      rcases hp with hp | hp <;> simp [hp, negd]
    · rw [← hd c q hcq, ← vecDet_mobVec g (u c) (u q)]
      rcases hq with hq | hq <;> simp [hq, negd]
  intro c
  induction hn : rank B c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hc : IsBase B c
    · have gb : mobVec g (u b) = u' b ∨ mobVec g (u b) = -u' b := by
        rcases hε with rfl | rfl
        · exact Or.inl (by rw [hgb, one_smul])
        · exact Or.inr (by rw [hgb, neg_one_smul])
      rcases hc with rfl | rfl | rfl
      · exact Or.inl hga
      · exact gb
      · exact step b a o (T.isEdge_comm.mp e1) e2 e3 (sbtw_cyclic_left hb) gb (Or.inl hga)
    · obtain ⟨q, r, w, hcut, h1, h2, h3, h4, h5⟩ := exists_parent B hc
      obtain ⟨rq, rr, -⟩ := rank_lt B hcut h1 h2 h3 h4 h5
      exact step q r c hcut.1 h1 h2 hcut.2.1 (ih _ (hn ▸ rq) _ rfl) (ih _ (hn ▸ rr) _ rfl)

include B in
/-- **The matrix of a deck transformation**: vectors in the cyclic order of the cusps with
invariant lambda lengths are moved by every element of the group as by a matrix, up to sign. -/
theorem exists_mobVec_smul
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b))
    (hd : ∀ a b i, T.label s(a, b) = some i → ∀ a' b', T.label s(a', b') = some i →
      |vecDet (u a) (u b)| = |vecDet (u a') (u b')|) (g : G) :
    ∃ M : SL(2, ℝ), ∀ c, mobVec M (u c) = u (g • c) ∨ mobVec M (u c) = -u (g • c) := by
  have := T.isFareyAction
  refine exists_mobVec_eq_or_neg B hu (u' := fun c => u (g • c))
    (fun a b c h hs => hu _ _ _ ((T.isEdge_smul_iff g).2 h) ((sbtw_smul_iff g).2 hs))
    (fun a b h => ?_)
  obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
  refine hd a b i hi _ _ ?_
  have e := T.label_smul g s(a, b)
  rw [Sym2.map_mk] at e
  rw [e, hi]

end Teichmuller
