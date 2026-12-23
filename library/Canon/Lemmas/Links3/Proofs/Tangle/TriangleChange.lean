/-
The two sides of a triangle of three strands of a parametrised tangle, and the third Reidemeister
move.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.StrandWindows

/-!
# Triangles in windows and the triple point move

`TangleB.IsTriangleChange` compares two parametrised tangles that are the same curves outside three
windows of parameters, which bound a triangle on its two sides.  `TangleB.IsTriplePointMove`
compares the images of two tangles that agree outside a rectangle of the plane.

## Main results

* `Published3.Links.TriangleChange.isTriplePointMove_iff_exists_isTriangleChange`: two tangles are
  related by a triple point move exactly when their images have parametrisations that are the two
  sides of a triangle of three windows that fill a rectangle.

The signs and orders of the crossings come from the count of crossings of arcs in a disc
(`A3.three_arcs`, `A3.three_arcs_two`).
-/

open Set TangleB

namespace Published3.Links.TriangleChange

open CurlChange (SameImage)
open StrandWindows

variable {k l : ℕ} {S S' T T' : TangleB k l} {a b : ℝ × ℝ} {x : Fin 3 → Fin k ⊕ Fin l}
  {lo hi : Fin 3 → ℝ} {p p' : Fin 3 → Fin 3 → ℝ}

/-- Every two of three windows cross exactly once, at the parameter `p i j` of the window `i` and
the parameter `p j i` of the window `j`. -/
structure Crosses (S : TangleB k l) (x : Fin 3 → Fin k ⊕ Fin l) (lo hi : Fin 3 → ℝ)
    (p : Fin 3 → Fin 3 → ℝ) : Prop where
  /-- The parameters lie in the windows. -/
  mem : ∀ i j, i ≠ j → p i j ∈ Icc (lo i) (hi i)
  /-- The windows cross there. -/
  proj_eq : ∀ i j, i ≠ j → proj (S.curve (x i) (p i j)) = proj (S.curve (x j) (p j i))
  /-- The windows cross nowhere else. -/
  unique : ∀ i j, i ≠ j → ∀ s ∈ Icc (lo i) (hi i), ∀ t ∈ Icc (lo j) (hi j),
    proj (S.curve (x i) s) = proj (S.curve (x j) t) → s = p i j ∧ t = p j i

/-- Three windows do not cross in one point. -/
theorem Crosses.notMem (h : Crosses S x lo hi p) (hG : S.HasGenericProjection)
    (hA : Apart S x lo hi) {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) {t : ℝ}
    (ht : t ∈ Icc (lo m) (hi m)) : proj (S.curve (x i) (p i j)) ≠ proj (S.curve (x m) t) := by
  have hc {i : Fin 3} {t : ℝ} (ht : t ∈ Icc (lo i) (hi i)) : S.curve (x i) t ∈ S.carrier :=
    CurlChange.curve_mem_carrier S (hA.subset i ht)
  intro e
  have h1 := h.mem i j hij
  have h2 := h.mem j i hij.symm
  rcases hG.2.2 _ (hc h1) _ (hc h2) _ (hc ht) (h.proj_eq i j hij)
    ((h.proj_eq i j hij).symm.trans e) with h' | h' | h'
  exacts [hA.ne i j hij _ h1 _ h2 h', hA.ne j m hjm _ h2 _ ht h', hA.ne i m him _ h1 _ ht h']

/-- The two crossings on a window are different. -/
theorem Crosses.ne (h : Crosses S x lo hi p) (hG : S.HasGenericProjection)
    (hA : Apart S x lo hi) {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    p i j ≠ p i m := fun e =>
  h.notMem hG hA hij him hjm (h.mem m i him.symm) (e ▸ h.proj_eq i m him)

/-- Strands that cross once give windows that cross once. -/
theorem exists_crosses {α : Fin 3 → ℝ → ℝ × ℝ × ℝ}
    (himg : ∀ j, S.curve (x j) '' Icc (lo j) (hi j) = α j '' Icc 0 1)
    (hA : Apart S x lo hi)
    (hα : ∀ i j, i < j → ∃ u v, CrossOnceAt (α i '' Icc 0 1) (α j '' Icc 0 1) u v) :
    ∃ p, Crosses S x lo hi p := by
  have key (i j : Fin 3) (hij : i < j) : ∃ s ∈ Icc (lo i) (hi i), ∃ t ∈ Icc (lo j) (hi j),
      proj (S.curve (x i) s) = proj (S.curve (x j) t) ∧ ∀ s' ∈ Icc (lo i) (hi i),
        ∀ t' ∈ Icc (lo j) (hi j), proj (S.curve (x i) s') = proj (S.curve (x j) t') →
          s' = s ∧ t' = t := by
    obtain ⟨u, v, hu, hv, huv, hun⟩ := hα i j hij
    rw [← himg] at hu hv
    obtain ⟨s, hs, rfl⟩ := hu
    obtain ⟨t, ht, rfl⟩ := hv
    refine ⟨s, hs, t, ht, huv.1, fun s' hs' t' ht' e => ?_⟩
    obtain ⟨h1, h2⟩ := hun _ (himg i ▸ ⟨s', hs', rfl⟩) _ (himg j ▸ ⟨t', ht', rfl⟩) e
    exact ⟨hA.injOn i hs' hs h1, hA.injOn j ht' ht h2⟩
  have key' (i j : Fin 3) : ∃ s, i ≠ j → s ∈ Icc (lo i) (hi i) ∧ ∃ t ∈ Icc (lo j) (hi j),
      proj (S.curve (x i) s) = proj (S.curve (x j) t) ∧ ∀ s' ∈ Icc (lo i) (hi i),
        ∀ t' ∈ Icc (lo j) (hi j), proj (S.curve (x i) s') = proj (S.curve (x j) t') →
          s' = s ∧ t' = t := by
    rcases lt_trichotomy i j with hij | hij | hij
    · obtain ⟨s, hs, h⟩ := key i j hij
      exact ⟨s, fun _ => ⟨hs, h⟩⟩
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨t, ht, s, hs, e, h⟩ := key j i hij
      exact ⟨s, fun _ => ⟨hs, t, ht, e.symm, fun s' hs' t' ht' e' =>
        (h t' ht' s' hs' e'.symm).symm⟩⟩
  choose p hp using key'
  have hpair (i j : Fin 3) (hij : i ≠ j) {t : ℝ} (ht : t ∈ Icc (lo j) (hi j))
      (e : proj (S.curve (x i) (p i j)) = proj (S.curve (x j) t)) : t = p j i := by
    obtain ⟨hs, -⟩ := hp i j hij
    obtain ⟨hs', s', hs'', e', h'⟩ := hp j i hij.symm
    exact (h' t ht _ hs e.symm).1
  refine ⟨p, fun i j hij => (hp i j hij).1, fun i j hij => ?_, fun i j hij s hs t ht e => ?_⟩
  · obtain ⟨hs, t, ht, e, h⟩ := hp i j hij
    rw [e, hpair i j hij ht e]
  · obtain ⟨hs', t', ht', e', h⟩ := hp i j hij
    obtain ⟨rfl, rfl⟩ := h s hs t ht e
    exact ⟨rfl, hpair i j hij ht e⟩

/-- The crossing of two windows, as arcs in the rectangle. -/
theorem Crosses.cross_arc (h : Crosses S x lo hi p) (hA : Apart S x lo hi)
    (hS : Fills S a b x lo hi) {i j : Fin 3} (hij : i ≠ j) :
    A3.cross (arc hA.lt hS i) (arc hA.lt hS j) = {(p i j, p j i)} := by
  ext ⟨s, t⟩
  constructor
  · rintro ⟨hs, ht, e⟩
    obtain ⟨h1, h2⟩ := h.unique i j hij s hs t ht e
    exact Prod.ext h1 h2
  · intro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨h.mem i j hij, h.mem j i hij.symm, h.proj_eq i j hij⟩

/-! ### Crossings over the boundary -/

/-- Following the window `i` up to its crossing with the window `j`, and then the window `j`, gives
an arc; its crossings with the window `m` are those of the two pieces. -/
theorem exists_join (h : Crosses S x lo hi p) (hG : S.HasGenericProjection) (hA : Apart S x lo hi)
    (hS : Fills S a b x lo hi) {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    (h1 : p i j ∈ Ioo (lo i) (hi i)) (h2 : p j i ∈ Ioo (lo j) (hi j)) :
    ∃ (J : A3P.Arc (rect a b)) (ε δ : ℤ), J.src = proj (S.curve (x i) (lo i)) ∧
      J.tgt = proj (S.curve (x j) (hi j)) ∧ A3P.Transverse (arc hA.lt hS m).toP J ∧ ε ≠ 0 ∧ δ ≠ 0 ∧
      A3P.count (arc hA.lt hS m).toP J =
        (if p i m < p i j then ε else 0) + if p j i < p j m then δ else 0 := by
  have hx : (arc hA.lt hS i).toP.f (p i j) ∉ (arc hA.lt hS m).toP.trace := by
    rintro ⟨t, ht, e⟩
    exact h.notMem hG hA hij him hjm ht e.symm
  have hp : A3P.cross (arc hA.lt hS m).toP (arc hA.lt hS i).toP = {(p m i, p i m)} :=
    h.cross_arc hA hS him.symm
  have hq : A3P.cross (arc hA.lt hS m).toP (arc hA.lt hS j).toP = {(p m j, p j m)} :=
    h.cross_arc hA hS hjm.symm
  have hP := (transverse_arc hG hA hS him.symm).toP
  have hQ := (transverse_arc hG hA hS hjm.symm).toP
  have hne {A : A3P.Arc (rect a b)} {st : ℝ × ℝ} (hT : A3P.Transverse (arc hA.lt hS m).toP A)
      (hst : A3P.cross (arc hA.lt hS m).toP A = {st}) :
      A3P.sgn (arc hA.lt hS m).toP A st ≠ 0 := by
    rcases A3P.sgn_mem hT (hst.superset rfl) with h | h <;> rw [h] <;> decide
  exact ⟨A3P.join (arc hA.lt hS i).toP (arc hA.lt hS j).toP h1 h2 (h.proj_eq i j hij), _, _,
    A3P.join_src .., A3P.join_tgt .., A3P.transverse_join h1 h2 _ _ hp hq hx hP hQ, hne hP hp,
    hne hQ hq, A3P.count_join h1 h2 _ _ hp hq hx⟩

/-- A crossing of two windows at an end is the same crossing in every tangle with the same ends. -/
theorem eq_end_of_notMem_Ioo (hF : Fills S a b x lo hi)
    (hlo : ∀ j, S'.curve (x j) (lo j) = S.curve (x j) (lo j))
    (hhi : ∀ j, S'.curve (x j) (hi j) = S.curve (x j) (hi j)) (h : Crosses S x lo hi p)
    (h' : Crosses S' x lo hi p') {i j : Fin 3} (hij : i ≠ j) (hn : p i j ∉ Ioo (lo i) (hi i)) :
    (p i j = lo i ∨ p i j = hi i) ∧ (p j i = lo j ∨ p j i = hi j) ∧ p' i j = p i j ∧
      p' j i = p j i := by
  have hI {i : Fin 3} {t : ℝ} (ht : t ∈ Icc (lo i) (hi i)) (hn : t ∉ Ioo (lo i) (hi i)) :
      t = lo i ∨ t = hi i := by
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr ((eq_or_lt_of_le ht.2).resolve_right fun h2 => hn ⟨h1, h2⟩)
  have hend {i : Fin 3} {t : ℝ} (ht : t = lo i ∨ t = hi i) :
      S'.curve (x i) t = S.curve (x i) t ∧ proj (S.curve (x i) t) ∉ openRect a b := by
    rcases ht with rfl | rfl
    exacts [⟨hlo i, (hF.lo_mem i).2⟩, ⟨hhi i, (hF.hi_mem i).2⟩]
  have h1 := hI (h.mem i j hij) hn
  have h2 : p j i = lo j ∨ p j i = hi j := hI (h.mem j i hij.symm) fun hj =>
    (hend h1).2 (h.proj_eq i j hij ▸ hF.inner j _ hj)
  have h3 := h'.unique i j hij _ (h.mem i j hij) _ (h.mem j i hij.symm) (by
    rw [(hend h1).1, (hend h2).1, h.proj_eq i j hij])
  exact ⟨h1, h2, h3.1.symm, h3.2.symm⟩

/-- The crossings of the window `m` with an arc that follows the window `i` and then the window `j`
are counted by the ends of the arc, which are the same in two tangles with the same ends. -/
theorem exists_count_eq {α α' : Fin 3 → ℝ → ℝ × ℝ × ℝ} (hG : S.HasGenericProjection)
    (hG' : S'.HasGenericProjection) (hR : Replaces S S' a b α α' x lo hi)
    (h : Crosses S x lo hi p) (h' : Crosses S' x lo hi p') {i j m : Fin 3} (hij : i ≠ j)
    (him : i ≠ m) (hjm : j ≠ m) (h1 : p i j ∈ Ioo (lo i) (hi i)) (h2 : p j i ∈ Ioo (lo j) (hi j))
    (h1' : p' i j ∈ Ioo (lo i) (hi i)) (h2' : p' j i ∈ Ioo (lo j) (hi j)) (hi' : p i m ≠ lo i)
    (hj' : p j m ≠ hi j) : ∃ ε δ ε' δ' : ℤ, ε ≠ 0 ∧ δ ≠ 0 ∧ ε' ≠ 0 ∧ δ' ≠ 0 ∧
      ((if p i m < p i j then ε else 0) + if p j i < p j m then δ else 0) =
        (if p' i m < p' i j then ε' else 0) + if p' j i < p' j m then δ' else 0 := by
  obtain ⟨J, ε, δ, hs, ht, hT, hε, hδ, hc⟩ := exists_join h hG hR.apart hR.fills hij him hjm h1 h2
  obtain ⟨J', ε', δ', hs', ht', hT', hε', hδ', hc'⟩ :=
    exists_join h' hG' hR.apart' hR.fills' hij him hjm h1' h2'
  have hlt := hR.apart.lt
  have hne : (openRect a b).Nonempty :=
    ⟨_, hR.fills.inner i ((lo i + hi i) / 2) ⟨by linarith [hlt i], by linarith [hlt i]⟩⟩
  have hlo (n : Fin 3) : lo n ∈ Icc (lo n) (hi n) := left_mem_Icc.2 (hlt n).le
  have hhi (n : Fin 3) : hi n ∈ Icc (lo n) (hi n) := right_mem_Icc.2 (hlt n).le
  have hE : A3P.EndsApart (arc hR.apart.lt hR.fills m).toP J := by
    have k1 (t : ℝ) (ht : t ∈ Icc (lo m) (hi m)) :
        proj (S.curve (x m) t) ≠ proj (S.curve (x i) (lo i)) := fun e =>
      hi' (h.unique i m him _ (hlo i) t ht e.symm).1.symm
    have k2 (t : ℝ) (ht : t ∈ Icc (lo m) (hi m)) :
        proj (S.curve (x m) t) ≠ proj (S.curve (x j) (hi j)) := fun e =>
      hj' (h.unique j m hjm _ (hhi j) t ht e.symm).1.symm
    rw [A3P.EndsApart, Set.disjoint_left, hs, ht]
    rintro q (rfl | rfl) (e | e)
    exacts [k1 _ (hlo m) e, k2 _ (hlo m) e, k1 _ (hhi m) e, k2 _ (hhi m) e]
  refine ⟨ε, δ, ε', δ', hε, hδ, hε', hδ', ?_⟩
  rw [← hc, ← hc']
  exact A3P.count_law (isClosedDisc_rect hne) _ _ _ _ hT hT' hE
    ⟨congrArg proj (hR.lo_eq m).symm, congrArg proj (hR.hi_eq m).symm⟩
    ⟨by rw [hs, hs', hR.lo_eq], by rw [ht, ht', hR.hi_eq]⟩

/-- **The crossings of three windows do not lie over the boundary of the rectangle**, if the first
window meets the two others in opposite orders in two tangles with the same ends. -/
theorem mem_Ioo_of_flip {α α' : Fin 3 → ℝ → ℝ × ℝ × ℝ} (hG : S.HasGenericProjection)
    (hG' : S'.HasGenericProjection) (hR : Replaces S S' a b α α' x lo hi)
    (h : Crosses S x lo hi p) (h' : Crosses S' x lo hi p')
    (hflip : p 0 1 < p 0 2 ↔ p' 0 2 < p' 0 1) :
    ∀ i j, i ≠ j → p i j ∈ Ioo (lo i) (hi i) := by
  have hbd {i j : Fin 3} (hij : i ≠ j) (hn : p i j ∉ Ioo (lo i) (hi i)) :=
    eq_end_of_notMem_Ioo hR.fills hR.lo_eq hR.hi_eq h h' hij hn
  have hne := h.ne hG hR.apart (i := 0) (j := 1) (m := 2) (by decide) (by decide) (by decide)
  have hne' := h'.ne hG' hR.apart' (i := 0) (j := 1) (m := 2) (by decide) (by decide) (by decide)
  have h01 : p 0 1 ∈ Ioo (lo 0) (hi 0) := by
    by_contra hn
    obtain ⟨h1, -, h2, -⟩ := hbd (by decide) hn
    have hp := h.mem 0 2 (by decide)
    have hp' := h'.mem 0 2 (by decide)
    rcases h1 with h1 | h1
    · have h4 := hflip.1 (lt_of_le_of_ne (h1 ▸ hp.1) hne)
      rw [h2, h1] at h4
      exact absurd hp'.1 (not_le.2 h4)
    · have h4 := hflip.2 (lt_of_le_of_ne (h2 ▸ h1 ▸ hp'.2) hne'.symm)
      rw [h1] at h4
      exact absurd hp.2 (not_le.2 h4)
  have h02 : p 0 2 ∈ Ioo (lo 0) (hi 0) := by
    by_contra hn
    obtain ⟨h1, -, h2, -⟩ := hbd (by decide) hn
    have hp := h.mem 0 1 (by decide)
    have hp' := h'.mem 0 1 (by decide)
    rcases h1 with h1 | h1
    · have h4 := hflip.2 (lt_of_le_of_ne (h2 ▸ h1 ▸ hp'.1) hne'.symm)
      rw [h1] at h4
      exact absurd hp.1 (not_le.2 h4)
    · have h4 := hflip.1 (lt_of_le_of_ne (h1 ▸ hp.2) hne)
      rw [h2, h1] at h4
      exact absurd hp'.2 (not_le.2 h4)
  have hswap {i j : Fin 3} (hij : i ≠ j) (hp : p i j ∈ Ioo (lo i) (hi i)) :
      p j i ∈ Ioo (lo j) (hi j) := by
    by_contra hn
    obtain ⟨-, h2 | h2, -⟩ := hbd hij.symm hn
    · exact hp.1.ne' h2
    · exact hp.2.ne h2
  have h10 := hswap (by decide) h01
  have hprime {i j : Fin 3} (hij : i ≠ j) (hp : p i j ∈ Ioo (lo i) (hi i)) :
      p' i j ∈ Ioo (lo i) (hi i) := by
    by_contra hn
    obtain ⟨-, -, h3, -⟩ := eq_end_of_notMem_Ioo hR.fills' (fun j => (hR.lo_eq j).symm)
      (fun j => (hR.hi_eq j).symm) h' h hij hn
    exact hn (h3 ▸ hp)
  have h01' := hprime (by decide) h01
  have h10' := hprime (by decide) h10
  have h12 : p 1 2 ∈ Ioo (lo 1) (hi 1) := by
    by_contra hn
    obtain ⟨h1 | h1, -, h2, -⟩ := hbd (by decide) hn
    · obtain ⟨ε, δ, ε', δ', hε, -, hε', -, hc⟩ := exists_count_eq hG hG' hR h h' (i := 0) (j := 1)
        (m := 2) (by decide) (by decide) (by decide) h01 h10 h01' h10' h02.1.ne'
        (h1 ▸ (hR.apart.lt 1).ne)
      have k : ¬ p 1 0 < p 1 2 := by rw [h1]; exact h10.1.not_gt
      have k' : ¬ p' 1 0 < p' 1 2 := by rw [h2, h1]; exact h10'.1.not_gt
      rw [if_neg k, if_neg k', add_zero, add_zero] at hc
      rcases lt_or_gt_of_ne hne with h3 | h3
      · rw [if_neg h3.not_gt, if_pos (hflip.1 h3)] at hc
        exact hε' hc.symm
      · rw [if_pos h3, if_neg fun h4 => h3.not_gt (hflip.2 h4)] at hc
        exact hε hc
    · obtain ⟨ε, δ, ε', δ', -, hδ, -, hδ', hc⟩ := exists_count_eq hG hG' hR h h' (i := 1) (j := 0)
        (m := 2) (by decide) (by decide) (by decide) h10 h01 h10' h01' (h1 ▸ (hR.apart.lt 1).ne')
        h02.2.ne
      have k : ¬ p 1 2 < p 1 0 := by rw [h1]; exact h10.2.not_gt
      have k' : ¬ p' 1 2 < p' 1 0 := by rw [h2, h1]; exact h10'.2.not_gt
      rw [if_neg k, if_neg k', zero_add, zero_add] at hc
      rcases lt_or_gt_of_ne hne with h3 | h3
      · rw [if_pos h3, if_neg (hflip.1 h3).not_gt] at hc
        exact hδ hc
      · rw [if_neg h3.not_gt, if_pos (lt_of_le_of_ne
          (not_lt.1 fun h4 => h3.not_gt (hflip.2 h4)) hne')] at hc
        exact hδ' hc.symm
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h01, h02, h10, absurd rfl hij, h12, hswap (by decide) h02,
    hswap (by decide) h12, absurd rfl hij]

/-- If the windows of a tangle over a rectangle have no double points and cross inside only, then no
crossing lies over the boundary of the rectangle. -/
theorem crossings_inter_subset (hF : Fills S a b x lo hi)
    (hinj : ∀ j, InjOn (fun t => proj (S.curve (x j) t)) (Icc (lo j) (hi j)))
    (h : Crosses S x lo hi p) (hp : ∀ i j, i ≠ j → p i j ∈ Ioo (lo i) (hi i)) :
    S.crossings ∩ rect a b ⊆ openRect a b := by
  rintro c ⟨⟨u, hu, v, hv, hne, huc, hvc⟩, hc⟩
  have hu' : proj u ∈ rect a b := huc ▸ hc
  have hv' : proj v ∈ rect a b := hvc ▸ hc
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 (hF.carrier_inter.subset ⟨hu, hu'⟩)
  obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 (hF.carrier_inter.subset ⟨hv, hv'⟩)
  rcases eq_or_ne i j with rfl | hij
  · exact absurd (congrArg _ (hinj i hs ht (huc.trans hvc.symm))) hne
  · rw [← huc, (h.unique i j hij s hs t ht (huc.trans hvc.symm)).1]
    exact hF.inner i _ (hp i j hij)

/-! ### The order of points on an arc -/

/-- Two parametrisations of an arc that start at the same end run through it in the same order. -/
theorem lt_iff_lt_of_image_subset {γ α : ℝ → ℝ × ℝ × ℝ} {u v : ℝ} (hγ : Continuous γ)
    (hinj : InjOn γ (Icc u v)) (hα : ContinuousOn α (Icc 0 1)) (hα' : InjOn α (Icc 0 1))
    (himg : α '' Icc 0 1 ⊆ γ '' Icc u v) {σ τ s t : ℝ} (hσ : σ ∈ Icc u v) (hτ : τ ∈ Icc u v)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (e₁ : γ σ = α s) (e₂ : γ τ = α t) :
    (γ u = α 0 → (σ < τ ↔ s < t)) ∧ (γ v = α 0 → (σ < τ ↔ t < s)) := by
  have huv : u ≤ v := hσ.1.trans hσ.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨g, hg, hgα⟩ := exists_continuousOn_lift isCompact_Icc Subset.rfl hγ.continuousOn hinj hα
    (fun y hy => himg ⟨y, hy, rfl⟩) fun _ _ _ ht _ => ht
  have hginj : InjOn g (Icc 0 1) := fun y hy z hz e =>
    hα' hy hz (by rw [← (hgα y hy).2, ← (hgα z hz).2, e])
  obtain rfl : g s = σ := hinj (hgα s hs).1 hσ ((hgα s hs).2.trans e₁.symm)
  obtain rfl : g t = τ := hinj (hgα t ht).1 hτ ((hgα t ht).2.trans e₂.symm)
  refine ⟨fun hu => ?_, fun hv => ?_⟩ <;>
    rcases hg.strictMonoOn_of_injOn_Icc' zero_le_one hginj with hm | hm
  · exact hm.lt_iff_lt hs ht
  · have h2 : g 0 = u := hinj (hgα 0 h0).1 (left_mem_Icc.2 huv) ((hgα 0 h0).2.trans hu.symm)
    exact absurd (hgα 1 h1).1.1 (not_le.2 (h2 ▸ hm h0 h1 zero_lt_one))
  · have h2 : g 0 = v := hinj (hgα 0 h0).1 (right_mem_Icc.2 huv) ((hgα 0 h0).2.trans hv.symm)
    exact absurd (hgα 1 h1).1.2 (not_le.2 (h2 ▸ hm h0 h1 zero_lt_one))
  · exact hm.lt_iff_gt hs ht

/-! ### Signs and orders -/

/-- A product of two numbers is positive if they have the same sign. -/
theorem mul_pos_iff_iff {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) : 0 < u * v ↔ (0 < u ↔ 0 < v) := by
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv
  · exact iff_of_true (mul_pos_of_neg_of_neg hu hv) (iff_of_false hu.not_gt hv.not_gt)
  · exact iff_of_false (mul_neg_of_neg_of_pos hu hv).not_gt fun h => hu.not_gt (h.2 hv)
  · exact iff_of_false (mul_neg_of_pos_of_neg hu hv).not_gt fun h => hv.not_gt (h.1 hu)
  · exact iff_of_true (mul_pos hu hv) (iff_of_true hu hv)

/-- Two numbers have the same sign exactly when both or neither are positive. -/
theorem sign_eq_iff {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (SignType.sign u : ℤ) = (SignType.sign v : ℤ) ↔ (0 < u ↔ 0 < v) := by
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv <;>
    simp [sign_neg, sign_pos, hu, hv, hu.not_gt, hv.not_gt]

/-- The corners of a triangle turn the same way, if the directions `u`, `v`, `w` of its sides and
the signs `d`, `e`, `f` of its corners fit together. -/
theorem corners_pos {u v w d e f : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (hf : f ≠ 0) (h₁ : (0 < u ↔ 0 < v) ↔ (0 < e ↔ 0 < f))
    (h₂ : (0 < v ↔ 0 < w) ↔ (0 < d ↔ 0 < e)) :
    0 < (u * v * d) * (u * w * e) ∧ 0 < (u * v * d) * (v * w * f) := by
  have h₃ : (0 < u ↔ 0 < w) ↔ (0 < d ↔ 0 < f) := by grind
  rw [← mul_pos_iff_iff hv hw, ← mul_pos_iff_iff hd he,
    ← mul_pos_iff_iff (mul_ne_zero hv hw) (mul_ne_zero hd he)] at h₂
  rw [← mul_pos_iff_iff hu hw, ← mul_pos_iff_iff hd hf,
    ← mul_pos_iff_iff (mul_ne_zero hu hw) (mul_ne_zero hd hf)] at h₃
  constructor
  · calc 0 < u ^ 2 * (v * w * (d * e)) := mul_pos (by positivity) h₂
      _ = _ := by ring
  · calc 0 < v ^ 2 * (u * w * (d * f)) := mul_pos (by positivity) h₃
      _ = _ := by ring

/-- Three windows of a tangle that cross pairwise once, as three arcs in the rectangle. -/
def three (h : IsLocalChange S S' x lo hi) (hF : Fills S a b x lo hi) (hc : Crosses S x lo hi p) :
    A3.Three' (rect a b) where
  A := arc h.lt hF
  apart _ _ hij := endsApart_arc h hF hij
  transverse _ _ hij := transverse_arc h.generic (apart_of_isLocalChange h) hF hij
  p i j := (p i j, p j i)
  single _ _ hij := hc.cross_arc (apart_of_isLocalChange h) hF hij.ne
  no_triple i j m hij hmi hmj := by
    rintro ⟨t, ht, e⟩
    exact hc.notMem h.generic (apart_of_isLocalChange h) hij.ne hmi.symm hmj.symm ht e.symm

/-- **Windows in layers that cross pairwise once** are the two sides of a triangle, if the first
window meets the two others in opposite orders. -/
theorem isTriangleChange_of_crosses (h : IsLocalChange S S' x lo hi) (hF : Fills S a b x lo hi)
    (hF' : Fills S' a b x lo hi)
    (hinj : ∀ j, InjOn (fun t => proj (S.curve (x j) t)) (Icc (lo j) (hi j)))
    (hinj' : ∀ j, InjOn (fun t => proj (S'.curve (x j) t)) (Icc (lo j) (hi j)))
    (hc : Crosses S x lo hi p) (hc' : Crosses S' x lo hi p')
    (hfront : ∀ i j, i < j → (S.curve (x i) (p i j)).2.1 < (S.curve (x j) (p j i)).2.1)
    (hfront' : ∀ i j, i < j → (S'.curve (x i) (p' i j)).2.1 < (S'.curve (x j) (p' j i)).2.1)
    (hflip : p 0 1 < p 0 2 ↔ p' 0 2 < p' 0 1) : IsTriangleChange S S' x lo hi p p' := by
  have hA := apart_of_isLocalChange h
  have hA' := apart_of_isLocalChange h.symm
  have hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) (rect a b) := isClosedDisc_rect
    ⟨_, hF.inner 0 ((lo 0 + hi 0) / 2) ⟨by linarith [h.lt 0], by linarith [h.lt 0]⟩⟩
  have hE (i : Fin 3) := sameEnds_arc h hF hF' i
  have hne {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) : p i j ≠ p i m :=
    hc.ne h.generic hA hij him hjm
  have hne' {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) : p' i j ≠ p' i m :=
    hc'.ne h.generic' hA' hij him hjm
  -- the orders of the crossings on the windows
  have hopp : ∀ i, (three h hF hc).order i ↔ ¬ (three h.symm hF' hc').order i := by
    refine (A3.three_arcs_two hK (three h hF hc) (three h.symm hF' hc') hE).resolve_left
      fun h1 => ?_
    have h2 : p 0 1 < p 0 2 ↔ p' 0 1 < p' 0 2 := h1 0
    rcases lt_or_gt_of_ne (hne (i := 0) (j := 1) (m := 2) (by decide) (by decide) (by decide))
      with h3 | h3
    · exact (h2.1 h3).not_gt (hflip.1 h3)
    · rcases lt_or_gt_of_ne (hne' (i := 0) (j := 1) (m := 2) (by decide) (by decide) (by decide))
        with h4 | h4
      exacts [h3.not_gt (h2.2 h4), h3.not_gt (hflip.2 h4)]
  have hord {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
      (ho : p i j < p i m ↔ ¬ p' i j < p' i m) :
      (p i j < p i m ↔ p' i m < p' i j) ∧ (p i m < p i j ↔ p' i j < p' i m) := by
    rcases lt_or_gt_of_ne (hne hij him hjm) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne' hij him hjm) with h2 | h2
    · exact absurd h2 (ho.1 h1)
    · exact ⟨iff_of_true h1 h2, iff_of_false h1.not_gt h2.not_gt⟩
    · exact ⟨iff_of_false h1.not_gt h2.not_gt, iff_of_true h1 h2⟩
    · exact absurd (ho.2 h2.not_gt) h1.not_gt
  have o0 := hord (i := 0) (j := 1) (m := 2) (by decide) (by decide) (by decide) (hopp 0)
  have o1 := hord (i := 1) (j := 0) (m := 2) (by decide) (by decide) (by decide) (hopp 1)
  have o2 := hord (i := 2) (j := 0) (m := 1) (by decide) (by decide) (by decide) (hopp 2)
  -- the signs of the crossings
  have hd {i j : Fin 3} (hij : i ≠ j) :
      det2 (proj (deriv (S.curve (x i)) (p i j))) (proj (deriv (S.curve (x j)) (p j i))) ≠ 0 := by
    have := transverse_arc h.generic hA hF hij (p i j, p j i)
      ⟨hc.mem i j hij, hc.mem j i hij.symm, hc.proj_eq i j hij⟩
    rwa [deriv_arc, deriv_arc] at this
  have hd' {i j : Fin 3} (hij : i ≠ j) : det2 (proj (deriv (S'.curve (x i)) (p' i j)))
      (proj (deriv (S'.curve (x j)) (p' j i))) ≠ 0 := by
    have := transverse_arc h.generic' hA' hF' hij (p' i j, p' j i)
      ⟨hc'.mem i j hij, hc'.mem j i hij.symm, hc'.proj_eq i j hij⟩
    rwa [deriv_arc, deriv_arc] at this
  have hσ (i j : Fin 3) : (three h hF hc).σ i j = (SignType.sign
      (det2 (proj (deriv (S.curve (x i)) (p i j))) (proj (deriv (S.curve (x j)) (p j i)))) : ℤ) :=
    sgn_arc h.lt hF i j _ _
  obtain ⟨h3, h4⟩ := A3.three_arcs hK (three h hF hc)
  rw [hσ, hσ, sign_eq_iff (hd (by decide)) (hd (by decide))] at h3 h4
  have hturn := corners_pos (u := p 0 2 - p 0 1) (v := p 1 2 - p 1 0) (w := p 2 1 - p 2 0)
    (sub_ne_zero.2 (hne (by decide) (by decide) (by decide)))
    (sub_ne_zero.2 (hne (by decide) (by decide) (by decide)))
    (sub_ne_zero.2 (hne (by decide) (by decide) (by decide)))
    (hd (i := 0) (j := 1) (by decide)) (hd (i := 0) (j := 2) (by decide))
    (hd (i := 1) (j := 2) (by decide)) (by rw [sub_pos, sub_pos]; exact h3)
    (by rw [sub_pos, sub_pos]; exact h4)
  refine ⟨h, hinj, hinj', fun i j hij => ?_, fun i j hij => ?_, hc.proj_eq, hc'.proj_eq, hc.unique,
    hc'.unique, hfront, hfront', fun i j hij => ?_, fun i j m hij him hjm => ?_, ?_, ?_⟩
  · exact (mem_Ioo_of_proj_eq h hF hij (hc.mem i j hij) (hc.mem j i hij.symm)
      (hc.proj_eq i j hij)).1
  · exact (mem_Ioo_of_proj_eq h.symm hF' hij (hc'.mem i j hij) (hc'.mem j i hij.symm)
      (hc'.proj_eq i j hij)).1
  · have e := A3.sgn_single_eq hK (transverse_arc h.generic hA hF hij.ne)
      (transverse_arc h.generic' hA' hF' hij.ne) (endsApart_arc h hF hij.ne) (hE i) (hE j)
      (hc.cross_arc hA hF hij.ne) (hc'.cross_arc hA' hF' hij.ne)
    rw [sgn_arc, sgn_arc, sign_eq_iff (hd hij.ne) (hd' hij.ne)] at e
    exact (mul_pos_iff_iff (hd hij.ne) (hd' hij.ne)).2 e
  · fin_cases i <;> fin_cases j <;> fin_cases m <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl him
      | exact absurd rfl hjm
      | exact o0.1
      | exact o0.2
      | exact o1.1
      | exact o1.2
      | exact o2.1
      | exact o2.2
  · exact hturn.1
  · exact hturn.2

/-! ### The triple point move -/

/-- A statement on the three indices. -/
theorem forall_fin_three {P : Fin 3 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) : ∀ j, P j := by
  intro j
  fin_cases j
  exacts [h₀, h₁, h₂]

/-- Strands that cross pairwise once, each over the later ones, lie in layers. -/
theorem layered_of_crossOnceAt {α : Fin 3 → ℝ → ℝ × ℝ × ℝ}
    (hα : ∀ j, InjOn (fun t => proj (α j t)) (Icc 0 1))
    (h : ∀ i j, i < j → ∃ u v, CrossOnceAt (α i '' Icc 0 1) (α j '' Icc 0 1) u v) : Layered α := by
  refine ⟨hα, fun i j hij s hs t ht e => ?_⟩
  obtain ⟨u, v, hu, hv, huv, hun⟩ := h i j hij
  obtain ⟨h1, h2⟩ := hun _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
  rw [h1, h2]
  exact huv.2

/-- The crossing of two windows is the crossing of the strands. -/
theorem Crosses.curve_eq (h : Crosses S x lo hi p) {α : Fin 3 → ℝ → ℝ × ℝ × ℝ}
    (himg : ∀ j, S.curve (x j) '' Icc (lo j) (hi j) = α j '' Icc 0 1) {i j : Fin 3} (hij : i ≠ j)
    {u v : ℝ × ℝ × ℝ} (hc : CrossOnceAt (α i '' Icc 0 1) (α j '' Icc 0 1) u v) :
    S.curve (x i) (p i j) = u :=
  (hc.2.2.2 _ (himg i ▸ ⟨_, h.mem i j hij, rfl⟩) _ (himg j ▸ ⟨_, h.mem j i hij.symm, rfl⟩)
    (h.proj_eq i j hij)).1

/-- **The two tangles of a triple point move have parametrisations that are the two sides of a
triangle of three windows**, and the windows fill the rectangle of the move. -/
theorem exists_isTriangleChange (h : IsTriplePointMove T T') :
    ∃ (S S' : TangleB k l) (a b : ℝ × ℝ) (x : Fin 3 → Fin k ⊕ Fin l) (lo hi : Fin 3 → ℝ)
      (p p' : Fin 3 → Fin 3 → ℝ), SameImage S T ∧ SameImage S' T' ∧ Fills S a b x lo hi ∧
        Fills S' a b x lo hi ∧ IsTriangleChange S S' x lo hi p p' := by
  obtain ⟨a, b, hA, α, β, γ, α', β', γ', hα, hβ, hγ, hα', hβ', hγ', hα0, hα1, hβ0, hβ1, hγ0, hγ1,
    hT, hT', iα, iβ, iγ, iα', iβ', iγ', s, hs, u, hu, s', hs', u', hu', q₁, q₂, q₃, r₃, q₁', q₂',
    q₃', r₃', c₁, c₂, c₃, c₁', c₂', c₃', hflip⟩ := h
  have hcr : ∀ i j : Fin 3, i < j →
      ∃ u v, CrossOnceAt (![α, β, γ] i '' Icc 0 1) (![α, β, γ] j '' Icc 0 1) u v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact ⟨_, _, c₁⟩
      | exact ⟨_, _, c₂⟩
      | exact ⟨_, _, c₃⟩
  have hcr' : ∀ i j : Fin 3, i < j →
      ∃ u v, CrossOnceAt (![α', β', γ'] i '' Icc 0 1) (![α', β', γ'] j '' Icc 0 1) u v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact ⟨_, _, c₁'⟩
      | exact ⟨_, _, c₂'⟩
      | exact ⟨_, _, c₃'⟩
  have hl : Layered ![α, β, γ] := layered_of_crossOnceAt (forall_fin_three iα iβ iγ) hcr
  have hl' : Layered ![α', β', γ'] := layered_of_crossOnceAt (forall_fin_three iα' iβ' iγ') hcr'
  have hun {ρ σ τ : ℝ → ℝ × ℝ × ℝ} : ρ '' Icc 0 1 ∪ σ '' Icc 0 1 ∪ τ '' Icc 0 1 =
      ⋃ j, ![ρ, σ, τ] j '' Icc 0 1 := by
    ext p
    simp [Fin.exists_fin_succ, or_assoc]
  obtain ⟨S, S', x, lo, hi, hS, hS', hR⟩ :=
    exists_windows (r := 3) (α := ![α, β, γ]) (α' := ![α', β', γ']) hA
      (forall_fin_three hα hβ hγ) (forall_fin_three hα' hβ' hγ') (forall_fin_three hα0 hβ0 hγ0)
      (forall_fin_three hα1 hβ1 hγ1) hl hl' (hun ▸ hT) (hun ▸ hT')
  have hG : S.HasGenericProjection :=
    hasGenericProjection_of_carrier_eq hS.1.symm hS.2.1.symm hS.2.2.symm hA.2.2.1
  have hG' : S'.HasGenericProjection :=
    hasGenericProjection_of_carrier_eq hS'.1.symm hS'.2.1.symm hS'.2.2.symm hA.2.2.2.1
  obtain ⟨p, hp⟩ := exists_crosses hR.image_eq hR.apart hcr
  obtain ⟨p', hp'⟩ := exists_crosses hR.image_eq' hR.apart' hcr'
  have hne := hp.ne hG hR.apart (i := 0) (j := 1) (m := 2) (by decide) (by decide) (by decide)
  have hne' := hp'.ne hG' hR.apart' (i := 0) (j := 1) (m := 2) (by decide) (by decide) (by decide)
  have hpflip : p 0 1 < p 0 2 ↔ p' 0 2 < p' 0 1 := by
    have e1 : S.curve (x 0) (p 0 1) = α s := hp.curve_eq hR.image_eq (by decide) c₁
    have e2 : S.curve (x 0) (p 0 2) = α u := hp.curve_eq hR.image_eq (by decide) c₂
    have e1' : S'.curve (x 0) (p' 0 1) = α' s' := hp'.curve_eq hR.image_eq' (by decide) c₁'
    have e2' : S'.curve (x 0) (p' 0 2) = α' u' := hp'.curve_eq hR.image_eq' (by decide) c₂'
    have h1 := lt_iff_lt_of_image_subset (S.comp_contDiff (x 0)).continuous (hR.apart.injOn 0) hα.1
      hα.2.1 (hR.image_eq 0).superset (hp.mem 0 1 (by decide)) (hp.mem 0 2 (by decide)) hs hu e1 e2
    have h2 := lt_iff_lt_of_image_subset (S'.comp_contDiff (x 0)).continuous (hR.apart'.injOn 0)
      hα'.1 hα'.2.1 (hR.image_eq' 0).superset (hp'.mem 0 2 (by decide)) (hp'.mem 0 1 (by decide))
      hu' hs' e2' e1'
    rcases hR.ends 0 with ⟨h3, -⟩ | ⟨-, h3⟩
    · rw [h1.1 h3, h2.1 ((hR.lo_eq 0).trans (h3.trans hα0))]
      exact hflip
    · rw [h1.2 h3, h2.2 ((hR.hi_eq 0).trans (h3.trans hα0))]
      have h4 : s ≠ u := by
        rintro rfl
        exact hne (hR.apart.injOn 0 (hp.mem 0 1 (by decide)) (hp.mem 0 2 (by decide))
          (e1.trans e2.symm))
      have h5 : s' ≠ u' := by
        rintro rfl
        exact hne' (hR.apart'.injOn 0 (hp'.mem 0 1 (by decide)) (hp'.mem 0 2 (by decide))
          (e1'.trans e2'.symm))
      rcases lt_or_gt_of_ne h4 with h6 | h6 <;> rcases lt_or_gt_of_ne h5 with h7 | h7
      · exact absurd (hflip.1 h6) h7.not_gt
      · exact iff_of_false h6.not_gt h7.not_gt
      · exact iff_of_true h6 h7
      · exact absurd (hflip.2 h7) h6.not_gt
  have hinj := injOn_of_layered hR.apart hl hR.image_eq
  have hloc := hR.isLocalChange (crossings_inter_subset hR.fills hinj hp
    (mem_Ioo_of_flip hG hG' hR hp hp' hpflip))
  exact ⟨S, S', a, b, x, lo, hi, p, p', hS, hS', hR.fills, hR.fills',
    isTriangleChange_of_crosses hloc hR.fills hR.fills' hinj
      (injOn_of_layered hR.apart' hl' hR.image_eq') hp hp'
      (fun i j hij => front_of_layered hl hR.image_eq hij (hp.mem i j hij.ne)
        (hp.mem j i hij.ne') (hp.proj_eq i j hij.ne))
      (fun i j hij => front_of_layered hl' hR.image_eq' hij (hp'.mem i j hij.ne)
        (hp'.mem j i hij.ne') (hp'.proj_eq i j hij.ne)) hpflip⟩

/-- The point of a strand that belongs to a parameter of the window. -/
theorem strand_div (hlt : ∀ j, lo j < hi j) (j : Fin 3) (t : ℝ) :
    strand S x lo hi j ((t - lo j) / (hi j - lo j)) = S.curve (x j) t := by
  rw [strand, div_mul_cancel₀ _ (sub_pos.2 (hlt j)).ne', add_sub_cancel]

/-- **The two sides of a triangle of windows that fill a rectangle** are related by a triple point
move. -/
theorem isTriplePointMove_of_isTriangleChange (h : IsTriangleChange S S' x lo hi p p')
    (hF : Fills S a b x lo hi) (hF' : Fills S' a b x lo hi) : IsTriplePointMove S S' := by
  have hlt := h.base.lt
  have hend (R : TangleB k l) (j : Fin 3) : strand R x lo hi j 0 = R.curve (x j) (lo j) ∧
      strand R x lo hi j 1 = R.curve (x j) (hi j) := by simp [strand]
  have h0 (j : Fin 3) : strand S x lo hi j 0 = strand S' x lo hi j 0 := by
    rw [(hend S j).1, (hend S' j).1, curve_end_eq h.base j (Or.inl rfl)]
  have h1 (j : Fin 3) : strand S x lo hi j 1 = strand S' x lo hi j 1 := by
    rw [(hend S j).2, (hend S' j).2, curve_end_eq h.base j (Or.inr rfl)]
  have hcov {R : TangleB k l} (hR : Fills R a b x lo hi) : R.carrier ∩ proj ⁻¹' rect a b =
      strand R x lo hi 0 '' Icc 0 1 ∪ strand R x lo hi 1 '' Icc 0 1 ∪
        strand R x lo hi 2 '' Icc 0 1 := by
    rw [hR.carrier_inter, image_strand hlt, image_strand hlt, image_strand hlt]
    ext p
    simp [Fin.exists_fin_succ, or_assoc]
  have hinj {R : TangleB k l}
      (hR : ∀ j, InjOn (fun t => proj (R.curve (x j) t)) (Icc (lo j) (hi j))) (j : Fin 3) :
      InjOn (proj ∘ strand R x lo hi j) (Icc 0 1) := by
    have hpos : 0 < hi j - lo j := sub_pos.2 (hlt j)
    have hmaps (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : lo j + t * (hi j - lo j) ∈ Icc (lo j) (hi j) :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    intro s hs t ht e
    exact mul_right_cancel₀ hpos.ne' (add_left_cancel (hR j (hmaps s hs) (hmaps t ht) e))
  have hcross {R : TangleB k l} {q : Fin 3 → Fin 3 → ℝ}
      (hm : ∀ i j, i ≠ j → q i j ∈ Ioo (lo i) (hi i))
      (hq : ∀ i j, i ≠ j → proj (R.curve (x i) (q i j)) = proj (R.curve (x j) (q j i)))
      (hu : ∀ i j, i ≠ j → ∀ s ∈ Icc (lo i) (hi i), ∀ t ∈ Icc (lo j) (hi j),
        proj (R.curve (x i) s) = proj (R.curve (x j) t) → s = q i j ∧ t = q j i)
      (hf : ∀ i j, i < j → (R.curve (x i) (q i j)).2.1 < (R.curve (x j) (q j i)).2.1)
      (i j : Fin 3) (hij : i < j) : CrossOnceAt (strand R x lo hi i '' Icc 0 1)
        (strand R x lo hi j '' Icc 0 1)
        (strand R x lo hi i ((q i j - lo i) / (hi i - lo i))) (R.curve (x j) (q j i)) := by
    rw [strand_div hlt, image_strand hlt, image_strand hlt]
    refine ⟨⟨_, Ioo_subset_Icc_self (hm i j hij.ne), rfl⟩,
      ⟨_, Ioo_subset_Icc_self (hm j i hij.ne'), rfl⟩, ⟨hq i j hij.ne, hf i j hij⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
    obtain ⟨rfl, rfl⟩ := hu i j hij.ne s hs t ht e
    exact ⟨rfl, rfl⟩
  have hpar {i : Fin 3} {t : ℝ} (ht : t ∈ Ioo (lo i) (hi i)) :
      (t - lo i) / (hi i - lo i) ∈ Icc (0 : ℝ) 1 := by
    have hpos : 0 < hi i - lo i := sub_pos.2 (hlt i)
    exact ⟨div_nonneg (by linarith [ht.1]) hpos.le, (div_le_one hpos).2 (by linarith [ht.2])⟩
  have hord {i : Fin 3} (s t : ℝ) :
      (s - lo i) / (hi i - lo i) < (t - lo i) / (hi i - lo i) ↔ s < t := by
    rw [div_lt_div_iff_of_pos_right (sub_pos.2 (hlt i)), sub_lt_sub_iff_right]
  have hc := hcross h.mem h.proj_eq h.unique h.front
  have hc' := hcross h.mem' h.proj_eq' h.unique' h.front'
  exact ⟨a, b, agreeOutside 0 h.base hF hF', strand S x lo hi 0, strand S x lo hi 1,
    strand S x lo hi 2, strand S' x lo hi 0, strand S' x lo hi 1, strand S' x lo hi 2,
    isStrandIn h.base hF 0, isStrandIn h.base hF 1, isStrandIn h.base hF 2,
    isStrandIn h.base.symm hF' 0, isStrandIn h.base.symm hF' 1, isStrandIn h.base.symm hF' 2,
    h0 0, h1 0, h0 1, h1 1, h0 2, h1 2, hcov hF, hcov hF', hinj h.injOn 0, hinj h.injOn 1,
    hinj h.injOn 2, hinj h.injOn' 0, hinj h.injOn' 1, hinj h.injOn' 2,
    _, hpar (h.mem 0 1 (by decide)), _, hpar (h.mem 0 2 (by decide)),
    _, hpar (h.mem' 0 1 (by decide)), _, hpar (h.mem' 0 2 (by decide)),
    _, _, _, _, _, _, _, _, hc 0 1 (by decide), hc 0 2 (by decide), hc 1 2 (by decide),
    hc' 0 1 (by decide), hc' 0 2 (by decide), hc' 1 2 (by decide), by
      rw [hord, hord]
      exact h.flip 0 1 2 (by decide) (by decide) (by decide)⟩

/-- Whether two tangles are related by a triple point move depends only on their images. -/
theorem isTriplePointMove_congr (hT : SameImage S T) (hT' : SameImage S' T')
    (h : IsTriplePointMove S S') : IsTriplePointMove T T' := by
  obtain ⟨hw, hh, hc⟩ := hT
  obtain ⟨hw', hh', hc'⟩ := hT'
  obtain ⟨a, b, ⟨h1, h2, hG, hG', hab, hne, hout⟩, h⟩ := h
  refine ⟨a, b, ⟨by rw [← hw, ← hw', h1], by rw [← hh, ← hh', h2],
    hasGenericProjection_of_carrier_eq hw hh hc hG,
    hasGenericProjection_of_carrier_eq hw' hh' hc' hG', by rwa [← hw, ← hh], hne,
    by rwa [← hc, ← hc']⟩, ?_⟩
  simpa only [hc, hc'] using h

/-- **The third Reidemeister move and triangles of windows.**  Two tangles are related by a triple
point move exactly when their images have parametrisations that are the two sides of a triangle of
three windows, and the windows fill a rectangle. -/
theorem isTriplePointMove_iff_exists_isTriangleChange :
    IsTriplePointMove T T' ↔ ∃ (S S' : TangleB k l) (a b : ℝ × ℝ) (x : Fin 3 → Fin k ⊕ Fin l)
      (lo hi : Fin 3 → ℝ) (p p' : Fin 3 → Fin 3 → ℝ), SameImage S T ∧ SameImage S' T' ∧
        Fills S a b x lo hi ∧ Fills S' a b x lo hi ∧ IsTriangleChange S S' x lo hi p p' :=
  ⟨exists_isTriangleChange, fun ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h⟩ =>
    isTriplePointMove_congr h1 h2 (isTriplePointMove_of_isTriangleChange h h3 h4)⟩

end Published3.Links.TriangleChange
