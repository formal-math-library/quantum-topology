/-
Curves beside the closed paths of a subgraph.
-/
import Canon.Lemmas.Surface.FatGraph.BoundaryCycle
import Canon.Lemmas.Surface.FatGraph.FirstReturn
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Canon.Lemmas.Surface.FatGraph.StripEnds
import Canon.Lemmas.Surface.LoopHomotopic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Curves beside a subgraph

Let every dart of a set of edges be followed by another one at its head.  Beside the set runs,
from each of its darts, a simple closed curve of the thickening: along the strips of the darts of
the set, and across the other edges at each corner.  It misses every edge path of the set and is
homotopic to the closed path which takes at each corner the first dart of the set.

* `Surface.FatGraph.walkLoop`: the loop of the thickening given by a closed edge path.
* `Surface.FatGraph.besideNext`, `Surface.FatGraph.besidePiece`: the pieces of the curve.
* `Surface.FatGraph.exists_besideLoop`: the curve.
-/

noncomputable section

open unitInterval Set Function Topology
open scoped Classical NNReal

namespace Surface

namespace FatGraph

variable {G : FatGraph} {B : Set G.Dart} {u v s e : G.Dart} {l : List G.Dart}

/-- The loop of an edge path in the thickening, once around in each unit of time. -/
def walkLoop (G : FatGraph) (u : G.Dart) (l : List G.Dart) (t : ℝ) : G.Thickening :=
  G.toThickening (G.pathPoint u l (l.length * Int.fract t))

theorem periodic_walkLoop (u : G.Dart) (l : List G.Dart) : Periodic (G.walkLoop u l) 1 :=
  fun t => by simp [walkLoop, Int.fract_add_one]

theorem continuous_walkLoop (h : G.IsWalk u l u) : Continuous (G.walkLoop u l) := by
  refine ContinuousOn.comp_fract'' (f := fun t => G.toThickening (G.pathPoint u l (l.length * t)))
    ((G.toThickening.continuous.comp ((continuous_pathPoint h).comp (by fun_prop))).continuousOn)
    ?_
  simp only [mul_zero, mul_one, h.pathPoint_of_le le_rfl, h.pathPoint_of_ge le_rfl]

/-- The dart after a dart on the way beside a set: along the boundary from a dart of the set,
around the vertex from another one. -/
def besideNext (G : FatGraph) (B : Set G.Dart) (s : G.Dart) : G.Dart :=
  if s ∈ B then G.next s else G.σ s

/-- A piece of the way beside a set, pressed to the graph by the factor `w`: along the strip of a
dart of the set, and for another dart from its strip across the edge into the strip of its
reverse. -/
def besidePiece (G : FatGraph) (B : Set G.Dart) (s : G.Dart) (w t : ℝ) : G.Thickening :=
  if s ∈ B then Thickening.mk s (projIcc 0 1 zero_le_one t) (Real.toNNReal w)
  else if t ≤ 1 / 2 then
    Thickening.mk s (projIcc 0 1 zero_le_one (w * (2 * t / 3))) (Real.toNNReal (w * (1 - 2 * t)))
  else
    Thickening.mk (G.τ s) (projIcc 0 1 zero_le_one (1 - w * ((2 - 2 * t) / 3)))
      (Real.toNNReal (w * (2 * t - 1)))

theorem continuous_besidePiece (G : FatGraph) (B : Set G.Dart) (s : G.Dart) :
    Continuous fun p : ℝ × ℝ => G.besidePiece B s p.1 p.2 := by
  have hmk : ∀ (d : G.Dart) (f g : ℝ × ℝ → ℝ), Continuous f → Continuous g →
      Continuous fun t => Thickening.mk d (projIcc 0 1 zero_le_one (f t)) (Real.toNNReal (g t)) :=
    fun d f g hf hg => continuous_quot_mk.comp (continuous_const.prodMk
      ((continuous_projIcc.comp hf).prodMk (continuous_real_toNNReal.comp hg)))
  unfold besidePiece
  by_cases hs : s ∈ B
  · simp only [hs, if_true]
    exact hmk s _ _ continuous_snd continuous_fst
  · simp only [hs, if_false]
    refine Continuous.if_le (hmk s _ _ (by fun_prop) (by fun_prop))
      (hmk (G.τ s) _ _ (by fun_prop) (by fun_prop)) continuous_snd continuous_const fun p hp => ?_
    rw [hp]
    norm_num
    refine (Quot.sound (StripGlue.bottom s _)).trans ?_
    rw [symm_projIcc]
    ring_nf
    rfl

theorem besidePiece_zero (G : FatGraph) (B : Set G.Dart) (s : G.Dart) (w : ℝ) :
    G.besidePiece B s w 0 = Thickening.mk s 0 (Real.toNNReal w) := by
  unfold besidePiece
  split_ifs with h h' <;> first | norm_num at h' | skip
  all_goals simp

/-- A piece ends where the next one starts. -/
theorem besidePiece_one (G : FatGraph) (B : Set G.Dart) (s : G.Dart) (w : ℝ) :
    G.besidePiece B s w 1 = G.besidePiece B (G.besideNext B s) w 0 := by
  rw [besidePiece_zero, besidePiece, besideNext]
  split_ifs with h h'
  · rw [projIcc_right]
    exact Quot.sound (StripGlue.side s _)
  · norm_num at h'
  · rw [show (1 : ℝ) - w * ((2 - 2 * 1) / 3) = 1 by ring, projIcc_right,
      show w * (2 * 1 - 1) = w by ring]
    refine (Quot.sound (StripGlue.side (G.τ s) _)).trans ?_
    rw [next, G.τ_τ]
    rfl

theorem besideNext_injective (hB : ∀ d ∈ B, G.τ d ∈ B) : Injective (G.besideNext B) := by
  intro a b h
  unfold besideNext next at h
  split_ifs at h with ha hb hb
  · exact G.next_injective h
  · exact absurd (G.σ.injective h ▸ hB a ha) hb
  · exact absurd (G.σ.injective h.symm ▸ hB b hb) ha
  · exact G.σ.injective h

/-! ### Positions in the thickening -/

/-- What is left of a point of the strips after the gluing: the pair of its places on the two
sides of an edge, its one place above the graph, or nothing at a vertex. -/
def placeSet (G : FatGraph) (p : G.Dart × I × ℝ≥0) : Set (G.Dart × ℝ) :=
  if p.2.2 = 0 then
    (if (p.2.1 : ℝ) = 0 ∨ (p.2.1 : ℝ) = 1 then ∅
      else {(p.1, (p.2.1 : ℝ)), (G.τ p.1, 1 - (p.2.1 : ℝ))})
  else if (p.2.1 : ℝ) = 1 then {(G.next p.1, 0)} else {(p.1, (p.2.1 : ℝ))}

theorem placeSet_eq {p q : G.Dart × I × ℝ≥0}
    (h : Thickening.mk p.1 p.2.1 p.2.2 = Thickening.mk q.1 q.2.1 q.2.2) :
    G.placeSet p = G.placeSet q := by
  refine congrArg (Quot.lift G.placeSet ?_) h
  rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
  · simp only [placeSet, if_true, coe_symm_eq, G.τ_τ, sub_sub_cancel]
    by_cases ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1
    · rw [if_pos ht, if_pos (by rcases ht with e | e <;> simp [e])]
    · rw [if_neg ht, if_neg (by intro e; apply ht; rcases e with e | e <;> [right; left] <;>
        linarith), pair_comm]
  · simp only [placeSet]
    split_ifs <;> simp_all

/-- The pieces of the way are disjoint and have no double points. -/
theorem besidePiece_inj {a b : G.Dart} {t t' : ℝ} (ht : t ∈ Ico 0 1)
    (ht' : t' ∈ Ico 0 1) (h : G.besidePiece B a 1 t = G.besidePiece B b 1 t') : a = b ∧ t = t' := by
  have key : ∀ (s : G.Dart) (x : ℝ), x ∈ Ico (0 : ℝ) 1 → ∃ p : G.Dart × I × ℝ≥0,
      G.besidePiece B s 1 x = Thickening.mk p.1 p.2.1 p.2.2 ∧
      ((s ∈ B ∧ (p.2.2 : ℝ) = 1 ∧ G.placeSet p = {(s, x)}) ∨
       (s ∉ B ∧ x < 1 / 2 ∧ (p.2.2 : ℝ) = 1 - 2 * x ∧ G.placeSet p = {(s, 2 * x / 3)}) ∨
       (s ∉ B ∧ x = 1 / 2 ∧ (p.2.2 : ℝ) = 0 ∧ G.placeSet p = {(s, 1 / 3), (G.τ s, 2 / 3)}) ∨
       (s ∉ B ∧ 1 / 2 < x ∧ (p.2.2 : ℝ) = 2 * x - 1 ∧
          G.placeSet p = {(G.τ s, (1 + 2 * x) / 3)})) := by
    intro s x ⟨hx0, hx1⟩
    by_cases hs : s ∈ B
    · refine ⟨(s, projIcc 0 1 zero_le_one x, 1), by simp [besidePiece, hs], Or.inl ⟨hs, by simp,
        ?_⟩⟩
      simp [placeSet, projIcc_of_mem zero_le_one ⟨hx0, hx1.le⟩, hx1.ne]
    rcases lt_trichotomy x (1 / 2) with hx | hx | hx
    · refine ⟨(s, projIcc 0 1 zero_le_one (2 * x / 3), Real.toNNReal (1 - 2 * x)),
        by simp only [besidePiece, hs, if_false, hx.le, if_true, one_mul], Or.inr (Or.inl ⟨hs, hx,
          Real.coe_toNNReal _ (by linarith), ?_⟩)⟩
      have h1 : Real.toNNReal (1 - 2 * x) ≠ 0 := (Real.toNNReal_pos.2 (by linarith)).ne'
      simp only [placeSet, h1, if_false,
        projIcc_of_mem zero_le_one (show 2 * x / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)]
      rw [if_neg (by linarith)]
    · refine ⟨(s, projIcc 0 1 zero_le_one (2 * x / 3), Real.toNNReal (1 - 2 * x)),
        by simp only [besidePiece, hs, if_false, hx.le, if_true, one_mul],
        Or.inr (Or.inr (Or.inl ⟨hs, hx, ?_, ?_⟩))⟩
      · subst hx
        norm_num
      · subst hx
        have h3 : ((projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2) / 3) : I) : ℝ) = 1 / 3 := by
          rw [projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
          norm_num
        simp only [placeSet, show Real.toNNReal (1 - 2 * (1 / 2)) = 0 by norm_num, if_true, h3]
        norm_num
    · refine ⟨(G.τ s, projIcc 0 1 zero_le_one ((1 + 2 * x) / 3), Real.toNNReal (2 * x - 1)),
        by simp only [besidePiece, hs, if_false, not_le.2 hx, one_mul,
          show (1 : ℝ) - (2 - 2 * x) / 3 = (1 + 2 * x) / 3 by ring], Or.inr (Or.inr (Or.inr ⟨hs, hx,
          Real.coe_toNNReal _ (by linarith), ?_⟩))⟩
      have h1 : Real.toNNReal (2 * x - 1) ≠ 0 := (Real.toNNReal_pos.2 (by linarith)).ne'
      simp only [placeSet, h1, if_false, projIcc_of_mem zero_le_one
        (show (1 + 2 * x) / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)]
      rw [if_neg (by linarith)]
  obtain ⟨p, hp, hpc⟩ := key a t ht
  obtain ⟨q, hq, hqc⟩ := key b t' ht'
  rw [hp, hq] at h
  have hy : (p.2.2 : ℝ) = q.2.2 := congrArg (fun z : ℝ≥0 => (z : ℝ))
    (congrArg G.height h)
  have hs := placeSet_eq h
  have h1 := ht.1
  have h2 := ht'.1
  rcases hpc with ⟨ha, hpy, hps⟩ | ⟨ha, hx, hpy, hps⟩ | ⟨ha, hx, hpy, hps⟩ | ⟨ha, hx, hpy, hps⟩ <;>
    rcases hqc with ⟨hb, hqy, hqs⟩ | ⟨hb, hx', hqy, hqs⟩ | ⟨hb, hx', hqy, hqs⟩ |
      ⟨hb, hx', hqy, hqs⟩ <;> rw [hpy, hqy] at hy <;> rw [hps, hqs] at hs <;>
    first
      | (exfalso; linarith [ht.2, ht'.2])
      | skip
  all_goals try simp only [singleton_eq_singleton_iff, Prod.mk.injEq] at hs
  · exact hs
  · exact absurd (hs.1 ▸ ha) hb
  · exact absurd (hs.1.symm ▸ hb) ha
  · exact ⟨hs.1, by linarith [hs.2]⟩
  · linarith [hs.2]
  · refine ⟨?_, by linarith⟩
    have := hs.subset (mem_insert (a, (1 : ℝ) / 3) {(G.τ a, 2 / 3)})
    rcases this with e | e
    · exact congrArg Prod.fst e
    · have := congrArg Prod.snd (mem_singleton_iff.1 e)
      norm_num at this
  · linarith [hs.2]
  · exact ⟨Function.Involutive.injective G.τ_τ hs.1, by linarith [hs.2]⟩

/-- The way beside a set meets the graph only inside the edges outside the set. -/
theorem besidePiece_ne_toThickening (hB : ∀ d ∈ B, G.τ d ∈ B) (hl : ∀ x ∈ l, x ∈ B)
    (x r : ℝ) : G.besidePiece B s 1 x ≠ G.toThickening (G.pathPoint u l r) := by
  obtain ⟨d, t, hd, ht⟩ : ∃ (d : G.Dart) (t : I), (d ∈ B ∨ t = 0) ∧
      G.toThickening (G.pathPoint u l r) = Thickening.mk d t 0 := by
    rcases eq_or_ne l [] with rfl | hne
    · exact ⟨u, 0, Or.inr rfl, by rw [pathPoint_nil]; rfl⟩
    · refine ⟨l.getD (min ⌊r⌋₊ (l.length - 1)) u,
        projIcc 0 1 zero_le_one (r - (min ⌊r⌋₊ (l.length - 1) : ℕ)), Or.inl ?_,
        by simp only [pathPoint, if_neg hne]; rfl⟩
      have hlen := List.length_pos_of_ne_nil hne
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hl _ (List.getElem_mem _)
  rw [ht]
  intro h
  have hy : G.besidePiece B s 1 x = Thickening.mk d t 0 := h
  unfold besidePiece at hy
  have hgood : ∀ {s : G.Dart} (w : I) (y : ℝ≥0), s ∉ B →
      (y = 0 → (w : ℝ) ≠ 0 ∧ (w : ℝ) ≠ 1) → Thickening.mk s w y ≠ Thickening.mk d t 0 := by
    intro s w y hs hw e
    have hy : y = 0 := congrArg G.height e
    subst hy
    have hsets := placeSet_eq (p := (s, w, 0)) (q := (d, t, 0)) e
    simp only [placeSet, if_true] at hsets
    rw [if_neg (by rintro (e | e) <;> simp_all)] at hsets
    split_ifs at hsets with h0
    · exact (Set.insert_nonempty _ _).ne_empty hsets
    · have hd' : d ∈ B := hd.resolve_right fun e => h0 (Or.inl (by simp [e]))
      rcases hsets.subset (mem_insert (s, (w : ℝ)) _) with e | e
      · obtain rfl : s = d := congrArg Prod.fst e
        exact hs hd'
      · obtain rfl : s = G.τ d := congrArg Prod.fst (mem_singleton_iff.1 e)
        exact hs (hB d hd')
  split_ifs at hy with hs hx
  · exact one_ne_zero (α := ℝ≥0) (by simpa using congrArg G.height hy)
  · refine hgood _ _ hs (fun e => ?_) hy
    have hx' : x = 1 / 2 := by
      linarith [Real.toNNReal_eq_zero.1 e]
    subst hx'
    rw [projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
    norm_num
  · refine hgood _ _ (fun e => hs (G.τ_τ s ▸ hB _ e)) (fun e => ?_) hy
    linarith [Real.toNNReal_eq_zero.1 e, not_le.1 hx]

/-! ### The way -/

/-- The darts of the set among the first darts of the way from a dart. -/
def besideWord (G : FatGraph) (B : Set G.Dart) (e : G.Dart) (m : ℕ) : List G.Dart :=
  ((List.range m).map ((G.besideNext B)^[·] e)).filter (· ∈ B)

theorem besideWord_succ (B : Set G.Dart) (e : G.Dart) (m : ℕ) :
    G.besideWord B e (m + 1) = G.besideWord B e m ++
      if (G.besideNext B)^[m] e ∈ B then [(G.besideNext B)^[m] e] else [] := by
  rw [besideWord, List.range_succ, List.map_append, List.filter_append]
  split_ifs with h <;> simp [besideWord, h]

theorem isWalk_besideWord (B : Set G.Dart) (e : G.Dart) (m : ℕ) :
    G.IsWalk e (G.besideWord B e m) ((G.besideNext B)^[m] e) := by
  induction m with
  | zero => exact isWalk_refl e
  | succ m ih =>
    rw [besideWord_succ, iterate_succ_apply']
    refine ih.append ?_
    split_ifs with h
    · rw [besideNext, if_pos h]
      exact (isWalk_singleton _).congr_end (sameVertex_τ_next _)
    · rw [besideNext, if_neg h]
      exact sameVertex_σ _

/-- Consecutive darts of the word are first returns of the rotation to the set. -/
theorem isChain_besideWord (B : Set G.Dart) (e : G.Dart) (m : ℕ) :
    (G.besideWord B e m).IsChain (fun x y => IsReturn G.σ B (G.τ x) y) ∧
      ∀ x ∈ (G.besideWord B e m).getLast?, ∃ k : ℕ,
        G.σ^[k + 1] (G.τ x) = (G.besideNext B)^[m] e ∧ ∀ i < k, G.σ^[i + 1] (G.τ x) ∉ B := by
  induction m with
  | zero => exact ⟨List.IsChain.nil, by simp [besideWord]⟩
  | succ m ih =>
    obtain ⟨hc, hlast⟩ := ih
    rw [besideWord_succ, iterate_succ_apply']
    split_ifs with h
    · refine ⟨List.isChain_append.2 ⟨hc, List.isChain_singleton _, fun x hx y hy => ?_⟩,
        fun x hx => ?_⟩
      · obtain rfl : (G.besideNext B)^[m] e = y := by simpa using hy
        obtain ⟨k, hk, hlt⟩ := hlast x hx
        exact ⟨k, hk, h, hlt⟩
      · obtain rfl : (G.besideNext B)^[m] e = x := by simpa using hx
        exact ⟨0, by simp [besideNext, next, h], by simp⟩
    · simp only [List.append_nil]
      refine ⟨hc, fun x hx => ?_⟩
      obtain ⟨k, hk, hlt⟩ := hlast x hx
      refine ⟨k + 1, by rw [iterate_succ_apply', hk, besideNext, if_neg h], fun i hi => ?_⟩
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
      · exact hlt i hi
      · rwa [hk]

/-- Where every head has another dart of the set, the word turns back nowhere. -/
theorem isReduced_of_isChain_isReturn
    (hhead : ∀ x ∈ B, ∃ z ∈ B, G.SameVertex (G.τ x) z ∧ z ≠ G.τ x) (hlB : ∀ x ∈ l, x ∈ B)
    (h : l.IsChain fun x y => IsReturn G.σ B (G.τ x) y) : G.IsReduced l := by
  refine h.imp_of_mem_imp fun x y hx _ hxy e => ?_
  obtain ⟨k, hk, -, hlt⟩ := hxy
  obtain ⟨z, hz, hxz, hne⟩ := hhead x (hlB x hx)
  obtain ⟨j, hj⟩ := hxz.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hj
  subst e
  rw [show G.σ^[j] (G.τ x) = G.σ^[j % (k + 1)] (G.τ x) from
    (IsPeriodicPt.iterate_mod_apply (n := k + 1) hk j).symm] at hj
  have hj' := Nat.mod_lt j (show 0 < k + 1 from Nat.succ_pos k)
  rcases hm : j % (k + 1) with _ | i <;> rw [hm] at hj hj'
  · exact hne hj.symm
  · refine hlt i (by omega) ?_
    rw [hj]
    exact hz

/-- The curve with the pieces of the first darts of the way. -/
def besidePath (G : FatGraph) (B : Set G.Dart) (e : G.Dart) (w x : ℝ) : G.Thickening :=
  G.besidePiece B ((G.besideNext B)^[⌊x⌋₊] e) w (x - ⌊x⌋₊)

theorem besidePath_eq (B : Set G.Dart) (e : G.Dart) (m : ℕ) {w x : ℝ}
    (hx : x ∈ Icc (m : ℝ) (m + 1)) :
    G.besidePath B e w x = G.besidePiece B ((G.besideNext B)^[m] e) w (x - m) := by
  rcases hx.2.lt_or_eq with h | h
  · rw [besidePath, (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hx.1)).2 ⟨hx.1, h⟩]
  · subst h
    have hf : ⌊(m : ℝ) + 1⌋₊ = m + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (m + 1)
    rw [besidePath, hf, Nat.cast_succ, sub_self, add_sub_cancel_left, iterate_succ_apply',
      besidePiece_one]

theorem continuousOn_besidePath (B : Set G.Dart) (e : G.Dart) (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => G.besidePath B e p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) m) := by
  induction m with
  | zero =>
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ => G.besidePiece B e p.1 0) ?_ fun p hp => ?_
    · exact ((continuous_besidePiece G B e).comp
        (continuous_fst.prodMk continuous_const)).continuousOn
    · have h0 : p.2 = 0 := le_antisymm (by simpa using hp.2.2) hp.2.1
      simp [besidePath, h0]
  | succ m ih =>
    rw [Nat.cast_succ, ← Icc_union_Icc_eq_Icc (Nat.cast_nonneg m)
      (le_add_of_nonneg_right zero_le_one), prod_union]
    refine ih.union_of_isClosed
      (ContinuousOn.congr ?_ fun p hp => besidePath_eq B e m hp.2)
      (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
    exact ((continuous_besidePiece G B _).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const))).continuousOn

/-- The progress along the word after the first pieces of the way. -/
def besideRate (G : FatGraph) (B : Set G.Dart) (e : G.Dart) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m,
    if (G.besideNext B)^[i] e ∈ B then (projIcc 0 1 zero_le_one (x - i) : ℝ) else 0

theorem continuous_besideRate (B : Set G.Dart) (e : G.Dart) (m : ℕ) :
    Continuous (G.besideRate B e m) := by
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  · exact continuous_const

theorem besideRate_le (B : Set G.Dart) (e : G.Dart) (m : ℕ) (x : ℝ) :
    G.besideRate B e m x ≤ (G.besideWord B e m).length := by
  induction m with
  | zero => simp [besideRate, besideWord]
  | succ m ih =>
    rw [besideRate, Finset.sum_range_succ, ← besideRate, besideWord_succ, List.length_append]
    push_cast
    refine add_le_add ih ?_
    split_ifs
    · simp
    · simp

theorem besideRate_of_ge (B : Set G.Dart) (e : G.Dart) (m : ℕ) {x : ℝ} (hx : (m : ℝ) ≤ x) :
    G.besideRate B e m x = (G.besideWord B e m).length := by
  induction m with
  | zero => simp [besideRate, besideWord]
  | succ m ih =>
    push_cast at hx
    rw [besideRate, Finset.sum_range_succ, ← besideRate, besideWord_succ, List.length_append,
      ih (by linarith)]
    push_cast
    congr 1
    split_ifs
    · simp [min_eq_left (show (1 : ℝ) ≤ x - m by linarith)]
    · simp

/-- Pressed to the graph the curve runs through the word. -/
theorem besidePath_zero (B : Set G.Dart) (e : G.Dart) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) m) :
    G.besidePath B e 0 x =
      G.toThickening (G.pathPoint e (G.besideWord B e m) (G.besideRate B e m x)) := by
  induction m with
  | zero =>
    obtain rfl : x = 0 := le_antisymm (by simpa using hx.2) hx.1
    simp [besidePath, besideWord, besideRate, besidePiece_zero, pathPoint_nil]
    rfl
  | succ m ih =>
    have hw := isWalk_besideWord B e m
    set s := (G.besideNext B)^[m] e with hs
    have hR : G.besideRate B e (m + 1) x =
        G.besideRate B e m x + if s ∈ B then (projIcc 0 1 zero_le_one (x - m) : ℝ) else 0 :=
      Finset.sum_range_succ _ _
    obtain ⟨v, hlast⟩ : ∃ v, G.IsWalk s (if s ∈ B then [s] else []) v := by
      split_ifs with h
      exacts [⟨_, isWalk_singleton s⟩, ⟨_, isWalk_refl s⟩]
    rw [hR, besideWord_succ, ← hs]
    rcases le_total x m with hxm | hxm
    · have hzero : (projIcc 0 1 zero_le_one (x - m) : ℝ) = 0 := by
        simp [projIcc_of_le_left zero_le_one (show x - m ≤ 0 by linarith)]
      simp only [hzero, ite_self, add_zero]
      rw [hw.pathPoint_append_of_le hlast (besideRate_le B e m x)]
      exact ih ⟨hx.1, hxm⟩
    · have hxm' : x ∈ Icc (m : ℝ) (m + 1) := ⟨hxm, by simpa using hx.2⟩
      rw [besidePath_eq B e m hxm', ← hs, besideRate_of_ge B e m hxm,
        hw.pathPoint_append_of_ge hlast (le_add_of_nonneg_right
          (by split_ifs <;> [exact (projIcc (0 : ℝ) 1 zero_le_one (x - m)).2.1; exact le_rfl])),
        add_sub_cancel_left]
      unfold besidePiece
      split_ifs with h h'
      · rw [(isWalk_singleton s).pathPoint_cons_of_le
          (projIcc (0 : ℝ) 1 zero_le_one (x - m)).2.2, projIcc_val, Real.toNNReal_zero]
        rfl
      · rw [pathPoint_nil]
        simp only [zero_mul, projIcc_left, Real.toNNReal_zero]
        rfl
      · rw [pathPoint_nil]
        simp only [zero_mul, sub_zero, projIcc_right, Real.toNNReal_zero]
        refine (Quot.sound (StripGlue.bottom (G.τ s) 1)).trans ?_
        rw [G.τ_τ, symm_one]
        rfl

/-- The curve is freely homotopic to the loop of its word. -/
theorem loopHomotopic_besidePath {n : ℕ} (hn : (G.besideNext B)^[n] e = e) :
    LoopHomotopic (fun t => G.besidePath B e 1 (n * Int.fract t))
      (G.walkLoop e (G.besideWord B e n)) := by
  have hw : G.IsWalk e (G.besideWord B e n) e := by simpa [hn] using isWalk_besideWord B e n
  set c := G.besideWord B e n with hc
  -- first press the curve, then slide along the word
  refine LoopHomotopic.trans (γ' := fun t => G.besidePath B e 0 (n * Int.fract t))
    ⟨fun p => G.besidePath B e (1 - p.1) (n * Int.fract p.2), ?_, fun t => by simp, fun t => by
      simp, fun u t => by simp [Int.fract_add_one]⟩
    ⟨fun p => G.toThickening (G.pathPoint e c
      ((1 - p.1) * G.besideRate B e n (n * Int.fract p.2) + p.1 * (c.length * Int.fract p.2))),
      ?_, fun t => ?_, fun t => by simp [walkLoop], fun u t => by simp [Int.fract_add_one]⟩
  · refine ContinuousOn.comp_fract' (f := fun (u : ℝ) t => G.besidePath B e (1 - u) (n * t)) ?_
      fun u => ?_
    · exact (continuousOn_besidePath B e n).comp
        (f := fun p : ℝ × ℝ => (1 - p.1, (n : ℝ) * p.2)) (by fun_prop) fun p hp => ⟨trivial,
          mul_nonneg (Nat.cast_nonneg n) hp.2.1,
          mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.2⟩
    · simp [besidePath, hn]
  · refine ContinuousOn.comp_fract' (f := fun (u : ℝ) t => G.toThickening (G.pathPoint e c
      ((1 - u) * G.besideRate B e n (n * t) + u * (c.length * t)))) ?_ fun u => ?_
    · exact (G.toThickening.continuous.comp ((continuous_pathPoint hw).comp
        (((continuous_const.sub continuous_fst).mul ((continuous_besideRate B e n).comp
          (continuous_const.mul continuous_snd))).add (by fun_prop)))).continuousOn
    · have h0 : G.besideRate B e n 0 = 0 := Finset.sum_eq_zero fun i _ => by
        split_ifs
        · simp
        · rfl
      simp only [mul_zero, mul_one, h0, add_zero, besideRate_of_ge B e n le_rfl]
      rw [← hc, ← add_mul, sub_add_cancel, one_mul, hw.pathPoint_of_le le_rfl,
        hw.pathPoint_of_ge le_rfl]
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact (besidePath_zero B e n ⟨mul_nonneg (Nat.cast_nonneg n) (Int.fract_nonneg t),
      mul_le_of_le_one_right (Nat.cast_nonneg n) (Int.fract_lt_one t).le⟩).symm

/-- **The curve beside a subgraph.**  From a dart of the set it is a simple closed curve, freely
homotopic to a cyclically reduced path of first returns in the set and missing its edge paths. -/
theorem exists_besideLoop (hB : ∀ d ∈ B, G.τ d ∈ B)
    (hhead : ∀ x ∈ B, ∃ z ∈ B, G.SameVertex (G.τ x) z ∧ z ≠ G.τ x) (he : e ∈ B) :
    ∃ (c : List G.Dart) (γ : ℝ → G.Thickening), G.IsWalk e c e ∧ e ∈ c ∧ (∀ x ∈ c, x ∈ B) ∧
      G.IsReduced (c ++ c) ∧ (c ++ c).IsChain (fun x y => IsReturn G.σ B (G.τ x) y) ∧
      Continuous γ ∧ Periodic γ 1 ∧ (∀ a b, γ a = γ b → ∃ m : ℤ, b = a + m) ∧
      LoopHomotopic γ (G.walkLoop e c) ∧
      ∀ (u : G.Dart) (l : List G.Dart), (∀ x ∈ l, x ∈ B) →
        ∀ a r, γ a ≠ G.toThickening (G.pathPoint u l r) := by
  set π := G.besideNext B with hπ
  have hinj : Injective π := besideNext_injective hB
  set n := minimalPeriod π e with hn
  have hn0 : 0 < n := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts e)
  have hper : π^[n] e = e := iterate_minimalPeriod
  set c := G.besideWord B e n with hc
  have hcc : c ++ c = G.besideWord B e (n + n) := by
    rw [hc, besideWord, besideWord, List.range_add, List.map_append, List.filter_append,
      List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    show _ = π^[n + i] e
    rw [add_comm n i, iterate_add_apply, hper]
  have hw : G.IsWalk e c e := by
    have := isWalk_besideWord B e n
    rwa [← hπ, hper] at this
  have hcB : ∀ x ∈ c, x ∈ B := fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2
  have hec : e ∈ c := List.mem_filter.2
    ⟨List.mem_map.2 ⟨0, List.mem_range.2 hn0, rfl⟩, decide_eq_true he⟩
  have hchain : (c ++ c).IsChain (fun x y => IsReturn G.σ B (G.τ x) y) :=
    hcc ▸ (isChain_besideWord B e (n + n)).1
  refine ⟨c, fun t => G.besidePath B e 1 (n * Int.fract t), hw, hec, hcB,
    isReduced_of_isChain_isReturn hhead (fun x hx => hcB x ((List.mem_append.1 hx).elim id id))
      hchain, hchain, ?_, fun t => by simp [Int.fract_add_one], fun a b hab => ?_, ?_,
    fun u l hl a r => besidePiece_ne_toThickening hB hl _ r⟩
  · refine ContinuousOn.comp_fract'' (f := fun t => G.besidePath B e 1 (n * t)) ?_ ?_
    · refine (continuousOn_besidePath B e n).comp (f := fun t : ℝ => ((1 : ℝ), (n : ℝ) * t))
        (by fun_prop) fun t ht => ?_
      exact ⟨trivial, mul_nonneg (Nat.cast_nonneg n) ht.1,
        mul_le_of_le_one_right (Nat.cast_nonneg n) ht.2⟩
    · simp [besidePath, ← hπ, hper]
  · -- no double points
    have hmem : ∀ a : ℝ, (n : ℝ) * Int.fract a - ⌊(n : ℝ) * Int.fract a⌋₊ ∈ Ico (0 : ℝ) 1 :=
      fun a => ⟨sub_nonneg.2 (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (Int.fract_nonneg a))),
        by linarith [Nat.lt_floor_add_one ((n : ℝ) * Int.fract a)]⟩
    have hlt : ∀ a : ℝ, ⌊(n : ℝ) * Int.fract a⌋₊ < n := fun a =>
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) (Int.fract_nonneg a))).2
        (mul_lt_of_lt_one_right (Nat.cast_pos.2 hn0) (Int.fract_lt_one a))
    obtain ⟨h1, h2⟩ := besidePiece_inj (hmem a) (hmem b) hab
    rw [(iterate_eq_iterate_iff_of_lt_minimalPeriod (hlt a) (hlt b)).1 h1, sub_left_inj,
      mul_right_inj' (Nat.cast_pos.2 hn0).ne'] at h2
    exact ⟨⌊b⌋ - ⌊a⌋, by push_cast; linarith [Int.floor_add_fract a, Int.floor_add_fract b]⟩
  · exact loopHomotopic_besidePath hper

end FatGraph

end Surface

end
