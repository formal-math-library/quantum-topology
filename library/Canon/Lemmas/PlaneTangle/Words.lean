/-
The word of a framed tangle of the plane.
-/
import Canon.Lemmas.PlaneTangle.GeneralPosition
import Canon.Lemmas.PlaneTangle.Shading
import Canon.Lemmas.PlaneTangle.SmoothCurve

/-!
# The word of a plane tangle

A framed tangle of the plane whose turning points are in general position draws a word of cups and
caps.

## Main results

* `PlaneTangle.exists_draws`: every framed tangle is isotopic to one that draws a word.
-/

open Set Filter Topology ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves Autonomous.WordCat
  FurtherNotions.PlanarIsotopy
open scoped RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b : List Bool} {X : Empty → Colour} {d : Empty → Bool} {w : List (Slice Empty)}

/-! ### Words from coloured strands -/

/-- A word is read from the list of its slices. -/
theorem reads_iff_map {ω : List (Slab strandSig)} :
    Reads d a w ω b ↔ IsPath a ω b ∧ ω.map slice = w := by
  have key : ∀ (g : Slice Empty) (s : Slab strandSig),
      (IsRead d g s.gen ∧ s.left.length = g.pos) ↔ g = slice s := by
    rintro g ⟨l, o, r⟩
    cases g with
    | min p =>
      refine ⟨fun ⟨⟨x, hx⟩, h⟩ => ?_, fun h => ?_⟩
      · subst hx
        exact congrArg Slice.min h.symm
      · cases o with
        | cup x => exact ⟨⟨x, rfl⟩, (congrArg Prod.fst h).symm⟩
        | cap x => cases congrArg Prod.snd h
        | box x => exact x.elim
    | max p =>
      refine ⟨fun ⟨⟨x, hx⟩, h⟩ => ?_, fun h => ?_⟩
      · subst hx
        exact congrArg Slice.max h.symm
      · cases o with
        | cup x => cases congrArg Prod.snd h
        | cap x => exact ⟨⟨x, rfl⟩, (congrArg Prod.fst h).symm⟩
        | box x => exact x.elim
    | disc p i => exact i.elim
  rw [reads_iff]
  refine and_congr_right fun _ => ?_
  simp only [key]
  rw [← List.forall₂_map_right_iff, List.forall₂_eq_eq_eq]
  exact eq_comm

theorem row_cons {s : Slab strandSig} {ω : List (Slab strandSig)} {k : ℕ} :
    row a (s :: ω) (k + 1) = row s.tgt ω k := by
  cases k <;> simp [row]

/-- A property of the entries of two lists, one after the other. -/
theorem forall_append {P : ℕ → Bool → Prop} {l r : List Bool} :
    (∀ t < (l ++ r).length, P t ((l ++ r).getD t false)) ↔
      (∀ t < l.length, P t (l.getD t false)) ∧
        ∀ t < r.length, P (l.length + t) (r.getD t false) := by
  constructor
  · refine fun h => ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have := h t (by simp; omega)
      rwa [List.getD_append _ _ _ _ ht] at this
    · have := h (l.length + t) (by simp; omega)
      rwa [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at this
  · rintro ⟨h1, h2⟩ t ht
    rcases lt_or_ge t l.length with h | h
    · rw [List.getD_append _ _ _ _ h]
      exact h1 t h
    · rw [List.getD_append_right _ _ _ _ h]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      exact h2 t (by simpa using ht)

/-- **Words from coloured strands.**  A colouring of the strands of a list of slices gives these
directions, and the list is read as a word. -/
theorem exists_reads {F : ℕ → ℕ → Bool} {e : Empty → ℕ → Bool} (hF : IsStrandColouring X w e F)
    {n : ℕ} (hw : Runs X a.length w n) (ha : ∀ t < a.length, (a.getD t false ^^ t.bodd) = F 0 t) :
    ∃ ω b, Reads d a w ω b ∧
      ∀ k ≤ w.length, ∀ t < (row a ω k).length, side a ω k t = F k t := by
  induction w generalizing a F with
  | nil =>
    refine ⟨[], a, ⟨rfl, rfl⟩, fun k hk => ?_⟩
    obtain rfl : k = 0 := by simpa using hk
    exact ha
  | cons g w ih =>
    obtain ⟨h1, h2, h3⟩ : StrandRule X e g (F 0) (F 1) := hF 0 (by simp)
    have hF' : IsStrandColouring X w e fun k => F (k + 1) := fun k hk =>
      hF (k + 1) (by simpa using hk)
    obtain ⟨l, r, o, rfl, hl, ho, hc⟩ : ∃ (l r : List Bool) (o : Gen strandSig),
        a = l ++ (o.dom ++ r) ∧ l.length = g.pos ∧ IsRead d g o ∧
          ∀ t < o.cod.length, (o.cod.getD t false ^^ (l.length + t).bodd) = F 1 (l.length + t) := by
      have hp : g.pos + g.inp ≤ a.length := hw.1
      have hl : (a.take g.pos).length = g.pos := by simp; omega
      cases g with
      | min p =>
        refine ⟨a.take p, a.drop p, .cup (F 1 p ^^ p.bodd), by simp [Gen.dom], hl, ⟨_, rfl⟩, ?_⟩
        change (a.take p).length = p at hl
        rw [hl]
        intro t ht
        obtain rfl | rfl : t = 0 ∨ t = 1 := by
          change t < 2 at ht
          omega
        · simp [Gen.cod]
        · have h4 : F 1 p = F 1 (p + 1) := h3
          simp [Gen.cod, h4]
      | max p =>
        change p + 2 ≤ a.length at hp
        have h4 : F 0 p = F 0 (p + 1) := h3
        rw [← ha p (by omega), ← ha (p + 1) (by omega), List.getD_eq_getElem _ _ (by omega),
          List.getD_eq_getElem _ _ (by omega)] at h4
        have h5 : a[p] = !a[p + 1] := by
          rw [Nat.bodd_succ] at h4
          revert h4
          cases a[p] <;> cases a[p + 1] <;> cases p.bodd <;> simp
        refine ⟨a.take p, a.drop (p + 2), .cap a[p + 1], ?_, hl, ⟨_, rfl⟩, fun t ht => ?_⟩
        · conv_lhs => rw [← List.take_append_drop p a, List.drop_eq_getElem_cons (by omega),
            List.drop_eq_getElem_cons (by omega), h5]
          rfl
        · exact absurd ht (Nat.not_lt_zero t)
      | disc p i => exact i.elim
    have hd : o.dom.length = g.inp := ho.length_dom
    have hc' : o.cod.length = g.out X := ho.length_cod nofun
    have h4 := (forall_append (P := fun t x => (x ^^ t.bodd) = F 0 t)).1 ha
    have h5 := (forall_append
      (P := fun t x => (x ^^ (l.length + t).bodd) = F 0 (l.length + t))).1 h4.2
    have h6 : ∀ t < (l ++ (o.cod ++ r)).length,
        ((l ++ (o.cod ++ r)).getD t false ^^ t.bodd) = F 1 t := by
      refine (forall_append (P := fun t x => (x ^^ t.bodd) = F 1 t)).2 ⟨fun t ht => ?_,
        (forall_append (P := fun t x => (x ^^ (l.length + t).bodd) = F 1 (l.length + t))).2
          ⟨hc, fun t ht => ?_⟩⟩
      · rw [h1 t (hl ▸ ht), h4.1 t ht]
      · have h7 := h2 (l.length + t) (by omega)
        have h8 : o.cod.length.bodd = o.dom.length.bodd := by
          cases o with
          | cup x => simp [Gen.cod, Gen.dom]
          | cap x => simp [Gen.cod, Gen.dom]
          | box x => exact x.elim
        rw [← hd, ← hc', add_right_comm, add_right_comm _ t, add_assoc, add_assoc] at h7
        rw [h7, ← h5.2 t ht]
        simp [h8]
    obtain ⟨ω, b, hω, hs⟩ := ih hF' (a := l ++ (o.cod ++ r)) (by
      have h7 := hw.2
      rw [← hd, ← hc'] at h7
      convert h7 using 1
      simp
      omega) h6
    refine ⟨⟨l, o, r⟩ :: ω, b, ⟨l, o, r, ω, ho, hl, rfl, rfl, hω⟩, fun k hk t ht => ?_⟩
    cases k with
    | zero => exact ha t ht
    | succ k =>
      rw [row_cons] at ht
      rw [side, row_cons]
      exact hs k (by simpa using hk) t ht

/-! ### The sides of the strands -/

variable {v : Empty → ℂ} {S : Set ℂ} {A B : Set ℝ} {r s t : ℝ} {z : ℕ → ℂ}

variable {M : FramedCurves 0 a b}

/-- The place of a point in its row. -/
theorem leftCount_eq_of_pairwise {l : List (ℝ × Bool)} (hl : l.Pairwise (·.1 < ·.1)) {q : ℂ}
    (hS : ∀ x : ℝ, (⟨x, q.im⟩ : ℂ) ∈ S ↔ ∃ p ∈ l, x = p.1) {k : ℕ} (hk : k < l.length)
    (hq : q.re = l[k].1) : leftCount S q = k := by
  have hlt : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i].1 < l[j].1 ↔ i < j := by
    have h1 : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i].1 < l[j].1 :=
      fun i j hi hj hij => List.pairwise_iff_getElem.1 hl i j hi hj hij
    refine fun i j hi hj => ⟨fun h2 => lt_of_not_ge fun h3 => ?_, h1 i j hi hj⟩
    rcases h3.eq_or_lt with rfl | h3
    · exact lt_irrefl _ h2
    · exact h2.not_gt (h1 j i hj hi h3)
  have h1 : {x : ℝ | (⟨x, q.im⟩ : ℂ) ∈ S ∧ x < q.re} =
      (fun i => (l.getD i (0, false)).1) '' {i | i < k} := by
    ext x
    constructor
    · rintro ⟨hx, hxq⟩
      obtain ⟨p, hp, rfl⟩ := (hS x).1 hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      rw [hq] at hxq
      exact ⟨i, (hlt i k hi hk).1 hxq, by simp [hi]⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < l.length := lt_trans hi hk
      simp only [mem_ofPred_eq, List.getD_eq_getElem _ _ hi', hq]
      exact ⟨(hS _).2 ⟨l[i], List.getElem_mem _, rfl⟩, (hlt i k hi' hk).2 hi⟩
  rw [← Complex.eta q, leftCount_mk, h1, InjOn.ncard_image fun i hi j hj hij => ?_]
  · exact ncard_Iio_nat k
  · have hi' : i < l.length := lt_trans hi hk
    have hj' : j < l.length := lt_trans hj hk
    simp only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij ((hlt i j hi' hj').2 h).ne
    · exact h
    · exact absurd hij ((hlt j i hj' hi').2 h).ne'

/-- The strands at the ends of a curve have the directions of its normal vectors. -/
theorem getElem?_of_hasEnds {n : ℂ → ℂ} {u : Set ℝ} (h : HasEnds S n u a) {q : ℂ} (hq : q.im ∈ u)
    (hqS : q ∈ S) : a[leftCount S q]? = some (decide (0 < (n q).re)) := by
  obtain ⟨l, rfl, hl, h⟩ := h
  obtain ⟨p, hp, hqp⟩ := (h q hq).1.1 hqS
  obtain ⟨c, hc, hn⟩ := (h q hq).2 p hp hqp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  rw [leftCount_eq_of_pairwise hl (fun x => (h ⟨x, q.im⟩ hq).1) hk hqp, List.getElem?_map,
    List.getElem?_eq_getElem hk, Option.map_some, hn]
  cases l[k].2 <;> simp [hc, hc.le]

theorem getElem?_dir {q : ℂ} (hq : q ∈ pic M) {x : Option Bool}
    (h : x = some (decide (0 < (dir (nor M q)).re))) : x = some (decide (0 < (nor M q).re)) := by
  have h1 := norm_pos_iff.2 (nor_ne_zero hq)
  rw [h, Option.some_inj, decide_eq_decide, dir, Complex.smul_re, smul_eq_mul]
  exact mul_pos_iff_of_pos_left (inv_pos.2 h1)

/-- The strands at the bottom of a framed tangle. -/
theorem getElem?_bottom {q : ℂ} (hq : q ∈ pic M) (h : q.im ≤ 0) :
    a[leftCount (pic M) q]? = some (decide (0 < (nor M q).re)) :=
  getElem?_dir hq (getElem?_of_hasEnds ((isMovie_still M).bottom 0) h hq)

/-- The strands at the top of a framed tangle. -/
theorem getElem?_top {q : ℂ} (hq : q ∈ pic M) (h : 1 ≤ q.im) :
    b[leftCount (pic M) q]? = some (decide (0 < (nor M q).re)) :=
  getElem?_dir hq (getElem?_of_hasEnds ((isMovie_still M).top 0) h hq)

/-- **The colour beside a curve.**  A function that is locally constant off the curve of a framed
tangle becomes a function on the curve as well, by its values on the side of the normal vectors. -/
theorem exists_sideColour {K : Type*} {h : ℂ → K}
    (hh : ∀ q ∉ pic M, ∀ᶠ q' in 𝓝 q, h q' = h q) : ∃ H : ℂ → K, (∀ q ∉ pic M, H q = h q) ∧
      ∀ q ∈ pic M, (∀ᶠ q' in 𝓝[pic M] q, H q' = H q) ∧
        ∀ μ, 0 < ⟪nor M q, μ⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), h (q + ε • μ) = H q := by
  have key : ∀ q, ∃ κ, (q ∉ pic M → κ = h q) ∧ (q ∈ pic M → ∀ᶠ z in 𝓝[pic M] q,
      ∀ μ, 0 < ⟪nor M z, μ⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), h (z + ε • μ) = κ) := by
    intro q
    by_cases hq : q ∈ pic M
    · obtain ⟨G, hG, h1, h2⟩ := exists_equation_nor hq
      obtain ⟨c, hc, h3⟩ := h2.self_of_nhdsWithin hq
      obtain ⟨κ, hκ⟩ := exists_eventually_side hh hG (h1.self_of_nhds.1 hq) (v := nor M q) (by
        rw [h3, real_inner_self_eq_norm_sq]
        have := norm_pos_iff.2 (nor_ne_zero hq)
        positivity) h1
      refine ⟨κ, fun h => absurd hq h, fun _ => ?_⟩
      filter_upwards [h2, hκ] with z ⟨c, hc, h4⟩ h5 μ hμ
      exact h5 μ (by rw [h4]; positivity)
    · exact ⟨h q, fun _ => rfl, fun h => absurd h hq⟩
  choose H hH hHS using key
  refine ⟨H, hH, fun q hq => ⟨?_, (hHS q hq).self_of_nhdsWithin hq⟩⟩
  filter_upwards [hHS q hq, self_mem_nhdsWithin] with z h1 hz
  have h2 : 0 < ⟪nor M z, nor M z⟫ := by
    rw [real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 (nor_ne_zero hz)
    positivity
  obtain ⟨ε, h3, h4⟩ := ((h1 _ h2).and ((hHS z hz).self_of_nhdsWithin hz _ h2)).exists
  exact h4.symm.trans h3

/-- Each strand that a word has between two slabs has the direction of the normal vectors if it is
on the right side of them. -/
theorem draws_of_side {ω : List (Slab strandSig)} (hω : IsPath a ω b)
    (hD : IsDrawing X v 0 1 (1 / 2) A (ω.map slice) B (pic M))
    (hz : HasEvents X v (ω.map slice) (pic M) z)
    (h : ∀ q ∈ pic M, (∀ k < (ω.map slice).length, (z k).im ≠ q.im) →
      side a ω (storey z (ω.map slice).length q.im) (leftCount (pic M) q) =
        (decide (0 < (nor M q).re) ^^ (leftCount (pic M) q).bodd)) : Draws M ω := by
  refine ⟨hω, ⟨X, v, A, B, hD⟩, fun q hq hqt => ?_⟩
  have h1 : ∀ k < (ω.map slice).length, (z k).im ≠ q.im := fun k hk h =>
    hqt ((mem_turns_iff hz).2 ⟨k, hk, h⟩)
  have h2 : leftCount (pic M) q < (row a ω (storey z (ω.map slice).length q.im)).length := by
    have h3 := reads_iff_map (d := nofun).2 ⟨hω, rfl⟩
    rw [(h3.runs_take nofun storey_le).eq (ncard_bottom hD ▸ hD.runs_take hz h1)]
    exact leftCount_lt_ncard (hD.finite_level q.im) hq
  have h3 := h q hq h1
  rw [side, List.getD_eq_getElem _ _ h2] at h3
  rw [ncard_turns hz, List.getElem?_eq_getElem h2, Bool.xor_left_inj.1 h3]

/-- **The word of a drawing.**  A framed tangle whose turning points are in general position draws a
word. -/
theorem exists_draws_of_pic (hD : IsDrawing X v 0 1 (1 / 2) A w B (pic M)) :
    ∃ ω, ω.map slice = w ∧ Draws M ω := by
  classical
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  obtain ⟨h, hh'⟩ : ∃ h : ℂ → Bool, ∀ q, h q = decide (IsShadedAt false (pic M) q) :=
    ⟨_, fun _ => rfl⟩
  have hh : ∀ q ∉ pic M, ∀ᶠ q' in 𝓝 q, h q' = h q := fun q hq => by
    filter_upwards [hD.eventually_isShadedAt (fun _ _ i => i.elim) hq] with q' h1
    rw [hh', hh', decide_eq_decide, h1]
  have hpar : ∀ q ∉ pic M, (∀ k < w.length, (z k).im ≠ q.im) → h q = (leftCount (pic M) q).bodd :=
    fun q hq hqz => by rw [hh', Bool.eq_iff_iff, decide_eq_true_iff, isShadedAt_iff hD hz hq hqz]
  obtain ⟨H, hH, hHS⟩ := exists_sideColour hh
  have hval : ∀ q ∈ pic M, (∀ k < w.length, (z k).im ≠ q.im) →
      H q = (decide (0 < (nor M q).re) ^^ (leftCount (pic M) q).bodd) := fun q hq hqz =>
    side_eq hq (hD.finite_level q.im) (fun q' hq' h => hpar q' hq' (by rwa [h]))
      (re_nor_ne_zero hq (hz.regular q hq fun k hk h => hqz k hk (by rw [h]))) (hHS q hq).2
  have hcol : IsPlaneColouring X v {i | i ∈ discs w} (pic M) nofun nofun
      (fun t p => if p then b.getD t false ^^ t.bodd else t.bodd) H := by
    refine ⟨fun q _ => ?_, fun i => i.elim, fun i => i.elim, fun i => i.elim, ?_⟩
    · by_cases hq : q ∈ pic M
      · filter_upwards [eventually_nhdsWithin_iff.1 (hHS q hq).1] with q' h1 h2 using h1 (h2.2 hq)
      · filter_upwards [hh q hq, hD.isClosed.isOpen_compl.mem_nhds hq] with q' h1 h2 _
        rw [hH q' h2, hH q hq, h1]
    · filter_upwards [eventually_ge_atTop 1] with y hy x
      have h1 : ∀ k < w.length, (z k).im ≠ y := fun k hk =>
        (((hz.event k hk).im_lt hD.above).trans_le hy).ne
      by_cases hx : (⟨x, y⟩ : ℂ) ∈ pic M
      · rw [hval _ hx h1, if_pos hx, List.getD_eq_getElem?_getD, getElem?_top hx hy,
          Option.getD_some]
      · rw [hH _ hx, hpar _ hx h1, if_neg hx]
  obtain ⟨F, -, hF, hFc, hFq⟩ := hcol.exists_colouring hD hz
  have hFS : ∀ q ∈ pic M, (∀ k < w.length, (z k).im ≠ q.im) →
      F (storey z w.length q.im) (leftCount (pic M) q) True =
        (decide (0 < (nor M q).re) ^^ (leftCount (pic M) q).bodd) := fun q hq hqz => by
    rw [← hval q hq hqz, ← hFq q hqz, rowColour_eq rfl rfl (iff_true_intro hq)]
  -- the strands at the bottom
  have ha : ∀ t < a.length, (a.getD t false ^^ t.bodd) = F 0 t True := fun t ht => by
    have h1 := hD.finite_level 0
    rw [← ncard_of_hasEnds ((isMovie_still M).bottom 0) self_mem_Iic] at ht
    obtain ⟨x, hx, hxt⟩ := exists_mem_ncard_eq h1 ht
    have h2 : ∀ k < w.length, 0 < (z k).im := fun k hk => (hz.event k hk).lt_im hD.below
    have h3 : leftCount (pic M) ⟨x, 0⟩ = t := (leftCount_eq _ _).trans hxt
    have h4 := hFS ⟨x, 0⟩ hx fun k hk => (h2 k hk).ne'
    have h5 := getElem?_bottom hx le_rfl
    rw [h3] at h4 h5
    rw [List.getD_eq_getElem?_getD, h5, Option.getD_some, ← h4]
    congr 1
    exact (storey_eq hz.im_lt (Nat.zero_le _) fun i hi => iff_of_false (h2 i hi).not_gt
      (Nat.not_lt_zero i)).symm ▸ rfl
  obtain ⟨ω, b', hω, hs⟩ := exists_reads (d := nofun) hF (ncard_bottom hD ▸ hD.runs) ha
  have hlen : ω.length = w.length := (reads_iff.1 hω).2.length_eq.symm
  obtain rfl : b' = b := by
    have h1 := row_length hω.isPath
    have h2 := hs w.length le_rfl
    rw [← hlen, h1, hlen] at h2
    have h3 : b'.length = b.length :=
      ((hω.runs nofun).eq (ncard_bottom hD ▸ hD.runs)).trans (ncard_top hD)
    refine List.ext_getElem h3 fun t ht ht' => ?_
    have h4 := h2 t ht
    rw [side, ← hlen, h1, hlen, hFc] at h4
    simp only [if_true, List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at h4
    exact Bool.xor_left_inj.1 h4
  obtain ⟨hω', rfl⟩ := reads_iff_map.1 hω
  refine ⟨ω, rfl, draws_of_side hω' hD hz fun q hq h1 => ?_⟩
  rw [← hFS q hq h1]
  refine hs _ storey_le _ ?_
  rw [(hω.runs_take nofun storey_le).eq (ncard_bottom hD ▸ hD.runs_take hz h1)]
  exact leftCount_lt_ncard (hD.finite_level q.im) hq

/-- The curve of a framed tangle is closed. -/
theorem isClosed_pic (M : FramedCurves 0 a b) : IsClosed (pic M) :=
  (isMovie_still M).isClosed.preimage (f := fun z : ℂ => (z, (0 : ℝ)))
    (continuous_id.prodMk continuous_const)

/-- The curve of a framed tangle is smooth. -/
theorem isCurveAt_pic {q : ℂ} (hq : q ∈ pic M) : IsCurveAt (pic M) q := by
  obtain ⟨G, hG, h1, h2⟩ := exists_equation_nor hq
  obtain ⟨c, hc, h3⟩ := h2.self_of_nhdsWithin hq
  refine isCurveAt_of_isLocalEquation (isLocalEquation hG h1 fun h0 => ?_) hq
  have h4 := h3 (nor M q)
  have h5 := norm_pos_iff.2 (nor_ne_zero hq)
  rw [h0, real_inner_self_eq_norm_sq] at h4
  exact (by positivity : c * ‖nor M q‖ ^ 2 ≠ 0) h4.symm

/-- **Every framed tangle of the plane draws a word** after an isotopy. -/
theorem exists_draws (M : FramedCurves 0 a b) :
    ∃ (M' : FramedCurves 0 a b) (ω : List (Slab strandSig)), M.IsIsotopic M' ∧ Draws M' ω := by
  have hends : ∀ {u : Set ℝ} {c : List Bool}, HasEnds (pic M) (fun z => dir (nor M z)) u c →
      ∃ A : Set ℝ, ∀ z : ℂ, z.im ∈ u → (z ∈ pic M ↔ z.re ∈ A) := fun ⟨l, _, _, h⟩ =>
    ⟨{x | ∃ p ∈ l, x = p.1}, fun z hz => (h z hz).1⟩
  obtain ⟨A, hA⟩ := hends ((isMovie_still M).bottom 0)
  obtain ⟨B, hB⟩ := hends ((isMovie_still M).top 0)
  obtain ⟨g, w, hg, hg', ⟨C, -, hC, hgC⟩, hD⟩ := exists_isDrawing_vertical (isClosed_pic M)
    (fun z hz => (isMovie_still M).abs_re_lt (z, 0) hz) hA hB (fun z hz => isCurveAt_pic hz)
    nofun nofun
  obtain ⟨M', hM, hM', -⟩ := exists_vertical hg hg'
    (fun z hz => (hgC z fun h => (hC h).2.1.not_ge hz).trans_le hz)
    (fun z hz => hz.trans_eq (hgC z fun h => (hC h).2.2.not_ge hz).symm) M
  obtain ⟨ω, -, hω⟩ := exists_draws_of_pic (M := M') (hM' ▸ hD)
  exact ⟨M', ω, hM, hω⟩

end PlaneTangle
