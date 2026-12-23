/-
A bubble at an edge of the link moves the link by an isotopy.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Linked
import Canon.Lemmas.SpineCalculus.Moves.EdgeChart
import Canon.Lemmas.SpineCalculus.Moves.Flip.Edges

/-!
# A bubble at a link edge keeps the link up to isotopy

A bubble at an edge of the link replaces it by the two segments from its ends to the centre of a
face at it. An isotopy inside the open star of the edge pushes the edge onto these segments and
moves no other edge.

## Main results

* `SpineCalculus.LinkedTriangulation.BubbleSite.ambientIsotopic_result`: the two links are
  ambient isotopic.
-/

open TuraevViro Set Equiv SpineCalculus.EdgeStar
open scoped unitInterval

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- The weight at a renamed vertex after renaming by a composite. -/
theorem renamePoint_mul_apply (π ρ : Perm (Fin 4)) (v : stdSimplex ℝ (Fin 4)) (k : Fin 4) :
    (renamePoint (π * ρ) v).1 (π k) = v.1 (ρ.symm k) := by
  show v.1 _ = _
  simp [Equiv.Perm.mul_def]

namespace LinkedTriangulation.BubbleSite

variable [T2Space M] {X : LinkedTriangulation M} (s : X.BubbleSite)

/-- The flag at the rerouted edge: its ends, the third vertex of the face, the vertex opposite. -/
def flag : X.tri.Tet × Perm (Fin 4) :=
  (bubbleBase s.face false, s.name * (swap 0 2 * swap 0 1))

omit [T2Space M] in
/-- The ends and the other vertices of the flag. -/
theorem flag_apply : (flag s).2 0 = s.name 1 ∧ (flag s).2 1 = s.name 2 ∧
    (flag s).2 2 = s.name 0 ∧ (flag s).2 3 = s.name 3 := by
  simp [flag, swap_apply_def]

/-- The edge to be rerouted is pushed onto the two segments to the centre of the face. -/
theorem image_pushPoint :
    flagPoint X.quasiRegular (flag s) '' (pushPoint '' {x | x.1 2 = 0 ∧ x.1 3 = 0}) =
      (X.freeBubble s.face).tri.edgeSet s.touch.fstEdge ∪
        (X.freeBubble s.face).tri.edgeSet s.touch.sndEdge := by
  obtain ⟨p0, p1, p2, p3⟩ := flag_apply s
  set a := bubbleApex s.face false with ha
  have hna : s.name 3 = a := s.name_apex
  have hne : ∀ i : Fin 4, i ≠ 3 → s.name i ≠ a := fun i hi h =>
    hi (s.name.injective (h.trans hna.symm))
  rw [Touch.fstEdge, Touch.sndEdge]
  erw [edgeSet_edgeOf (X.freeBubble s.face).quasiRegular.1 s.touch.fst_ne_mid,
    edgeSet_edgeOf (X.freeBubble s.face).quasiRegular.1 s.touch.snd_ne_mid.symm]
  have key : ∀ (i j : Fin 4) (_ : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
      (x : stdSimplex ℝ (Fin 4)), (∀ c, c ≠ s.name i → c ≠ a → x.1 c = 0) →
      ∀ k, (Bubble.tent a x.1) (s.name k) =
        if k = i then 1 - 2 / 3 * x.1 a else if k = 3 then 0 else x.1 a / 3 := by
    intro i j hij x hx k
    have hi3 : i ≠ 3 := by rcases hij with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    obtain ⟨c, hci, hc3⟩ : ∃ c : Fin 4, c ≠ i ∧ c ≠ 3 := by
      rcases hij with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨0, by decide, by decide⟩
    have hoff : Bubble.offMin a x.1 = 0 := Bubble.offMin_eq_zero x.2 (hne c hc3)
      (hx _ (s.name.injective.ne hci) (hne c hc3))
    have hsum : x.1 (s.name i) + x.1 a = 1 := by
      have h4 := (Equiv.sum_comp s.name x.1).trans x.2.2
      rw [Fin.sum_univ_four] at h4
      rw [← hna, ← h4]
      have hz : ∀ c : Fin 4, c ≠ i → c ≠ 3 → x.1 (s.name c) = 0 := fun c h h' =>
        hx _ (s.name.injective.ne h) (hne c h')
      rcases hij with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [hz 0 (by decide) (by decide), hz 2 (by decide) (by decide)]; ring
      · rw [hz 0 (by decide) (by decide), hz 1 (by decide) (by decide)]; ring
    by_cases hk3 : k = 3
    · subst hk3
      rw [if_neg hi3.symm, if_pos rfl, hna]
      simp [Bubble.tent, hoff]
    rw [Bubble.tent, Bubble.shift_of_ne (hne k hk3), hoff]
    by_cases hki : k = i
    · subst hki
      rw [if_pos rfl]
      linarith
    · rw [if_neg hki, if_neg hk3, hx _ (s.name.injective.ne hki) (hne k hk3)]
      ring
  have point : ∀ (x : stdSimplex ℝ (Fin 4)) (y : stdSimplex ℝ (Fin 4)),
      (∀ k : Fin 4, (renamePoint (flag s).2 y).1 (s.name k) = Bubble.tent a x.1 (s.name k)) →
      flagPoint X.quasiRegular (flag s) y =
        tetMap (X.freeBubble s.face).quasiRegular (.inr false) x := by
    intro x y h
    refine congrArg (tetMap X.quasiRegular _) (Subtype.ext (funext fun c => ?_))
    obtain ⟨k, rfl⟩ := s.name.surjective c
    exact h k
  have coords : ∀ y : stdSimplex ℝ (Fin 4), ∀ k : Fin 4,
      (renamePoint (flag s).2 y).1 (s.name k) = y.1 (![2, 0, 1, 3] k) := by
    intro y k
    show y.1 ((flag s).2.symm (s.name k)) = _
    refine congrArg y.1 ((Equiv.symm_apply_eq _).2 ?_)
    fin_cases k
    exacts [p2.symm, p0.symm, p1.symm, p3.symm]
  ext p
  constructor
  · rintro ⟨_, ⟨y, ⟨h2, h3⟩, rfl⟩, rfl⟩
    have hy := sum_four y
    rcases le_total (y.1 1) (y.1 0) with h | h
    · refine Or.inl ?_
      let x := renamePoint (s.name * swap 0 1)
        ⟨![y.1 0 - y.1 1, 0, 0, 1 - (y.1 0 - y.1 1)],
          fun i => by fin_cases i <;> simp <;> linarith [y.2.1 0, y.2.1 1],
          by simp [Fin.sum_univ_four]⟩
      refine ⟨x, fun c hc hca => ?_, (point x _ fun k => ?_).symm⟩
      · obtain ⟨k, rfl⟩ := s.name.surjective c
        have h1 : k ≠ 1 := fun e => hc (e ▸ rfl)
        have h3' : k ≠ 3 := fun e => hca (e ▸ hna)
        show x.1 (s.name k) = 0
        simp only [x, renamePoint_mul_apply]
        fin_cases k <;> simp [swap_apply_def] at h1 h3' ⊢
      · rw [coords, key 1 2 (.inl ⟨rfl, rfl⟩) x ?_ k]
        · have hxa : x.1 a = 1 - (y.1 0 - y.1 1) := by
            rw [← hna]
            simp [x, renamePoint_mul_apply, swap_apply_def]
          rw [hxa]
          simp only [pushPoint, abs_of_nonneg (sub_nonneg.2 h)]
          fin_cases k <;> simp <;> ring
        · intro c hc hca
          obtain ⟨k, rfl⟩ := s.name.surjective c
          have h1 : k ≠ 1 := fun e => hc (e ▸ rfl)
          have h3' : k ≠ 3 := fun e => hca (e ▸ hna)
          show x.1 (s.name k) = 0
          simp only [x, renamePoint_mul_apply]
          fin_cases k <;> simp [swap_apply_def] at h1 h3' ⊢
    · refine Or.inr ?_
      let x := renamePoint (s.name * swap 0 2)
        ⟨![y.1 1 - y.1 0, 0, 0, 1 - (y.1 1 - y.1 0)],
          fun i => by fin_cases i <;> simp <;> linarith [y.2.1 0, y.2.1 1],
          by simp [Fin.sum_univ_four]⟩
      refine ⟨x, fun c hca hc => ?_, (point x _ fun k => ?_).symm⟩
      · obtain ⟨k, rfl⟩ := s.name.surjective c
        have h1 : k ≠ 2 := fun e => hc (e ▸ rfl)
        have h3' : k ≠ 3 := fun e => hca (e ▸ hna)
        show x.1 (s.name k) = 0
        simp only [x, renamePoint_mul_apply]
        fin_cases k <;> simp [swap_apply_def] at h1 h3' ⊢
      · rw [coords, key 2 1 (.inr ⟨rfl, rfl⟩) x ?_ k]
        · have hxa : x.1 a = 1 - (y.1 1 - y.1 0) := by
            rw [← hna]
            simp [x, renamePoint_mul_apply, swap_apply_def]
          rw [hxa]
          simp only [pushPoint, abs_of_nonpos (sub_nonpos.2 h)]
          fin_cases k <;> simp <;> ring
        · intro c hc hca
          obtain ⟨k, rfl⟩ := s.name.surjective c
          have h1 : k ≠ 2 := fun e => hc (e ▸ rfl)
          have h3' : k ≠ 3 := fun e => hca (e ▸ hna)
          show x.1 (s.name k) = 0
          simp only [x, renamePoint_mul_apply]
          fin_cases k <;> simp [swap_apply_def] at h1 h3' ⊢
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hr1 : x.1 a ≤ 1 := stdSimplex.le_one x _
      let y : stdSimplex ℝ (Fin 4) := ⟨![1 - x.1 a / 2, x.1 a / 2, 0, 0],
        fun i => by fin_cases i <;> simp <;> linarith [x.2.1 a],
        by simp [Fin.sum_univ_four]⟩
      refine ⟨_, mem_image_of_mem _ (show y ∈ _ from ⟨rfl, rfl⟩), point x _ fun k => ?_⟩
      rw [coords, key 1 2 (.inl ⟨rfl, rfl⟩) x (fun c hc hca => hx c hc hca) k]
      have hσ : y.1 0 - y.1 1 = 1 - x.1 a := by simp [y]; ring
      simp only [pushPoint, hσ, abs_of_nonneg (sub_nonneg.2 hr1)]
      fin_cases k <;> simp <;> ring
    · have hr1 : x.1 a ≤ 1 := stdSimplex.le_one x _
      let y : stdSimplex ℝ (Fin 4) := ⟨![x.1 a / 2, 1 - x.1 a / 2, 0, 0],
        fun i => by fin_cases i <;> simp <;> linarith [x.2.1 a],
        by simp [Fin.sum_univ_four]⟩
      refine ⟨_, mem_image_of_mem _ (show y ∈ _ from ⟨rfl, rfl⟩), point x _ fun k => ?_⟩
      rw [coords, key 2 1 (.inr ⟨rfl, rfl⟩) x (fun c hc hca => hx c hca hc) k]
      have hσ : y.1 0 - y.1 1 = -(1 - x.1 a) := by simp [y]; ring
      simp only [pushPoint, hσ, abs_neg, abs_of_nonneg (sub_nonneg.2 hr1)]
      fin_cases k <;> simp <;> ring

/-- **A bubble at a link edge keeps the link up to ambient isotopy.** -/
theorem ambientIsotopic_result : Knot.AmbientIsotopic X.carrier s.result.carrier := by
  classical
  obtain ⟨p0, p1, p2, p3⟩ := flag_apply s
  obtain ⟨H, hH, hH0, hpush, hfix⟩ := exists_isotopy_push X.quasiRegular (flag s)
  refine ⟨H, hH, hH0, ?_⟩
  set e₀ := edgeOf X.tri (bubbleBase s.face false) (s.name 1) (s.name 2) with he₀
  have hflag : edgeOf X.tri (flag s).1 ((flag s).2 0) ((flag s).2 1) = e₀ := by rw [p0, p1]; rfl
  have h01 : (flag s).2 0 ≠ (flag s).2 1 := (flag s).2.injective.ne (by decide)
  have hother : ∀ e, e ≠ e₀ → ∀ p ∈ X.tri.edgeSet e, H 1 p = p := by
    intro e he p hp
    refine hfix 1 p fun i x hx => ?_
    by_contra hne
    obtain ⟨h0, h1⟩ := not_or.1 hne
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    rw [edgeSet_edgeOf X.quasiRegular.1 hab] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    replace h0 := lt_of_le_of_ne (x.2.1 0) (Ne.symm h0)
    replace h1 := lt_of_le_of_ne (x.2.1 1) (Ne.symm h1)
    obtain ⟨k, w, ht, hw, hc⟩ := inStarAt_of_flagPoint_eq X.quasiRegular (flag s) h0 h1 hx
    obtain ⟨g0, g1⟩ := (norm_ringCoord_lt_iff _ _ _).1
        (hc ▸ (norm_ringCoord_lt_iff _ i x).2 ⟨h0, h1⟩)
    have hin : ∀ m, 0 < w.1 m → (flagAt (flag s) k).2 m = a ∨ (flagAt (flag s) k).2 m = b := by
      intro m hm
      by_contra hm'
      obtain ⟨ha, hb⟩ := not_or.1 hm'
      have h' := (congrFun hw _).trans (hz _ ha hb)
      change w.1 ((flagAt (flag s) k).2.symm ((flagAt (flag s) k).2 m)) = 0 at h'
      rw [Equiv.symm_apply_apply] at h'
      linarith
    refine he ?_
    rw [← hflag, ← edgeOf_flagAt (flag s) k, ← ht]
    have hne01 : (flagAt (flag s) k).2 0 ≠ (flagAt (flag s) k).2 1 :=
      (flagAt (flag s) k).2.injective.ne (by decide)
    rcases hin 0 g0 with e0 | e0 <;> rcases hin 1 g1 with e1 | e1
    · exact absurd (e0.trans e1.symm) hne01
    · rw [e0, e1]
    · rw [e0, e1, edgeOf_swap]
    · exact absurd (e0.trans e1.symm) hne01
  have himg : H 1 '' X.tri.edgeSet e₀ =
      flagPoint X.quasiRegular (flag s) '' (pushPoint '' {x | x.1 2 = 0 ∧ x.1 3 = 0}) := by
    rw [← hflag, edgeSet_edgeOf X.quasiRegular.1 h01, image_image, image_image]
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      let x := renamePoint (flag s).2.symm z
      have hxz : renamePoint (flag s).2 x = z := by
        simp [x, renamePoint_renamePoint, Equiv.Perm.mul_def]
        rfl
      have hx : ∀ m : Fin 4, m ≠ 0 → m ≠ 1 → x.1 m = 0 := fun m hm0 hm1 =>
        hz _ (by simpa using hm0) (by simpa using hm1)
      refine ⟨x, ⟨hx 2 (by decide) (by decide), hx 3 (by decide) (by decide)⟩, ?_⟩
      dsimp only
      rw [← hpush x (hx 2 (by decide) (by decide)) (hx 3 (by decide) (by decide)), flagPoint, hxz]
      rfl
    · rintro ⟨x, ⟨h2, h3⟩, rfl⟩
      refine ⟨renamePoint (flag s).2 x, fun c hc0 hc1 => ?_, hpush x h2 h3⟩
      obtain ⟨m, rfl⟩ := (flag s).2.surjective c
      show x.1 ((flag s).2.symm ((flag s).2 m)) = 0
      rw [Equiv.symm_apply_apply]
      fin_cases m
      exacts [absurd rfl hc0, absurd rfl hc1, h2, h3]
  have hold : (X.freeBubble s.face).linkEdges \ {s.touch.oldEdge} =
      bubbleEdge X.quasiRegular s.face '' (X.linkEdges \ {e₀}) := by
    rw [image_sdiff (bubbleEdge_injective X.quasiRegular s.face), image_singleton, s.oldEdge_touch]
  have hsplit : X.carrier = X.tri.edgeSet e₀ ∪ ⋃ e ∈ X.linkEdges \ {e₀}, X.tri.edgeSet e := by
    rw [← biUnion_insert, insert_sdiff_singleton, insert_eq_of_mem s.mem]
    rfl
  show H 1 '' X.carrier = s.touch.reroute.carrier
  rw [s.touch.carrier_reroute, hold, biUnion_image, hsplit, image_union, himg, image_pushPoint,
    union_assoc, image_iUnion₂]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (iUnion₂_congr fun e he => ?_))
  erw [edgeSet_bubbleEdge]
  exact (image_congr (hother e he.2)).trans (image_id _)

end LinkedTriangulation.BubbleSite

end SpineCalculus

end
