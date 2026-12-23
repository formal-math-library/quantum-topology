/-
Lifts of the sides of walks in a marked surface give lifts of paths off it.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopMap
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopPairing

/-!
# Lifts of paths off a marked surface

A graph of nodes is mapped by walks to a complex with a marked surface: a flat step goes to a
path off the surface and a crossing step to one marked edge.  Suppose that between two crossings
whose images are joined by a walk in the surface the left side of the walk lifts to flat steps.
Then a path off the surface that is homotopic to the image of a path of nodes is, off the
surface, homotopic to the image of a path of flat steps: two crossings that cancel in the target
are replaced by the lift, and the path crosses less.

## Main results

* `LowDimensionalTopology.Tower.IsWalkMap.exists_flat_preimage`: paths off the surface lift off it.
* `LowDimensionalTopology.Tower.IsWalkMap.exists_flat_path_to`: every label is reached off the surface.

This file contains auxiliary lemmas only.
-/

noncomputable section

namespace LowDimensionalTopology.Tower

variable {U V : Type*} {G : U → U → U → Prop} {F : V → V → V → Prop} {X : V → V → Prop}
  {L A : ℕ} {f : U → V} {π : U → U → List V} {Step Cross : U → U → Prop}

/-- The left side of a walk in the surface is a path off it. -/
theorem IsMarking.isChain_left (hX : IsMarking F X) {p q : V × V} {k : ℕ}
    {Ls Rs : List V} (h : SlideWalk F X p q k Ls Rs) :
    Ls.IsChain fun x y => offFaces F X x x y := by
  induction h with
  | single => exact List.isChain_singleton _
  | @cons a b p q k L R hs h' ih =>
    obtain ⟨l, rfl⟩ := exists_eq_cons h'.ends.1
    refine List.isChain_cons_cons.2 ⟨⟨?_, hX.irrefl _, (hX.slide_side hs).1⟩, ih⟩
    rcases hs.2.2 with ⟨e, hF⟩ | ⟨-, hF⟩
    · change a = p.1 at e
      exact e ▸ hX.dup (hX.dup hF)
    · exact hX.dup hF

/-- The image of a path is the first walk run into the image of the rest. -/
theorem IsWalkMap.walkImage_cons (h : IsWalkMap G F L A f π) (x y : U) (w : List U) :
    walkImage f π (x :: y :: w) = (π x y).dropLast ++ walkImage f π (y :: w) := by
  obtain ⟨l, hl⟩ := exists_eq_concat (h.ends x y).2
  obtain ⟨t, ht⟩ := exists_eq_cons (h.head?_walkImage y w)
  rw [walkImage, ht, hl, List.dropLast_concat]
  simp

/-- A marked edge of the image of a path is the image of a crossing step. -/
theorem IsWalkMap.exists_cross_of_image (h : IsWalkMap G F L A f π)
    (hflat : ∀ u v, Step u v → IsFlat X (π u v))
    (hcross : ∀ u v, Cross u v → X (f u) (f v) ∧ π u v = [f u, f v]) :
    ∀ {w : List U}, w.IsChain (fun u v => Step u v ∨ Cross u v) →
      ∀ {P W : List V} {a b : V}, X a b → walkImage f π w = P ++ a :: b :: W →
      ∃ w₁ p q w₂, w = w₁ ++ p :: q :: w₂ ∧ Cross p q ∧ f p = a ∧ f q = b ∧
        walkImage f π (w₁ ++ [p]) = P ++ [a] ∧ walkImage f π (q :: w₂) = b :: W := by
  intro w hw
  induction w with
  | nil => intro P W a b _ e; simp [walkImage] at e
  | cons x w ih =>
    cases w with
    | nil =>
      intro P W a b _ e
      rcases P with _ | ⟨c, _ | ⟨c', P⟩⟩ <;> simp [walkImage] at e
    | cons y w =>
      intro P W a b hab e
      obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.1 hw
      obtain ⟨t, ht⟩ := exists_eq_cons (h.head?_walkImage y w)
      obtain ⟨l, hl⟩ := exists_eq_concat (h.ends x y).2
      rw [h.walkImage_cons, ht, hl, List.dropLast_concat] at e
      -- a marked edge in the image of the rest
      have back : ∀ P', P = l ++ P' → f y :: t = P' ++ a :: b :: W →
          ∃ w₁ p q w₂, x :: y :: w = w₁ ++ p :: q :: w₂ ∧ Cross p q ∧ f p = a ∧ f q = b ∧
            walkImage f π (w₁ ++ [p]) = P ++ [a] ∧ walkImage f π (q :: w₂) = b :: W := by
        rintro P' rfl hy
        obtain ⟨w₁, p, q, w₂, e₁, hpq, hp, hq, e₂, e₃⟩ := ih hrest hab (ht.trans hy)
        refine ⟨x :: w₁, p, q, w₂, by simp [e₁], hpq, hp, hq, ?_, e₃⟩
        obtain ⟨r, hr⟩ : ∃ r, w₁ ++ [p] = y :: r := by
          cases w₁ with
          | nil => exact ⟨[], by simp at e₁; simp [e₁.1]⟩
          | cons z w₁ => exact ⟨w₁ ++ [p], by simp at e₁; simp [e₁.1]⟩
        rw [List.cons_append, hr, h.walkImage_cons, hl, List.dropLast_concat, ← hr, e₂,
          List.append_assoc]
      rcases hxy with hs | hc
      · have he : [] ++ π x y ++ t = P ++ a :: b :: W := by simpa [hl] using e
        rcases split_of_isFlat hab (hflat x y hs) he with ⟨s, hs₁, hs₂⟩ | ⟨s, hs₁, -⟩
        · rw [List.nil_append, hl, List.append_assoc, List.singleton_append] at hs₂
          obtain ⟨P', hP'⟩ : ∃ P', f y :: s = P' ++ [a] := by
            refine exists_eq_concat ?_
            have := congrArg List.getLast? hs₂
            rw [List.getLast?_concat,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
            exact this.symm
          rw [hP', ← List.append_assoc] at hs₂
          refine back P' (List.append_cancel_right hs₂) ?_
          rw [hs₁, ← List.cons_append, hP']
          simp
        · exact absurd hs₁.symm (by simp)
      · obtain ⟨-, hπ⟩ := hcross x y hc
        obtain rfl : l = [f x] := by
          rw [hπ] at hl
          rcases l with _ | ⟨c, _ | ⟨c', l⟩⟩ <;> simp_all
        rcases P with _ | ⟨c, P⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
          refine ⟨[], x, y, w, rfl, hc, e.1, e.2.1, ?_, ?_⟩
          · simp [walkImage, e.1]
          · rw [ht, e.2.1, e.2.2]
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
          exact back P (by simp [e.1]) (by simp [e.2])

/-- The image of a path of flat steps is flat. -/
theorem IsWalkMap.isFlat_walkImage (h : IsWalkMap G F L A f π)
    (hflat : ∀ u v, Step u v → IsFlat X (π u v)) :
    ∀ {w : List U}, w.IsChain Step → IsFlat X (walkImage f π w)
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton _
  | a :: b :: w, hc => by
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.1 hc
    have ih := IsWalkMap.isFlat_walkImage h hflat hrest
    obtain ⟨l, hl⟩ := exists_eq_cons (h.head?_walkImage b w)
    rw [hl] at ih
    obtain ⟨P, hP⟩ := exists_eq_concat (h.ends a b).2
    have hP' := hflat a b hab
    rw [hP] at hP'
    simp only [walkImage, hl, List.tail_cons, hP, List.append_assoc, List.singleton_append]
    exact List.isChain_split.2 ⟨hP', ih⟩

/-- A path whose image is flat takes flat steps only. -/
theorem IsWalkMap.isChain_of_isFlat_image (h : IsWalkMap G F L A f π)
    (hcross : ∀ u v, Cross u v → X (f u) (f v) ∧ π u v = [f u, f v]) :
    ∀ {w : List U}, w.IsChain (fun u v => Step u v ∨ Cross u v) →
      IsFlat X (walkImage f π w) → w.IsChain Step
  | [], _, _ => List.isChain_nil
  | [a], _, _ => List.isChain_singleton _
  | a :: b :: w, hc, hfl => by
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨l, hl⟩ := exists_eq_cons (h.head?_walkImage b w)
    obtain ⟨P, hP⟩ := exists_eq_concat (h.ends a b).2
    simp only [walkImage, hl, List.tail_cons, hP, List.append_assoc, List.singleton_append] at hfl
    obtain ⟨hflP, hfll⟩ := List.isChain_split.1 hfl
    refine List.isChain_cons_cons.2 ⟨hab.resolve_right fun hcr => ?_,
      IsWalkMap.isChain_of_isFlat_image h hcross hrest (hl ▸ hfll)⟩
    obtain ⟨hX, hπ⟩ := hcross a b hcr
    rw [← hP, hπ] at hflP
    exact (List.isChain_cons_cons.1 hflP).1 hX

variable (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
include hX hedge

/-- **Paths off the surface lift off it.** -/
theorem IsWalkMap.exists_flat_preimage (h : IsWalkMap G F L A f π) {Φ : ℕ → ℕ} (hmono : Monotone Φ)
    (hfill : ∀ {p q : V × V} {k k' : ℕ} {L R L' R' : List V}, SlideWalk F X p q k L R →
      SlideWalk F X p q k' L' R' → (∃ i, MovesWithin F i R R') →
      MovesWithin (offFaces F X) (Φ (k + k')) L L')
    (hflat : ∀ u v, Step u v → IsFlat X (π u v))
    (hcross : ∀ u v, Cross u v → X (f u) (f v) ∧ π u v = [f u, f v])
    (hlift : ∀ {a b c d : U} {k : ℕ} {Ls Rs : List V}, Cross a b → Cross c d →
      SlideWalk F X (f a, f b) (f d, f c) k Ls Rs → ∃ w : List U, w.head? = some a ∧
        w.getLast? = some d ∧ w.IsChain Step ∧ ∃ n, MovesWithin F n (walkImage f π w) Ls)
    {a b : U} {w : List U} {v : List V} (ha : w.head? = some a) (hb : w.getLast? = some b)
    (hw : w.IsChain fun u v => Step u v ∨ Cross u v) (hv : IsFlat X v) {n : ℕ}
    (hn : MovesWithin F n (walkImage f π w) v) :
    ∃ w' : List U, w'.head? = some a ∧ w'.getLast? = some b ∧ w'.IsChain Step ∧
      ∃ m, MovesWithin (offFaces F X) m (walkImage f π w') v := by
  suffices H : ∀ N (w : List U), (cuts X (walkImage f π w)).length = N → w.head? = some a →
      w.getLast? = some b → (w.IsChain fun u v => Step u v ∨ Cross u v) →
      (∃ n, MovesWithin F n (walkImage f π w) v) →
      ∃ w' : List U, w'.head? = some a ∧ w'.getLast? = some b ∧ w'.IsChain Step ∧
        ∃ m, MovesWithin (offFaces F X) m (walkImage f π w') v from
    H _ w rfl ha hb hw ⟨n, hn⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro w hN ha hb hw ⟨n, hn⟩
    by_cases hfl : IsFlat X (walkImage f π w)
    · exact ⟨w, ha, hb, h.isChain_of_isFlat_image hcross hw hfl, _,
        movesWithin_off hX hmono hfill hfl hv hn⟩
    have hr := reducible_of_movesWithin hX hmono hfill hv hn
    generalize hI : walkImage f π w = I at hr
    generalize n * (Φ n + 5 * n + 6) = B₀ at hr
    generalize n₀ : n = n₁ at hr
    cases hr with
    | flat hflat' _ => exact absurd (hI ▸ hflat') hfl
    | @pair n' k B j u M s x y z t Ls Rs hxy hzt hM hy hz hq hj _ =>
      obtain ⟨M₀, rfl⟩ := exists_eq_cons hy
      obtain ⟨M₁, hM₁⟩ := exists_eq_concat hz
      obtain ⟨w₁, p, q, w₂, rfl, hpq, hp, hq', e₁, e₂⟩ :=
        h.exists_cross_of_image hflat hcross hw (P := u) (W := M₀ ++ t :: s) hxy
          (by rw [hI]; simp)
      have hrest : (q :: w₂).IsChain fun u v => Step u v ∨ Cross u v :=
        (List.isChain_cons_cons.1 (List.isChain_append.1 hw).2.1).2
      have e₂' : walkImage f π (q :: w₂) = M₁ ++ z :: t :: s := by
        rw [e₂, show y :: (M₀ ++ t :: s) = (y :: M₀) ++ t :: s from rfl, hM₁]
        simp
      obtain ⟨w₃, c, d, w₄, e₃, hcd, hc, hd, e₄, e₅⟩ :=
        h.exists_cross_of_image hflat hcross hrest hzt e₂'
      subst hp hq' hc hd
      obtain ⟨l, hl₁, hl₂, hl₃, m, hl₄⟩ := hlift hpq hcd hq
      obtain ⟨l₀, rfl⟩ := exists_eq_cons hl₁
      obtain ⟨l₁, hl⟩ := exists_eq_concat hl₂
      -- the path through the lift
      let w' := w₁ ++ p :: l₀ ++ w₄
      have hw₄ : (d :: w₄).IsChain fun u v => Step u v ∨ Cross u v := by
        rw [e₃] at hrest
        exact (List.isChain_cons_cons.1 (List.isChain_append.1 hrest).2.1).2
      have hwl : w' = w₁ ++ l₁ ++ d :: w₄ := by
        simp only [w', List.append_assoc, hl, List.singleton_append]
      have himg : walkImage f π w' = u ++ walkImage f π (p :: l₀) ++ s := by
        obtain ⟨t', ht'⟩ := exists_eq_cons (h.head?_walkImage p l₀)
        rw [show w' = w₁ ++ p :: (l₀ ++ w₄) by simp [w'], h.walkImage_append w₁ p, e₁,
          show p :: (l₀ ++ w₄) = l₁ ++ d :: w₄ by rw [← List.cons_append, hl]; simp,
          h.walkImage_append l₁ d, e₅, ← hl, ht']
        simp
      have hLI : MovesWithin F (2 * k + 2 + j) Ls (f p :: (f q :: M₀) ++ [f d]) := by
        refine (hq.moves_left hX hedge).trans ?_
        simpa using (hj.imp fun _ _ _ e => e.1).symm.congr [f p] [f d]
      have hmove : MovesWithin F (m + (2 * k + 2 + j) + n) (walkImage f π w') v := by
        have h₁ := (hl₄.trans hLI).congr u s
        rw [← himg] at h₁
        refine h₁.trans ?_
        have : u ++ (f p :: (f q :: M₀) ++ [f d]) ++ s = walkImage f π (w₁ ++ p :: q :: w₂) := by
          rw [hI]; simp
        rw [this]
        exact hn
      refine IH _ ?_ w' rfl ?_ ?_ ?_ ⟨_, hmove⟩
      · rw [← hN, hI, himg]
        have hflL : IsFlat X (walkImage f π (p :: l₀)) := h.isFlat_walkImage hflat hl₃
        obtain ⟨t', ht'⟩ := exists_eq_cons (h.head?_walkImage p l₀)
        have hlast : (f p :: t').getLast? = some (f d) := by
          rw [← ht', hl]; exact h.getLast?_walkImage l₁ d
        obtain ⟨t₁, ht₁⟩ := exists_eq_concat hlast
        rw [ht'] at hflL ⊢
        have hcz : (cuts X (f c :: f d :: s)).length = (cuts X (f d :: s)).length + 1 := by
          rw [cuts, if_pos hzt]; simp [Nat.add_comm]
        have hcx : (cuts X (f p :: f q :: (M₀ ++ f d :: s))).length =
            (cuts X (f q :: (M₀ ++ f d :: s))).length + 1 := by
          rw [cuts, if_pos hxy]; simp [Nat.add_comm]
        rw [show u ++ (f p :: t') ++ s = u ++ f p :: (t' ++ s) by simp,
          length_cuts_append u (f p) (t' ++ s),
          show f p :: (t' ++ s) = t₁ ++ f d :: s by rw [← List.cons_append, ht₁]; simp,
          length_cuts_append t₁ (f d) s, ← ht₁, cuts_of_isFlat hflL,
          show u ++ f p :: (f q :: M₀) ++ f d :: s = u ++ f p :: f q :: (M₀ ++ f d :: s) by simp,
          length_cuts_append u (f p) (f q :: (M₀ ++ f d :: s)), hcx,
          show f q :: (M₀ ++ f d :: s) = M₁ ++ f c :: f d :: s by
            rw [← List.cons_append, hM₁]; simp,
          length_cuts_append M₁ (f c) (f d :: s), hcz]
        simp only [List.length_nil]
        omega
      · cases w₁ <;> simpa [w'] using ha
      · rw [hwl, List.getLast?_append]
        rw [show w₁ ++ p :: q :: w₂ = (w₁ ++ p :: w₃ ++ [c]) ++ d :: w₄ by
          rw [e₃]; simp, List.getLast?_append] at hb
        simpa using hb
      · show (w₁ ++ p :: l₀ ++ w₄).IsChain _
        have hu₁ : (w₁ ++ [p]).IsChain fun u v => Step u v ∨ Cross u v :=
          (List.isChain_split.1 hw).1
        rw [show w₁ ++ p :: l₀ ++ w₄ = w₁ ++ p :: (l₀ ++ w₄) by simp]
        refine List.isChain_split.2 ⟨hu₁, ?_⟩
        rw [← List.cons_append, hl, List.append_assoc, List.singleton_append]
        exact List.isChain_split.2 ⟨(hl ▸ hl₃).imp fun _ _ => Or.inl, hw₄⟩

omit hedge in
/-- **Every label is reached off the surface**, when every marked edge is joined in the surface to
the image of a crossing. -/
theorem IsWalkMap.exists_flat_path_to
    (hreach : ∀ x y, X x y → ∃ p q, Cross p q ∧ ∃ k Ls Rs,
      SlideWalk F X (f p, f q) (y, x) k Ls Rs)
    {a : U} {y : V} {v : List V} (hv : (f a :: v).IsChain fun x y => F x x y)
    (hy : (f a :: v).getLast? = some y) :
    ∃ (b : U) (v' : List V), (b = a ∨ ∃ q, Cross b q) ∧
      (f b :: v').IsChain (fun x y => offFaces F X x x y) ∧ (f b :: v').getLast? = some y := by
  classical
  suffices H : ∀ (N : ℕ) (v : List V) (y : V), v.length = N →
      (f a :: v).IsChain (fun x y => F x x y) → (f a :: v).getLast? = some y →
      ∃ (b : U) (v' : List V), (b = a ∨ ∃ q, Cross b q) ∧
        (f b :: v').IsChain (fun x y => offFaces F X x x y) ∧ (f b :: v').getLast? = some y from
    H _ v y rfl hv hy
  intro N
  induction N with
  | zero =>
    intro v y hN _ hy
    rw [List.length_eq_zero_iff.1 hN] at hy
    exact ⟨a, [], Or.inl rfl, List.isChain_singleton _, hy⟩
  | succ N IH =>
    intro v y hN hv hy
    rcases List.eq_nil_or_concat v with rfl | ⟨v₀, y', rfl⟩
    · simp at hN
    rw [List.concat_eq_append] at hN hv hy
    rw [← List.cons_append, List.getLast?_concat, Option.some.injEq] at hy
    subst hy
    obtain ⟨x, hx⟩ : ∃ x, (f a :: v₀).getLast? = some x :=
      Option.isSome_iff_exists.1 (by simp)
    rw [← List.cons_append, List.isChain_append] at hv
    have hstep : F x x y' := hv.2.2 x hx y' rfl
    by_cases hxy : X x y'
    · obtain ⟨p, q, hpq, k, Ls, Rs, hwalk⟩ := hreach x y' hxy
      obtain ⟨Ls₀, rfl⟩ := exists_eq_cons hwalk.ends.1
      refine ⟨p, Ls₀, Or.inr ⟨q, hpq⟩, ?_, hwalk.ends.2.1⟩
      exact hX.isChain_left hwalk
    · obtain ⟨b, v', hb, hc, hlast⟩ := IH v₀ x (by simpa using hN) hv.1 hx
      refine ⟨b, v' ++ [y'], hb, ?_, by rw [← List.cons_append, List.getLast?_concat]⟩
      rw [← List.cons_append, List.isChain_append]
      refine ⟨hc, List.isChain_singleton _, fun u hu z hz => ?_⟩
      rw [hlast, Option.mem_def, Option.some.injEq] at hu
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      exact hu ▸ hz ▸ ⟨hstep, hX.irrefl _, hxy⟩

end LowDimensionalTopology.Tower
