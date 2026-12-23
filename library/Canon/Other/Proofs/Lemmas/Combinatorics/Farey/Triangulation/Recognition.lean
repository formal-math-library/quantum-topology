import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Flip
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Walk

/-!
# Recognition of flips

A triangulation of the model is maximal. So one that keeps every chord outside one orbit of
another, and differs from it, is the flip of the other at that orbit; in particular this orbit
then separates two different faces.

## Main results

* `Canon.Farey.Triangulation.eq_of_forall_chord`
* `Canon.Farey.Triangulation.exists_eq_flip_of_keep`
-/

namespace Canon.FareyCusp

/-- The vector of a parabolic image: a word fixing `c` shears along the vector of `c`. -/
lemma exists_turn_eq_of_smul_eq {c : FareyCusp} {g : ModularWord} (hg : g • c = c) :
    ∃ t : ℤ, ∀ x, turn c (g • x) x = t * det c x ^ 4 := by
  obtain ⟨m, hm⟩ := ModularWord.exists_matrix g
  rw [hm] at hg
  obtain ⟨u, v, huv⟩ := c.coprime
  obtain ⟨e, he, hn, hd⟩ := exists_smul m c
  rw [hg] at hn hd
  have hdet : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact m.2
  -- the image `(A, B)` of the vector that completes the basis
  set A := m 0 1 * u - m 0 0 * v with hA
  set B := m 1 1 * u - m 1 0 * v with hB
  have e₁ : m 0 0 * c.num + m 0 1 * c.den = e * c.num := by
    linear_combination (-e) * hn - (m 0 0 * c.num + m 0 1 * c.den) * he
  have e₂ : m 1 0 * c.num + m 1 1 * c.den = e * c.den := by
    linear_combination (-e) * hd - (m 1 0 * c.num + m 1 1 * c.den) * he
  have hAB : c.num * B - c.den * A = e := by
    have h : e * (c.num * B - c.den * A) = 1 := by
      rw [hA, hB]
      linear_combination -(m 1 1 * u - m 1 0 * v) * e₁ + (m 0 1 * u - m 0 0 * v) * e₂ +
        (u * c.num + v * c.den) * hdet + huv
    linear_combination e * h - (c.num * B - c.den * A) * he
  refine ⟨-(e * (u * A + v * B)), fun x => ?_⟩
  obtain ⟨f, hf, hn', hd'⟩ := exists_smul m x
  -- the coordinates of `x` in the basis
  set α := u * x.num + v * x.den with hα
  set β := c.num * x.den - c.den * x.num with hβ
  have hp : x.num = α * c.num - β * v := by rw [hα, hβ]; linear_combination -x.num * huv
  have hq : x.den = α * c.den + β * u := by rw [hα, hβ]; linear_combination -x.den * huv
  have hP : m 0 0 * x.num + m 0 1 * x.den = e * α * c.num + β * A := by
    rw [hA]; linear_combination m 0 0 * hp + m 0 1 * hq + α * e₁
  have hQ : m 1 0 * x.num + m 1 1 * x.den = e * α * c.den + β * B := by
    rw [hB]; linear_combination m 1 0 * hp + m 1 1 * hq + α * e₂
  have h₁ : det c (g • x) = f * (e * β) := by
    rw [hm, det, hn', hd', hP, hQ]
    linear_combination (f * β) * hAB
  have h₂ : det (g • x) x = f * ((u * A + v * B) * β ^ 2) := by
    rw [hm, det, hn', hd', hP, hQ]
    linear_combination (f * (e * α * c.num + β * A)) * hq - (f * (e * α * c.den + β * B)) * hp -
      f * α * β * hAB + f * e * α * β * huv
  rw [turn, h₁, h₂, det_swap c x, show det c x = β from rfl]
  linear_combination -(e * (u * A + v * B) * β ^ 4) * hf

end Canon.FareyCusp

namespace Canon.Farey.Triangulation

open FareyCusp

variable {I : Type*} {G : I → Subgroup ModularWord} {P Q : Triangulation G}

/-- Every cusp is an end of a chord in every component. -/
lemma exists_chord (i : I) (z : FareyCusp) : ∃ p, P.chord i z p := by
  obtain ⟨a, b, h⟩ := P.nonempty i
  by_cases ha : z = a
  · exact ⟨b, ha ▸ h⟩
  by_cases hb : z = b
  · exact ⟨a, hb ▸ P.symm _ _ _ h⟩
  let w : P.Dart := ⟨i, a, b, h⟩
  have step : ∀ w : P.Dart, sbtw w.src z w.dst → ∃ p, P.chord w.idx z p := fun w hw =>
    induction_beyond (motive := fun w => ∃ p, P.chord w.idx z p)
      (fun x _ e => ⟨x.src, e ▸ x.isTriangle.2.2.2⟩) (fun _ _ _ => id) (fun _ _ _ => id) w hw
  rcases sbtw_or_sbtw (P.ne _ _ _ h) ha hb with hs | hs
  · exact step w hs
  · exact step w.rev hs

/-- A pair of cusps that is no chord crosses a chord: triangulations are maximal. -/
theorem exists_crosses_chord {i : I} {a b : FareyCusp} (hab : a ≠ b) (h : ¬P.chord i a b) :
    ∃ p q, P.chord i p q ∧ Crosses a b p q := by
  obtain ⟨p, hp⟩ := P.exists_chord i a
  have hbp : b ≠ p := fun e => h (e ▸ hp)
  let w : P.Dart := ⟨i, a, p, hp⟩
  have step : ∀ w : P.Dart, w.idx = i → (w.src = a ∨ w.dst = a) → sbtw w.src b w.dst →
      ∃ p q, P.chord i p q ∧ Crosses a b p q := by
    intro w hi hw hs
    revert hi hw
    refine induction_beyond (motive := fun w => w.idx = i → (w.src = a ∨ w.dst = a) →
      ∃ p q, P.chord i p q ∧ Crosses a b p q) ?_ ?_ ?_ w hs
    · intro x _ e hi hx
      refine absurd ?_ h
      change x.dst = a ∨ x.src = a at hx
      change x.idx = i at hi
      rw [← hi, ← e]
      rcases hx with rfl | rfl
      exacts [x.isTriangle.2.2.1, P.symm _ _ _ x.isTriangle.2.2.2]
    · intro x hz h' ih hi hx
      change x.dst = a ∨ x.src = a at hx
      rcases hx with rfl | rfl
      · exact ih hi (Or.inl rfl)
      · exact ⟨x.dst, x.apex, hi ▸ x.isTriangle.2.2.1,
          crosses_comm.1 (crosses_swap_right.1 (crosses_of_sbtw h' (sbtw_cyclic_right
            x.isTriangle.1)))⟩
    · intro x hz h' ih hi hx
      change x.dst = a ∨ x.src = a at hx
      rcases hx with rfl | rfl
      · exact ⟨x.apex, x.src, hi ▸ x.isTriangle.2.2.2,
          crosses_comm.1 (crosses_swap_right.1 (crosses_of_sbtw h' x.isTriangle.1))⟩
      · exact ih hi (Or.inr (by rw [x.next_next_eq]))
  rcases sbtw_or_sbtw (P.ne _ _ _ hp) hab.symm hbp with hs | hs
  · exact step w rfl (Or.inl rfl) hs
  · exact step w.rev rfl (Or.inr rfl) hs

/-- A triangulation with all chords of another is the same. -/
theorem eq_of_forall_chord (h : ∀ i a b, P.chord i a b → Q.chord i a b) : P = Q := by
  refine ext fun i a b => ⟨h i a b, fun hQ => ?_⟩
  by_contra hP
  obtain ⟨p, q, hpq, hc⟩ := exists_crosses_chord (Q.ne _ _ _ hQ) hP
  exact Q.noncrossing _ _ _ _ _ hQ (h _ _ _ hpq) hc

variable {x : P.Dart} (hQ : ∀ i p q, Keep x i p q → Q.chord i p q) (hne : Q ≠ P)
include hQ hne

/-- A triangulation that keeps all chords outside the orbit of `x` and differs has a chord that
crosses the chord of `x`. -/
lemma exists_crossing_of_keep : ∃ u v, Q.chord x.idx u v ∧ Crosses x.src x.dst u v := by
  refine exists_crosses_chord (P.ne _ _ _ x.chord) fun h =>
      hne (eq_of_forall_chord fun i a b hab => ?_).symm
  by_cases e : P.edgeAt ⟨i, a, b, hab⟩ = P.edgeAt x
  · obtain ⟨hi, g, hg, h'⟩ := edgeAt_eq_iff.1 e.symm
    change x.idx = i at hi
    subst hi
    have hgx := Q.invariant _ g hg _ _ h
    rcases h' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at hgx
    exacts [hgx, Q.symm _ _ _ hgx]
  · exact hQ i a b ⟨hab, e⟩

/-- No such triangulation exists when the next dart lies in the orbit of the reversed one. -/
lemma false_of_rev_eq_next (h : P.mkDart x.rev = P.mkDart x.next) : False := by
  obtain ⟨u, v, huv, hc⟩ := exists_crossing_of_keep hQ hne
  obtain ⟨-, g, hg, e₁, e₂⟩ := mkDart_eq_iff.1 h
  change g • x.dst = x.dst at e₁
  change g • x.src = x.apex at e₂
  have hkeep : Q.chord x.idx x.apex x.src := hQ _ _ _ ⟨x.isTriangle.2.2.2, fun e => by
    rw [show (⟨x.idx, x.apex, x.src, _⟩ : P.Dart) = x.next.next from x.next_next_eq.symm] at e
    rcases P.edgeOf_eq_iff.1 e.symm with e' | e'
    · refine next_ne (P.mkDart x) ?_
      have := congrArg next (show next (next (P.mkDart x)) = P.mkDart x from e')
      rwa [next_next_next, eq_comm] at this
    · exact next_ne (next (P.mkDart x))
        ((show next (next (P.mkDart x)) = rev (P.mkDart x) from e').trans h)⟩
  obtain ⟨t, ht⟩ := exists_turn_eq_of_smul_eq e₁
  have q₂ := x.isTriangle.1
  have hdir : ∀ z, z ≠ x.dst → sbtw x.dst (g • z) z := fun z hz => by
    have h₀ : 0 < turn x.dst (g • x.src) x.src := by
      rw [e₂]; exact sbtw_cyclic_left q₂
    rw [ht] at h₀
    show 0 < turn x.dst (g • z) z
    rw [ht]
    have h₁ : 0 < det x.dst z ^ 4 :=
      Even.pow_pos (by decide) (det_ne_zero_iff.2 hz.symm)
    have h₂ : 0 ≤ det x.dst x.src ^ 4 := Even.pow_nonneg (by decide) _
    exact mul_pos (pos_of_mul_pos_left h₀ h₂) h₁
  -- `u` lies beyond the chord, `v` between `dst` and the apex; the chord crosses its translate
  have key : ∀ u v, Q.chord x.idx u v → sbtw x.src u x.dst → sbtw x.dst v x.src → False := by
    intro u v huv hu hv
    have hv' : v = x.apex ∨ sbtw x.dst v x.apex := by
      by_cases hva : v = x.apex
      · exact Or.inl hva
      rcases sbtw_or_sbtw (ne_of_sbtw q₂).2.1 (ne_of_sbtw hv).1.symm hva with k | k
      · exact Or.inr k
      refine absurd (crosses_of_sbtw (a := x.apex) (b := x.src) (c := v) (d := u) ?_ ?_)
        fun hc => Q.noncrossing _ _ _ _ _ hkeep (Q.symm _ _ _ huv) hc
      · exact sbtw_cyclic_right (sbtw_trans_right (sbtw_cyclic_right (sbtw_cyclic_right hv))
          (sbtw_cyclic_left k))
      · exact sbtw_trans_right hu q₂
    have hgu : sbtw x.dst x.apex (g • u) := by
      have := (ModularWord.sbtw_smul g).2 (sbtw_cyclic_right hu)
      rwa [e₁, e₂] at this
    have hvgu : sbtw x.dst v (g • u) := by
      rcases hv' with rfl | k
      exacts [hgu, sbtw_trans_right k hgu]
    have hv₁ := hdir v (ne_of_sbtw hv).1.symm
    have hu₁ := hdir u (ne_of_sbtw hu).2.1
    have hvu : sbtw x.dst v u := sbtw_trans_right hvgu hu₁
    exact Q.noncrossing _ v u (g • u) (g • v) (Q.symm _ _ _ huv) (Q.invariant _ g hg _ _ huv)
      (crosses_of_sbtw (sbtw_cyclic_left (sbtw_trans_left (sbtw_cyclic_right hu₁) hvgu))
        (sbtw_trans_left (sbtw_cyclic_right hvu) hv₁))
  rcases crosses_iff_sbtw.1 hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact key u v huv h₁ h₂
  · exact key v u (Q.symm _ _ _ huv) h₁ h₂

omit hQ hne in
/-- Keeping the chords outside the orbit of a dart or of its reverse is the same. -/
lemma keep_rev_iff {i : I} {p q : FareyCusp} : Keep x.rev i p q ↔ Keep x i p q := by
  simp only [Keep, edgeAt_rev]

/-- The orbit of `x` separates two different faces. -/
theorem faceAt_ne_of_keep : P.faceAt x ≠ P.faceAt x.rev := by
  intro hf
  rcases faceAt_eq_iff.1 hf with e | e | e
  · obtain ⟨u, v, huv, hc⟩ := exists_crossing_of_keep hQ hne
    obtain ⟨-, g, hg, e₁, e₂⟩ := mkDart_eq_iff.1 e
    change g • x.dst = x.src at e₁
    change g • x.src = x.dst at e₂
    have e₃ : g • x.rev.apex = x.apex :=
      Dart.Rel.smul_apex (x := x.rev) (y := x) rfl hg e₁ e₂
    have e₄ : g • x.apex = x.rev.apex :=
      Dart.Rel.smul_apex (x := x) (y := x.rev) rfl hg e₂ e₁
    have keep : ∀ y : P.Dart, y.idx = x.idx → P.faceAt y = P.faceAt x → P.mkDart y ≠ P.mkDart x →
        Q.chord x.idx y.src y.dst := fun y hy _ hne' => hy ▸ hQ _ _ _ ⟨y.chord, fun e' => by
      rcases P.edgeOf_eq_iff.1 e'.symm with h | h
      · exact hne' h
      · exact hne' (h.trans e)⟩
    have k₁ := keep x.next rfl (faceAt_next x) (next_ne (P.mkDart x))
    have k₂ : Q.chord x.idx x.apex x.src := by
      have := keep x.next.next rfl ((faceAt_next _).trans (faceAt_next x)) fun h => by
        refine next_ne (P.mkDart x) ?_
        have := congrArg next (show next (next (P.mkDart x)) = P.mkDart x from h)
        rwa [next_next_next, eq_comm] at this
      rwa [x.next_next_eq] at this
    have k₃ : Q.chord x.idx x.rev.apex x.dst := by
      have := Q.invariant _ g hg _ _ k₂
      rwa [e₂, e₄] at this
    have k₄ : Q.chord x.idx x.src x.rev.apex := by
      have := Q.invariant _ g hg _ _ k₁
      change Q.chord x.idx (g • x.dst) (g • x.apex) at this
      rwa [e₁, e₄] at this
    have hd : u = x.apex ∨ v = x.apex := by
      rcases crosses_triangle (c := x.apex) hc with h | h | h
      exacts [absurd h (Q.noncrossing _ _ _ _ _ k₁ huv), absurd h (Q.noncrossing _ _ _ _ _ k₂ huv),
        h]
    have hb : u = x.rev.apex ∨ v = x.rev.apex := by
      rcases crosses_triangle (c := x.rev.apex) (crosses_swap_left.1 hc) with h | h | h
      exacts [absurd h (Q.noncrossing _ _ _ _ _ k₄ huv), absurd h (Q.noncrossing _ _ _ _ _ k₃ huv),
        h]
    have hbd : Q.chord x.idx x.rev.apex x.apex := by
      have := (crosses_comm.1 (crosses_quad x)).ne
      rcases hd with rfl | rfl <;> rcases hb with h | h
      exacts [absurd h.symm this, h ▸ Q.symm _ _ _ huv, h ▸ huv, absurd h.symm this]
    exact IsEdge.not_crosses (P.halfTurn _ g hg _ _ x.chord e₂ e₁)
      (Q.halfTurn _ g hg _ _ hbd e₃ e₄) (crosses_quad x)
  · exact false_of_rev_eq_next hQ hne e
  · refine false_of_rev_eq_next (x := x.rev) (fun i p q h => hQ i p q (keep_rev_iff.1 h)) hne ?_
    exact (show next (P.mkDart x.rev) = P.mkDart x from
      (congrArg next e).trans (next_next_next (P.mkDart x))).symm

/-- It is the flip at the orbit of `x`. -/
theorem exists_eq_flip_of_keep : ∃ hx : P.faceAt x ≠ P.faceAt x.rev, Q = flip hx := by
  have hx := faceAt_ne_of_keep hQ hne
  refine ⟨hx, (eq_of_forall_chord fun i a b hab => ?_).symm⟩
  rcases hab with hab | hab
  · exact hQ i a b hab
  obtain ⟨u, v, huv, hc⟩ := exists_crossing_of_keep hQ hne
  obtain ⟨k₁, k₂, k₃, k₄⟩ := keep_sides hx
  have hd : u = x.apex ∨ v = x.apex := by
    rcases crosses_triangle (c := x.apex) hc with h | h | h
    exacts [absurd h (Q.noncrossing _ _ _ _ _ (hQ _ _ _ k₃) huv),
      absurd h (Q.noncrossing _ _ _ _ _ (hQ _ _ _ k₄) huv), h]
  have hb : u = x.rev.apex ∨ v = x.rev.apex := by
    rcases crosses_triangle (c := x.rev.apex) (crosses_swap_left.1 hc) with h | h | h
    exacts [absurd h (Q.noncrossing _ _ _ _ _ (hQ _ _ _ k₁) huv),
      absurd h (Q.noncrossing _ _ _ _ _ (hQ _ _ _ k₂) huv), h]
  have hbd : Q.chord x.idx x.rev.apex x.apex := by
    have := (crosses_comm.1 (crosses_quad x)).ne
    rcases hd with rfl | rfl <;> rcases hb with h | h
    exacts [absurd h.symm this, h ▸ Q.symm _ _ _ huv, h ▸ huv, absurd h.symm this]
  obtain ⟨rfl, g, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
  exacts [Q.invariant _ g hg _ _ hbd, Q.symm _ _ _ (Q.invariant _ g hg _ _ hbd)]

end Canon.Farey.Triangulation
