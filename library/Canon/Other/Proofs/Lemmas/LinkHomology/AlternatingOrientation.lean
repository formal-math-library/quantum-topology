import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Basic

/-!
# Circles of an alternatingly oriented state

The circles of a state are the orbits of two involutions of the edge ends: `f` follows an edge,
`g` crosses a smoothing arc. If a two-colouring of the ends is reversed by both (an alternating
orientation, as a checkerboard colouring gives), then the circles are the cycles of `f ∘ g` on
one colour, and changing one smoothing multiplies this permutation by a transposition. Hence a
change of one crossing merges two circles or splits one.
-/

namespace Canon.LinkHomology

variable {E : Type*}

variable {f g g' : E → E} {s : Setoid E}

theorem generatedSetoid_apply_left (f g : E → E) (x : E) : generatedSetoid f g x (f x) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem generatedSetoid_apply_right (f g : E → E) (x : E) : generatedSetoid f g x (g x) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

theorem generatedSetoid_le_iff : generatedSetoid f g ≤ s ↔ (∀ x, s x (f x)) ∧ ∀ x, s x (g x) := by
  refine ⟨fun h => ⟨fun x => h (generatedSetoid_apply_left f g x),
    fun x => h (generatedSetoid_apply_right f g x)⟩, ?_⟩
  rintro ⟨hf, hg⟩ x y hxy
  induction hxy with
  | rel x y h => rcases h with rfl | rfl <;> [exact hf x; exact hg x]
  | refl x => exact s.refl x
  | symm _ _ _ ih => exact s.symm ih
  | trans _ _ _ _ _ ih ih' => exact s.trans ih ih'

/-- If `g'` differs from `g` only by exchanging the partners of `p` and `q`, then uniting the
orbits of `p` and `q` gives the same partition for both. -/
theorem joinPair_generatedSetoid_le {p q : E} (h₁ : g' p = g q) (h₂ : g' q = g p)
    (h₃ : g' (g p) = q) (h₄ : g' (g q) = p)
    (hg' : ∀ x, x ≠ p → x ≠ q → x ≠ g p → x ≠ g q → g' x = g x) :
    joinPair (generatedSetoid f g') p q ≤ joinPair (generatedSetoid f g) p q := by
  set J := joinPair (generatedSetoid f g) p q
  have hg : ∀ x, J x (g x) := fun x => le_joinPair _ p q (generatedSetoid_apply_right f g x)
  have hpq : J p q := joinPair_rel _ p q
  refine joinPair_le (generatedSetoid_le_iff.2
    ⟨fun x => le_joinPair _ p q (generatedSetoid_apply_left f g x), fun x => ?_⟩) hpq
  by_cases hp : x = p
  · rw [hp, h₁]; exact J.trans hpq (hg q)
  by_cases hq : x = q
  · rw [hq, h₂]; exact J.trans (J.symm hpq) (hg p)
  by_cases hgp : x = g p
  · rw [hgp, h₃]; exact J.trans (J.symm (hg p)) hpq
  by_cases hgq : x = g q
  · rw [hgq, h₄]; exact J.trans (J.symm (hg q)) (J.symm hpq)
  rw [hg' x hp hq hgp hgq]
  exact hg x

section Colouring

variable (ε : E → Bool) (hf : Function.Involutive f) (hg : Function.Involutive g)
  (hεf : ∀ x, ε (f x) = !ε x) (hεg : ∀ x, ε (g x) = !ε x)

/-- The permutation `f ∘ g` of the ends of one colour. -/
def positivePerm : Equiv.Perm {x // ε x = true} where
  toFun x := ⟨f (g x), by rw [hεf, hεg, x.2]; rfl⟩
  invFun x := ⟨g (f x), by rw [hεg, hεf, x.2]; rfl⟩
  left_inv x := Subtype.ext (by simp [hf _, hg _])
  right_inv x := Subtype.ext (by simp [hf _, hg _])

include hf hg hεf hεg

/-- Two ends of one colour lie on one circle exactly when they lie in one cycle of `f ∘ g`. -/
theorem generatedSetoid_iff_sameCycle [Finite E] (x y : {x // ε x = true}) :
    generatedSetoid f g x y ↔ (positivePerm ε hf hg hεf hεg).SameCycle x y := by
  classical
  set π := positivePerm ε hf hg hεf hεg
  constructor
  · intro h
    let φ : E → {x // ε x = true} := fun z =>
      if hz : ε z = true then ⟨z, hz⟩
      else ⟨f z, by rw [hεf]; simpa using hz⟩
    have hφ : ∀ z : {x // ε x = true}, φ z = z := fun z => by simp [φ, z.2]
    let s : Setoid E := Setoid.comap φ (Equiv.Perm.SameCycle.setoid π)
    have hs : generatedSetoid f g ≤ s := by
      refine generatedSetoid_le_iff.2 ⟨fun z => ?_, fun z => ?_⟩
      · refine Eq.sameCycle ?_ π
        by_cases hz : ε z = true <;> simp [φ, hz, hεf, hf z]
      · show π.SameCycle (φ z) (φ (g z))
        by_cases hz : ε z = true
        · have : φ (g z) = π (φ z) := Subtype.ext (by simp [φ, π, positivePerm, hz, hεg])
          rw [this]
          exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
        · have : φ z = π (φ (g z)) :=
            Subtype.ext (by simp [φ, π, positivePerm, hz, hεg, hg z])
          rw [this]
          exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)
    simpa [s, hφ] using show π.SameCycle (φ x) (φ y) from hs h
  · intro h
    have hs : Equiv.Perm.SameCycle.setoid π ≤ Setoid.comap Subtype.val (generatedSetoid f g) :=
      sameCycle_setoid_le π fun z =>
        (generatedSetoid f g).trans (generatedSetoid_apply_right f g z.1)
          (generatedSetoid_apply_left f g _)
    exact hs h

/-- Changing one smoothing of an alternatingly oriented state merges two circles or splits one:
here `g'` exchanges the partners of two ends `p`, `q` of the positive colour. -/
theorem isMerge_or_isMerge_of_alternating [Finite E] (hg' : Function.Involutive g')
    (hεg' : ∀ x, ε (g' x) = !ε x) {p q : E} (hp : ε p = true) (hq : ε q = true) (hpq : p ≠ q)
    (h₁ : g' p = g q) (h₂ : g' q = g p)
    (hrest : ∀ x, x ≠ p → x ≠ q → x ≠ g p → x ≠ g q → g' x = g x) :
    (¬ generatedSetoid f g p q ∧ IsMerge (generatedSetoid f g) (generatedSetoid f g') p q) ∨
      (generatedSetoid f g p q ∧ IsMerge (generatedSetoid f g') (generatedSetoid f g) p q) := by
  classical
  have h₃ : g' (g p) = q := by rw [← h₂, hg']
  have h₄ : g' (g q) = p := by rw [← h₁, hg']
  refine isMerge_or_isMerge ?_ ?_
  · refine le_antisymm
      (joinPair_generatedSetoid_le h₂.symm h₁.symm (by rw [h₁, hg]) (by rw [h₂, hg]) ?_)
      (joinPair_generatedSetoid_le h₁ h₂ h₃ h₄ hrest)
    intro x hxp hxq hxp' hxq'
    exact (hrest x hxp hxq (by rwa [← h₂]) (by rwa [← h₁])).symm
  · set π := positivePerm ε hf hg hεf hεg
    set π' := positivePerm ε hf hg' hεf hεg'
    have hswap : π' = π * Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩ := by
      refine Equiv.ext fun x => Subtype.ext ?_
      obtain ⟨x, hx⟩ := x
      show f (g' x) = _
      rw [Equiv.Perm.mul_apply]
      by_cases hxp : x = p
      · subst hxp
        rw [Equiv.swap_apply_left]
        exact congrArg f h₁
      by_cases hxq : x = q
      · subst hxq
        rw [Equiv.swap_apply_right]
        exact congrArg f h₂
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hxp) (by simpa using hxq)]
      show f (g' x) = f (g x)
      have hne : ∀ z, ε z = true → x ≠ g z := fun z hz e => by simp [e, hεg, hz] at hx
      rw [hrest x hxp hxq (hne p hp) (hne q hq)]
    rw [generatedSetoid_iff_sameCycle ε hf hg hεf hεg ⟨p, hp⟩ ⟨q, hq⟩,
      generatedSetoid_iff_sameCycle ε hf hg' hεf hεg' ⟨p, hp⟩ ⟨q, hq⟩]
    show π.SameCycle _ _ ↔ ¬ π'.SameCycle _ _
    rw [hswap, sameCycle_mul_swap_iff π (by simpa using hpq), not_not]

end Colouring

end Canon.LinkHomology
