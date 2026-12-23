import Canon.Other.Proofs.Lemmas.Knot.Flyping.FirstReturn

/-!
# Chords through joins

Some ends of chords are joined in pairs. Following the chords through the joins pairs the
remaining ends, and each of them with another one.

## Main results

* `Canon.Flyping.exists_joinMate`
-/

open Function

namespace Canon.Flyping

variable {P X : Type} [Finite P] {m J : Equiv.Perm P} {f : X → P}

/-- Following the chords `m` through the joins `J` pairs the ends placed by `f`, the ends on the
chosen chords that no join moves. -/
theorem exists_joinMate (hm : ∀ p, m (m p) = p) (hne : ∀ p, m p ≠ p) (hJ : ∀ p, J (J p) = p)
    (hf : Injective f) {Off : P → Prop} (hmo : ∀ p, Off p → Off (m p))
    (hJo : ∀ p, Off p → Off (J p)) (hfo : ∀ x, Off (f x))
    (hfix : ∀ p, Off p → (p ∈ Set.range f ↔ J p = p)) :
    ∃ g : Equiv.Perm X, IsFirstReturn (m.trans J) f g ∧ (∀ x, g (g x) = x) ∧ ∀ x, g x ≠ x := by
  obtain ⟨g, hg⟩ := exists_isFirstReturn (m.trans J) hf
  have hfx : ∀ x, J (f x) = f x := fun x => (hfix _ (hfo x)).1 ⟨x, rfl⟩
  have hback : J.trans ((m.trans J).trans J) = (m.trans J).symm := by
    refine Equiv.ext fun p => ((Equiv.symm_apply_eq (m.trans J)).2 ?_).symm
    simp [hm, hJ]
  refine ⟨g, hg, fun x => ?_, fun x hx => ?_⟩
  · have h := isFirstReturn_conj hg hJ hfx
    rw [hback] at h
    rw [Equiv.ext_iff.1 (h.unique (isFirstReturn_symm hg)) (g x)]
    exact g.symm_apply_apply x
  obtain ⟨k, hk, hk', hj⟩ := hg.exists_iterate x
  rw [hx] at hk'
  have hoff : ∀ i, Off ((m.trans J)^[i] (f x)) := fun i => by
    induction i with
    | zero => exact hfo x
    | succ i ih =>
      rw [iterate_succ_apply']
      exact hJo _ (hmo _ ih)
  have key : ∀ i ≤ k, J ((m.trans J)^[i] (f x)) = (m.trans J)^[k - i] (f x) := fun i => by
    induction i with
    | zero => exact fun _ => by rw [Nat.sub_zero, hk']; exact hfx x
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      rw [show k - i = k - (i + 1) + 1 by omega, iterate_succ_apply'] at h
      apply (m.trans J).injective
      rw [← h, iterate_succ_apply']
      simp [hm, hJ]
  obtain ⟨l, rfl | rfl⟩ : ∃ l, k = 2 * l ∨ k = 2 * l + 1 := ⟨k / 2, by omega⟩
  · have h := key l (by omega)
    rw [show 2 * l - l = l by omega] at h
    exact hj l (by omega) (by omega) ((hfix _ (hoff l)).2 h)
  · have h := key l (by omega)
    rw [show 2 * l + 1 - l = l + 1 by omega, iterate_succ_apply'] at h
    exact hne _ (J.injective h).symm

end Canon.Flyping
