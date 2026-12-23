import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Track
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands

/-!
# Tracks with the same order in depth

The strands of a track are ordered in depth by a ranking when, whenever two of them have the same
first coordinate, the one of larger rank is above. Two tracks with the same permutation and one
such ranking are joined by a family of tracks: first the strands are moved to heights given by the
ranking, then sideways, then back.

## Main definitions

* `Canon.StrandSystem.Track.IsDepthOrdered`: a track ordered in depth by a ranking.

## Main results

* `Canon.StrandSystem.Track.exists_family_of_isDepthOrdered`: the family.
* `Canon.StrandSystem.Track.isIsotopic_close_of_isDepthOrdered`: such tracks inside a row of three
  give isotopic closures.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition)
open Canon.BraidWord (layerBump layerBump_pos layerBump_outside)

namespace Canon.StrandSystem.Track

variable {n : ℕ}

/-- Strands at the same first coordinate are ordered in the second one as the ranking orders
them. -/
def IsDepthOrdered (T : Track n) (r : Fin n → ℤ) : Prop :=
  ∀ t p q, p ≠ q → (T.point p t).1 = (T.point q t).1 →
    0 < ((T.point p t).2 - (T.point q t).2) * ((r p : ℝ) - r q)

/-- Two tracks with the same permutation and the same order in depth are joined by a family. -/
theorem exists_family_of_isDepthOrdered {T U : Track n} {r : Fin n → ℤ} (hr : Injective r)
    (hT : T.IsDepthOrdered r) (hU : U.IsDepthOrdered r) (hperm : U.perm = T.perm) {E : ℝ}
    (hE : 0 < E) (hTE : T.len ≤ E) (hUE : U.len ≤ E) :
    ∃ H : ℝ → Fin n → ℝ → ℝ × ℝ, (∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p t, t ≤ 0 → H s p t = base p) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p t, E ≤ t → H s p t = base (T.perm p)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H s p t) ∧
      (∀ p t, H 0 p t = T.point p t) ∧ ∀ p t, H 1 p t = U.point p t := by
  set A : ℝ → ℝ := fun s => smoothTransition (3 * s)
  set B : ℝ → ℝ := fun s => smoothTransition (3 * s - 1)
  set C : ℝ → ℝ := fun s => smoothTransition (3 * s - 2)
  set X : ℝ → Fin n → ℝ → ℝ := fun s p t => (1 - B s) * (T.point p t).1 + B s * (U.point p t).1
  set Y : ℝ → Fin n → ℝ → ℝ := fun s p t => (1 - A s) * (T.point p t).2 +
    A s * (1 - C s) * ((r p : ℝ) * layerBump (t / E)) + C s * (U.point p t).2
  have hA : ∀ s, 0 ≤ A s ∧ A s ≤ 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hC : ∀ s, 0 ≤ C s ∧ C s ≤ 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  refine ⟨fun s p t => (X s p t, Y s p t), fun p => ?_, fun s _ p t ht => ?_,
    fun s _ p t ht => ?_, fun s _ t p q h => ?_, fun p t => ?_, fun p t => ?_⟩
  · have hbump : ContDiff ℝ ∞ fun x : ℝ × ℝ => layerBump (x.2 / E) :=
      BraidWord.Layer.contDiff_layerBump.comp (contDiff_snd.div_const E)
    have hTp := (T.contDiff p).comp (contDiff_snd : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2)
    have hUp := (U.contDiff p).comp (contDiff_snd : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2)
    simp only [X, Y, A, B, C, Function.comp_def] at hTp hUp ⊢
    fun_prop
  · simp [X, Y, base, T.before p t ht, U.before p t ht,
      layerBump_outside (Or.inl (div_nonpos_of_nonpos_of_nonneg ht hE.le))]
    ring
  · simp [X, Y, base, T.after p t (hTE.trans ht), U.after p t (hUE.trans ht), hperm,
      layerBump_outside (Or.inr ((one_le_div hE).2 ht))]
    ring
  · obtain ⟨hX, hY⟩ := Prod.mk.inj h
    by_contra hne
    rcases le_or_gt t 0 with ht | ht
    · simp [X, T.before _ t ht, U.before _ t ht, base] at hX
      exact hne (Fin.ext (by exact_mod_cast (by linarith : (p : ℝ) = q)))
    rcases le_or_gt E t with ht' | ht'
    · simp [X, T.after _ t (hTE.trans ht'), U.after _ t (hUE.trans ht'), hperm, base] at hX
      exact hne (T.perm.injective (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))))
    have hd : 0 < layerBump (t / E) * ((r p : ℝ) - r q) ^ 2 :=
      mul_pos (layerBump_pos (div_pos ht hE) ((div_lt_one hE).2 ht'))
        (sq_pos_of_ne_zero (sub_ne_zero.2 fun e => hne (hr (by exact_mod_cast e))))
    have hY' : (1 - A s) * (((T.point p t).2 - (T.point q t).2) * ((r p : ℝ) - r q)) +
        A s * (1 - C s) * (layerBump (t / E) * ((r p : ℝ) - r q) ^ 2) +
        C s * (((U.point p t).2 - (U.point q t).2) * ((r p : ℝ) - r q)) = 0 := by
      linear_combination ((r p : ℝ) - r q) * hY
    rcases le_or_gt s (1 / 3) with hs' | hs'
    · have hB0 : B s = 0 := smoothTransition.zero_of_nonpos (by linarith)
      have hC0 : C s = 0 := smoothTransition.zero_of_nonpos (by linarith)
      have := hT t p q hne (by simpa [X, hB0] using hX)
      rw [hC0] at hY'
      rcases (hA s).2.eq_or_lt with e | e
      · rw [e] at hY'; nlinarith
      · nlinarith [mul_pos (sub_pos.2 e) this, mul_nonneg (hA s).1 hd.le]
    rcases le_or_gt (2 / 3) s with hs'' | hs''
    · have hB1 : B s = 1 := smoothTransition.one_of_one_le (by linarith)
      have hA1 : A s = 1 := smoothTransition.one_of_one_le (by linarith)
      have := hU t p q hne (by simpa [X, hB1] using hX)
      rw [hA1] at hY'
      rcases (hC s).1.eq_or_lt with e | e
      · rw [← e] at hY'; nlinarith
      · nlinarith [mul_pos e this, mul_nonneg (sub_nonneg.2 (hC s).2) hd.le]
    · have hC0 : C s = 0 := smoothTransition.zero_of_nonpos (by linarith)
      have hA1 : A s = 1 := smoothTransition.one_of_one_le (by linarith)
      rw [hA1, hC0] at hY'
      linarith
  all_goals
    norm_num [X, Y, A, B, C, smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le]

/-- The middle one of three tracks in a row may be exchanged for one with the same permutation
and the same order in depth. -/
theorem isIsotopic_close_of_isDepthOrdered (T S : Track n) {U U' : Track n} {r : Fin n → ℤ}
    {a E M : ℝ} (hr : Injective r) (hU : U.IsDepthOrdered r) (hU' : U'.IsDepthOrdered r)
    (hperm : U'.perm = U.perm) (hTa : T.len ≤ a) (hE : 0 < E) (hUE : U.len ≤ E)
    (hUE' : U'.len ≤ E) (hM : a + E + S.len ≤ M) (hM₀ : 0 < M) :
    (((T.appendAt U a hTa).appendAt S (a + E) (add_le_add le_rfl hUE)).close M hM
        hM₀).toLink.IsIsotopic
      (((T.appendAt U' a hTa).appendAt S (a + E) (add_le_add le_rfl hUE')).close M hM
        hM₀).toLink := by
  obtain ⟨H, hH, hb, ha, hinj, h₀, h₁⟩ :=
    exists_family_of_isDepthOrdered hr hU hU' hperm hE hUE hUE'
  exact T.isIsotopic_close_replace S hTa hUE hUE' hM hM₀ hM hM₀ hperm H hH hb
    (fun u hu p t ht => ha u hu p t (le_of_eq_of_le (by ring) ht)) hinj h₀ h₁

end Canon.StrandSystem.Track
