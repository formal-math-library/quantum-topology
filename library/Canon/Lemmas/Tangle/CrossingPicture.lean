import Canon.Lemmas.Tangle.CrossingMatch
import Canon.Lemmas.Tangle.IsElementary
import Canon.Lemmas.Tangle.MorseOneIsotopy
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# The tangles with the picture of a crossing

* `TangleB.existsUnique_freeEndIsotopic_crossing`: a tangle of two strands whose diagram has one
  double point and no horizontal tangent is isotopic to exactly one of the crossings.
-/

open Set Autonomous.WordCat

namespace TangleB

/-- An arc without horizontal tangents passes every height once. -/
theorem eq_of_arc_height_eq {a c : ℕ} {T : TangleB a c} (hz : ∀ j ∈ T.jets, j.2.2.2 ≠ 0) {i : Fin a}
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (T.arc i s).2.2 = (T.arc i t).2.2) : s = t := by
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this ht hs h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hd : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  obtain ⟨r, hr, h0⟩ := exists_deriv_eq_zero (f := fun r => (T.arc i r).2.2) hlt
    (fun r _ => (hd r).snd.snd.continuousAt.continuousWithinAt) h
  have h1 : HasDerivAt (fun r => (T.arc i r).2.2) (deriv (T.arc i) r).2.2 r :=
    (hd r).hasDerivAt.snd.snd
  exact hz _ (Or.inl ⟨i, r, ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩, rfl⟩) (h1.deriv.symm.trans h0)

/-- **The picture of a crossing.** A tangle of two strands whose diagram has one double point and no
horizontal tangent is isotopic, with free ends, to exactly one of the crossings. -/
theorem existsUnique_freeEndIsotopic_crossing {T : TangleB 2 0} (hT : T.HasGenericProjection)
    (hz : ∀ j ∈ T.jets, j.2.2.2 ≠ 0) {q : ℝ × ℝ} (hq : T.crossings = {q}) :
    ∃! k : Bool × Bool × Bool, T.FreeEndIsotopic (crossing k.1 k.2.1 k.2.2) := by
  suffices h : ∃ p s t, T.IsMorseWord [⟨[], .box (p, s, t), []⟩] by
    obtain ⟨p, s, t, h⟩ := h
    have h1 := freeEndIsotopic_of_isMorseWord_of_length_le_one le_rfl h (isMorseWord_crossing p s t)
      fun h => absurd h (List.cons_ne_nil _ _)
    refine ⟨(p, !s, !t), h1, fun k hk => ?_⟩
    obtain ⟨h2, h3, h4⟩ := crossing_eq_of_freeEndIsotopic (hk.symm.trans h1)
    exact Prod.ext h2 (Prod.ext h3 h4)
  have hc : ∀ x ∈ T.carrier, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, T.arc i t = x := fun x hx => by
    simpa [carrier] using hx
  have hj : ∀ j ∈ T.jets, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, j = (T.arc i t, deriv (T.arc i) t) :=
    fun j hj => hj.resolve_right fun ⟨k, _⟩ => k.elim0
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ T.carrier := fun i t ht =>
    Or.inl (mem_iUnion_of_mem i (mem_image_of_mem _ ht))
  -- the two branches at the double point
  obtain ⟨_, hx, _, hy, hne, h1, h2⟩ : q ∈ T.crossings := hq ▸ rfl
  obtain ⟨i, u, hu, rfl⟩ := hc _ hx
  obtain ⟨i', u', hu', rfl⟩ := hc _ hy
  have hh : (T.arc i u).2.2 = (T.arc i' u').2.2 := (Prod.ext_iff.1 (h1.trans h2.symm)).2
  have hi : i ≠ i' := by
    rintro rfl
    exact hne (congrArg _ (eq_of_arc_height_eq hz hu hu' hh))
  have hbox := T.arc_mem_openBox i u (T.mem_Ioo_of_proj_arc_mem_crossings hu (by rw [h1, hq]; rfl))
  let J : Fin 2 → ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun i t => (T.arc i t, deriv (T.arc i) t)
  have hJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, J i t ∈ T.jets := fun i t ht => Or.inl ⟨i, t, ht, rfl⟩
  obtain ⟨g, hg⟩ := T.exists_isNode_of_double (hJ i u hu) (hJ i' u' hu') hne (h1.trans h2.symm)
    (hz _ (hJ i u hu)) (hz _ (hJ i' u' hu'))
    (hT.2.1 _ (hJ i u hu) _ (hJ i' u' hu') hne (h1.trans h2.symm)) fun k hk hkq => by
      obtain ⟨l, t, ht, rfl⟩ := hj k hk
      rcases hT.2.2 _ (hmem l t ht) _ (hmem i u hu) _ (hmem i' u' hu') hkq (h1.trans h2.symm) with
        h | h | h
      exacts [Or.inl h, absurd h hne, Or.inr h]
  obtain ⟨p, s, t, rfl⟩ : ∃ p s t, g = .box (p, s, t) := by
    cases g with
    | box g => exact ⟨g.1, g.2.1, g.2.2, rfl⟩
    | cup s | cap s =>
      obtain ⟨κ | κ, t, ht, -, h0, -⟩ := hg
      exacts [absurd h0 (hz _ (Or.inl ⟨κ, t, ht, rfl⟩)), κ.elim0]
  refine ⟨p, s, t, T.isMorseWord_singleton ⟨hbox.1, hbox.2.1⟩ hbox.2.2.2.2 hg (fun k hk hkz => ?_)
    fun k hk hkz => ⟨hz k hk, fun k' hk' he => ?_⟩⟩
  · obtain ⟨l, r, hr, rfl⟩ := hj k hk
    obtain rfl | rfl : l = i ∨ l = i' := by omega
    · rw [eq_of_arc_height_eq hz hr hu hkz]
    · rw [eq_of_arc_height_eq hz hr hu' (hkz.trans hh)]
      exact (Prod.ext_iff.1 (h1.trans h2.symm)).1.symm
  · by_contra hkk
    have h3 : proj k.1 ∈ T.crossings := by
      obtain ⟨l, r, hr, rfl⟩ := hj k hk
      obtain ⟨l', r', hr', rfl⟩ := hj k' hk'
      exact ⟨_, hmem l' r' hr', _, hmem l r hr, hkk, he, rfl⟩
    rw [hq, mem_singleton_iff, ← h1] at h3
    exact hkz (Prod.ext_iff.1 h3).2

end TangleB
