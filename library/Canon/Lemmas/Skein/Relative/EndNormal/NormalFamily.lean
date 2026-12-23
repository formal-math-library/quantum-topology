/-
Every parametrised relative framed link is joined by a family to one which is collared at a
given end.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Surgery

/-!
# The family which makes an end a collar

Let the rectangle `j` of a parametrised relative framed link start, read from its end `e`, on
the framed point `ξ i`, and let a collar of the piece `[c, 1]` of this framed point be given.
Then the link is joined, by a family of relative framed links with the same closed bands and
the same end lines of all rectangles, to one whose rectangle `j` is the collar near the end `e`,
over a smaller piece `[c₁, 1]` (`Skein.IsRelLinkParam.exists_isRelFamily_isCollarEnd`).  This
is the surgery `Skein.IsRelLinkParam.exists_endSurgery` applied to the link itself.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Every parametrised link is joined to a collared one.**  Let `(b, a)` parametrise a
relative framed link whose rectangle `j`, read from its end `e`, starts on the framed point
`ξ i`, and let `G` be a collar of the piece `[c, 1]` of `ξ i`, read in the chart at `x₀`.  For
`c < c₁` there is a family of relative framed links with the closed bands `b`, which begins
with the rectangles `a`, keeps the two end lines of every rectangle at all times of `[0, 1]`,
and ends with rectangles of which the one of index `j` is the collar, over `[c₁, 1]`, to some
positive depth from its end `e`. -/
theorem IsRelLinkParam.exists_isRelFamily_isCollarEnd (hξ : IsFramedPoints I univ ξ)
    {i : Fin k} {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c 1 G)
    (hcc : c < c₁) (hp : IsRelLinkParam I univ ξ b a) {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) :
    ∃ (ε : ℝ) (a' : ℝ → Fin m → ℝ × ℝ → W), 0 < ε ∧ IsRelFamily I univ ξ (fun _ => b) a' ∧
      (∀ j', ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 0 j' q = a j' q) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ j', ∀ t ∈ Icc (-1 : ℝ) 1,
        a' u j' (0, t) = a j' (0, t) ∧ a' u j' (1, t) = a j' (1, t)) ∧
      IsCollarEnd (collarMap I x₀ G) c₁ 1 ε (a' 1 j) e := by
  classical
  obtain ⟨η, ε, -, hη, hε, Z, Y, -, -, hsurg⟩ := hp.exists_endSurgery hξ hG (Or.inl hcc) hje
    isOpen_univ (fun t _ => mem_univ (ξ i t)) (η₁ := 1 / 2) (by norm_num)
  obtain ⟨R, hfam, hR0, hRfar, hRend, -, hcol, -⟩ :=
    hsurg hp (fun q _ => rfl) inter_subset_left
  have hη1 : η < 1 := hη.trans (by norm_num)
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨ε, fun v => Function.update a j (R v), hε, hfam, fun j' q hq => ?_,
    fun u hu j' t ht => ?_, hcol.2⟩
  · beta_reduce
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self]
      exact hR0 q hq
    · rw [Function.update_of_ne hj]
  · beta_reduce
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self]
      cases e
      · have h1 := hRend u hu (-t) (hneg t ht)
        rw [← hje (-t) (hneg t ht), endGerm_false, endGerm_false, neg_neg] at h1
        have h2 := hRfar u (1, -t) hη1
        rw [endGerm_false, endGerm_false, neg_neg] at h2
        exact ⟨h1, h2⟩
      · have h1 := hRend u hu t ht
        rw [← hje t ht, endGerm_true, endGerm_true, sub_zero] at h1
        have h2 := hRfar u (1, t) hη1
        rw [endGerm_true, endGerm_true, sub_self] at h2
        exact ⟨h2, h1⟩
    · rw [Function.update_of_ne hj]
      exact ⟨rfl, rfl⟩

end Skein
