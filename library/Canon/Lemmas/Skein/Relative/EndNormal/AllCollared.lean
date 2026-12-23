/-
Every parametrised relative framed link is joined to one all of whose ends are collared.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Collared

/-!
# Collaring all the ends of a relative framed link

Let a collar `G i` of the whole framed point `ξ i` be given, in a chart of `W`, for every `i`.
A parametrised relative framed link is joined, by a family of relative framed links with the
same closed bands, to a link all of whose rectangles are these collars near their two ends.

The ends are collared one framed point after the other
(`Skein.IsRelLinkParam.exists_family_isCollaredAt`); while the end on `ξ i` is moved, the ends on
the framed points before it stay collared, because this is a background
(`Skein.IsEndBackground`) for `ξ i`.

## Main definitions

* `Skein.IsCollaredBelow ξ κ r ε m a`: the ends of the rectangles `a` on the framed points
  `ξ i`, `i < r`, are the collars `κ i` to the depth `ε`.

## Main results

* `Skein.isEndBackground_isCollaredBelow`: this condition is a background for `ξ i` when
  `r = i`.
* `Skein.IsRelLinkParam.exists_family_isCollarEnd`: a parametrised link is joined to one all
  of whose ends are collared.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- The rectangles `a` are **collared below `r`** to the depth `ε`: every end of a rectangle
which is a framed point `ξ i` with `i < r` is the collar `κ i` of the whole framed point to the
depth `ε`. -/
def IsCollaredBelow (ξ : Fin k → ℝ → W) (κ : Fin k → ℝ × ℝ → W) (r : ℕ) (ε : ℝ) (m : ℕ)
    (a : Fin m → ℝ × ℝ → W) : Prop :=
  ∀ i : Fin k, (i : ℕ) < r → ∀ (j : Fin m) (e : Bool),
    (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) → IsCollarEnd (κ i) (-1) 1 ε (a j) e

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- A rectangle read from one end is the rectangle read from the other end, with the depth
and the parameter reflected. -/
theorem endGerm_not (X : ℝ × ℝ → W) (e : Bool) (σ t : ℝ) :
    endGerm X (!e) (σ, t) = endGerm X e (1 - σ, -t) := by
  cases e
  · simp [endGerm]
  · simp [endGerm]

variable [T2Space W] [IsManifold I ∞ W]

/-- **Collared ends on the earlier framed points are a background.**  While a rectangle which
ends on the framed point `ξ i` is replaced by another one with the same half away from this
end, the ends on the framed points before `ξ i` stay collared. -/
theorem isEndBackground_isCollaredBelow (hξ : IsFramedPoints I univ ξ)
    (κ : Fin k → ℝ × ℝ → W) (i : Fin k) : IsEndBackground ξ i (IsCollaredBelow ξ κ i) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun hε hQ i' hi' j e hje => (hQ i' hi' j e hje).mono le_rfl le_rfl hε, ?_⟩
  intro ε m a j e A hε hQ hje hA hfar i' hi' j' e' hje'
  by_cases hj : j' = j
  · subst hj
    rw [Function.update_self] at hje' ⊢
    by_cases he : e' = e
    · -- the end on `ξ i` is not an end on an earlier framed point
      subst he
      have h1 := (hje' 0 h0).symm.trans (hA 0 h0)
      exact absurd (congrArg Fin.val (hξ.2.2.1 i' i 0 h0 0 h0 h1).1) hi'.ne
    · -- the other end lies in the half which is kept
      obtain rfl : e' = !e := by cases e <;> cases e' <;> simp_all
      have hkeep : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm A (!e) (σ, t) = endGerm (a j') (!e) (σ, t) := fun σ hσ t ht => by
        rw [endGerm_not, endGerm_not]
        exact hfar _ ⟨⟨by linarith [hσ.2], by linarith [hσ.1]⟩, by linarith [ht.2],
          by linarith [ht.1]⟩
      have hend : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j') (!e) (0, t) = ξ i' t := fun t ht =>
        (hkeep 0 ⟨le_rfl, by norm_num⟩ t ht).symm.trans (hje' t ht)
      intro σ hσ t ht
      rw [hkeep σ ⟨hσ.1, hσ.2.trans hε⟩ t ht]
      exact hQ i' hi' j' (!e) hend σ hσ t ht
  · rw [Function.update_of_ne hj] at hje' ⊢
    exact hQ i' hi' j' e' hje'

omit [T2Space W] [IsManifold I ∞ W] [TopologicalSpace W] [ChartedSpace H W] in
/-- The concatenation of a constant family with itself is the constant family. -/
theorem KRel.timeConcat_const {α : Type*} (x : α) :
    KRel.timeConcat (fun _ : ℝ => x) (fun _ => x) = fun _ => x := by
  funext u
  by_cases hu : u ≤ 1 / 2
  · rw [KRel.timeConcat_of_le hu]
  · rw [KRel.timeConcat_of_not_le hu]

/-- A parametrised link is joined, by a family with the same closed bands, to one whose ends on
the first `r` framed points are collared. -/
theorem IsRelLinkParam.exists_family_isCollaredBelow (hξ : IsFramedPoints I univ ξ)
    {x₀ : Fin k → W} {G : Fin k → ℝ × ℝ → E} (hG : ∀ i, IsChartCollar I ξ i (x₀ i) (-1) 1 (G i))
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a)
    {r : ℕ} (hr : r ≤ k) :
    ∃ (ε : ℝ) (a' : ℝ → Fin m → ℝ × ℝ → W), 0 < ε ∧ IsRelFamily I univ ξ (fun _ => b) a' ∧
      (∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 0 j q = a j q) ∧
      IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m (a' 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  induction r with
  | zero =>
    exact ⟨1, fun _ => a, one_pos, hp.isRelFamily_const, fun _ _ _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨ε, a₁, hε, hfam, ha₁, hQ⟩ := ih (Nat.le_of_succ_le hr)
    set i : Fin k := ⟨r, hr⟩
    have hp₁ : IsRelLinkParam I univ ξ b (a₁ 1) := hfam.2.2 1 h1
    obtain ⟨j, e, hje⟩ := hp₁.exists_endGerm_eq hξ i
    obtain ⟨ε', a₂, hε', -, hfam', hQ', ha₂, -, hc, -⟩ :=
      hp₁.exists_family_isCollaredAt
        (isEndBackground_isCollaredBelow hξ (fun i => collarMap I (x₀ i) (G i)) i) hξ (hG i)
        (Or.inr ⟨rfl, rfl⟩) hje hε hQ
    have hcat := hfam.trans hfam' rfl fun j' q hq => (ha₂ j' q hq).symm
    rw [KRel.timeConcat_const] at hcat
    refine ⟨ε', KRel.timeConcat a₁ a₂, hε', hcat, fun j' q hq => ?_, ?_⟩
    · rw [KRel.timeConcat_zero]
      exact ha₁ j' q hq
    · rw [KRel.timeConcat_one]
      intro i' hi' j' e' hje'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | heq
      · exact hQ' 1 h1 i' hlt j' e' hje'
      · obtain rfl : i' = i := Fin.ext heq
        obtain ⟨rfl, rfl⟩ : j' = j ∧ e' = e :=
          (hfam'.2.2 1 h1).end_unique ((hje' 0 ht0).trans (hc.1 0 ht0).symm)
        exact hc.2

/-- **Every parametrised link is joined to one all of whose ends are collared.**  Let `G i` be
a collar of the whole framed point `ξ i`, for every `i`.  Then a parametrised relative framed
link `(b, a)` is the beginning of a family of relative framed links, with the closed bands `b`
throughout, which ends at rectangles every end of which, on the framed point `ξ i`, is the
collar of `G i` to a depth `ε`. -/
theorem IsRelLinkParam.exists_family_isCollarEnd (hξ : IsFramedPoints I univ ξ)
    {x₀ : Fin k → W} {G : Fin k → ℝ × ℝ → E} (hG : ∀ i, IsChartCollar I ξ i (x₀ i) (-1) 1 (G i))
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a) :
    ∃ (ε : ℝ) (a' : ℝ → Fin m → ℝ × ℝ → W), 0 < ε ∧ IsRelFamily I univ ξ (fun _ => b) a' ∧
      (∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 0 j q = a j q) ∧
      ∀ (i : Fin k) (j : Fin m) (e : Bool),
        (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' 1 j) e (0, t) = ξ i t) →
        IsCollarEnd (collarMap I (x₀ i) (G i)) (-1) 1 ε (a' 1 j) e := by
  obtain ⟨ε, a', hε, hfam, ha', hQ⟩ := hp.exists_family_isCollaredBelow hξ hG le_rfl
  exact ⟨ε, a', hε, hfam, ha', fun i j e hje => hQ i i.2 j e hje⟩

end Skein
