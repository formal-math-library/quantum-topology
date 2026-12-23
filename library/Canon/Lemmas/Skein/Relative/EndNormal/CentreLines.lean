/-
Collaring all the ends of a relative framed link without moving its centre lines.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.AllCollared

/-!
# Collaring the ends with fixed centre lines

Let a collar `G i` of the whole framed point `ξ i` be given for every `i`, and let `(b, a)`
parametrise a relative framed link whose rectangles, near their ends, have the centre lines of
the collars as their centre lines: the point of depth `σ` on the centre line of a rectangle,
read from its end on `ξ i`, is the point of depth `σ` on the centre line of the collar of
`ξ i`.  Then the link is joined to one all of whose ends are collared by a family of relative
framed links which does not move the centre lines of the rectangles
(`Skein.IsRelLinkParam.exists_family_isCollarEnd_of_centre`).

The ends are collared one framed point after the other, as in
`Skein.IsRelLinkParam.exists_family_isCollarEnd`; the blend of an end into its collar does not
move the points at which the rectangle is the collar already, and moves nothing beyond a small
depth (`Skein.IsRelLinkParam.exists_family_isCollaredAt`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {k n m : ℕ} {ξ : Fin k → ℝ → W}

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Two rectangles have the same centre line exactly when they have the same centre line read
from an end. -/
theorem forall_endGerm_centre_eq_iff {X Y : ℝ × ℝ → W} (e : Bool) :
    (∀ σ ∈ Icc (0 : ℝ) 1, endGerm X e (σ, 0) = endGerm Y e (σ, 0)) ↔
      ∀ σ ∈ Icc (0 : ℝ) 1, X (σ, 0) = Y (σ, 0) := by
  cases e
  · simp only [endGerm_false, neg_zero]
  · simp only [endGerm_true]
    constructor
    · intro h σ hσ
      have h1 := h (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
      rwa [sub_sub_cancel] at h1
    · exact fun h σ hσ => h (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩

variable [T2Space W] [IsManifold I ∞ W]

/-- A parametrised link whose rectangles have the centre lines of the collars near their ends
is joined, by a family with the same closed bands which does not move the centre lines of the
rectangles, to one whose ends on the first `r` framed points are collared. -/
theorem IsRelLinkParam.exists_family_isCollaredBelow_of_centre (hξ : IsFramedPoints I univ ξ)
    {x₀ : Fin k → W} {G : Fin k → ℝ × ℝ → E} (hG : ∀ i, IsChartCollar I ξ i (x₀ i) (-1) 1 (G i))
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcentre : ∀ (i : Fin k) (j : Fin m) (e : Bool),
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) → ∀ σ ∈ Icc (0 : ℝ) ε₀,
      endGerm (a j) e (σ, 0) = collarMap I (x₀ i) (G i) (σ, 0))
    {r : ℕ} (hr : r ≤ k) :
    ∃ (ε : ℝ) (a' : ℝ → Fin m → ℝ × ℝ → W), 0 < ε ∧ IsRelFamily I univ ξ (fun _ => b) a' ∧
      (∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 0 j q = a j q) ∧
      IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m (a' 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a' u j (σ, 0) = a j (σ, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  induction r with
  | zero =>
    exact ⟨1, fun _ => a, one_pos, hp.isRelFamily_const, fun _ _ _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨ε, a₁, hε, hfam, ha₁, hQ, hcen⟩ := ih (Nat.le_of_succ_le hr)
    set i : Fin k := ⟨r, hr⟩
    have hp₁ : IsRelLinkParam I univ ξ b (a₁ 1) := hfam.2.2 1 h1
    obtain ⟨j, e, hje⟩ := hp₁.exists_endGerm_eq hξ i
    -- the end `(j, e)` of the link at the beginning lies on `ξ i` as well
    have hje0 : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t := fun t ht => by
      rw [endGerm_apply, ← ha₁ j _ (endFlip_mem ⟨h0, ht⟩)]
      exact (endGerm_apply (a₁ 0 j) e (0, t)).symm.trans
        (hfam.endGerm_zero_eq hξ h1 h0 hje t ht)
    -- near this end the centre line is still the centre line of the collar
    have hκ : ∀ σ ∈ Icc (0 : ℝ) (min (min ε ε₀) (1 / 2)),
        endGerm (a₁ 1 j) e (σ, 0) = collarMap I (x₀ i) (G i) (σ, 0) := fun σ hσ => by
      have hσ1 : σ ∈ Icc (0 : ℝ) 1 :=
        ⟨hσ.1, hσ.2.trans ((min_le_right _ _).trans (by norm_num))⟩
      rw [(forall_endGerm_centre_eq_iff e).2 (hcen 1 h1 j) σ hσ1]
      exact hcentre i j e hje0 σ ⟨hσ.1, hσ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    obtain ⟨ε', a₂, hε', -, hfam', hQ', ha₂, -, hc, hother, hfix, hdepth⟩ :=
      hp₁.exists_family_isCollaredAt
        (isEndBackground_isCollaredBelow hξ (fun i => collarMap I (x₀ i) (G i)) i) hξ (hG i)
        (Or.inr ⟨rfl, rfl⟩) hje (lt_min hε hε₀)
        (fun i' hi' j' e' hje' => (hQ i' hi' j' e' hje').mono le_rfl le_rfl (min_le_left _ _))
    -- the second family does not move the centre lines
    have hcen' : ∀ u, ∀ j', ∀ σ ∈ Icc (0 : ℝ) 1, a₂ u j' (σ, 0) = a₁ 1 j' (σ, 0) := by
      intro u j'
      by_cases hj : j' = j
      · subst hj
        refine (forall_endGerm_centre_eq_iff e).1 fun σ hσ => ?_
        rcases le_or_gt (min (min ε ε₀) (1 / 2)) σ with hle | hlt
        · exact hdepth u (σ, 0) hle
        · rw [hκ σ ⟨hσ.1, hlt.le⟩]
          exact hfix u (σ, 0) ⟨hσ, ht0⟩ (hκ σ ⟨hσ.1, hlt.le⟩)
      · intro σ _
        rw [hother u j' hj]
    have hcat := hfam.trans hfam' rfl fun j' q hq => (ha₂ j' q hq).symm
    rw [KRel.timeConcat_const] at hcat
    refine ⟨ε', KRel.timeConcat a₁ a₂, hε', hcat, fun j' q hq => ?_, ?_, fun u _ => ?_⟩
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
    · exact KRel.timeConcat_mem
        (P := fun a' : Fin m → ℝ × ℝ → W => ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a' j (σ, 0) = a j (σ, 0))
        hcen (fun u _ j' σ hσ => (hcen' u j' σ hσ).trans (hcen 1 h1 j' σ hσ)) u

/-- **Collaring all the ends with fixed centre lines.**  Let `G i` be a collar of the whole
framed point `ξ i`, for every `i`, and let `(b, a)` parametrise a relative framed link such
that, to a depth `ε₀`, the centre line of every rectangle read from an end on `ξ i` is the
centre line of the collar of `G i`.  Then `(b, a)` is the beginning of a family of relative
framed links, with the closed bands `b` throughout and with the same centre lines of the
rectangles at all times, which ends at rectangles every end of which, on the framed point
`ξ i`, is the collar of `G i` to a depth `ε`. -/
theorem IsRelLinkParam.exists_family_isCollarEnd_of_centre (hξ : IsFramedPoints I univ ξ)
    {x₀ : Fin k → W} {G : Fin k → ℝ × ℝ → E} (hG : ∀ i, IsChartCollar I ξ i (x₀ i) (-1) 1 (G i))
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcentre : ∀ (i : Fin k) (j : Fin m) (e : Bool),
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) → ∀ σ ∈ Icc (0 : ℝ) ε₀,
      endGerm (a j) e (σ, 0) = collarMap I (x₀ i) (G i) (σ, 0)) :
    ∃ (ε : ℝ) (a' : ℝ → Fin m → ℝ × ℝ → W), 0 < ε ∧ IsRelFamily I univ ξ (fun _ => b) a' ∧
      (∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 0 j q = a j q) ∧
      (∀ (i : Fin k) (j : Fin m) (e : Bool),
        (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' 1 j) e (0, t) = ξ i t) →
        IsCollarEnd (collarMap I (x₀ i) (G i)) (-1) 1 ε (a' 1 j) e) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a' u j (σ, 0) = a j (σ, 0) := by
  obtain ⟨ε, a', hε, hfam, ha', hQ, hcen⟩ :=
    hp.exists_family_isCollaredBelow_of_centre hξ hG hε₀ hcentre le_rfl
  exact ⟨ε, a', hε, hfam, ha', fun i j e hje => hQ i i.2 j e hje, hcen⟩

end Skein
