/-
Heights for the layered arcs of a move of marked diagrams.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.LayeredMove
import Canon.Lemmas.Diagram.MarkedRealization.Core

/-!
# Heights for layered arcs

Two marked diagrams which differ on layered arcs in a disc
(`Diagram.MarkedDiagram.IsLayeredMove`) are lifted to the total space of an `I`-bundle by giving
the arcs heights in a fibre chart over the disc.  This file chooses the heights: on the arc `κ`
the height is an affine function of the parameter, the arcs lie in pairwise disjoint layers, the
arc with the smaller index above, and the height decreases along an arc exactly if the arc runs
downwards.  With these heights, at every vertex on the arcs of either diagram the determinant of
the marked directions, read in the base chart of the fibre chart, has the sign of the difference
of the heights of the two branches: the marks make the higher branch pass over.

## Main results

* `Diagram.MarkedDiagram.planeDet_mul_sub_pos_of_layered`: for one diagram, heights which
  respect the layering of the arcs have the sign property at every vertex on the arcs.
* `Diagram.MarkedDiagram.IsLayeredMove.exists_heights`: affine heights for the arcs of two
  diagrams which differ on layered arcs, in disjoint layers and with the sign property for both
  diagrams.
-/

open scoped Manifold ContDiff

open Set

namespace Diagram

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {D D' : MarkedDiagram J F n} {e e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {q : ℕ} {comp : Fin q → Fin n} {lo hi : Fin q → ℝ} {down : Fin q → Prop}

/-- **Heights which respect the layering.**  Let arcs `[lo κ, hi κ]` of the circles `comp κ` of
a marked diagram `X` be layered, read in a chart `e`: where two different arcs meet, the arc
with the smaller index passes over, and where the arc `κ` meets itself, the branch passed first
passes over exactly if `down κ` holds.  Let `e₁` be a smooth chart whose domain contains the
arcs and which reads the marks as `e` does, and let `A κ + B κ * u` be heights on the arcs such
that an arc lies above the arcs with a larger index, and such that the height decreases along
the arc `κ` if `down κ` holds and increases otherwise.  Then at every vertex on the arcs the
determinant of the marked directions, read in `e₁`, has the sign of the difference of the
heights of the two branches. -/
theorem planeDet_mul_sub_pos_of_layered {X : MarkedDiagram J F n}
    (he₁ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e₁ e₁.source)
    (he₁' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e₁.symm e₁.target)
    (hsrc : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), X (comp κ) u ∈ e₁.source)
    (hover : ∀ i s j t, X i s ∈ e₁.source → X i s = X j t →
      (X.OverIn e₁ i s j t ↔ X.OverIn e i s j t))
    (hcross : ∀ κ μ, κ < μ → ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
      X (comp κ) u = X (comp μ) v → X.OverIn e (comp κ) u (comp μ) v)
    (hself : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo κ) (hi κ), u < v →
      X (comp κ) u = X (comp κ) v → (X.OverIn e (comp κ) u (comp κ) v ↔ down κ))
    {A B : Fin q → ℝ}
    (hlt : ∀ κ μ, κ < μ → ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
      A μ + B μ * v < A κ + B κ * u)
    (hneg : ∀ κ, down κ → B κ < 0) (hpos : ∀ κ, ¬ down κ → 0 < B κ)
    {κ μ : Fin q} {u v : ℝ} (hu : u ∈ Icc (lo κ) (hi κ)) (hv : v ∈ Icc (lo μ) (hi μ))
    (huv : X (comp κ) u = X (comp μ) v) (hne : ¬ SameParam (comp κ) (comp μ) u v) :
    0 < planeDet (X.markedDir e₁ (comp κ) u) (X.markedDir e₁ (comp μ) v) *
      (A κ + B κ * u - (A μ + B μ * v)) := by
  -- the determinant is positive where the first branch passes over, negative where the second
  have hP : ∀ {κ μ : Fin q} {u v : ℝ}, u ∈ Icc (lo κ) (hi κ) → X (comp κ) u = X (comp μ) v →
      X.OverIn e (comp κ) u (comp μ) v →
      0 < planeDet (X.markedDir e₁ (comp κ) u) (X.markedDir e₁ (comp μ) v) :=
    fun {κ μ u v} hu huv ho => (hover _ _ _ _ (hsrc κ u hu) huv).2 ho
  have hN : ∀ {κ μ : Fin q} {u v : ℝ}, u ∈ Icc (lo κ) (hi κ) → X (comp κ) u = X (comp μ) v →
      ¬ SameParam (comp κ) (comp μ) u v → ¬ X.OverIn e (comp κ) u (comp μ) v →
      planeDet (X.markedDir e₁ (comp κ) u) (X.markedDir e₁ (comp μ) v) < 0 := by
    intro κ μ u v hu huv hne ho
    have h1 : ¬ 0 < planeDet (X.markedDir e₁ (comp κ) u) (X.markedDir e₁ (comp μ) v) :=
      fun h2 => ho ((hover _ _ _ _ (hsrc κ u hu) huv).1 h2)
    exact lt_of_le_of_ne (not_lt.1 h1)
      (X.planeDet_markedDir_ne_zero he₁ he₁' huv hne (hsrc κ u hu))
  have hne' : ¬ SameParam (comp μ) (comp κ) v u := fun h => hne ⟨h.1.symm, by
    obtain ⟨k, hk⟩ := h.2
    exact ⟨-k, by push_cast; linarith⟩⟩
  rcases lt_trichotomy κ μ with hκμ | hκμ | hκμ
  · exact mul_pos (hP hu huv (hcross κ μ hκμ u hu v hv huv))
      (sub_pos.2 (hlt κ μ hκμ u hu v hv))
  · subst hκμ
    have huv' : u ≠ v := fun h => hne ⟨rfl, 0, by simp [h]⟩
    have hdiff : A κ + B κ * u - (A κ + B κ * v) = B κ * (u - v) := by ring
    rw [hdiff]
    rcases lt_or_gt_of_ne huv' with hlt' | hlt'
    · by_cases hd : down κ
      · exact mul_pos (hP hu huv ((hself κ u hu v hv hlt' huv).2 hd))
          (mul_pos_of_neg_of_neg (hneg κ hd) (by linarith))
      · exact mul_pos_of_neg_of_neg
          (hN hu huv hne fun ho => hd ((hself κ u hu v hv hlt' huv).1 ho))
          (mul_neg_of_pos_of_neg (hpos κ hd) (by linarith))
    · rw [planeDet_swap]
      by_cases hd : down κ
      · exact mul_pos_of_neg_of_neg
          (neg_neg_of_pos (hP hv huv.symm ((hself κ v hv u hu hlt' huv.symm).2 hd)))
          (mul_neg_of_neg_of_pos (hneg κ hd) (by linarith))
      · exact mul_pos
          (neg_pos.2 (hN hv huv.symm hne' fun ho => hd ((hself κ v hv u hu hlt' huv.symm).1 ho)))
          (mul_pos (hpos κ hd) (by linarith))
  · rw [planeDet_swap]
    exact mul_pos_of_neg_of_neg
      (neg_neg_of_pos (hP hv huv.symm (hcross μ κ hκμ v hv u hu huv.symm)))
      (sub_neg.2 (hlt μ κ hκμ v hv u hu))

/-- **Heights for layered arcs.**  Let the marked diagrams `D` and `D'` differ on layered arcs
in the disc of the chart `e`, and let `e₁` be a smooth chart whose domain contains the disc and
which reads the marks as `e` does.  Then there are heights `A κ + B κ * u` on the arcs, with
`B κ ≠ 0`, which take different values on different arcs, even when the arcs are extended by
`1` at both ends, and such that at every vertex of `D` and at every vertex of `D'` on the arcs
the determinant of the marked directions, read in `e₁`, has the sign of the difference of the
heights of the two branches. -/
theorem IsLayeredMove.exists_heights (h : D.IsLayeredMove D' e comp lo hi down)
    {e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he₁ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e₁ e₁.source)
    (he₁' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e₁.symm e₁.target)
    (hsub : disc e ⊆ e₁.source)
    (hover : ∀ (X : MarkedDiagram J F n) (i : Fin n) (s : ℝ) (j : Fin n) (t : ℝ),
      X i s ∈ e₁.source → X i s = X j t → (X.OverIn e₁ i s j t ↔ X.OverIn e i s j t)) :
    ∃ A B : Fin q → ℝ, (∀ κ, B κ ≠ 0) ∧
      (∀ κ μ, κ ≠ μ → ∀ u ∈ Icc (lo κ - 1) (hi κ + 1), ∀ v ∈ Icc (lo μ - 1) (hi μ + 1),
        A κ + B κ * u ≠ A μ + B μ * v) ∧
      (∀ κ μ, ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
        D (comp κ) u = D (comp μ) v → ¬ SameParam (comp κ) (comp μ) u v →
        0 < planeDet (D.markedDir e₁ (comp κ) u) (D.markedDir e₁ (comp μ) v) *
          (A κ + B κ * u - (A μ + B μ * v))) ∧
      (∀ κ μ, ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
        D' (comp κ) u = D' (comp μ) v → ¬ SameParam (comp κ) (comp μ) u v →
        0 < planeDet (D'.markedDir e₁ (comp κ) u) (D'.markedDir e₁ (comp μ) v) *
          (A κ + B κ * u - (A μ + B μ * v))) := by
  classical
  -- the direction of the height along an arc, and the length of the extended arc
  set σ : Fin q → ℝ := fun κ => if down κ then -1 else 1 with hσ
  set W : Fin q → ℝ := fun κ => hi κ - lo κ + 2 with hW
  have hWpos : ∀ κ, 0 < W κ := fun κ => by
    have := h.lo_lt_hi κ
    simp only [hW]
    linarith
  have hσ1 : ∀ κ, down κ → σ κ = -1 := fun κ hd => if_pos hd
  have hσ2 : ∀ κ, ¬ down κ → σ κ = 1 := fun κ hd => if_neg hd
  have hσabs : ∀ κ, |σ κ| = 1 := fun κ => by
    by_cases hd : down κ
    · rw [hσ1 κ hd]
      norm_num
    · rw [hσ2 κ hd]
      norm_num
  -- the arc `κ`, extended by `1` at both ends, lies in the layer `[-3κ - 1, -3κ + 1]`
  set A : Fin q → ℝ := fun κ => -3 * ((κ : ℕ) : ℝ) + σ κ * (1 - lo κ) / W κ with hA
  set B : Fin q → ℝ := fun κ => σ κ / W κ with hB
  have hL : ∀ κ u, A κ + B κ * u = -3 * ((κ : ℕ) : ℝ) + σ κ * ((u - lo κ + 1) / W κ) := by
    intro κ u
    have h0 := (hWpos κ).ne'
    simp only [hA, hB]
    field_simp
    ring
  have hbound : ∀ κ, ∀ u ∈ Icc (lo κ - 1) (hi κ + 1),
      |A κ + B κ * u + 3 * ((κ : ℕ) : ℝ)| ≤ 1 := by
    intro κ u hu
    have h0 : 0 ≤ (u - lo κ + 1) / W κ := div_nonneg (by linarith [hu.1]) (hWpos κ).le
    have h1 : (u - lo κ + 1) / W κ ≤ 1 :=
      (div_le_one (hWpos κ)).2 (by simp only [hW]; linarith [hu.2])
    have h2 : A κ + B κ * u + 3 * ((κ : ℕ) : ℝ) = σ κ * ((u - lo κ + 1) / W κ) := by
      rw [hL]
      ring
    rw [h2, abs_mul, hσabs, one_mul, abs_of_nonneg h0]
    exact h1
  have hlt : ∀ κ μ, κ < μ → ∀ u ∈ Icc (lo κ - 1) (hi κ + 1), ∀ v ∈ Icc (lo μ - 1) (hi μ + 1),
      A μ + B μ * v < A κ + B κ * u := by
    intro κ μ hκμ u hu v hv
    have h1 := abs_le.1 (hbound κ u hu)
    have h2 := abs_le.1 (hbound μ v hv)
    have h3 : ((κ : ℕ) : ℝ) + 1 ≤ ((μ : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.1 hκμ)
    linarith [h1.1, h2.2]
  have hsubset : ∀ κ, Icc (lo κ) (hi κ) ⊆ Icc (lo κ - 1) (hi κ + 1) := fun κ =>
    Icc_subset_Icc (by linarith) (by linarith)
  have hlt' : ∀ κ μ, κ < μ → ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
      A μ + B μ * v < A κ + B κ * u := fun κ μ hκμ u hu v hv =>
    hlt κ μ hκμ u (hsubset κ hu) v (hsubset μ hv)
  have hneg : ∀ κ, down κ → B κ < 0 := fun κ hd =>
    div_neg_of_neg_of_pos (by rw [hσ1 κ hd]; norm_num) (hWpos κ)
  have hpos : ∀ κ, ¬ down κ → 0 < B κ := fun κ hd =>
    div_pos (by rw [hσ2 κ hd]; norm_num) (hWpos κ)
  refine ⟨A, B, fun κ => ?_, fun κ μ hκμ u hu v hv => ?_, fun κ μ u hu v hv huv hne => ?_,
    fun κ μ u hu v hv huv hne => ?_⟩
  · by_cases hd : down κ
    · exact (hneg κ hd).ne
    · exact (hpos κ hd).ne'
  · rcases lt_or_gt_of_ne hκμ with h1 | h1
    · exact (hlt κ μ h1 u hu v hv).ne'
    · exact (hlt μ κ h1 v hv u hu).ne
  · exact planeDet_mul_sub_pos_of_layered he₁ he₁'
      (fun κ u hu => hsub (h.apply_mem_disc κ hu)) (hover D) h.overIn h.overIn_iff hlt' hneg
      hpos hu hv huv hne
  · exact planeDet_mul_sub_pos_of_layered he₁ he₁'
      (fun κ u hu => hsub (h.apply_mem_disc' κ hu)) (hover D') h.overIn' h.overIn_iff' hlt' hneg
      hpos hu hv huv hne

end MarkedDiagram

end Diagram
