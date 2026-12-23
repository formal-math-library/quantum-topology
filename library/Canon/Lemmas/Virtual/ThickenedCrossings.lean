/-
Crossings of the projection of a link in a thickened manifold `S × [0, 1]`.
-/
import Canon.Knot.Basic
import Canon.Lemmas.GaussDiagram.Crossings
import Canon.Lemmas.Manifold.CurveCrossings
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Crossings of the projection of a link in `S × [0, 1]`  For a parametrized link `L` in a product `S × unitInterval` it studies
the projection to `S`: the shadow curves `t ↦ (L i t).1` and the heights `t ↦ (L i t).2`.

* `Virtual.sameParam_of_shadow_eq_of_height_eq`: two parameter points with the same shadow and the
  same height are the same point of the circles, and conversely
  (`Virtual.link_eq_of_sameParam`).
* `Virtual.finite_crossingParams_of_link`: if the shadow curves are immersed and distinct points
  of the link over one point of `S` have transversal shadows, the shadow has finitely many
  crossing parameters.
* `Virtual.finite_crossings_of_link` and the three lemmas after it: the crossings, each given by
  the parameter point of its upper branch and that of its lower branch, are finitely many, and in
  the absence of triple points no parameter point lies on two crossings.
* `Virtual.exists_gaussDiagram_of_link`: a link with regular projection has a Gauss diagram, for
  any rule `pos` that gives the crossings their signs.
-/

open Set Function
open scoped Manifold ContDiff

namespace Virtual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The shadow of each component of a link in `S × [0, 1]` is a smooth curve in `S`. -/
theorem contMDiff_shadow (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (L i t).1 :=
  (L.contMDiff i).fst

/-- The shadow of each component of a link in `S × [0, 1]` has period `2π`. -/
theorem periodic_shadow (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n) (i : Fin n) :
    Periodic (fun t => (L i t).1) (2 * Real.pi) := fun t =>
  congrArg Prod.fst (L.periodic i t)

/-- The same point of the circles has the same image: if `s - t` is a multiple of `2π` then
`L i s = L i t`. -/
theorem link_eq_of_sameParam (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n) {i j : Fin n}
    {s t : ℝ} (h : i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) : L i s = L j t := by
  obtain ⟨rfl, k, hk⟩ := h
  have h1 : s = t + k * (2 * Real.pi) := by linarith
  rw [h1]
  exact (L.periodic i).int_mul k t

/-- Two parameter points of a link in `S × [0, 1]` with the same shadow and the same height are
the same point of the circles. -/
theorem sameParam_of_shadow_eq_of_height_eq (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    {i j : Fin n} {s t : ℝ} (h₁ : (L i s).1 = (L j t).1)
    (h₂ : ((L i s).2 : ℝ) = ((L j t).2 : ℝ)) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  L.injective (Prod.ext h₁ (Subtype.ext h₂))

/-- A link in `S × [0, 1]` whose shadow curves are immersed, and such that two points of the link
at different heights over the same point of `S` have linearly independent shadow tangent vectors,
has finitely many crossing parameters: the parameter points `(i, s)`, `0 ≤ s < 2π`, over whose
shadow lies a second point of the link at another height, form a finite set. -/
theorem finite_crossingParams_of_link [T2Space S]
    (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (fun t => (L i t).1) t ≠ 0)
    (htrans : ∀ i j s t, (L i s).1 = (L j t).1 → ((L i s).2 : ℝ) ≠ ((L j t).2 : ℝ) →
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun t => (L i t).1) s (1 : ℝ) : E),
        (mfderiv 𝓘(ℝ, ℝ) I (fun t => (L j t).1) t (1 : ℝ) : E)]) :
    {x : Fin n × ℝ | x.2 ∈ Ico 0 (2 * Real.pi) ∧
      ∃ j t, (L x.1 x.2).1 = (L j t).1 ∧ ((L x.1 x.2).2 : ℝ) ≠ ((L j t).2 : ℝ)}.Finite := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine (Manifold.finite_crossingParams (I := I) Real.two_pi_pos hn (fun i t => (L i t).1)
    (contMDiff_shadow L) (periodic_shadow L) himm ?_).subset ?_
  · intro i j s t hst hns
    refine htrans i j s t hst fun hh => hns ?_
    exact sameParam_of_shadow_eq_of_height_eq L hst hh
  · rintro ⟨i, s⟩ ⟨hs, j, t, hst, hne⟩
    refine ⟨hs, j, t, hst, fun hsame => hne ?_⟩
    exact congrArg (fun p : S × unitInterval => (p.2 : ℝ)) (link_eq_of_sameParam L hsame)

/-- The crossings of the shadow of a link as in `finite_crossingParams_of_link`, each recorded by
the parameter point `(i, s)` of its upper branch and the parameter point `(j, t)` of its lower
branch, both parameters in `[0, 2π)`, form a finite set. -/
theorem finite_crossings_of_link [T2Space S]
    (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (fun t => (L i t).1) t ≠ 0)
    (htrans : ∀ i j s t, (L i s).1 = (L j t).1 → ((L i s).2 : ℝ) ≠ ((L j t).2 : ℝ) →
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun t => (L i t).1) s (1 : ℝ) : E),
        (mfderiv 𝓘(ℝ, ℝ) I (fun t => (L j t).1) t (1 : ℝ) : E)]) :
    {c : (Fin n × ℝ) × (Fin n × ℝ) | c.1.2 ∈ Ico 0 (2 * Real.pi) ∧
      c.2.2 ∈ Ico 0 (2 * Real.pi) ∧ (L c.1.1 c.1.2).1 = (L c.2.1 c.2.2).1 ∧
        ((L c.2.1 c.2.2).2 : ℝ) < ((L c.1.1 c.1.2).2 : ℝ)}.Finite := by
  have hX := finite_crossingParams_of_link L himm htrans
  refine (hX.prod hX).subset ?_
  rintro ⟨⟨i, s⟩, ⟨j, t⟩⟩ ⟨hs, ht, hst, hlt⟩
  exact ⟨⟨hs, j, t, hst, ne_of_gt hlt⟩, ⟨ht, i, s, hst.symm, ne_of_lt hlt⟩⟩

/-- Without triple points, the upper branch of a crossing determines its lower branch: if the
points `(j, t)` and `(j', t')` of the link both lie under the point `(i, s)`, with `t`, `t'` in
`[0, 2π)`, they are the same parameter point. -/
theorem lower_unique_of_link (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    (hnt : ∀ i j k s t u, (L i s).1 = (L j t).1 → (L j t).1 = (L k u).1 →
      ((L i s).2 : ℝ) = ((L j t).2 : ℝ) ∨ ((L j t).2 : ℝ) = ((L k u).2 : ℝ) ∨
        ((L i s).2 : ℝ) = ((L k u).2 : ℝ))
    {i j j' : Fin n} {s t t' : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) (ht' : t' ∈ Ico 0 (2 * Real.pi))
    (h : (L i s).1 = (L j t).1 ∧ ((L j t).2 : ℝ) < ((L i s).2 : ℝ))
    (h' : (L i s).1 = (L j' t').1 ∧ ((L j' t').2 : ℝ) < ((L i s).2 : ℝ)) : j = j' ∧ t = t' := by
  have h1 : ((L j t).2 : ℝ) = ((L j' t').2 : ℝ) := by
    rcases hnt j i j' t s t' h.1.symm h'.1 with h2 | h2 | h2
    · exact absurd h2 (ne_of_lt h.2)
    · exact absurd h2 (ne_of_gt h'.2)
    · exact h2
  obtain ⟨rfl, k, hk⟩ := sameParam_of_shadow_eq_of_height_eq L (h.1.symm.trans h'.1) h1
  refine ⟨rfl, ?_⟩
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [ht.1, ht.2, ht'.1, ht'.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  rw [hk0] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- Without triple points, the lower branch of a crossing determines its upper branch: if the
points `(i, s)` and `(i', s')` of the link both lie over the point `(j, t)`, with `s`, `s'` in
`[0, 2π)`, they are the same parameter point. -/
theorem upper_unique_of_link (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    (hnt : ∀ i j k s t u, (L i s).1 = (L j t).1 → (L j t).1 = (L k u).1 →
      ((L i s).2 : ℝ) = ((L j t).2 : ℝ) ∨ ((L j t).2 : ℝ) = ((L k u).2 : ℝ) ∨
        ((L i s).2 : ℝ) = ((L k u).2 : ℝ))
    {i i' j : Fin n} {s s' t : ℝ} (hs : s ∈ Ico 0 (2 * Real.pi)) (hs' : s' ∈ Ico 0 (2 * Real.pi))
    (h : (L i s).1 = (L j t).1 ∧ ((L j t).2 : ℝ) < ((L i s).2 : ℝ))
    (h' : (L i' s').1 = (L j t).1 ∧ ((L j t).2 : ℝ) < ((L i' s').2 : ℝ)) : i = i' ∧ s = s' := by
  have h1 : ((L i s).2 : ℝ) = ((L i' s').2 : ℝ) := by
    rcases hnt i j i' s t s' h.1 h'.1.symm with h2 | h2 | h2
    · exact absurd h2 (ne_of_gt h.2)
    · exact absurd h2 (ne_of_lt h'.2)
    · exact h2
  obtain ⟨rfl, k, hk⟩ := sameParam_of_shadow_eq_of_height_eq L (h.1.trans h'.1.symm) h1
  refine ⟨rfl, ?_⟩
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hs.1, hs.2, hs'.1, hs'.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hs.1, hs.2, hs'.1, hs'.2]
  rw [hk0] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- Without triple points, no point of the link is the upper branch of one crossing and the lower
branch of another: if `(j, t)` lies under `(i, s)`, then `(i, s)` lies under no point `(k, u)`. -/
theorem not_lower_of_upper_of_link (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    (hnt : ∀ i j k s t u, (L i s).1 = (L j t).1 → (L j t).1 = (L k u).1 →
      ((L i s).2 : ℝ) = ((L j t).2 : ℝ) ∨ ((L j t).2 : ℝ) = ((L k u).2 : ℝ) ∨
        ((L i s).2 : ℝ) = ((L k u).2 : ℝ))
    {i j k : Fin n} {s t u : ℝ}
    (h : (L i s).1 = (L j t).1 ∧ ((L j t).2 : ℝ) < ((L i s).2 : ℝ)) :
    ¬ ((L k u).1 = (L i s).1 ∧ ((L i s).2 : ℝ) < ((L k u).2 : ℝ)) := by
  rintro ⟨h1, h2⟩
  rcases hnt k i j u s t h1 h.1 with h3 | h3 | h3
  · exact absurd h3 (ne_of_gt h2)
  · exact absurd h3 (ne_of_gt h.2)
  · exact absurd h3 (ne_of_gt (h.2.trans h2))

/-- A link in `S × [0, 1]` with regular projection has a Gauss diagram.  Regular means: the shadow
curves are immersed; of three points of the link over one point of `S` two have the same height;
and two points of the link at different heights over one point of `S` have linearly independent
shadow tangent vectors.  A crossing is a pair of points of the link over one point of `S`, the
upper one first; `pos` is any rule that says which crossings are positive.  The conclusion gives a
Gauss diagram `G` with lists `ends i` of arrow ends and parameters `θ e` in `[0, 2π)`: `G.circle i`
is the cyclic word of `ends i`, along which the parameters increase strictly; every arrow joins
the two points of a crossing, from the upper to the lower point, with sign `1` exactly when the
crossing is positive; and every crossing with parameters in `[0, 2π)` is the crossing of an
arrow. -/
theorem exists_gaussDiagram_of_link [T2Space S]
    (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (fun t => (L i t).1) t ≠ 0)
    (hnt : ∀ i j k s t u, (L i s).1 = (L j t).1 → (L j t).1 = (L k u).1 →
      ((L i s).2 : ℝ) = ((L j t).2 : ℝ) ∨ ((L j t).2 : ℝ) = ((L k u).2 : ℝ) ∨
        ((L i s).2 : ℝ) = ((L k u).2 : ℝ))
    (htrans : ∀ i j s t, (L i s).1 = (L j t).1 → ((L i s).2 : ℝ) ≠ ((L j t).2 : ℝ) →
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun t => (L i t).1) s (1 : ℝ) : E),
        (mfderiv 𝓘(ℝ, ℝ) I (fun t => (L j t).1) t (1 : ℝ) : E)])
    (pos : Fin n → ℝ → Fin n → ℝ → Prop) :
    ∃ (G : GaussDiagramB n) (ends : Fin n → List (Fin G.arrows × Bool))
      (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          ((L i (θ (a, false))).1 = (L j (θ (a, true))).1 ∧
              ((L j (θ (a, true))).2 : ℝ) < ((L i (θ (a, false))).2 : ℝ)) ∧
            (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          ((L i s).1 = (L j t).1 ∧ ((L j t).2 : ℝ) < ((L i s).2 : ℝ)) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t :=
  GaussDiagramB.exists_of_crossings
    (fun i s j t => (L i s).1 = (L j t).1 ∧ ((L j t).2 : ℝ) < ((L i s).2 : ℝ)) pos
    (finite_crossings_of_link L himm htrans)
    (fun _ _ _ _ _ _ _ ht ht' h h' => lower_unique_of_link L hnt ht ht' h h')
    (fun _ _ _ _ _ _ hs hs' _ h h' => upper_unique_of_link L hnt hs hs' h h')
    (fun _ _ _ _ _ _ _ _ _ h => not_lower_of_upper_of_link L hnt h)

end Virtual
