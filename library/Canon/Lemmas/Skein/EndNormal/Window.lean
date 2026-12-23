/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Near

/-!
# One end window of a boundary tangle moving in a smooth family

The engine for end windows (`Skein.KRel.IsTangleParam.exists_isotopicB_endWindows`) is applied
to one window.  The hypotheses on the other points of the tangle are replaced by one on the
moving part of the window: it stays in a box about the end in which the tangle has no other
point (`Skein.KRel.exists_pos_forall_eq_endWindow`).

## Main results

* `Skein.KRel.exists_contDiff_cutoff`: a smooth cut-off of the line, `1` up to `v / 2` and `0`
  from `v` on.
* `Skein.KRel.exists_isotopicB_endWindow`: one window moving in a smooth family of embedded
  ribbons.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- A smooth cut-off of the line with values in `[0, 1]`, equal to `1` up to `v / 2` and to `0`
from `v` on. -/
theorem exists_contDiff_cutoff {v : ℝ} (hv : 0 < v) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ τ, β τ ∈ Icc (0 : ℝ) 1) ∧ (∀ τ, τ ≤ v / 2 → β τ = 1) ∧
      ∀ τ, v ≤ τ → β τ = 0 := by
  refine ⟨fun τ => Real.smoothTransition (2 - 2 * τ / v),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    fun τ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun τ hτ => Real.smoothTransition.one_of_one_le ?_,
    fun τ hτ => Real.smoothTransition.zero_of_nonpos ?_⟩
  · have h : 2 * τ / v ≤ 1 := by
      rw [div_le_one hv]
      linarith
    linarith
  · have h : 2 ≤ 2 * τ / v := by
      rw [le_div_iff₀ hv]
      linarith
    linarith

/-- A smooth function whose derivative does not vanish on an interval is injective on it. -/
theorem injOn_Icc_of_deriv_ne_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (h : ∀ τ ∈ Icc a b, deriv g τ ≠ 0) : InjOn g (Icc a b) := by
  have key : ∀ τ ∈ Icc a b, ∀ τ' ∈ Icc a b, τ < τ' → g τ ≠ g τ' := by
    intro τ hτ τ' hτ' hlt he
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_zero hlt hg.continuous.continuousOn he
    exact h ξ ⟨hτ.1.trans hξ.1.le, hξ.2.le.trans hτ'.2⟩ hd
  intro τ hτ τ' hτ' he
  rcases lt_trichotomy τ τ' with hlt | heq | hgt
  · exact absurd he (key τ hτ τ' hτ' hlt)
  · exact heq
  · exact absurd he.symm (key τ' hτ' τ hτ hgt)

/-- A property which holds near `0` holds on an interval `[0, r]`, `r > 0`. -/
theorem exists_pos_forall_Icc_of_eventually {P : ℝ → Prop} (h : ∀ᶠ τ in 𝓝 (0 : ℝ), P τ) :
    ∃ r : ℝ, 0 < r ∧ ∀ τ ∈ Icc (0 : ℝ) r, P τ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, by positivity, fun τ hτ => hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
  linarith [hτ.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **One end window moving in a smooth family: an isotopy.**  The rectangle `j` of the
parametrisation `(c, a)` leaves its end `e` along the ribbon `(X 0, Y 0, Z 0)` of the chart
`ψ × f` as far as the distance `w`.  The ribbons `(X u, Y u, Z u)` depend smoothly on the time
`u`, agree with the ribbon of the time `0` from the distance `v` on, start on the boundary face
at a fixed height and leave it at once, are immersed, lie in the box of the chart and have
embedded plane curves; up to the distance `v` they stay in a box about the end in which every
point of the tangle is a point of the window (`hη`).  Then the stated tangles of `a` and of a
new parametrisation `a₁`, with any labelling of the ends, are isotopic; the window of `a₁` is
the ribbon of the time `1`, `a₁` is `a` off the moving part of the window, and what it changes lies
over the standard half-disc of the chart. -/
theorem exists_isotopicB_endWindow (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (hp : IsTangleParam I (I.boundary S) c a) {j : Fin m} {e : Bool} {w v η : ℝ}
    {X Y Z : ℝ → ℝ → ℝ} (hvw : 0 ≤ v ∧ v < w ∧ w < 1)
    (hη : ∀ x y z s : ℝ, |x| ≤ η → |y - Y 0 0| ≤ η → |z - Z 0 0| ≤ η → s ∈ Icc (-1 : ℝ) 1 →
      halfChart ψ f ((x, y), z + s / 4) ∈ bandSystemSet c a →
      ∃ τ ∈ Ico (0 : ℝ) w, ∃ s' ∈ Icc (-1 : ℝ) 1,
        halfChart ψ f ((x, y), z + s / 4) = a j (fromEnd e τ, s'))
    (hwin : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = halfChart ψ f (curveRibbon (X 0) (Y 0) (Z 0) (τ, s)))
    (hX : ContDiff ℝ ∞ fun q : ℝ × ℝ => X q.1 q.2)
    (hY : ContDiff ℝ ∞ fun q : ℝ × ℝ => Y q.1 q.2)
    (hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc v w,
      X u τ = X 0 τ ∧ Y u τ = Y 0 τ ∧ Z u τ = Z 0 τ)
    (hX0 : ∀ u ∈ Icc (0 : ℝ) 1, X u 0 = 0)
    (hXpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) w, 0 < X u τ)
    (hZ0 : ∀ u ∈ Icc (0 : ℝ) 1, Z u 0 = Z 0 0)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) w, deriv (X u) τ ≠ 0 ∨ deriv (Y u) τ ≠ 0)
    (hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
      curveRibbon (X u) (Y u) (Z u) (τ, s) ∈ halfBox)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) w, ∀ τ' ∈ Icc (0 : ℝ) w,
      X u τ = X u τ' → Y u τ = Y u τ' → τ = τ')
    (hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) v,
      |X u τ| ≤ η ∧ |Y u τ - Y 0 0| ≤ η ∧ |Z u τ - Z 0 0| ≤ η) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam I (I.boundary S) c a₁),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1, a₁ j (fromEnd e τ, s) =
        halfChart ψ f (curveRibbon (X 1) (Y 1) (Z 1) (τ, s))) ∧
      (∀ j' p, (j' = j → fromEnd e p.1 ∉ Icc (0 : ℝ) v) → a₁ j' p = a j' p) ∧
      ∀ j', ∀ p ∈ bandRect, a₁ j' p = a j' p ∨ (a₁ j' p).1 ∈ ψ '' standardHalfDisc := by
  obtain ⟨a₁, h₁, hiso, hwin₁, hoff⟩ := IsTangleParam.exists_isotopicB_endWindows hψ hf hp
    (ι := Unit) (j := fun _ => j) (e := fun _ => e) (w := fun _ => w) (v := fun _ => v)
    (X := fun _ => X) (Y := fun _ => Y) (Z := fun _ => Z)
    (fun k k' _ => Subsingleton.elim k k') (fun _ => hvw)
    (fun k k' hkk' => absurd (Subsingleton.elim k k') hkk') (fun _ => hwin) (fun _ => hX)
    (fun _ => hY) (fun _ => hZ) (fun _ => hfix) (fun _ => hX0) (fun _ => hXpos) (fun _ => hZ0)
    (fun _ => himm) (fun _ => hbox)
    (fun u hu k k' τ hτ τ' hτ' h1 h2 _ => ⟨Subsingleton.elim k k', hinj u hu τ hτ τ' hτ' h1 h2⟩)
    (fun u hu k τ hτ s hs hmem => by
      rcases le_total τ v with hτv | hτv
      · obtain ⟨h1, h2, h3⟩ := hnear u hu τ ⟨hτ.1, hτv⟩
        obtain ⟨τ', hτ', s', hs', he⟩ := hη (X u τ) (Y u τ) (Z u τ) s h1 h2 h3 hs hmem
        exact ⟨(), τ', s', ⟨hτ'.1, hτ'.2.le⟩, hs', he⟩
      · obtain ⟨h1, h2, h3⟩ := hfix u hu τ ⟨hτv, hτ.2⟩
        refine ⟨(), τ, s, hτ, hs, ?_⟩
        rw [hwin τ hτ s hs]
        simp only [curveRibbon, h1, h2, h3])
  have hoff' : ∀ j' p, (j' = j → fromEnd e p.1 ∉ Icc (0 : ℝ) v) → a₁ j' p = a j' p :=
    fun j' p h => hoff j' p fun _ hk => h hk.symm
  refine ⟨a₁, h₁, hiso, hwin₁ (), hoff', fun j' p hp => ?_⟩
  by_cases hmov : j' = j ∧ fromEnd e p.1 ∈ Icc (0 : ℝ) v
  · obtain ⟨rfl, hτ⟩ := hmov
    have hτw : fromEnd e p.1 ∈ Icc (0 : ℝ) w := ⟨hτ.1, hτ.2.trans hvw.2.1.le⟩
    have h1 := hwin₁ () _ hτw p.2 hp.2
    rw [fromEnd_fromEnd] at h1
    obtain ⟨-, b2, b3, -⟩ := hbox 1 ⟨zero_le_one, le_rfl⟩ _ hτw p.2 hp.2
    exact Or.inr ⟨_, halfPlanePt_mem_standardHalfDisc b2 b3, (congrArg Prod.fst h1).symm⟩
  · exact Or.inl (hoff' j' p fun hj hτ => hmov ⟨hj, hτ⟩)

end Skein.KRel
