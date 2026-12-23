/-
Event times of a generic one-parameter family of closed plane curves are isolated.
-/
import Canon.Lemmas.Reidemeister.Smooth.LocalCusp
import Canon.Lemmas.Reidemeister.Smooth.LocalTangency
import Canon.Lemmas.Reidemeister.Smooth.LocalTriple
import Canon.Lemmas.Reidemeister.GenericOpen
import Canon.Lemmas.Diagram.EventTime

/-!
# Event times are isolated

A jointly smooth one-parameter family `c u` of closed plane curves is in general position
(`Reidemeister.IsGeneric`) at most times `u`, and at an event time (`Diagram.IsEventTimeAt`) it has
one nondegenerate defect: a cusp, a tangency or a triple point.  This file shows that the family
is in general position at all times near an event time and different from it, and that a family
all of whose times in a compact interval are regular or event times has finitely many event times
there.

The proofs remove small open boxes round the points of the circles that take part in the event.
On the complement of a box the curves of the event time are in general position, hence so are the
curves of the nearby times, general position on closed sets of points of the circles being an open
condition (`Reidemeister.eventually_isGenericOn`).  Points of the circles inside the boxes are
controlled by the local form of the event (`Reidemeister.Smooth.exists_local_cusp`,
`Reidemeister.Smooth.exists_local_tangency`, `Reidemeister.Smooth.exists_local_triple`).

* At a triple point the three boxes are disjoint, and two points of the circles, or three points
  that do not occupy all three boxes, avoid one of the boxes; three points with the same image,
  one in each box, do not exist off the event time since the crossings of the three pairs of
  branches are different.
* At a tangency the velocity vanishes nowhere, so that having no triple points is an open
  condition (`Reidemeister.eventually_no_triple`); double points with one point in each of the two
  boxes are transversal off the event time.
* At a cusp the box is taken at two scales: a point of the circles with the image of a point of
  the small box lies in the big box (`Reidemeister.exists_pos_eventually_forall_box`), where the
  local form lists the double points.

## Main results

* `Diagram.IsCuspTime.eventually_isGeneric`, `Diagram.IsTangencyTime.eventually_isGeneric`,
  `Diagram.IsTripleTime.eventually_isGeneric`, `Diagram.IsEventTimeAt.eventually_isGeneric`:
  event times are isolated.
* `Diagram.finite_setOf_not_isGeneric`, `Diagram.exists_finite_event_times`: finitely many event
  times in a compact interval.
-/

open Set Function Filter Topology
open scoped ContDiff

namespace Reidemeister

variable {ι : Type*}

/-- Two different points of the circles are at a positive distance from each other. -/
theorem exists_farApart_of_not_sameParam {T : ℝ} (hT : 0 < T) {i j : ι} {s t : ℝ}
    (h : ¬ SameParam T i j s t) : ∃ r > 0, FarApart T r i j s t := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨k₀, hk₀⟩ := exists_int_sub_mem_Ico hT (s - t)
    have hv0 : s - t - k₀ * T ≠ 0 := fun h0 => h ⟨rfl, k₀, by linarith⟩
    have hvpos : 0 < s - t - k₀ * T := lt_of_le_of_ne hk₀.1 (Ne.symm hv0)
    refine ⟨min (s - t - k₀ * T) (T - (s - t - k₀ * T)), lt_min hvpos (by linarith [hk₀.2]),
      Or.inr fun k => ?_⟩
    rcases lt_trichotomy k k₀ with hlt | rfl | hgt
    · have h1 : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast Int.add_one_le_iff.2 hlt
      have h2 : s - t - k₀ * T + T ≤ s - t - k * T := by nlinarith
      exact (min_le_left _ _).trans ((by linarith : s - t - k₀ * T ≤ s - t - k * T).trans
        (le_abs_self _))
    · exact (min_le_left _ _).trans (le_abs_self _)
    · have h1 : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.2 hgt
      have h2 : T - (s - t - k₀ * T) ≤ -(s - t - k * T) := by nlinarith
      exact (min_le_right _ _).trans (h2.trans (neg_le_abs _))
  · exact ⟨1, one_pos, Or.inl hij⟩

/-- The points of the circles outside an open box round a point form a closed set. -/
theorem isClosed_setOf_not_box (T ρ : ℝ) (i : ι) (τ₀ : ℝ) (l : ι) :
    IsClosed {τ : ℝ | ¬ (l = i ∧ ∃ m : ℤ, |τ - τ₀ - m * T| < ρ)} := by
  have h : IsOpen {τ : ℝ | l = i ∧ ∃ m : ℤ, |τ - τ₀ - m * T| < ρ} := by
    by_cases hl : l = i
    · have e : {τ : ℝ | l = i ∧ ∃ m : ℤ, |τ - τ₀ - m * T| < ρ} =
          ⋃ m : ℤ, {τ : ℝ | |τ - τ₀ - m * T| < ρ} := by
        ext τ
        simp [hl]
      rw [e]
      exact isOpen_iUnion fun m => isOpen_lt (by fun_prop) continuous_const
    · have e : {τ : ℝ | l = i ∧ ∃ m : ℤ, |τ - τ₀ - m * T| < ρ} = ∅ := by
        ext τ
        simp [hl]
      rw [e]
      exact isOpen_empty
  exact h.isClosed_compl

/-- The set of points of the circles outside an open box round a point is invariant under the
translations by multiples of the period. -/
theorem not_box_sub_int_mul {T ρ : ℝ} {i : ι} {τ₀ : ℝ} {l : ι} {τ : ℝ} (m : ℤ)
    (h : ¬ (l = i ∧ ∃ m : ℤ, |τ - τ₀ - m * T| < ρ)) :
    ¬ (l = i ∧ ∃ m' : ℤ, |τ - m * T - τ₀ - m' * T| < ρ) := by
  rintro ⟨hl, m', hm'⟩
  refine h ⟨hl, m + m', ?_⟩
  have e : τ - τ₀ - ((m + m' : ℤ) : ℝ) * T = τ - m * T - τ₀ - m' * T := by push_cast; ring
  rwa [e]

/-- Open boxes of radius `ρ` round two points of the circles at distance at least `2ρ` are
disjoint. -/
theorem not_box_of_box_of_farApart {T ρ : ℝ} {i j : ι} {s t : ℝ}
    (hf : FarApart T (2 * ρ) i j s t) {l : ι} {τ : ℝ}
    (h : l = i ∧ ∃ m : ℤ, |τ - s - m * T| < ρ) : ¬ (l = j ∧ ∃ m : ℤ, |τ - t - m * T| < ρ) := by
  rintro ⟨hl', m', hm'⟩
  obtain ⟨hl, m, hm⟩ := h
  rcases hf with hf | hf
  · exact hf (hl.symm.trans hl')
  · have h1 := hf (m' - m)
    have e : s - t - ((m' - m : ℤ) : ℝ) * T = (τ - t - m' * T) - (τ - s - m * T) := by
      push_cast; ring
    rw [e] at h1
    have h2 := abs_sub (τ - t - m' * T) (τ - s - m * T)
    linarith

/-- A point of the circles that is the same point as the centre of an open box lies in the
box. -/
theorem box_of_sameParam {T ρ : ℝ} (hρ : 0 < ρ) {i l : ι} {τ₀ τ : ℝ}
    (h : SameParam T i l τ₀ τ) : l = i ∧ ∃ m : ℤ, |τ - τ₀ - m * T| < ρ := by
  obtain ⟨rfl, m, hm⟩ := h
  refine ⟨rfl, -m, ?_⟩
  have e : τ - τ₀ - ((-m : ℤ) : ℝ) * T = 0 := by push_cast; linarith
  rw [e, abs_zero]
  exact hρ


/-- Two points of the circles that are the same point as a third one are the same point. -/
theorem sameParam_of_sameParam_of_sameParam {T : ℝ} {A l l' : ι} {α q q' : ℝ}
    (h : SameParam T A l α q) (h' : SameParam T A l' α q') : SameParam T l l' q q' := by
  obtain ⟨rfl, a, ha⟩ := h
  obtain ⟨rfl, b, hb⟩ := h'
  exact ⟨rfl, b - a, by push_cast; linarith⟩

/-- Of three points of the circles each of which is one of two given points, two are the same
point. -/
theorem sameParam_of_three_of_two {T : ℝ} {A B l₁ l₂ l₃ : ι} {α β q₁ q₂ q₃ : ℝ}
    (h₁ : SameParam T A l₁ α q₁ ∨ SameParam T B l₁ β q₁)
    (h₂ : SameParam T A l₂ α q₂ ∨ SameParam T B l₂ β q₂)
    (h₃ : SameParam T A l₃ α q₃ ∨ SameParam T B l₃ β q₃) :
    SameParam T l₁ l₂ q₁ q₂ ∨ SameParam T l₂ l₃ q₂ q₃ ∨ SameParam T l₁ l₃ q₁ q₃ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃
  · exact Or.inl (sameParam_of_sameParam_of_sameParam h₁ h₂)
  · exact Or.inl (sameParam_of_sameParam_of_sameParam h₁ h₂)
  · exact Or.inr (Or.inr (sameParam_of_sameParam_of_sameParam h₁ h₃))
  · exact Or.inr (Or.inl (sameParam_of_sameParam_of_sameParam h₂ h₃))
  · exact Or.inr (Or.inl (sameParam_of_sameParam_of_sameParam h₂ h₃))
  · exact Or.inr (Or.inr (sameParam_of_sameParam_of_sameParam h₁ h₃))
  · exact Or.inl (sameParam_of_sameParam_of_sameParam h₁ h₂)
  · exact Or.inl (sameParam_of_sameParam_of_sameParam h₁ h₂)


/-- Of three pairwise exclusive conditions, exactly one holds or none does. -/
theorem exclusive_cases {P₁ P₂ P₃ : Prop} (h₁₂ : P₁ → ¬ P₂) (h₁₃ : P₁ → ¬ P₃)
    (h₂₃ : P₂ → ¬ P₃) :
    (P₁ ∧ ¬ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ ¬ P₂ ∧ P₃) ∨ (¬ P₁ ∧ ¬ P₂ ∧ ¬ P₃) := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;> simp_all

/-- Of three pairwise exclusive conditions, one fails for both of two given objects. -/
theorem exists_avoided_of_two {P₁ P₂ P₃ Q₁ Q₂ Q₃ : Prop} (hP₁₂ : P₁ → ¬ P₂) (hP₁₃ : P₁ → ¬ P₃)
    (hP₂₃ : P₂ → ¬ P₃) (hQ₁₂ : Q₁ → ¬ Q₂) (hQ₁₃ : Q₁ → ¬ Q₃) (hQ₂₃ : Q₂ → ¬ Q₃) :
    (¬ P₁ ∧ ¬ Q₁) ∨ (¬ P₂ ∧ ¬ Q₂) ∨ (¬ P₃ ∧ ¬ Q₃) := by
  rcases exclusive_cases hP₁₂ hP₁₃ hP₂₃ with
    ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
  rcases exclusive_cases hQ₁₂ hQ₁₃ hQ₂₃ with
    ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;>
  simp only [p1, p2, p3, q1, q2, q3, not_true_eq_false, not_false_eq_true,
    and_self, and_false, false_and, or_false, or_true]

/-- Of three pairwise exclusive conditions, one fails for all of three given objects, or each
of the conditions holds for exactly one of the objects. -/
theorem exists_avoided_of_three {P₁ P₂ P₃ Q₁ Q₂ Q₃ S₁ S₂ S₃ : Prop} (hP₁₂ : P₁ → ¬ P₂)
    (hP₁₃ : P₁ → ¬ P₃) (hP₂₃ : P₂ → ¬ P₃) (hQ₁₂ : Q₁ → ¬ Q₂) (hQ₁₃ : Q₁ → ¬ Q₃)
    (hQ₂₃ : Q₂ → ¬ Q₃) (hS₁₂ : S₁ → ¬ S₂) (hS₁₃ : S₁ → ¬ S₃) (hS₂₃ : S₂ → ¬ S₃) :
    (¬ P₁ ∧ ¬ Q₁ ∧ ¬ S₁) ∨ (¬ P₂ ∧ ¬ Q₂ ∧ ¬ S₂) ∨ (¬ P₃ ∧ ¬ Q₃ ∧ ¬ S₃) ∨ (P₁ ∧ Q₂ ∧ S₃) ∨
      (P₁ ∧ Q₃ ∧ S₂) ∨ (P₂ ∧ Q₁ ∧ S₃) ∨ (P₂ ∧ Q₃ ∧ S₁) ∨ (P₃ ∧ Q₁ ∧ S₂) ∨ (P₃ ∧ Q₂ ∧ S₁) := by
  rcases exclusive_cases hP₁₂ hP₁₃ hP₂₃ with
    ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
  rcases exclusive_cases hQ₁₂ hQ₁₃ hQ₂₃ with
    ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;>
  rcases exclusive_cases hS₁₂ hS₁₃ hS₂₃ with
    ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ <;>
  simp only [p1, p2, p3, q1, q2, q3, s1, s2, s3, not_true_eq_false, not_false_eq_true,
    and_self, and_false, false_and, or_false, or_true]

/-- Having no triple points is an open condition on the parameter of a family of immersed closed
curves of class `C¹`: if the curves of the parameter `a₀` have nowhere vanishing velocity and no
three different points of the circles have the same image under them, then the same holds for
the images under the curves of all parameters near `a₀`. -/
theorem eventually_no_triple {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {ι : Type*} [Finite ι] {T : ℝ}
    (hT : 0 < T) {g : ι → A × ℝ → V} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hper : ∀ i a, Function.Periodic (fun x => g i (a, x)) T) {a₀ : A}
    (himm : ∀ i τ, deriv (fun x => g i (a₀, x)) τ ≠ 0)
    (h₀ : ∀ i j k σ τ υ, g i (a₀, σ) = g j (a₀, τ) → g j (a₀, τ) = g k (a₀, υ) →
      SameParam T i j σ τ ∨ SameParam T j k τ υ ∨ SameParam T i k σ υ) :
    ∀ᶠ a in 𝓝 a₀, ∀ i j k σ τ υ, g i (a, σ) = g j (a, τ) → g j (a, τ) = g k (a, υ) →
      SameParam T i j σ τ ∨ SameParam T j k τ υ ∨ SameParam T i k σ υ := by
  obtain ⟨r, hr, hloc⟩ := exists_pos_eventually_dslope_ne_zero hT hg hper (R := fun _ => univ)
    (fun _ => isClosed_univ) (fun _ _ _ _ => mem_univ _) (fun i τ _ => himm i τ)
  have hval : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => g i (p.1, p.2.1) := fun i =>
    (hg i).continuous.comp (by fun_prop)
  have hval2 : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => g i (p.1, p.2.2.1) := fun i =>
    (hg i).continuous.comp (by fun_prop)
  have hval3 : ∀ i, Continuous fun p : A × ℝ × ℝ × ℝ => g i (p.1, p.2.2.2) := fun i =>
    (hg i).continuous.comp (by fun_prop)
  have htri : ∀ i j k, ∀ᶠ a in 𝓝 a₀, ∀ σ τ υ : ℝ, ¬ (g i (a, σ) = g j (a, τ) ∧
      g j (a, τ) = g k (a, υ) ∧ FarApart T r i j σ τ ∧ FarApart T r j k τ υ ∧
      FarApart T r i k σ υ) := by
    intro i j k
    refine eventually_forall_not_of_periodic hT
      (P := fun a σ τ υ => g i (a, σ) = g j (a, τ) ∧ g j (a, τ) = g k (a, υ) ∧
        FarApart T r i j σ τ ∧ FarApart T r j k τ υ ∧ FarApart T r i k σ υ) ?_ ?_ ?_ ?_ ?_
    · refine (isClosed_eq (hval i) (hval2 j)).inter ((isClosed_eq (hval2 j) (hval3 k)).inter
        (((isClosed_setOf_farApart T r i j).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1)) (by fun_prop)).inter
        (((isClosed_setOf_farApart T r j k).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.2.1, p.2.2.2)) (by fun_prop)).inter
        ((isClosed_setOf_farApart T r i k).preimage
          (f := fun p : A × ℝ × ℝ × ℝ => (p.2.1, p.2.2.2)) (by fun_prop)))))
    · rintro a σ τ υ m ⟨h4, h5, h6, h7, h8⟩
      refine ⟨((hper i a).sub_int_mul_eq m).trans h4, h5, ?_, h7, ?_⟩
      · simpa using h6.sub_int_mul m 0
      · simpa using h8.sub_int_mul m 0
    · rintro a σ τ υ m ⟨h4, h5, h6, h7, h8⟩
      refine ⟨h4.trans ((hper j a).sub_int_mul_eq m).symm,
        ((hper j a).sub_int_mul_eq m).trans h5, ?_, ?_, h8⟩
      · simpa using h6.sub_int_mul 0 m
      · simpa using h7.sub_int_mul m 0
    · rintro a σ τ υ m ⟨h4, h5, h6, h7, h8⟩
      refine ⟨h4, h5.trans ((hper k a).sub_int_mul_eq m).symm, h6, ?_, ?_⟩
      · simpa using h7.sub_int_mul 0 m
      · simpa using h8.sub_int_mul 0 m
    · rintro σ τ υ ⟨h4, h5, h6, h7, h8⟩
      rcases h₀ i j k σ τ υ h4 h5 with h | h | h
      · exact h6.not_sameParam hr h
      · exact h7.not_sameParam hr h
      · exact h8.not_sameParam hr h
  have htri' := eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 (htri i j)
  filter_upwards [hloc, htri'] with a ha1 ha3 i j k σ τ υ h1 h2
  by_contra hcon
  rw [not_or, not_or] at hcon
  have hfar : ∀ i j σ τ, g i (a, σ) = g j (a, τ) → ¬ SameParam T i j σ τ →
      FarApart T r i j σ τ := fun i j σ τ hst hns =>
    farApart_of_forall_dslope_ne_zero (f := fun i x => g i (a, x)) (fun i => hper i a)
      (ha1 i σ (mem_univ _)) hst hns
  exact ha3 i j k σ τ υ ⟨h1, h2, hfar i j σ τ h1 hcon.1, hfar j k τ υ h2 hcon.2.1,
    hfar i k σ υ (h1.trans h2) hcon.2.2⟩

/-- Points of the circles with the image of a simple point stay near it in a family: if at the
parameter `a₀` of a continuous family of closed curves only one point of the circles has the
image of the point `(i, τ₀)`, then for all parameters near `a₀` every point of the circles with
the same image as a point close to `(i, τ₀)` lies in a given box round `(i, τ₀)`. -/
theorem exists_pos_eventually_forall_box {X V ι : Type*} [TopologicalSpace X]
    [TopologicalSpace V] [T2Space V] [Finite ι] {T : ℝ} (hT : 0 < T) {g : ι → X × ℝ → V}
    (hg : ∀ i, Continuous (g i)) (hper : ∀ i a, Function.Periodic (fun x => g i (a, x)) T)
    {a₀ : X} {i : ι} {τ₀ ρ : ℝ} (hρ : 0 < ρ)
    (h₀ : ∀ l q, g i (a₀, τ₀) = g l (a₀, q) → SameParam T i l τ₀ q) :
    ∃ ρ' > 0, ∀ᶠ a in 𝓝 a₀, ∀ d, |d| < ρ' → ∀ l q, g i (a, τ₀ + d) = g l (a, q) →
      l = i ∧ ∃ m : ℤ, |q - τ₀ - m * T| < ρ := by
  have key : ∀ l, ∀ᶠ x in 𝓝 (a₀, (0 : ℝ)), ∀ q σ υ : ℝ,
      ¬ (g i (x.1, τ₀ + x.2) = g l (x.1, q) ∧ ¬ (l = i ∧ ∃ m : ℤ, |q - τ₀ - m * T| < ρ)) := by
    intro l
    refine eventually_forall_not_of_periodic hT
      (P := fun (x : X × ℝ) q _ _ => g i (x.1, τ₀ + x.2) = g l (x.1, q) ∧
        ¬ (l = i ∧ ∃ m : ℤ, |q - τ₀ - m * T| < ρ))
      ?_ ?_ (fun _ _ _ _ _ hP => hP) (fun _ _ _ _ _ hP => hP) ?_
    · refine (isClosed_eq ?_ ?_).inter ((isClosed_setOf_not_box T ρ i τ₀ l).preimage
        (f := fun p : (X × ℝ) × ℝ × ℝ × ℝ => p.2.1) (by fun_prop))
      · exact (hg i).comp (by fun_prop)
      · exact (hg l).comp (by fun_prop)
    · rintro x q σ υ m ⟨h1, h2⟩
      exact ⟨h1.trans ((hper l x.1).sub_int_mul_eq m).symm, not_box_sub_int_mul m h2⟩
    · rintro q σ υ ⟨h1, h2⟩
      rw [add_zero] at h1
      exact h2 (box_of_sameParam hρ (h₀ l q h1))
  have key' := eventually_all.2 key
  rw [nhds_prod_eq, eventually_prod_iff] at key'
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := key'
  obtain ⟨ρ', hρ', hrb⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨ρ', hρ', ?_⟩
  filter_upwards [hpa] with a ha d hd l q heq
  have hb : pb d := hrb (by rwa [Real.dist_eq, sub_zero])
  by_contra hcon
  exact hab ha hb l q 0 0 ⟨heq, hcon⟩

end Reidemeister

namespace Diagram

variable {n : ℕ} {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The curves of a jointly smooth family of curves are of class `C¹`. -/
theorem contDiff_curve_of_family (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2) (u : ℝ)
    (i : Fin n) : ContDiff ℝ 1 (c u i) :=
  ((hc i).comp (contDiff_prodMk_right u)).of_le (WithTop.coe_le_coe.2 le_top)

/-- At the time of a triple point, the curves are in general position on all sets of points of
the circles that avoid one of the three points of the circles over the triple point. -/
theorem IsTripleTime.isGenericOn {e : ℝ} {i j k : Fin n} {s t r : ℝ}
    (he : IsTripleTime c e i j k s t r) {R : Fin n → Set ℝ}
    (hR : (∀ l, ∀ q ∈ R l, ¬ SameParam i l s q) ∨ (∀ l, ∀ q ∈ R l, ¬ SameParam j l t q) ∨
      ∀ l, ∀ q ∈ R l, ¬ SameParam k l r q) :
    Reidemeister.IsGenericOn (2 * Real.pi) (c e) R := by
  refine ⟨fun l q _ => he.deriv_ne_zero l q,
    fun l m q _ q' _ h hns => he.transversal l m q q' h hns,
    fun l₁ l₂ l₃ q₁ hq₁ q₂ hq₂ q₃ hq₃ h12 h23 => ?_⟩
  by_contra hcon
  have hcon' := hcon
  rw [not_or, not_or] at hcon'
  have hx := he.eq_of_triple l₁ l₂ l₃ q₁ q₂ q₃ h12 h23 hcon'.1 hcon'.2.1 hcon'.2.2
  have h1 := he.sameParam_of_eq l₁ q₁ hx
  have h2 := he.sameParam_of_eq l₂ q₂ (h12.symm.trans hx)
  have h3 := he.sameParam_of_eq l₃ q₃ (h23.symm.trans (h12.symm.trans hx))
  rcases hR with hR | hR | hR
  · exact hcon (Reidemeister.sameParam_of_three_of_two (h1.resolve_left (hR l₁ q₁ hq₁))
      (h2.resolve_left (hR l₂ q₂ hq₂)) (h3.resolve_left (hR l₃ q₃ hq₃)))
  · exact hcon (Reidemeister.sameParam_of_three_of_two
      (h1.imp_right fun h => h.resolve_left (hR l₁ q₁ hq₁))
      (h2.imp_right fun h => h.resolve_left (hR l₂ q₂ hq₂))
      (h3.imp_right fun h => h.resolve_left (hR l₃ q₃ hq₃)))
  · exact hcon (Reidemeister.sameParam_of_three_of_two
      (h1.imp_right fun h => h.resolve_right (hR l₁ q₁ hq₁))
      (h2.imp_right fun h => h.resolve_right (hR l₂ q₂ hq₂))
      (h3.imp_right fun h => h.resolve_right (hR l₃ q₃ hq₃)))

/-- **Triple point times are isolated.**  If a jointly smooth family of closed plane curves has a
nondegenerate triple point at the time `e` and is regular otherwise, then at all times near `e`
and different from `e` the curves are in general position. -/
theorem IsTripleTime.eventually_isGeneric
    (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) {e : ℝ} {i j k : Fin n} {s t r : ℝ}
    (he : IsTripleTime c e i j k s t r) :
    ∀ᶠ u in 𝓝[≠] e, Reidemeister.IsGeneric (2 * Real.pi) (c u) := by
  have hT : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨r₁₂, hr₁₂, hf₁₂⟩ := Reidemeister.exists_farApart_of_not_sameParam hT he.not_sameParam₁₂
  obtain ⟨r₁₃, hr₁₃, hf₁₃⟩ := Reidemeister.exists_farApart_of_not_sameParam hT he.not_sameParam₁₃
  obtain ⟨r₂₃, hr₂₃, hf₂₃⟩ := Reidemeister.exists_farApart_of_not_sameParam hT he.not_sameParam₂₃
  obtain ⟨ρ, hρ, hρle, δ, hδ, x, y, z, σ₁, σ₂, σ₃, -, -, -, hloc, hflip⟩ :=
    Reidemeister.Smooth.exists_local_triple (c₁ := fun u => c u i) (c₂ := fun u => c u j)
      (c₃ := fun u => c u k) (hc i) (hc j) (hc k) he.eq₁₂ he.eq₂₃
      (he.transversal i j s t he.eq₁₂ he.not_sameParam₁₂)
      (he.transversal i k s r (he.eq₁₂.trans he.eq₂₃) he.not_sameParam₁₃)
      (he.transversal j k t r he.eq₂₃ he.not_sameParam₂₃) he.injective_fderiv
      (min r₁₂ (min r₁₃ r₂₃) / 2) (by positivity)
  have hm₁ : min r₁₂ (min r₁₃ r₂₃) ≤ r₁₂ := min_le_left _ _
  have hm₂ : min r₁₂ (min r₁₃ r₂₃) ≤ r₁₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : min r₁₂ (min r₁₃ r₂₃) ≤ r₂₃ := (min_le_right _ _).trans (min_le_right _ _)
  -- the three boxes are pairwise disjoint
  have hb₁₂ : ∀ l q, (l = i ∧ ∃ m : ℤ, |q - s - m * (2 * Real.pi)| < ρ) →
      ¬ (l = j ∧ ∃ m : ℤ, |q - t - m * (2 * Real.pi)| < ρ) :=
    fun l q => Reidemeister.not_box_of_box_of_farApart (hf₁₂.mono (by linarith))
  have hb₁₃ : ∀ l q, (l = i ∧ ∃ m : ℤ, |q - s - m * (2 * Real.pi)| < ρ) →
      ¬ (l = k ∧ ∃ m : ℤ, |q - r - m * (2 * Real.pi)| < ρ) :=
    fun l q => Reidemeister.not_box_of_box_of_farApart (hf₁₃.mono (by linarith))
  have hb₂₃ : ∀ l q, (l = j ∧ ∃ m : ℤ, |q - t - m * (2 * Real.pi)| < ρ) →
      ¬ (l = k ∧ ∃ m : ℤ, |q - r - m * (2 * Real.pi)| < ρ) :=
    fun l q => Reidemeister.not_box_of_box_of_farApart (hf₂₃.mono (by linarith))
  -- general position outside each of the boxes, at the times near `e`
  have hg₁ : ∀ᶠ u in 𝓝 e, Reidemeister.IsGenericOn (2 * Real.pi) (c u)
      fun l => {q | ¬ (l = i ∧ ∃ m : ℤ, |q - s - m * (2 * Real.pi)| < ρ)} :=
    Reidemeister.eventually_isGenericOn (g := fun l p => c p.1 l p.2) hT
      (fun l => (hc l).of_le (WithTop.coe_le_coe.2 le_top)) (fun l a => hper a l)
      (fun l => Reidemeister.isClosed_setOf_not_box _ _ _ _ _)
      (fun l τ m hτ => Reidemeister.not_box_sub_int_mul m hτ)
      (he.isGenericOn (Or.inl fun l q hq h => hq (Reidemeister.box_of_sameParam hρ h)))
  have hg₂ : ∀ᶠ u in 𝓝 e, Reidemeister.IsGenericOn (2 * Real.pi) (c u)
      fun l => {q | ¬ (l = j ∧ ∃ m : ℤ, |q - t - m * (2 * Real.pi)| < ρ)} :=
    Reidemeister.eventually_isGenericOn (g := fun l p => c p.1 l p.2) hT
      (fun l => (hc l).of_le (WithTop.coe_le_coe.2 le_top)) (fun l a => hper a l)
      (fun l => Reidemeister.isClosed_setOf_not_box _ _ _ _ _)
      (fun l τ m hτ => Reidemeister.not_box_sub_int_mul m hτ)
      (he.isGenericOn (Or.inr (Or.inl fun l q hq h => hq (Reidemeister.box_of_sameParam hρ h))))
  have hg₃ : ∀ᶠ u in 𝓝 e, Reidemeister.IsGenericOn (2 * Real.pi) (c u)
      fun l => {q | ¬ (l = k ∧ ∃ m : ℤ, |q - r - m * (2 * Real.pi)| < ρ)} :=
    Reidemeister.eventually_isGenericOn (g := fun l p => c p.1 l p.2) hT
      (fun l => (hc l).of_le (WithTop.coe_le_coe.2 le_top)) (fun l a => hper a l)
      (fun l => Reidemeister.isClosed_setOf_not_box _ _ _ _ _)
      (fun l τ m hτ => Reidemeister.not_box_sub_int_mul m hτ)
      (he.isGenericOn (Or.inr (Or.inr fun l q hq h => hq (Reidemeister.box_of_sameParam hρ h))))
  have hδ' : ∀ᶠ u in 𝓝 e, |u - e| < δ := by
    filter_upwards [Metric.ball_mem_nhds e hδ] with u hu
    rwa [Metric.mem_ball, Real.dist_eq] at hu
  filter_upwards [hg₁.filter_mono nhdsWithin_le_nhds, hg₂.filter_mono nhdsWithin_le_nhds,
    hg₃.filter_mono nhdsWithin_le_nhds, hδ'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u h₁ h₂ h₃ hu hne
  obtain ⟨-, -, -, hxu, -, -, -, hyu, -, -, -, -⟩ := hloc u hu
  obtain ⟨hf1, -, -⟩ := hflip u hne hu
  -- no triple point with one point in each box
  have hbox : ∀ (la lb lc : Fin n) (qa qb qc : ℝ),
      (la = i ∧ ∃ m : ℤ, |qa - s - m * (2 * Real.pi)| < ρ) →
      (lb = j ∧ ∃ m : ℤ, |qb - t - m * (2 * Real.pi)| < ρ) →
      (lc = k ∧ ∃ m : ℤ, |qc - r - m * (2 * Real.pi)| < ρ) →
      c u la qa = c u lb qb → c u lb qb = c u lc qc → False := by
    rintro la lb lc qa qb qc ⟨hla, ma, hma⟩ ⟨hlb, mb, hmb⟩ ⟨hlc, mc, hmc⟩ hab hbc
    rw [hla, hlb] at hab
    rw [hlb, hlc] at hbc
    rw [abs_lt] at hma hmb hmc
    have ea : c u i (qa - ma * (2 * Real.pi)) = c u i qa := (hper u i).sub_int_mul_eq ma
    have eb : c u j (qb - mb * (2 * Real.pi)) = c u j qb := (hper u j).sub_int_mul_eq mb
    have ec : c u k (qc - mc * (2 * Real.pi)) = c u k qc := (hper u k).sub_int_mul_eq mc
    have ha : qa - ma * (2 * Real.pi) ∈ Icc (s - ρ) (s + ρ) := ⟨by linarith, by linarith⟩
    have hb : qb - mb * (2 * Real.pi) ∈ Icc (t - ρ) (t + ρ) := ⟨by linarith, by linarith⟩
    have hd : qc - mc * (2 * Real.pi) ∈ Icc (r - ρ) (r + ρ) := ⟨by linarith, by linarith⟩
    have e1 := hxu _ ha _ hb (by rw [ea, eb]; exact hab)
    have e2 := hyu _ ha _ hd (by rw [ea, ec]; exact hab.trans hbc)
    have e3 : (x u).1 = (y u).1 := by rw [← e1, ← e2]
    rw [e3, sub_self, mul_zero] at hf1
    exact lt_irrefl _ hf1
  refine ⟨hT, contDiff_curve_of_family hc u, hper u, fun l q => ?_, fun l l' q q' hcr => ?_,
    fun l₁ l₂ l₃ q₁ q₂ q₃ h12 h23 => ?_⟩
  · by_cases hb : l = i ∧ ∃ m : ℤ, |q - s - m * (2 * Real.pi)| < ρ
    · exact h₂.deriv_ne_zero l q (hb₁₂ l q hb)
    · exact h₁.deriv_ne_zero l q hb
  · rcases Reidemeister.exists_avoided_of_two (hb₁₂ l q) (hb₁₃ l q) (hb₂₃ l q) (hb₁₂ l' q')
      (hb₁₃ l' q') (hb₂₃ l' q') with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h₁.transversal l l' q ha q' hb hcr.1 hcr.2
    · exact h₂.transversal l l' q ha q' hb hcr.1 hcr.2
    · exact h₃.transversal l l' q ha q' hb hcr.1 hcr.2
  · rcases Reidemeister.exists_avoided_of_three (hb₁₂ l₁ q₁) (hb₁₃ l₁ q₁) (hb₂₃ l₁ q₁)
      (hb₁₂ l₂ q₂) (hb₁₃ l₂ q₂) (hb₂₃ l₂ q₂) (hb₁₂ l₃ q₃) (hb₁₃ l₃ q₃) (hb₂₃ l₃ q₃) with
      ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ |
      ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩
    · exact h₁.no_triple l₁ l₂ l₃ q₁ ha q₂ hb q₃ hd h12 h23
    · exact h₂.no_triple l₁ l₂ l₃ q₁ ha q₂ hb q₃ hd h12 h23
    · exact h₃.no_triple l₁ l₂ l₃ q₁ ha q₂ hb q₃ hd h12 h23
    · exact (hbox l₁ l₂ l₃ q₁ q₂ q₃ ha hb hd h12 h23).elim
    · exact (hbox l₁ l₃ l₂ q₁ q₃ q₂ ha hd hb (h12.trans h23) h23.symm).elim
    · exact (hbox l₂ l₁ l₃ q₂ q₁ q₃ hb ha hd h12.symm (h12.trans h23)).elim
    · exact (hbox l₃ l₁ l₂ q₃ q₁ q₂ hd ha hb (h12.trans h23).symm h12).elim
    · exact (hbox l₂ l₃ l₁ q₂ q₃ q₁ hb hd ha h23 (h12.trans h23).symm).elim
    · exact (hbox l₃ l₂ l₁ q₃ q₂ q₁ hd hb ha h23.symm h12.symm).elim

/-- At the time of a tangency, the curves are in general position on all sets of points of the
circles that avoid one of the two points of the circles over the point of tangency. -/
theorem IsTangencyTime.isGenericOn {e : ℝ} {i j : Fin n} {s t : ℝ}
    (he : IsTangencyTime c e i j s t) {R : Fin n → Set ℝ}
    (hR : (∀ l, ∀ q ∈ R l, ¬ SameParam i l s q) ∨ ∀ l, ∀ q ∈ R l, ¬ SameParam j l t q) :
    Reidemeister.IsGenericOn (2 * Real.pi) (c e) R := by
  refine ⟨fun l q _ => he.deriv_ne_zero l q, fun l m q hq q' hq' h hns h0 => ?_,
    fun l₁ l₂ l₃ q₁ _ q₂ _ q₃ _ h12 h23 => he.no_triple l₁ l₂ l₃ q₁ q₂ q₃ h12 h23⟩
  rcases he.sameParam_of_planeDet_eq_zero l m q q' h hns h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hR with hR | hR
    · exact hR l q hq h1
    · exact hR m q' hq' h2
  · rcases hR with hR | hR
    · exact hR m q' hq' h2
    · exact hR l q hq h1

/-- **Tangency times are isolated.**  If a jointly smooth family of closed plane curves has a
nondegenerate tangency at the time `e` and is regular otherwise, then at all times near `e` and
different from `e` the curves are in general position. -/
theorem IsTangencyTime.eventually_isGeneric
    (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) {e : ℝ} {i j : Fin n} {s t : ℝ}
    (he : IsTangencyTime c e i j s t) :
    ∀ᶠ u in 𝓝[≠] e, Reidemeister.IsGeneric (2 * Real.pi) (c u) := by
  have hT : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨r₁₂, hr₁₂, hf₁₂⟩ := Reidemeister.exists_farApart_of_not_sameParam hT he.not_sameParam
  obtain ⟨ρ, hρ, hρle, δ, hδ, σ, hσ, -, hnone, htwo⟩ :=
    Reidemeister.Smooth.exists_local_tangency (c₁ := fun u => c u i) (c₂ := fun u => c u j)
      (hc i) (hc j) he.eq (he.deriv_ne_zero i s) (he.deriv_ne_zero j t) he.planeDet_eq_zero
      he.injective_fderiv (r₁₂ / 2) (by positivity)
  -- the two boxes are disjoint
  have hb₁₂ : ∀ l q, (l = i ∧ ∃ m : ℤ, |q - s - m * (2 * Real.pi)| < ρ) →
      ¬ (l = j ∧ ∃ m : ℤ, |q - t - m * (2 * Real.pi)| < ρ) :=
    fun l q => Reidemeister.not_box_of_box_of_farApart (hf₁₂.mono (by linarith))
  -- general position outside each of the boxes, at the times near `e`
  have hg₁ : ∀ᶠ u in 𝓝 e, Reidemeister.IsGenericOn (2 * Real.pi) (c u)
      fun l => {q | ¬ (l = i ∧ ∃ m : ℤ, |q - s - m * (2 * Real.pi)| < ρ)} :=
    Reidemeister.eventually_isGenericOn (g := fun l p => c p.1 l p.2) hT
      (fun l => (hc l).of_le (WithTop.coe_le_coe.2 le_top)) (fun l a => hper a l)
      (fun l => Reidemeister.isClosed_setOf_not_box _ _ _ _ _)
      (fun l τ m hτ => Reidemeister.not_box_sub_int_mul m hτ)
      (he.isGenericOn (Or.inl fun l q hq h => hq (Reidemeister.box_of_sameParam hρ h)))
  have hg₂ : ∀ᶠ u in 𝓝 e, Reidemeister.IsGenericOn (2 * Real.pi) (c u)
      fun l => {q | ¬ (l = j ∧ ∃ m : ℤ, |q - t - m * (2 * Real.pi)| < ρ)} :=
    Reidemeister.eventually_isGenericOn (g := fun l p => c p.1 l p.2) hT
      (fun l => (hc l).of_le (WithTop.coe_le_coe.2 le_top)) (fun l a => hper a l)
      (fun l => Reidemeister.isClosed_setOf_not_box _ _ _ _ _)
      (fun l τ m hτ => Reidemeister.not_box_sub_int_mul m hτ)
      (he.isGenericOn (Or.inr fun l q hq h => hq (Reidemeister.box_of_sameParam hρ h)))
  -- no triple points at the times near `e`
  have hnt : ∀ᶠ u in 𝓝 e, ∀ l₁ l₂ l₃ q₁ q₂ q₃, c u l₁ q₁ = c u l₂ q₂ → c u l₂ q₂ = c u l₃ q₃ →
      Reidemeister.SameParam (2 * Real.pi) l₁ l₂ q₁ q₂ ∨
        Reidemeister.SameParam (2 * Real.pi) l₂ l₃ q₂ q₃ ∨
        Reidemeister.SameParam (2 * Real.pi) l₁ l₃ q₁ q₃ :=
    Reidemeister.eventually_no_triple (g := fun l p => c p.1 l p.2) hT
      (fun l => (hc l).of_le (WithTop.coe_le_coe.2 le_top)) (fun l a => hper a l)
      (fun l q => he.deriv_ne_zero l q) he.no_triple
  have hδ' : ∀ᶠ u in 𝓝 e, |u - e| < δ := by
    filter_upwards [Metric.ball_mem_nhds e hδ] with u hu
    rwa [Metric.mem_ball, Real.dist_eq] at hu
  filter_upwards [hg₁.filter_mono nhdsWithin_le_nhds, hg₂.filter_mono nhdsWithin_le_nhds,
    hnt.filter_mono nhdsWithin_le_nhds, hδ'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u h₁ h₂ h₃ hu hne
  have hσu : |σ * (u - e)| = |u - e| := by
    rcases hσ with h | h <;> rw [h] <;> simp [abs_sub_comm]
  have hσu' : σ * (e - u) = -(σ * (u - e)) := by ring
  -- double points with one point in each box are transversal
  have hbox : ∀ (la lb : Fin n) (qa qb : ℝ),
      (la = i ∧ ∃ m : ℤ, |qa - s - m * (2 * Real.pi)| < ρ) →
      (lb = j ∧ ∃ m : ℤ, |qb - t - m * (2 * Real.pi)| < ρ) →
      c u la qa = c u lb qb → planeDet (deriv (c u la) qa) (deriv (c u lb) qb) ≠ 0 := by
    rintro la lb qa qb ⟨hla, ma, hma⟩ ⟨hlb, mb, hmb⟩ hab
    rw [hla, hlb] at hab ⊢
    rw [abs_lt] at hma hmb
    have ea : c u i (qa - ma * (2 * Real.pi)) = c u i qa := (hper u i).sub_int_mul_eq ma
    have eb : c u j (qb - mb * (2 * Real.pi)) = c u j qb := (hper u j).sub_int_mul_eq mb
    have da : deriv (c u i) (qa - ma * (2 * Real.pi)) = deriv (c u i) qa :=
      (Reidemeister.periodic_deriv (hper u i)).sub_int_mul_eq ma
    have db : deriv (c u j) (qb - mb * (2 * Real.pi)) = deriv (c u j) qb :=
      (Reidemeister.periodic_deriv (hper u j)).sub_int_mul_eq mb
    have ha : qa - ma * (2 * Real.pi) ∈ Icc (s - ρ) (s + ρ) := ⟨by linarith, by linarith⟩
    have hb : qb - mb * (2 * Real.pi) ∈ Icc (t - ρ) (t + ρ) := ⟨by linarith, by linarith⟩
    have hab' : c u i (qa - ma * (2 * Real.pi)) = c u j (qb - mb * (2 * Real.pi)) := by
      rw [ea, eb]; exact hab
    have h0 : σ * (u - e) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hσu
      exact hne (sub_eq_zero.1 (abs_eq_zero.1 hσu.symm))
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact (hnone u (by rw [hσu']; linarith) (by
        rw [hσu', ← abs_of_neg hlt, hσu]; exact hu) _ ha _ hb hab').elim
    · obtain ⟨a, b, a', b', -, -, -, -, -, -, hprod, huniq⟩ :=
        htwo u hgt (by rw [← abs_of_pos hgt, hσu]; exact hu)
      rw [← da, ← db]
      rcases huniq _ ha _ hb hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        intro h
        simp only [h, zero_mul, lt_self_iff_false] at hprod
      · rw [h1, h2]
        intro h
        simp only [h, mul_zero, lt_self_iff_false] at hprod
  refine ⟨hT, contDiff_curve_of_family hc u, hper u, fun l q => ?_, fun l l' q q' hcr => ?_,
    h₃⟩
  · by_cases hb : l = i ∧ ∃ m : ℤ, |q - s - m * (2 * Real.pi)| < ρ
    · exact h₂.deriv_ne_zero l q (hb₁₂ l q hb)
    · exact h₁.deriv_ne_zero l q hb
  · by_cases ha : l = i ∧ ∃ m : ℤ, |q - s - m * (2 * Real.pi)| < ρ
    · by_cases hb : l' = j ∧ ∃ m : ℤ, |q' - t - m * (2 * Real.pi)| < ρ
      · exact hbox l l' q q' ha hb hcr.1
      · exact h₂.transversal l l' q (hb₁₂ l q ha) q' hb hcr.1 hcr.2
    · by_cases hb : l' = i ∧ ∃ m : ℤ, |q' - s - m * (2 * Real.pi)| < ρ
      · by_cases hd : l = j ∧ ∃ m : ℤ, |q - t - m * (2 * Real.pi)| < ρ
        · have h := hbox l' l q' q hb hd hcr.1.symm
          intro h'
          apply h
          simp only [planeDet] at h' ⊢
          linarith
        · exact h₂.transversal l l' q hd q' (hb₁₂ l' q' hb) hcr.1 hcr.2
      · exact h₁.transversal l l' q ha q' hb hcr.1 hcr.2

/-- At the time of a cusp, the curves are in general position on all sets of points of the
circles that avoid the point of the circles at which the velocity vanishes. -/
theorem IsCuspTime.isGenericOn {e : ℝ} {i : Fin n} {t₀ : ℝ} (he : IsCuspTime c e i t₀)
    {R : Fin n → Set ℝ} (hR : ∀ l, ∀ q ∈ R l, ¬ SameParam i l t₀ q) :
    Reidemeister.IsGenericOn (2 * Real.pi) (c e) R :=
  ⟨fun l q hq h0 => hR l q hq (he.sameParam_of_deriv_eq_zero l q h0),
    fun l m q _ q' _ h hns => he.transversal l m q q' h hns,
    fun l₁ l₂ l₃ q₁ _ q₂ _ q₃ _ h12 h23 => he.no_triple l₁ l₂ l₃ q₁ q₂ q₃ h12 h23⟩

/-- At the time of a cusp, the cusp is a simple point of the curves: every point of the circles
with the image of the cusp is the point at which the velocity vanishes. -/
theorem IsCuspTime.sameParam_of_eq {e : ℝ} {i : Fin n} {t₀ : ℝ} (he : IsCuspTime c e i t₀)
    {l : Fin n} {q : ℝ} (h : c e i t₀ = c e l q) : SameParam i l t₀ q := by
  by_contra hns
  have h1 := he.transversal i l t₀ q h hns
  rw [he.deriv_eq_zero] at h1
  exact h1 (by simp [planeDet])

/-- **Cusp times are isolated.**  If a jointly smooth family of closed plane curves has a
nondegenerate cusp at the time `e` and is regular otherwise, then at all times near `e` and
different from `e` the curves are in general position. -/
theorem IsCuspTime.eventually_isGeneric
    (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) {e : ℝ} {i : Fin n} {t₀ : ℝ}
    (he : IsCuspTime c e i t₀) :
    ∀ᶠ u in 𝓝[≠] e, Reidemeister.IsGeneric (2 * Real.pi) (c u) := by
  have hT : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨ρ, hρ, -, δ, hδ, σ, hσ, hzero, hinj, hone⟩ :=
    Reidemeister.Smooth.exists_local_cusp (c := fun u => c u i) (hc i) he.deriv_eq_zero
      he.planeDet_time he.planeDet_cusp 1 one_pos
  obtain ⟨ρ', hρ', hL⟩ := Reidemeister.exists_pos_eventually_forall_box
    (g := fun l p => c p.1 l p.2) hT (fun l => (hc l).continuous) (fun l a => hper a l)
    (i := i) (τ₀ := t₀) hρ (fun l q h => he.sameParam_of_eq h)
  -- general position outside the small box, at the times near `e`
  have hg : ∀ᶠ u in 𝓝 e, Reidemeister.IsGenericOn (2 * Real.pi) (c u)
      fun l => {q | ¬ (l = i ∧ ∃ m : ℤ, |q - t₀ - m * (2 * Real.pi)| < min ρ' ρ)} :=
    Reidemeister.eventually_isGenericOn (g := fun l p => c p.1 l p.2) hT
      (fun l => (hc l).of_le (WithTop.coe_le_coe.2 le_top)) (fun l a => hper a l)
      (fun l => Reidemeister.isClosed_setOf_not_box _ _ _ _ _)
      (fun l τ m hτ => Reidemeister.not_box_sub_int_mul m hτ)
      (he.isGenericOn fun l q hq h => hq (Reidemeister.box_of_sameParam (lt_min hρ' hρ) h))
  have hδ' : ∀ᶠ u in 𝓝 e, |u - e| < δ := by
    filter_upwards [Metric.ball_mem_nhds e hδ] with u hu
    rwa [Metric.mem_ball, Real.dist_eq] at hu
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds, hL.filter_mono nhdsWithin_le_nhds,
    hδ'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u h₁ hLu hu hne
  have hσu : |σ * (u - e)| = |u - e| := by
    rcases hσ with h | h <;> rw [h] <;> simp [abs_sub_comm]
  have hσu' : σ * (e - u) = -(σ * (u - e)) := by ring
  have h0 : σ * (u - e) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hσu
    exact hne (sub_eq_zero.1 (abs_eq_zero.1 hσu.symm))
  -- the small box is contained in the big one
  have hmono : ∀ l q, (l = i ∧ ∃ m : ℤ, |q - t₀ - m * (2 * Real.pi)| < min ρ' ρ) →
      l = i ∧ ∃ m : ℤ, |q - t₀ - m * (2 * Real.pi)| < ρ :=
    fun l q ⟨hl, m, hm⟩ => ⟨hl, m, lt_of_lt_of_le hm (min_le_right _ _)⟩
  -- a point with the image of a point of the small box lies in the big box
  have hK : ∀ l l' q q', (l = i ∧ ∃ m : ℤ, |q - t₀ - m * (2 * Real.pi)| < min ρ' ρ) →
      c u l q = c u l' q' → l' = i ∧ ∃ m : ℤ, |q' - t₀ - m * (2 * Real.pi)| < ρ := by
    rintro l l' q q' ⟨hl, m, hm⟩ heq
    rw [hl] at heq
    refine hLu (q - t₀ - m * (2 * Real.pi)) (lt_of_lt_of_le hm (min_le_left _ _)) l' q' ?_
    have e1 : t₀ + (q - t₀ - m * (2 * Real.pi)) = q - m * (2 * Real.pi) := by ring
    rw [e1, (hper u i).sub_int_mul_eq m]
    exact heq
  -- the double points in the window
  have hpairs : ∀ x ∈ Icc (t₀ - ρ) (t₀ + ρ), ∀ y ∈ Icc (t₀ - ρ) (t₀ + ρ), x ≠ y →
      c u i x = c u i y → planeDet (deriv (c u i) x) (deriv (c u i) y) ≠ 0 ∧
        ∀ z ∈ Icc (t₀ - ρ) (t₀ + ρ), c u i z = c u i x → z = x ∨ z = y := by
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · intro x hx y hy hxy heq
      exact (hxy (hinj u (by rw [hσu']; linarith)
        (by rw [hσu', ← abs_of_neg hlt, hσu]; exact hu) hx hy heq)).elim
    · obtain ⟨a, b, -, hab, -, -, hdet, huniq⟩ :=
        hone u hgt (by rw [← abs_of_pos hgt, hσu]; exact hu)
      have hpair : ∀ x ∈ Icc (t₀ - ρ) (t₀ + ρ), ∀ y ∈ Icc (t₀ - ρ) (t₀ + ρ), x ≠ y →
          c u i x = c u i y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        intro x hx y hy hxy heq
        rcases lt_or_gt_of_ne hxy with h | h
        · exact Or.inl (huniq x hx y hy h heq)
        · exact Or.inr (huniq y hy x hx h heq.symm).symm
      intro x hx y hy hxy heq
      refine ⟨?_, fun z hz hzx => ?_⟩
      · rcases hpair x hx y hy hxy heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact hdet
        · rw [h1, h2]
          intro h'
          apply hdet
          simp only [planeDet] at h' ⊢
          linarith
      · by_cases hzx' : z = x
        · exact Or.inl hzx'
        · right
          rcases hpair z hz x hx hzx' hzx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hpair x hx y hy hxy heq with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  -- the velocity does not vanish in the big box
  have hZ : ∀ l q, (l = i ∧ ∃ m : ℤ, |q - t₀ - m * (2 * Real.pi)| < ρ) →
      deriv (c u l) q ≠ 0 := by
    rintro l q ⟨hl, m, hm⟩ hq0
    rw [hl] at hq0
    rw [abs_lt] at hm
    have dq : deriv (c u i) (q - m * (2 * Real.pi)) = deriv (c u i) q :=
      (Reidemeister.periodic_deriv (hper u i)).sub_int_mul_eq m
    exact hne (hzero u (q - m * (2 * Real.pi)) hu ⟨by linarith, by linarith⟩
      (dq.trans hq0)).1
  -- double points in the big box are transversal
  have hD : ∀ (la lb : Fin n) (qa qb : ℝ),
      (la = i ∧ ∃ m : ℤ, |qa - t₀ - m * (2 * Real.pi)| < ρ) →
      (lb = i ∧ ∃ m : ℤ, |qb - t₀ - m * (2 * Real.pi)| < ρ) → c u la qa = c u lb qb →
      ¬ Reidemeister.SameParam (2 * Real.pi) la lb qa qb →
      planeDet (deriv (c u la) qa) (deriv (c u lb) qb) ≠ 0 := by
    rintro la lb qa qb ⟨hla, ma, hma⟩ ⟨hlb, mb, hmb⟩ hab hns
    rw [hla, hlb] at hab hns ⊢
    rw [abs_lt] at hma hmb
    have ea : c u i (qa - ma * (2 * Real.pi)) = c u i qa := (hper u i).sub_int_mul_eq ma
    have eb : c u i (qb - mb * (2 * Real.pi)) = c u i qb := (hper u i).sub_int_mul_eq mb
    have da : deriv (c u i) (qa - ma * (2 * Real.pi)) = deriv (c u i) qa :=
      (Reidemeister.periodic_deriv (hper u i)).sub_int_mul_eq ma
    have db : deriv (c u i) (qb - mb * (2 * Real.pi)) = deriv (c u i) qb :=
      (Reidemeister.periodic_deriv (hper u i)).sub_int_mul_eq mb
    have hne' : qa - ma * (2 * Real.pi) ≠ qb - mb * (2 * Real.pi) := fun h =>
      hns ⟨rfl, ma - mb, by push_cast; linarith⟩
    have h := (hpairs _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ hne'
      (by rw [ea, eb]; exact hab)).1
    rwa [da, db] at h
  -- no triple points in the big box
  have hT3 : ∀ (la lb lc : Fin n) (qa qb qc : ℝ),
      (la = i ∧ ∃ m : ℤ, |qa - t₀ - m * (2 * Real.pi)| < ρ) →
      (lb = i ∧ ∃ m : ℤ, |qb - t₀ - m * (2 * Real.pi)| < ρ) →
      (lc = i ∧ ∃ m : ℤ, |qc - t₀ - m * (2 * Real.pi)| < ρ) →
      c u la qa = c u lb qb → c u lb qb = c u lc qc →
      Reidemeister.SameParam (2 * Real.pi) la lb qa qb ∨
        Reidemeister.SameParam (2 * Real.pi) lb lc qb qc ∨
        Reidemeister.SameParam (2 * Real.pi) la lc qa qc := by
    rintro la lb lc qa qb qc ⟨hla, ma, hma⟩ ⟨hlb, mb, hmb⟩ ⟨hlc, mc, hmc⟩ hab hbc
    rw [hla, hlb] at hab
    rw [hlb, hlc] at hbc
    rw [hla, hlb, hlc]
    rw [abs_lt] at hma hmb hmc
    have ea : c u i (qa - ma * (2 * Real.pi)) = c u i qa := (hper u i).sub_int_mul_eq ma
    have eb : c u i (qb - mb * (2 * Real.pi)) = c u i qb := (hper u i).sub_int_mul_eq mb
    have ec : c u i (qc - mc * (2 * Real.pi)) = c u i qc := (hper u i).sub_int_mul_eq mc
    by_cases hne' : qa - ma * (2 * Real.pi) = qb - mb * (2 * Real.pi)
    · exact Or.inl ⟨rfl, ma - mb, by push_cast; linarith⟩
    · rcases (hpairs _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ hne'
        (by rw [ea, eb]; exact hab)).2 (qc - mc * (2 * Real.pi)) ⟨by linarith, by linarith⟩
        (by rw [ea, ec]; exact (hab.trans hbc).symm) with h | h
      · exact Or.inr (Or.inr ⟨rfl, ma - mc, by push_cast; linarith⟩)
      · exact Or.inr (Or.inl ⟨rfl, mb - mc, by push_cast; linarith⟩)
  refine ⟨hT, contDiff_curve_of_family hc u, hper u, fun l q => ?_, fun l l' q q' hcr => ?_,
    fun l₁ l₂ l₃ q₁ q₂ q₃ h12 h23 => ?_⟩
  · by_cases hb : l = i ∧ ∃ m : ℤ, |q - t₀ - m * (2 * Real.pi)| < min ρ' ρ
    · exact hZ l q (hmono l q hb)
    · exact h₁.deriv_ne_zero l q hb
  · by_cases ha : l = i ∧ ∃ m : ℤ, |q - t₀ - m * (2 * Real.pi)| < min ρ' ρ
    · exact hD l l' q q' (hmono l q ha) (hK l l' q q' ha hcr.1) hcr.1 hcr.2
    · by_cases hb : l' = i ∧ ∃ m : ℤ, |q' - t₀ - m * (2 * Real.pi)| < min ρ' ρ
      · exact hD l l' q q' (hK l' l q' q hb hcr.1.symm) (hmono l' q' hb) hcr.1 hcr.2
      · exact h₁.transversal l l' q ha q' hb hcr.1 hcr.2
  · by_cases ha : l₁ = i ∧ ∃ m : ℤ, |q₁ - t₀ - m * (2 * Real.pi)| < min ρ' ρ
    · exact hT3 l₁ l₂ l₃ q₁ q₂ q₃ (hmono l₁ q₁ ha) (hK l₁ l₂ q₁ q₂ ha h12)
        (hK l₁ l₃ q₁ q₃ ha (h12.trans h23)) h12 h23
    · by_cases hb : l₂ = i ∧ ∃ m : ℤ, |q₂ - t₀ - m * (2 * Real.pi)| < min ρ' ρ
      · exact hT3 l₁ l₂ l₃ q₁ q₂ q₃ (hK l₂ l₁ q₂ q₁ hb h12.symm) (hmono l₂ q₂ hb)
          (hK l₂ l₃ q₂ q₃ hb h23) h12 h23
      · by_cases hd : l₃ = i ∧ ∃ m : ℤ, |q₃ - t₀ - m * (2 * Real.pi)| < min ρ' ρ
        · exact hT3 l₁ l₂ l₃ q₁ q₂ q₃ (hK l₃ l₁ q₃ q₁ hd (h12.trans h23).symm)
            (hK l₃ l₂ q₃ q₂ hd h23.symm) (hmono l₃ q₃ hd) h12 h23
        · exact h₁.no_triple l₁ l₂ l₃ q₁ ha q₂ hb q₃ hd h12 h23

/-- **Event times are isolated.**  If a jointly smooth family of closed plane curves has a
nondegenerate cusp, tangency or triple point at the time `e` and is regular otherwise, then at
all times near `e` and different from `e` the curves are in general position. -/
theorem IsEventTimeAt.eventually_isGeneric
    (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (he : IsEventTimeAt c e x) :
    ∀ᶠ u in 𝓝[≠] e, Reidemeister.IsGeneric (2 * Real.pi) (c u) := by
  rcases he with ⟨i, t₀, h, -⟩ | ⟨i, j, s, t, h, -⟩ | ⟨i, j, k, s, t, r, h, -⟩
  · exact h.eventually_isGeneric hc hper
  · exact h.eventually_isGeneric hc hper
  · exact h.eventually_isGeneric hc hper

/-- **Finitely many event times.**  If at every time of a compact interval a jointly smooth
family of closed plane curves is in general position or has one nondegenerate event (a cusp, a
tangency or a triple point), then the curves are in general position at all but finitely many
times of the interval. -/
theorem finite_setOf_not_isGeneric (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) {a b : ℝ}
    (h : ∀ u ∈ Icc a b, Reidemeister.IsGeneric (2 * Real.pi) (c u) ∨ ∃ x, IsEventTimeAt c u x) :
    {u | u ∈ Icc a b ∧ ¬ Reidemeister.IsGeneric (2 * Real.pi) (c u)}.Finite := by
  have key : (Icc a b ∩
      {u | u ∈ Icc a b ∧ ¬ Reidemeister.IsGeneric (2 * Real.pi) (c u)}).Finite := by
    refine isCompact_Icc.induction_on (p := fun V =>
        (V ∩ {u | u ∈ Icc a b ∧ ¬ Reidemeister.IsGeneric (2 * Real.pi) (c u)}).Finite)
      (by simp) (fun V W hVW hW => hW.subset (inter_subset_inter_left _ hVW))
      (fun V W hV hW => by rw [union_inter_distrib_right]; exact hV.union hW) ?_
    intro u hu
    rcases h u hu with hgen | ⟨x, hx⟩
    · have h1 : ∀ᶠ v in 𝓝 u, Reidemeister.IsGeneric (2 * Real.pi) (c v) :=
        Reidemeister.eventually_isGeneric (g := fun l p => c p.1 l p.2)
          (fun l => (hc l).of_le (WithTop.coe_le_coe.2 le_top)) (fun l a => hper a l) hgen
      refine ⟨{v | Reidemeister.IsGeneric (2 * Real.pi) (c v)}, mem_nhdsWithin_of_mem_nhds h1, ?_⟩
      exact finite_empty.subset fun v hv => (hv.2.2 hv.1).elim
    · have h1 := hx.eventually_isGeneric hc hper
      rw [eventually_nhdsWithin_iff] at h1
      refine ⟨{v | v ∈ ({u}ᶜ : Set ℝ) → Reidemeister.IsGeneric (2 * Real.pi) (c v)},
        mem_nhdsWithin_of_mem_nhds h1, (finite_singleton u).subset ?_⟩
      rintro v ⟨hv1, -, hv2⟩
      by_contra hvu
      exact hv2 (hv1 hvu)
  exact key.subset fun u hu => ⟨hu.1, hu⟩

/-- If at every time of a compact interval a jointly smooth family of closed plane curves is in
general position or has one nondegenerate event, and the curves are in general position at the
two ends of the interval, then there is a finite set of times in the interior of the interval
such that the curves are in general position at the other times and have one nondegenerate event
at each time of the set. -/
theorem exists_finite_event_times (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) {a b : ℝ}
    (ha : Reidemeister.IsGeneric (2 * Real.pi) (c a))
    (hb : Reidemeister.IsGeneric (2 * Real.pi) (c b))
    (h : ∀ u ∈ Icc a b, Reidemeister.IsGeneric (2 * Real.pi) (c u) ∨ ∃ x, IsEventTimeAt c u x) :
    ∃ T : Set ℝ, T.Finite ∧ T ⊆ Ioo a b ∧
      (∀ u ∈ Icc a b, u ∉ T → Reidemeister.IsGeneric (2 * Real.pi) (c u)) ∧
      ∀ e ∈ T, ∃ x, IsEventTimeAt c e x := by
  refine ⟨{u | u ∈ Icc a b ∧ ¬ Reidemeister.IsGeneric (2 * Real.pi) (c u)},
    finite_setOf_not_isGeneric hc hper h, ?_, ?_, ?_⟩
  · rintro u ⟨hu, hng⟩
    refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
    · rintro rfl
      exact hng ha
    · rintro rfl
      exact hng hb
  · intro u hu hnT
    by_contra hng
    exact hnT ⟨hu, hng⟩
  · rintro e ⟨he, hng⟩
    exact (h e he).resolve_left hng

end Diagram
