import Canon.Other.Proofs.Knot.Virtual.SurfaceLink
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CircleInterpolation
import Canon.Other.Proofs.Lemmas.Knot.Virtual.RegularProjection
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The visits of a Gauss diagram along a link

The visits on one component follow each other in the cyclic order of the Gauss diagram and come
back after one turn, and the projection meets itself only at the two visits of an arrow. So two
regular projections with one Gauss diagram correspond by a renumbering of the components and
changes of parameter that take each visit to the same visit.

## Main results

* `Canon.GaussDiagram.exists_visit_correspondence`;
* `Canon.GaussDiagram.shadow_eq_iff_visits`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.GaussDiagram

variable {G : GaussDiagram} {S S' : ClosedOrientedManifold 2} {L : SurfaceLink S}
  {L' : SurfaceLink S'}

variable {P : Fin G.numArrows × Bool → Fin L.numComponents × ℝ}
  {P' : Fin G.numArrows × Bool → Fin L'.numComponents × ℝ}

/-- The visits of one component, in the order of the Gauss diagram from any of them, make one
turn of it. -/
theorem exists_visit_times (hinj : Injective P)
    (hrange : ∀ p, p ∈ range P ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hnext : ∀ x, (P (G.next x)).1 = (P x).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (P x).2 + δ = (P (G.next x)).2 + k) ∧
        ∀ u ∈ Ioo (P x).2 ((P x).2 + δ), ¬ L.IsDoublePoint ((P x).1, u))
    (x : Fin G.numArrows × Bool) :
    ∃ T : ℕ → ℝ, StrictMonoOn T (Iic (minimalPeriod G.next x)) ∧
      T (minimalPeriod G.next x) = T 0 + 1 ∧
      (∀ k, (P (G.next^[k] x)).1 = (P x).1) ∧
      (∀ k, ∃ j : ℤ, T k = (P (G.next^[k] x)).2 + j) ∧
      ∀ y, (P y).1 = (P x).1 → ∃ k < minimalPeriod G.next x, y = G.next^[k] x := by
  classical
  choose hcomp δ hδ0 _ hδk hfree using hnext
  choose kk hkk using hδk
  set T : ℕ → ℝ := fun k => (P x).2 + ∑ i ∈ Finset.range k, δ (G.next^[i] x) with hT
  have hsucc : ∀ k, T (k + 1) = T k + δ (G.next^[k] x) := fun k => by
    simp [hT, Finset.sum_range_succ, add_assoc]
  have hc : ∀ k, (P (G.next^[k] x)).1 = (P x).1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hcomp, ih]
  have hj : ∀ k, ∃ j : ℤ, T k = (P (G.next^[k] x)).2 + j := fun k => by
    induction k with
    | zero => exact ⟨0, by simp [hT]⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      refine ⟨j + kk (G.next^[k] x), ?_⟩
      rw [hsucc, hj, iterate_succ_apply', Int.cast_add]
      linarith [hkk (G.next^[k] x)]
  have hmono : StrictMono T := strictMono_nat_of_lt_succ fun k => by
    rw [hsucc]; linarith [hδ0 (G.next^[k] x)]
  set m := minimalPeriod G.next x
  have hfix : G.next^[m] x = x := iterate_minimalPeriod
  have hm : 0 < m := IsPeriodicPt.minimalPeriod_pos (orderOf_pos G.next) (by
    show G.next^[orderOf G.next] x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl)
  have hIco : ∀ y, (P y).2 ∈ Ico (0 : ℝ) 1 := fun y => ((hrange _).1 ⟨y, rfl⟩).1
  -- a visit on the component between the first time and the last is one of those listed
  have hfind : ∀ y, (P y).1 = (P x).1 → ∀ j : ℤ, T 0 ≤ (P y).2 + j → (P y).2 + j < T m →
      ∃ k < m, T k = (P y).2 + j ∧ y = G.next^[k] x := by
    intro y hy j hlo hhi
    have hex : ∃ k, (P y).2 + j < T k := ⟨m, hhi⟩
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_add_one.2 (by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact absurd (h0 ▸ Nat.find_spec hex) (not_lt.2 hlo))
    have hk₁ : (P y).2 + j < T (k + 1) := hk ▸ Nat.find_spec hex
    have hk₀ : T k ≤ (P y).2 + j := not_lt.1 (Nat.find_min hex (by omega))
    have hkm : k < m := by
      have := Nat.find_min' hex hhi
      omega
    rcases hk₀.eq_or_lt with he | hlt
    · refine ⟨k, hkm, he, hinj (Prod.ext (hy.trans (hc k).symm) ?_)⟩
      obtain ⟨i, hi⟩ := hj k
      exact congrArg Prod.snd (L.eq_of_sameParam_of_mem (p := P y) (q := P (G.next^[k] x))
        (hIco _) (hIco _) ⟨hy.trans (hc k).symm, j - i, by push_cast; linarith⟩)
    · exfalso
      obtain ⟨i, hi⟩ := hj k
      refine hfree (G.next^[k] x) ((P y).2 + ((j - i : ℤ) : ℝ)) ⟨?_, ?_⟩ ?_
      · push_cast; linarith
      · push_cast; linarith [hsucc k]
      · rw [hc k, ← hy]
        exact L.isDoublePoint_congr (p := P y) ⟨rfl, j - i, rfl⟩ ((hrange _).1 ⟨y, rfl⟩).2
  obtain ⟨K, hK⟩ := hj m
  rw [hfix] at hK
  have hT0 : T 0 = (P x).2 := by simp [hT]
  have hK1 : K = 1 := by
    have h0 : (0 : ℝ) < K := by linarith [hmono hm]
    by_contra hne
    have h2 : (2 : ℤ) ≤ K := by
      have : (0 : ℤ) < K := by exact_mod_cast h0
      omega
    have h2' : (2 : ℝ) ≤ K := by exact_mod_cast h2
    obtain ⟨k, hk, hkT, hkx⟩ := hfind x rfl 1 (by push_cast; linarith) (by push_cast; linarith)
    have hk0 : k ≠ 0 := fun h => by
      rw [h, hT0] at hkT; push_cast at hkT; linarith
    exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk0 hk hkx.symm
  subst hK1
  push_cast at hK
  refine ⟨T, hmono.strictMonoOn _, by linarith, hc, hj, fun y hy => ?_⟩
  obtain ⟨k, hk, -, hy'⟩ := hfind y hy ⌈(P x).2 - (P y).2⌉
    (by linarith [Int.le_ceil ((P x).2 - (P y).2)])
    (by linarith [Int.ceil_lt_add_one ((P x).2 - (P y).2)])
  exact ⟨k, hk, hy'⟩

/-- Two regular projections with one Gauss diagram have their components and their parameters
matched so that each visit of the one goes to the same visit of the other. -/
theorem exists_visit_correspondence (hinj : Injective P)
    (hrange : ∀ p, p ∈ range P ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hnext : ∀ x, (P (G.next x)).1 = (P x).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (P x).2 + δ = (P (G.next x)).2 + k) ∧
        ∀ u ∈ Ioo (P x).2 ((P x).2 + δ), ¬ L.IsDoublePoint ((P x).1, u))
    (hempty : G.numEmptyCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i})
    (hinj' : Injective P')
    (hrange' : ∀ p, p ∈ range P' ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L'.IsDoublePoint p)
    (hnext' : ∀ x, (P' (G.next x)).1 = (P' x).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (P' x).2 + δ = (P' (G.next x)).2 + k) ∧
        ∀ u ∈ Ioo (P' x).2 ((P' x).2 + δ), ¬ L'.IsDoublePoint ((P' x).1, u))
    (hempty' : G.numEmptyCircles = Nat.card {i : Fin L'.numComponents // ∀ x, (P' x).1 ≠ i}) :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (h : Fin L.numComponents → CircleReparam),
      ∀ x, (P' x).1 = e (P x).1 ∧ ∃ k : ℤ, (h (P x).1).toFun (P x).2 = (P' x).2 + k := by
  classical
  choose T hTm hT1 hTc hTj hTy using exists_visit_times hinj hrange hnext
  choose T' hTm' hT1' hTc' hTj' hTy' using exists_visit_times hinj' hrange' hnext'
  have hiff : ∀ x y, (P x).1 = (P y).1 ↔ (P' x).1 = (P' y).1 := fun x y => by
    constructor
    · intro h
      obtain ⟨k, -, rfl⟩ := hTy x y h.symm
      exact (hTc' x k).symm
    · intro h
      obtain ⟨k, -, rfl⟩ := hTy' x y h.symm
      exact (hTc x k).symm
  let A := {i : Fin L.numComponents // ∃ x, (P x).1 = i}
  let A' := {i : Fin L'.numComponents // ∃ x, (P' x).1 = i}
  let f : A → A' := fun i => ⟨(P' i.2.choose).1, _, rfl⟩
  have hf : Bijective f := ⟨fun i j hij => Subtype.ext <|
      i.2.choose_spec.symm.trans (((hiff _ _).2 (congrArg Subtype.val hij)).trans j.2.choose_spec),
    fun ⟨i, x, hx⟩ => ⟨⟨(P x).1, x, rfl⟩, Subtype.ext
      (((hiff _ _).1 (⟨(P x).1, x, rfl⟩ : A).2.choose_spec).trans hx)⟩⟩
  have hcard : Fintype.card {i : Fin L.numComponents // ¬∃ x, (P x).1 = i} =
      Fintype.card {i : Fin L'.numComponents // ¬∃ x, (P' x).1 = i} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    simp only [not_exists]
    exact hempty.symm.trans hempty'
  let e : Fin L.numComponents ≃ Fin L'.numComponents :=
    (Equiv.sumCompl fun i => ∃ x, (P x).1 = i).symm.trans
      (((Equiv.ofBijective f hf).sumCongr (Fintype.equivOfCardEq hcard)).trans
        (Equiv.sumCompl fun i => ∃ x, (P' x).1 = i))
  have he : ∀ x, (P' x).1 = e (P x).1 := fun x => by
    have hx : ∃ y, (P y).1 = (P x).1 := ⟨x, rfl⟩
    simp only [e, Equiv.trans_apply]
    rw [show (Equiv.sumCompl fun i => ∃ x, (P x).1 = i).symm (P x).1 = Sum.inl ⟨(P x).1, hx⟩ from
      (Equiv.symm_apply_eq _).2 rfl]
    exact ((hiff _ _).1 hx.choose_spec).symm
  choose r hr using fun x => CircleReparam.exists_through (hTm x) (hTm' x) (hT1 x) (hT1' x)
  refine ⟨e, fun i => if hi : ∃ x, (P x).1 = i then r hi.choose else CircleReparam.id,
    fun y => ⟨he y, ?_⟩⟩
  have hy : ∃ x, (P x).1 = (P y).1 := ⟨y, rfl⟩
  simp only [dif_pos hy]
  obtain ⟨k, hk, hky⟩ := hTy hy.choose y hy.choose_spec.symm
  obtain ⟨j, hj⟩ := hTj hy.choose k
  obtain ⟨j', hj'⟩ := hTj' hy.choose k
  rw [← hky] at hj hj'
  refine ⟨j' - j, ?_⟩
  have h1 := hr hy.choose k hk.le
  rw [hj, CircleReparam.map_add_int, hj'] at h1
  push_cast
  linarith

/-- The projection of a link meets itself only at the two visits of an arrow. -/
theorem shadow_eq_iff_visits (hL : L.IsGeneric) (hinj : Injective P)
    (hrange : ∀ p, p ∈ range P ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hmeet : ∀ a, L.shadow (P (a, true)).1 (P (a, true)).2 =
      L.shadow (P (a, false)).1 (P (a, false)).2)
    {i j : Fin L.numComponents} {t u : ℝ} :
    L.shadow i t = L.shadow j u ↔ (i = j ∧ ∃ k : ℤ, u = t + k) ∨
      ∃ a b, ((P (a, b)).1 = i ∧ ∃ k : ℤ, t = (P (a, b)).2 + k) ∧
        ((P (a, !b)).1 = j ∧ ∃ k : ℤ, u = (P (a, !b)).2 + k) := by
  have hboth : ∀ a b, L.shadow (P (a, b)).1 (P (a, b)).2 =
      L.shadow (P (a, !b)).1 (P (a, !b)).2 := fun a b => by
    cases b
    exacts [(hmeet a).symm, hmeet a]
  constructor
  · intro h
    by_cases hsame : i = j ∧ ∃ k : ℤ, u = t + k
    · exact .inl hsame
    refine .inr ?_
    have hsub : ∀ (i : Fin L.numComponents) (t : ℝ),
        L.shadow i (Int.fract t) = L.shadow i t := fun i t => by
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int]
    have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hdiff : ¬(i = j ∧ ∃ k : ℤ, Int.fract u = Int.fract t + k) := fun ⟨h₁, k, hk⟩ =>
      hsame ⟨h₁, k + ⌊u⌋ - ⌊t⌋, by rw [Int.fract, Int.fract] at hk; push_cast; linarith⟩
    have hqp : L.shadow i (Int.fract t) = L.shadow j (Int.fract u) := by rw [hsub, hsub, h]
    obtain ⟨⟨a, b⟩, hx⟩ := (hrange (i, Int.fract t)).2 ⟨hI t, (j, Int.fract u), hI u,
      fun ⟨h₁, k, hk⟩ => hdiff ⟨h₁.symm, -k, by push_cast; simp only at hk; linarith⟩, hqp.symm⟩
    refine ⟨a, b, ⟨congrArg Prod.fst hx, ⌊t⌋, by rw [hx]; exact (Int.fract_add_floor t).symm⟩, ?_⟩
    suffices hy : P (a, !b) = (j, Int.fract u) from
      ⟨congrArg Prod.fst hy, ⌊u⌋, by rw [hy]; exact (Int.fract_add_floor u).symm⟩
    rcases hL.double (i, Int.fract t) (P (a, !b)) (j, Int.fract u) (hI t)
      ((hrange _).1 ⟨_, rfl⟩).1 (hI u) (by simpa [hx] using hboth a b) hqp with h' | h' | h'
    · exact absurd (hinj (hx.trans h')) (by simp)
    · exact absurd ⟨congrArg Prod.fst h', 0, by simpa using (congrArg Prod.snd h').symm⟩ hdiff
    · exact h'
  · rintro (⟨rfl, k, rfl⟩ | ⟨a, b, ⟨rfl, k, rfl⟩, rfl, k', rfl⟩)
    · exact (L.shadow_add_int i t k).symm
    · rw [L.shadow_add_int, L.shadow_add_int, hboth]

end Canon.GaussDiagram

end
