import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Points
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Translation
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsDescent

/-!
# Torsors of a split torus on a curve

A torsor of a split torus on a smooth projective connected curve has a section on an affine open
through any given finitely many closed points: a local section near one more point is moved to
agree with a given one by a rational point of the torus with the required orders. Hence it has
sections on two affine charts.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.CurveBridge

open _root_.ClassicalLanglands.CurveBridge
open CurveField AlgebraicGeometry AlgebraicSet

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f]

include f

/-- A non-zero rational function with prescribed orders at finitely many closed points. -/
theorem exists_ord_eq (s : Finset (closedPoints X)) (n : closedPoints X → ℤ) :
    letI := functionFieldAlgebra f
    ∃ z : X.functionField, z ≠ 0 ∧ ∀ x ∈ s, ord (toPlace f x) z = n x := by
  classical
  let _ := functionFieldAlgebra f
  have := isCurveField f
  choose π hπ0 hπ using fun x : closedPoints X => exists_ord_eq_one (toPlace f x)
  let a : closedPoints X → X.functionField := fun x => π x ^ n x
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ s, ∀ y ∈ s, |ord (toPlace f y) (a x)| + |n y| < N :=
    ⟨(∑ x ∈ s, ∑ y ∈ s, ((ord (toPlace f y) (a x)).natAbs + (n y).natAbs)) + 1, fun x hx y hy => by
      have h1 := Finset.single_le_sum
        (f := fun y => (ord (toPlace f y) (a x)).natAbs + (n y).natAbs)
        (fun _ _ => Nat.zero_le _) hy
      have h2 := Finset.single_le_sum
        (f := fun x => ∑ y ∈ s, ((ord (toPlace f y) (a x)).natAbs + (n y).natAbs))
        (fun _ _ => Nat.zero_le _) hx
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      omega⟩
  by_cases hs : s.Nonempty
  swap
  · exact ⟨1, one_ne_zero, fun x hx => absurd ⟨x, hx⟩ hs⟩
  have hsub (x : closedPoints X) :
      toPlace f x ∉ (s.erase x).image (toPlace f) := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun y hy h => (Finset.ne_of_mem_erase hy) (toPlace_injective f h)
  choose e he he' using fun x : closedPoints X =>
    exists_near_one (toPlace f x) ((s.erase x).image (toPlace f)) (hsub x) (2 * N)
  let z := ∑ x ∈ s, a x * e x
  have key : ∀ y ∈ s, z - a y = 0 ∨ n y < ord (toPlace f y) (z - a y) := by
    intro y hy
    have hmem (b : X.functionField) (hb : b ≠ 0) (c : X.functionField)
        (hc : c = 0 ∨ ((2 * N : ℕ) : ℤ) ≤ ord (toPlace f y) c)
        (hbN : |ord (toPlace f y) b| + |n y| < N) :
        b * c = 0 ∨ n y < ord (toPlace f y) (b * c) := by
      refine hc.imp (fun h => by rw [h, mul_zero]) fun h => ?_
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [CurveField.ord_zero] at h
        have := abs_nonneg (ord (toPlace f y) b)
        have := abs_nonneg (n y)
        omega
      rw [ord_mul _ hb hc0]
      have := neg_abs_le (ord (toPlace f y) b)
      have := le_abs_self (n y)
      omega
    have hne : ∀ x, a x ≠ 0 := fun x => zpow_ne_zero _ (hπ0 x)
    have hsplit : z - a y = a y * (e y - 1) + ∑ x ∈ s.erase y, a x * e x := by
      simp only [z]
      rw [← Finset.add_sum_erase s _ hy]
      ring
    rw [hsplit]
    have hall : ∀ t ∈ ({a y * (e y - 1)} : Multiset X.functionField) +
        ((s.erase y).val.map fun x => a x * e x),
        t = 0 ∨ n y < ord (toPlace f y) t := by
      intro t ht
      rcases Multiset.mem_add.1 ht with ht | ht
      · rw [Multiset.mem_singleton.1 ht]
        exact hmem _ (hne y) _ (he y) (hN y hy y hy)
      · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ht
        have hx' : x ≠ y ∧ x ∈ s := Finset.mem_erase.1 hx
        exact hmem _ (hne x) _ (he' x (toPlace f y) (Finset.mem_image_of_mem _
          (Finset.mem_erase.2 ⟨hx'.1.symm, hy⟩))) (hN x hx'.2 y hy)
    have hsum : a y * (e y - 1) + ∑ x ∈ s.erase y, a x * e x =
        (({a y * (e y - 1)} : Multiset X.functionField) +
          ((s.erase y).val.map fun x => a x * e x)).sum := by
      simp [Finset.sum]
    rw [hsum]
    revert hall
    induction (({a y * (e y - 1)} : Multiset X.functionField) +
        ((s.erase y).val.map fun x => a x * e x)) using Multiset.induction_on with
    | empty => simp
    | cons t m ih =>
      intro hall
      rw [Multiset.sum_cons]
      have h1 := hall t (Multiset.mem_cons_self _ _)
      have h2 := ih fun u hu => hall u (Multiset.mem_cons_of_mem hu)
      by_cases h0 : t + m.sum = 0
      · exact Or.inl h0
      rcases h1 with h1 | h1
      · simpa [h1] using h2
      rcases h2 with h2 | h2
      · exact Or.inr (by rwa [h2, add_zero])
      exact Or.inr (lt_of_lt_of_le (lt_min h1 h2) (le_ord_add _ h0))
  have hord : ∀ y ∈ s, z ≠ 0 ∧ ord (toPlace f y) z = n y := by
    intro y hy
    have ha : ord (toPlace f y) (a y) = n y := by rw [ord_zpow, hπ, mul_one]
    rcases key y hy with h | h
    · rw [sub_eq_zero.1 h]; exact ⟨zpow_ne_zero _ (hπ0 y), ha⟩
    by_cases hd : z - a y = 0
    · rw [sub_eq_zero.1 hd]; exact ⟨zpow_ne_zero _ (hπ0 y), ha⟩
    have := ord_add_eq_of_lt (toPlace f y) (zpow_ne_zero _ (hπ0 y)) hd (by rwa [ha])
    rwa [add_sub_cancel, ha] at this
  exact ⟨z, (hord _ hs.choose_spec).1, fun y hy => (hord y hy).2⟩

end SatakeTheory.RankOne.ClassicalLanglands.CurveBridge
