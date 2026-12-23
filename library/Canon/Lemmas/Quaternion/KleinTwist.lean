/-
Maps of the plane into the rotation group that are twisted by two anticommuting quaternions.
-/
import Canon.Lemmas.Quaternion.AdPair
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# No map of the plane is twisted by two anticommuting unit quaternions

The unit quaternions cover the space `Quaternion.ImPairs` of pairs of anticommuting square roots
of `-1`, a copy of the rotation group of three-space, twice, by `p ↦ (p i p̄, p j p̄)`.  A map of
the plane into this space lifts to the unit quaternions, the plane being simply connected.  If
the map turned into its conjugate by `u` under `x ↦ x + 1` and into its conjugate by `v` under
`y ↦ y + 1`, the lift would be multiplied by `±u` and by `±v`, and the two ways from `(0, 0)` to
`(1, 1)` would give `u v = v u`.  So no such map exists when `u` and `v` anticommute: the flat
bundle of rotation groups over the two-torus with these two holonomies has no section.

## Main definitions and results

* `Quaternion.adPairCover`: the map `p ↦ (p i p̄, p j p̄)` to `Quaternion.ImPairs`, a covering map
  (`Quaternion.isCoveringMap_adPairCover`).
* `Quaternion.conjPair`: conjugation of both members of a pair by a quaternion.
* `Quaternion.not_exists_continuous_conjPair_twist`: no continuous map of the plane to
  `Quaternion.ImPairs` is twisted by two anticommuting unit quaternions.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace Quaternion

/-- The map `p ↦ (p i p̄, p j p̄)` from the unit quaternions to the space of pairs of anticommuting
square roots of `-1`. -/
def adPairCover (p : sphere (0 : ℍ[ℝ]) 1) : ImPairs :=
  ⟨adPair p, adPair_mem p⟩

/-- The map `p ↦ (p i p̄, p j p̄)` is a covering map of the space of pairs of anticommuting square
roots of `-1` by the unit quaternions. -/
theorem isCoveringMap_adPairCover : IsCoveringMap adPairCover :=
  (Manifold3.SphereQuotient.isCoveringMap_mk signSubgroup).homeomorph_comp adPairHomeomorph

/-- Both members of a pair of quaternions conjugated by the quaternion `u`. -/
def conjPair (u : ℍ[ℝ]) (r : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (u * r.1 * star u, u * r.2 * star u)

/-- The pair of a product of unit quaternions is the pair of the second factor conjugated by the
first. -/
theorem adPair_mul (u p : sphere (0 : ℍ[ℝ]) 1) :
    adPair (u * p) = conjPair (u : ℍ[ℝ]) (adPair p) := by
  have h (a b c : ℍ[ℝ]) : a * b * c * star (a * b) = a * (b * c * star b) * star a := by
    rw [star_mul]
    simp only [mul_assoc]
  exact Prod.ext (h _ _ _) (h _ _ _)

/-- Opposite unit quaternions have the same pair. -/
theorem adPair_neg (p : sphere (0 : ℍ[ℝ]) 1) : adPair (-p) = adPair p :=
  adPair_eq_iff.2 (Or.inr (neg_neg p).symm)

/-- **No map of the plane is twisted by two anticommuting unit quaternions.**  There is no
continuous map `f` of the plane to the pairs of anticommuting square roots of `-1` such that
`f (x + 1, y)` is `f (x, y)` conjugated by `u` and `f (x, y + 1)` is `f (x, y)` conjugated by
`v`, when the unit quaternions `u` and `v` anticommute. -/
theorem not_exists_continuous_conjPair_twist {u v : sphere (0 : ℍ[ℝ]) 1}
    (huv : (u : ℍ[ℝ]) * v = -((v : ℍ[ℝ]) * u)) :
    ¬ ∃ f : ℝ × ℝ → ℍ[ℝ] × ℍ[ℝ], Continuous f ∧ (∀ q, f q ∈ ImPairs) ∧
      (∀ x y, f (x + 1, y) = conjPair (u : ℍ[ℝ]) (f (x, y))) ∧
      ∀ x y, f (x, y + 1) = conjPair (v : ℍ[ℝ]) (f (x, y)) := by
  rintro ⟨f, hf, hmem, hx, hy⟩
  -- lift `f` to the unit quaternions
  let F : C(ℝ × ℝ, ImPairs) := ⟨fun q => ⟨f q, hmem q⟩, hf.subtype_mk _⟩
  obtain ⟨p₀, hp₀⟩ := exists_adPair_eq (hmem 0)
  obtain ⟨t, ⟨-, ht⟩, -⟩ := isCoveringMap_adPairCover.existsUnique_continuousMap_lifts F 0 p₀
    (Subtype.ext hp₀)
  have htf : ∀ q, adPair (t q) = f q := fun q => congrArg Subtype.val (congrFun ht q)
  -- a shift that conjugates `f` by `w` multiplies the lift by `w` or by `-w`
  have key : ∀ (w : sphere (0 : ℍ[ℝ]) 1) (s : ℝ × ℝ → ℝ × ℝ), Continuous s →
      (∀ q, f (s q) = conjPair (w : ℍ[ℝ]) (f q)) →
      ∃ ε : ℍ[ℝ], (ε = 1 ∨ ε = -1) ∧ ∀ q, (t (s q) : ℍ[ℝ]) = ε * ((w : ℍ[ℝ]) * t q) := by
    intro w s hs hws
    have hcomp : ∀ q, adPair (t (s q)) = adPair (w * t q) := fun q => by
      rw [htf, hws, adPair_mul, htf]
    rcases adPair_eq_iff.1 (hcomp 0) with h | h
    · refine ⟨1, Or.inl rfl, fun q => ?_⟩
      have h' := congrFun (isCoveringMap_adPairCover.eq_of_comp_eq
        (g₁ := fun q => t (s q)) (g₂ := fun q => w * t q) (t.continuous.comp hs)
        (continuous_const.mul t.continuous) (funext fun q => Subtype.ext (hcomp q)) 0 h.symm) q
      rw [one_mul]
      exact congrArg Subtype.val h'
    · refine ⟨-1, Or.inr rfl, fun q => ?_⟩
      have h' := congrFun (isCoveringMap_adPairCover.eq_of_comp_eq
        (g₁ := fun q => t (s q)) (g₂ := fun q => -(w * t q)) (t.continuous.comp hs)
        (continuous_const.mul t.continuous).neg
        (funext fun q => Subtype.ext ((hcomp q).trans (adPair_neg _).symm)) 0
        (by rw [h, neg_neg])) q
      rw [neg_one_mul]
      exact congrArg Subtype.val h'
  obtain ⟨ε₁, hε₁, hX⟩ := key u (fun q => (q.1 + 1, q.2)) (by fun_prop) fun q => hx q.1 q.2
  obtain ⟨ε₂, hε₂, hY⟩ := key v (fun q => (q.1, q.2 + 1)) (by fun_prop) fun q => hy q.1 q.2
  -- the two ways from `(0, 0)` to `(1, 1)`
  have h1 : (t (0 + 1, 0 + 1) : ℍ[ℝ]) = ε₁ * ((u : ℍ[ℝ]) * (ε₂ * ((v : ℍ[ℝ]) * t (0, 0)))) := by
    rw [hX (0, 0 + 1), hY (0, 0)]
  have h2 : (t (0 + 1, 0 + 1) : ℍ[ℝ]) = ε₂ * ((v : ℍ[ℝ]) * (ε₁ * ((u : ℍ[ℝ]) * t (0, 0)))) := by
    rw [hY (0 + 1, 0), hX (0, 0)]
  have h3 : (u : ℍ[ℝ]) * v * t (0, 0) = (v : ℍ[ℝ]) * u * t (0, 0) := by
    have h := h1.symm.trans h2
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
      simpa [mul_assoc] using h
  have h4 : (u : ℍ[ℝ]) * v = (v : ℍ[ℝ]) * u := by
    have hs (p : sphere (0 : ℍ[ℝ]) 1) : (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
      simp
    have h := congrArg (· * star (t (0, 0) : ℍ[ℝ])) h3
    simpa [mul_assoc, hs] using h
  have h5 : (v : ℍ[ℝ]) * u = 0 := by
    have h : (v : ℍ[ℝ]) * u = -((v : ℍ[ℝ]) * u) := h4.symm.trans huv
    have h' : (2 : ℝ) • ((v : ℍ[ℝ]) * u) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h').resolve_left two_ne_zero
  have h6 : ‖(v : ℍ[ℝ]) * u‖ = 1 := by
    rw [norm_mul, mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 u.2, mul_one]
  rw [h5, norm_zero] at h6
  exact zero_ne_one h6

end Quaternion
