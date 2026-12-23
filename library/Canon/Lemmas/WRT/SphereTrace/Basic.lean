/-
The normalised traces of banded links in the 3-sphere at level three.
-/
import Canon.Lemmas.WRT.GreatCircleTrace
import Canon.Lemmas.WRT.SphereTrace.LevelThree
import Canon.Lemmas.WRT.SphereTrace.Linking

/-!
# Banded links in the 3-sphere at level three

At the level `p = 6` the normalised trace of a banded link with `k` components in the 3-sphere is
`(-1) ^ k (-A ^ 3) ^ q`, where `q` is the sum of the entries of the linking matrix, with the
framings of the bands on the diagonal.  This holds on every surgery presentation: the linking
numbers of the presentation determine those of the banded link, and a shift of the variables of the
Gauss sum in the numerator turns it into the one in the denominator.

## Main results

* `WRT.SphereTrace.eq_of_isLinkTrace_three`: this value.
-/

open scoped Manifold ContDiff Matrix
open Metric Polynomial Finset

namespace WRT.SphereTrace

/-- A root of the twelfth cyclotomic polynomial is a root of `X ^ 4 - X ^ 2 + 1`. -/
theorem pow_four_sub_of_isRoot {R : Type*} [CommRing R] {a : R}
    (h : (cyclotomic (4 * 3) R).IsRoot a) : a ^ 4 - a ^ 2 + 1 = 0 := by
  rw [show 4 * 3 = 6 * 2 by rfl, ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (by norm_num),
    cyclotomic_six, IsRoot.def] at h
  simpa [expand_eval, ← pow_mul] using h

/-- **The shift of the Gauss sum.**  If the matrix `B` sends `a` to a vector that vanishes on the
summed variables, the sum over the other variables equal to `1` is a power of `μ` times the sum
over the other variables equal to `0`. -/
theorem sum_zpow_eq {G : Type*} [CommRing G] {μ : Gˣ} (hμ : μ ^ 2 = -1) {n k : ℕ}
    {B : Matrix (Fin (n + k)) (Fin (n + k)) ℤ} (hB : B.IsSymm) {a : Fin (n + k) → ℤ}
    (ha : ∀ j : Fin k, a (Fin.natAdd n j) = 1) (h0 : ∀ i : Fin n, (B *ᵥ a) (Fin.castAdd k i) = 0) :
    ∑ y ∈ Fintype.piFinset fun _ : Fin n => range 2,
        ((μ ^ ((fun i => ((Fin.append y (fun _ => 1) i : ℕ) : ℤ)) ⬝ᵥ B *ᵥ
          fun i => ((Fin.append y (fun _ => 1) i : ℕ) : ℤ)) : Gˣ) : G) =
      ((μ ^ ∑ j : Fin k, (B *ᵥ a) (Fin.natAdd n j) : Gˣ) : G) *
        ∑ y ∈ Fintype.piFinset fun _ : Fin n => range 2,
          ((μ ^ ((fun i => ((Fin.append y (fun _ => 0) i : ℕ) : ℤ)) ⬝ᵥ B *ᵥ
            fun i => ((Fin.append y (fun _ => 0) i : ℕ) : ℤ)) : Gˣ) : G) := by
  rw [mul_sum]
  let φ : (Fin n → ℕ) → Fin n → ℕ := fun y i => (y i + (a (Fin.castAdd k i)).natAbs) % 2
  have hφ : ∀ y, φ y ∈ Fintype.piFinset fun _ : Fin n => range 2 := fun y =>
    Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.mod_lt _ two_pos)
  have hφφ : ∀ y ∈ Fintype.piFinset fun _ : Fin n => range 2, φ (φ y) = y := fun y hy =>
    funext fun i => by
      have := mem_range.1 (Fintype.mem_piFinset.1 hy i)
      simp only [φ]
      omega
  refine sum_nbij' φ φ (fun y _ => hφ y) (fun y _ => hφ y) hφφ hφφ fun y _ => ?_
  rw [← Units.val_mul, ← zpow_add]
  refine congrArg Units.val (Checks.QuarterTurn.zpow_eq_of_dvd hμ ?_)
  let v : Fin (n + k) → ℤ := fun i => ((Fin.append y (fun _ => 1) i : ℕ) : ℤ)
  let z : Fin (n + k) → ℤ := fun i => ((Fin.append (φ y) (fun _ => 0) i : ℕ) : ℤ)
  have h1 : 4 ∣ (v - a) ⬝ᵥ B *ᵥ (v - a) - z ⬝ᵥ B *ᵥ z := by
    refine Checks.QuarterTurn.four_dvd_sub hB fun x => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp only [v, z, φ, Pi.sub_apply, Fin.append_left]
      omega
    · simp [v, z, ha]
  have h2 : v ⬝ᵥ B *ᵥ v = ∑ j : Fin k, (B *ᵥ a) (Fin.natAdd n j) + (v - a) ⬝ᵥ B *ᵥ (v - a) := by
    have h3 : (v - a) ⬝ᵥ B *ᵥ a = 0 := by
      simp [dotProduct, Fin.sum_univ_add, h0, v, ha]
    have h4 : a ⬝ᵥ B *ᵥ a = ∑ j : Fin k, (B *ᵥ a) (Fin.natAdd n j) := by
      rw [dotProduct, Fin.sum_univ_add]
      simp [h0, ha]
    have h5 : a ⬝ᵥ B *ᵥ (v - a) = (v - a) ⬝ᵥ B *ᵥ a := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq, dotProduct_comm]
    calc v ⬝ᵥ B *ᵥ v = (a + (v - a)) ⬝ᵥ B *ᵥ (a + (v - a)) := by rw [add_sub_cancel]
      _ = _ := by
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h5, h3, h4]
        ring
  rw [h2, add_sub_add_left_eq_sub]
  exact h1

/-- The linking matrix of a presentation on a diagram of it. -/
theorem framedLinkingMatrix_eq {m : ℕ} {D : Diagram.PD} {o : D.Orientation}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {lab : D.Component → Fin m}
    (h : IsMatchedDiagram D o L lab) (f : Fin m → ℤ) (s t : D.Component) :
    framedLinkingMatrix D o (fun s => f (lab s)) s t = L.linkingMatrix f (lab s) (lab t) := by
  obtain ⟨hlab, K, P, comp, par, hiso, hP, hM, hcomp⟩ := h
  simp only [framedLinkingMatrix, Knot.Link.linkingMatrix, Matrix.of_apply]
  by_cases hst : s = t
  · rw [if_pos hst, if_pos (congrArg lab hst)]
  · rw [if_neg hst, if_neg (hlab.1.ne hst), hM.linking_eq hP (Equiv.ofBijective lab hlab) hcomp hst,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso]
    rfl

/-- **Banded links in the 3-sphere at level three.**  The normalised trace of a banded link with
`k` components is `(-1) ^ k (-A ^ 3) ^ q`, with `q` the sum of the entries of its linking matrix,
on every surgery presentation. -/
theorem eq_of_isLinkTrace_three {F : Type*} [CommRing F] {A : Fˣ} {k : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {TK : Knot.Tube K} {t : F}
    (h : IsLinkTrace A 3 (Manifold.sphereOrientation 3) TK t) :
    t = (-1) ^ k * ((twistFactor A 1 ^ ∑ i, ∑ j,
      K.linkingMatrix (fun i => (TK.corePair i).sphereLinkingNumber 0 1) i j : Fˣ) : F) := by
  obtain ⟨-, hA, n, L, T, g, D, oD, lab, hfr, hsur, hcarry, hmatch, hu, ht⟩ := h
  replace hA := pow_four_sub_of_isRoot hA
  obtain ⟨a, ha, h0, h1⟩ := exists_linkingVector hsur hcarry
  have hfr' : (fun i => (T.corePair i).sphereLinkingNumber 0 1) = L.framing := funext hfr
  rw [hfr'] at h0 h1
  have hB := framedLinkingMatrix_eq hmatch L.framing
  have hsymm : (L.toLink.linkingMatrix L.framing).IsSymm := Matrix.IsSymm.ext fun x y => by
    obtain ⟨s, rfl⟩ := hmatch.1.2 x
    obtain ⟨t, rfl⟩ := hmatch.1.2 y
    rw [← hB, ← hB, framedLinkingMatrix, Matrix.of_apply, Matrix.of_apply]
    rcases eq_or_ne s t with rfl | hst
    · rfl
    · rw [if_neg hst, if_neg hst.symm]
      exact D.isPlanar.sum_sign_comm oD (fun d => D.componentOf d = t)
        (fun d => D.componentOf d = s) (fun d => by rw [D.componentOf_edge])
        (fun d => by rw [D.componentOf_opp])
        (fun d => by rw [D.componentOf_edge]) (fun d => by rw [D.componentOf_opp])
  have hμ : twistFactor A 1 ^ 2 = -1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, coe_twistFactor_one]
    push_cast
    linear_combination ((A : F) ^ 2 + 1) * hA
  have h2 := traceBracket_three hA D oD hmatch.1 L.framing hB one_lt_two
  have h3 := traceBracket_three hA D oD hmatch.1 L.framing hB two_pos
  rw [sum_zpow_eq hμ hsymm ha h0] at h2
  rw [mul_zero, pow_zero, one_mul] at h3
  refine hu.mul_right_cancel (ht.trans (h2.trans ?_))
  rw [← h3, mul_one, mul_assoc]
  refine congrArg (fun x : ℤ => (-1) ^ k * (((twistFactor A 1 ^ x : Fˣ) : F) * _)) ?_
  exact sum_congr rfl fun j _ => h1 j

/-- At level three the great circle of the 3-sphere with its band of framing `f` has exactly one
normalised trace, the number `-(-A ^ 3) ^ f`. -/
theorem isLinkTrace_three_greatCircle_iff {F : Type*} [CommRing F] {A : Fˣ}
    (hA : (cyclotomic (4 * 3) F).IsRoot (A : F)) (f : ℤ) (t : F) :
    IsLinkTrace A 3 (Manifold.sphereOrientation 3) (Knot.SphereTube.tube f) t ↔
      t = -((twistFactor A 1 ^ f : Fˣ) : F) := by
  refine ⟨fun h => (eq_of_isLinkTrace_three h).trans ?_, fun h => ?_⟩
  · simp [Knot.Link.linkingMatrix, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  · have h1 := pow_four_sub_of_isRoot hA
    have hi : (A : F) ^ 2 * (((A ^ 2)⁻¹ : Fˣ) : F) = 1 := by
      rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
    have hδ : -((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ) = -1 := by
      rw [Units.val_pow_eq_pow_val]
      linear_combination -(((A ^ 2)⁻¹ : Fˣ) : F) * h1 + ((A : F) ^ 2 - 1) * hi
    have h2 := isColouredLinkTrace_greatCircle A (r := 3) (by norm_num) hA f 2
    rw [hδ] at h2
    rw [h]
    unfold IsLinkTrace
    simpa using h2

end WRT.SphereTrace
