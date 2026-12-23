/-
In Euclidean 3-space, complete resolutions and positive complete resolutions of singular links
give the same Vassiliev invariants.
-/
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Vassiliev.SignedUnfolding

/-!
# Resolutions and positive resolutions

A complete resolution of a singular link (`Knot.MarkedSingularLink.IsUnsignedResolution`) names the
two resolutions of each double point `true` and `false` in an arbitrary way.  In `ℝ³` the two
resolutions can be told apart: an unfolding is positive at the `j`-th double point if the velocities
of the two branches and the velocity at which the first moves away from the second as `u j` grows
have positive triple product.

* `Knot.MarkedSingularLink.IsUnfolding.isCurveUnfolding`,
  `Knot.MarkedSingularLink.isUnfolding_of_isCurveUnfolding`: unfoldings of singular links of `ℝ³` in
  terms of plain functions.
* `Knot.MarkedSingularLink.IsUnsignedResolution.sum_eq_zero_of_forall_pos`: if the alternating sum
  of a function of links vanishes over the corners of all positive unfoldings of a singular link, it
  vanishes over all its complete resolutions.
* `Knot.MarkedSingularLink.IsUnsignedResolution.exists_xor_pos`: every complete resolution consists
  of the corners of a positive unfolding after exchanging the names of the two resolutions at some
  double points.
* `Knot.Link.isVassilievOfOrderLE_iff_forall_pos`: a function of links in `ℝ³` is a Vassiliev
  invariant of order at most `d` exactly when it is an isotopy invariant and its alternating sums
  over the corners of the positive unfoldings of the singular links with more than `d` double
  points vanish, which is the definition by the Vassiliev skein relation with positive and
  negative resolutions.
-/

open Function Finset
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n k : ℕ}

namespace MarkedSingularLink

variable {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k}
  {F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- An unfolding of a singular link of `ℝ³` satisfies the conditions of an unfolding of plain
curves. -/
theorem IsUnfolding.isCurveUnfolding (hF : K.IsUnfolding F) :
    Vassiliev.IsCurveUnfolding K.toFun K.branch F := by
  refine ⟨fun i => contMDiff_pi_prod_iff_contDiff.1 (hF.contMDiff_uncurry i), hF.apply_zero,
    fun u i t => ?_, hF.eq_iff, fun u j hu => ?_⟩
  · rw [← velocity_eq_deriv]
    exact fun h => hF.mfderiv_ne_zero u i t ((velocity_eq_zero_iff _ _).1 h)
  · have h := hF.linearIndependent u j hu
    simp only [velocity_eq_deriv] at h
    exact h

/-- A family of plain curves that satisfies the conditions of an unfolding of the curves of a
singular link of `ℝ³` is an unfolding of it. -/
theorem isUnfolding_of_isCurveUnfolding (h : Vassiliev.IsCurveUnfolding K.toFun K.branch F) :
    K.IsUnfolding F :=
  isUnfolding_of_contDiff K F h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- The triple product of the velocities of the two branches and of the velocity of separation on
a wall of an unfolding in `ℝ³`, in terms of velocities of curves in a manifold. -/
theorem wallTriple_eq_velocity (F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (br : Fin k → Bool → Fin n × ℝ) (j : Fin k) (u : Fin k → ℝ) :
    Vassiliev.wallTriple F br j u = tripleProduct
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (br j true).1) (br j true).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (br j false).1) (br j false).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => F (update u j s) (br j true).1 (br j true).2) 0 -
        velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => F (update u j s) (br j false).1 (br j false).2) 0) := by
  simp only [velocity_eq_deriv]
  rfl

/-- **Positive resolutions suffice.**  Let `v` be a function of links in `ℝ³` with values in an
abelian group and `K` a singular link.  If the alternating sum of `v` vanishes over the corners
of every unfolding of `K` in which, on each wall `u j = 0`, the velocities of the two branches
through the `j`-th double point and the velocity at which the first moves away from the second
have positive triple product, then it vanishes over every complete resolution of `K`. -/
theorem IsUnsignedResolution.sum_eq_zero_of_forall_pos {A : Type*} [AddCommGroup A]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A)
    (H : ∀ (F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
      (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      K.IsUnfolding F →
      (∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
        (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j true).1) (K.branch j true).2)
        (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j false).1) (K.branch j false).2)
        (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun s => F (update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
          velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun s => F (update u j s) (K.branch j false).1 (K.branch j false).2) 0)) →
      (∀ ε i t, T ε i t = F (fun j => if ε j then 1 else -1) i t) →
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card • v (T ε) = 0)
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsUnsignedResolution T) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  classical
  obtain ⟨F, hF, hTF⟩ := hT
  let g : (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) → A := fun c =>
    if h : ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      ∀ i t, L i t = c i t then v h.choose else 0
  have hg : ∀ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)), (∀ i t, L i t = c i t) → g c = v L := by
    intro L c hL
    have h : ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        ∀ i t, L i t = c i t := ⟨L, hL⟩
    have e : h.choose = L := Link.ext fun i t => (h.choose_spec i t).trans (hL i t).symm
    simp only [g, dif_pos h, e]
  have key := Vassiliev.IsCurveUnfolding.sum_corner_eq_zero_of_forall_pos g
    (γ := K.toFun) (br := K.branch) (fun G hG hpos => ?_) hF.isCurveUnfolding
  · simp only [hg _ _ (hTF _)] at key
    exact key
  · have hG' := isUnfolding_of_isCurveUnfolding hG
    have h := H G (fun ε => hG'.link (fun j => if ε j then 1 else -1)
      (IsUnfolding.corner_ne_zero ε)) hG'
      (fun u j hu => by rw [← wallTriple_eq_velocity]; exact hpos u j hu) (fun _ _ _ => rfl)
    simp only [hg _ _ (fun i t => hG'.link_apply _ (IsUnfolding.corner_ne_zero _) i t)]
    exact h

/-- **Every complete resolution becomes positive after exchanging names.**  For a complete
resolution `T` of a singular link of `ℝ³` there are a set of double points, marked by `σ`, and an
unfolding that is positive on every wall, whose corners are the links of `T` with the names
`true` and `false` exchanged at the marked double points. -/
theorem IsUnsignedResolution.exists_xor_pos
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsUnsignedResolution T) :
    ∃ (σ : Fin k → Bool) (F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)),
      K.IsUnfolding F ∧
      (∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
        (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j true).1) (K.branch j true).2)
        (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j false).1) (K.branch j false).2)
        (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun s => F (update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
          velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun s => F (update u j s) (K.branch j false).1 (K.branch j false).2) 0)) ∧
      ∀ (ε : Fin k → Bool) (i : Fin n) (t : ℝ),
        T (fun j => xor (σ j) (ε j)) i t = F (fun j => if ε j then 1 else -1) i t := by
  obtain ⟨F, hF, hTF⟩ := hT
  obtain ⟨σ, hσ, hpos⟩ := hF.isCurveUnfolding.exists_negCoords_pos
  refine ⟨σ, fun u => F (Vassiliev.negCoords σ u), isUnfolding_of_isCurveUnfolding hσ,
    fun u j hu => ?_, fun ε i t => ?_⟩
  · have h := hpos u j hu
    rw [wallTriple_eq_velocity] at h
    exact h
  · rw [hTF, ← Vassiliev.negCoords_corner]

end MarkedSingularLink

/-- **Vassiliev invariants by positive and negative resolutions.**  A function `v` of links in
`ℝ³` is a Vassiliev invariant of order at most `d` exactly when it takes the same value on
isotopic links and, for every singular link `K` with more than `d` double points, the alternating
sum of `v` vanishes over the corners of every unfolding of `K` that is positive on each wall: the
velocities of the two branches through the double point and the velocity at which the first moves
away from the second have positive triple product, so that the corner with `u j = 1` has a
positive crossing and that with `u j = -1` a negative crossing in place of the `j`-th double
point. -/
theorem Link.isVassilievOfOrderLE_iff_forall_pos {A : Type*} [AddCommGroup A] (d : ℕ)
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A) :
    Link.IsVassilievOfOrderLE d v ↔
      (∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L' → v L = v L') ∧
      ∀ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) n k)
        (F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
        (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        d < k → K.IsUnfolding F →
        (∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
          (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j true).1) (K.branch j true).2)
          (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j false).1)
            (K.branch j false).2)
          (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (fun s => F (update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
            velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (fun s => F (update u j s) (K.branch j false).1 (K.branch j false).2) 0)) →
        (∀ ε i t, T ε i t = F (fun j => if ε j then 1 else -1) i t) →
        ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k K F T hk hF _ hT => h2 k K T hk ⟨F, hF, hT⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k K T hk hT => hT.sum_eq_zero_of_forall_pos v
      fun F T' hF hpos hT' => h2 k K F T' hk hF hpos hT'⟩

end Knot
